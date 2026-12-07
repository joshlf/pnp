/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BLS85QualOracleAccessAndClassCore

/-!
# Qualitative Relativization Equivalences (Book–Long–Selman 1985 Core Theorems)

This module proves the main qualitative relativization equivalence theorems and unrestricted-oracle
contrasts of Ronald V. Book, Timothy J. Long, and Alan L. Selman,
*"Qualitative relativizations of complexity classes"*,
*Journal of Computer and System Sciences* **30**(3):395–413 (June 1985),
`doi:10.1016/0022-0000(85)90053-4`.

## Architecture

1. **Class Equations, Structural Inclusions, and Empty-Oracle Coincidences (Section 1):**
   Defines `PEqNP`, `NPEqCoNP`, `PEqPSPACE`, `NPEqPSPACE`, proves alternating depth padding
   `altEval_extend_depth`, establishes complementation closures and `P ⊆ NP ⊆ PSPACE` across
   unrelativized, unrestricted, non-adaptive, and deterministic-pool hierarchies, proves
   `P^A = P^A_{det-pool}` for every oracle `A`, and establishes exact coincidences at
   `emptyOracle`.
2. **`P`-Oracle Inlining, Tally Collapse, and `NP ∩ co-NP` Oracle Closure (Section 2):**
   Proves `P^A = P`, `NP^A = NP`, `PSPACE^A = PSPACE` for `A ∈ P`; unconditional non-adaptive
   collapse `P^T = P_{||}^T`, `NP^T = NP_{||}^T`, `PSPACE^T = PSPACE_{||}^T` for every tally
   oracle `T`; and full adaptive closure `NP^{NP ∩ co-NP} = NP` and `P^{NP ∩ co-NP} = NP ∩ co-NP`
   via the oracle-free pool-coverage checker `checkPoolB` and `zipCertWord`.
3. **Qualitative Relativization Equivalences & Flagship Theorem 1 (Section 3):**
   Proves **Flagship Theorem 1 (`bls85_qual_p_eq_np_iff_pos_or_nonadapt_rel`)** uniting
   deterministic-pool (`NP_Q(A) = P_Q(A)`), non-adaptive (`NP_{||}^A = P_{||}^A`), monotone
   non-adaptive, tally-oracle, `P`-oracle, and `NP ∩ co-NP`-oracle characterizations of `P = NP`,
   alongside qualitative equivalences for `NP = co-NP`, `P = PSPACE`, and `NP = PSPACE`.
4. **Computable Gödel Coding & Unrestricted Oracles `sepOracle` and `colOracle` (Section 4):**
   Constructs computable round-trip Gödel encodings of `OracleWordProg`, `OracleBoolProg`,
   `NDetOracleMachine`, and `AltPolyMachine`; constructs the Baker–Gill–Solovay diagonal oracle
   `sepOracle` simultaneously separating `NP^{sepOracle}` (and `NP_+^{sepOracle}`) from
   `NP^{sepOracle}_{det-pool}`, `P^{sepOracle}`, and `co-NP^{sepOracle}`; and constructs the
   length-guarded universal `AltPolyMachine` oracle `colOracle` collapsing
   `PSPACE^{colOracle} = P^{colOracle}`.
5. **Flagship Theorems 2 & 3 (Section 5):**
   Packages `bls85_qual_np_cap_conp_and_sparse` and `bls85_unrestricted_oracle_breaks_qual_collapse`.
-/

set_option autoImplicit false

namespace PNP.BLS85

/-! ## Section 1: Class Equations, Depth Padding, Inclusions, and Empty-Oracle Coincidences -/

/-- Unrelativized `P = NP` equation inside the clocked `OracleBoolProg` model. -/
def PEqNP : Prop := ∀ L : Lang, InNP L ↔ InP L

/-- Unrelativized `NP = co-NP` equation inside the clocked `OracleBoolProg` model. -/
def NPEqCoNP : Prop := ∀ L : Lang, InNP L ↔ InCoNP L

/-- Unrelativized `P = PSPACE` equation inside the clocked `OracleBoolProg` model. -/
def PEqPSPACE : Prop := ∀ L : Lang, InPSPACE L ↔ InP L

/-- Unrelativized `NP = PSPACE` equation inside the clocked `OracleBoolProg` model. -/
def NPEqPSPACE : Prop := ∀ L : Lang, InPSPACE L ↔ InNP L

/-- Monotone non-adaptive `NP_{||,+}^A`: decided by an oracle-free `(queryGen, post)` whose
induced language is monotone in the oracle `A`. -/
def InNPNonAdaptPos (A : Oracle) (L : Lang) : Prop :=
  ∃ (queryGen : OracleWordProg) (post : NDetOracleMachine),
    IsOracleFreeW queryGen = true ∧ IsOracleFreeB post.verifier = true ∧
    (∀ A₁ A₂ : Oracle, oracleSub A₁ A₂ → ∀ x : Word,
      post.accepts emptyOracle (QualNonAdaptive queryGen A₁ x) = true →
      post.accepts emptyOracle (QualNonAdaptive queryGen A₂ x) = true) ∧
    ∀ x : Word, post.accepts emptyOracle (QualNonAdaptive queryGen A x) = L x

/-- Monotone non-adaptive `P_{||,+}^A`: decided by an oracle-free `(queryGen, post)` whose
induced language is monotone in the oracle `A`. -/
def InPNonAdaptPos (A : Oracle) (L : Lang) : Prop :=
  ∃ (queryGen : OracleWordProg) (post : OracleBoolProg),
    IsOracleFreeW queryGen = true ∧ IsOracleFreeB post = true ∧
    (∀ A₁ A₂ : Oracle, oracleSub A₁ A₂ → ∀ x : Word,
      evalB emptyOracle post (QualNonAdaptive queryGen A₁ x) = true →
      evalB emptyOracle post (QualNonAdaptive queryGen A₂ x) = true) ∧
    ∀ x : Word, evalB emptyOracle post (QualNonAdaptive queryGen A x) = L x

/-- If `leaf` returns a constant `b` across all depth-`d` trace extensions of `acc`, then
`altEval A leaf x mode d acc = b` by idempotence of `||` and `&&`. -/
theorem altEval_const_tail {A : Oracle} {leaf : OracleBoolProg} {x : Word} {b : Bool} :
    ∀ (mode : Bool) (d : Nat) (acc : Word),
      (∀ ext : Word, ext.length = d → evalB A leaf (pairWord x (acc ++ ext)) = b) →
      altEval A leaf x mode d acc = b
  | _, 0, acc, h => by simpa [altEval] using h [] rfl
  | true, d + 1, acc, h => by
    simp only [altEval]
    rw [altEval_const_tail false d (acc ++ [false]) (fun ext he => by
          simpa [List.append_assoc] using h (false :: ext) (by simp [he])),
        altEval_const_tail false d (acc ++ [true]) (fun ext he => by
          simpa [List.append_assoc] using h (true :: ext) (by simp [he])),
        Bool.or_self]
  | false, d + 1, acc, h => by
    simp only [altEval]
    rw [altEval_const_tail true d (acc ++ [false]) (fun ext he => by
          simpa [List.append_assoc] using h (false :: ext) (by simp [he])),
        altEval_const_tail true d (acc ++ [true]) (fun ext he => by
          simpa [List.append_assoc] using h (true :: ext) (by simp [he])),
        Bool.and_self]

/-- Padding an alternating computation from depth `d₁` to any `d₂ ≥ d₁` while truncating the trace
to `acc.length + d₁` bits at the leaf preserves `altEval` identically. -/
theorem altEval_extend_depth {A₁ A₂ : Oracle} {l₁ l₂ : OracleBoolProg} {x₁ x₂ : Word} :
    ∀ (mode : Bool) (d₁ d₂ : Nat) (acc : Word), d₁ ≤ d₂ →
      (∀ y : Word, y.length = acc.length + d₂ →
        evalB A₂ l₂ (pairWord x₂ y) = evalB A₁ l₁ (pairWord x₁ (y.take (acc.length + d₁)))) →
      altEval A₂ l₂ x₂ mode d₂ acc = altEval A₁ l₁ x₁ mode d₁ acc
  | mode, 0, d₂, acc, _, h => by
    simp only [altEval]
    exact altEval_const_tail mode d₂ acc (fun ext he => by
      have := h (acc ++ ext) (by simp [he])
      simpa [List.take_left] using this)
  | true, _ + 1, 0, _, hle, _ => by omega
  | false, _ + 1, 0, _, hle, _ => by omega
  | true, d₁ + 1, d₂ + 1, acc, hle, h => by
    simp only [altEval]
    rw [altEval_extend_depth false d₁ d₂ (acc ++ [false]) (by omega) (fun y hy => by
          have := h y (by simp at hy ⊢; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 d₁] using this),
        altEval_extend_depth false d₁ d₂ (acc ++ [true]) (by omega) (fun y hy => by
          have := h y (by simp at hy ⊢; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 d₁] using this)]
  | false, d₁ + 1, d₂ + 1, acc, hle, h => by
    simp only [altEval]
    rw [altEval_extend_depth true d₁ d₂ (acc ++ [false]) (by omega) (fun y hy => by
          have := h y (by simp at hy ⊢; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 d₁] using this),
        altEval_extend_depth true d₁ d₂ (acc ++ [true]) (by omega) (fun y hy => by
          have := h y (by simp at hy ⊢; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 d₁] using this)]

/-- `InP` is closed under Boolean complementation. -/
theorem inP_compl {L : Lang} (h : InP L) : InP (langCompl L) := by
  rcases h with ⟨p, hof, hdec⟩
  exact ⟨.bNot p, hof, fun x => by simp [evalB, langCompl, hdec x]⟩

/-- `InPRel A` is closed under Boolean complementation for every oracle `A`. -/
theorem inPRel_compl {A : Oracle} {L : Lang} (h : InPRel A L) : InPRel A (langCompl L) := by
  rcases h with ⟨p, hdec⟩
  exact ⟨.bNot p, fun x => by simp [evalB, langCompl, hdec x]⟩

/-- `InPNonAdapt A` is closed under Boolean complementation for every oracle `A`. -/
theorem inPNonAdapt_compl {A : Oracle} {L : Lang} (h : InPNonAdapt A L) :
    InPNonAdapt A (langCompl L) := by
  rcases h with ⟨qGen, post, hq, hp, hdec⟩
  exact ⟨qGen, .bNot post, hq, hp, fun x => by simp [evalB, langCompl, hdec x]⟩

/-- `InPDetPool A` is closed under Boolean complementation for every oracle `A`. -/
theorem inPDetPool_compl {A : Oracle} {L : Lang} (h : InPDetPool A L) :
    InPDetPool A (langCompl L) := by
  rcases h with ⟨p, poolGen, hdec, hpool⟩
  exact ⟨.bNot p, poolGen, fun x => by simp [evalB, langCompl, hdec x],
    fun x q hq => hpool x q hq⟩

/-- `InPSPACE` is closed under Boolean complementation. -/
theorem inPSPACE_compl {L : Lang} (h : InPSPACE L) : InPSPACE (langCompl L) := by
  rcases h with ⟨M, hof, hdec⟩
  exact ⟨M.compl, hof, fun x => by rw [M.compl_accepts, hdec x]; rfl⟩

/-- `InPSPACERel A` is closed under Boolean complementation. -/
theorem inPSPACERel_compl {A : Oracle} {L : Lang} (h : InPSPACERel A L) :
    InPSPACERel A (langCompl L) := by
  rcases h with ⟨M, hdec⟩
  exact ⟨M.compl, fun x => by rw [M.compl_accepts, hdec x]; rfl⟩

/-- `InPSPACENonAdapt A` is closed under Boolean complementation. -/
theorem inPSPACENonAdapt_compl {A : Oracle} {L : Lang} (h : InPSPACENonAdapt A L) :
    InPSPACENonAdapt A (langCompl L) := by
  rcases h with ⟨qGen, post, hq, hp, hdec⟩
  exact ⟨qGen, post.compl, hq, hp, fun x => by rw [post.compl_accepts, hdec x]; rfl⟩

/-- `InPSPACEDetPool A` is closed under Boolean complementation. -/
theorem inPSPACEDetPool_compl {A : Oracle} {L : Lang} (h : InPSPACEDetPool A L) :
    InPSPACEDetPool A (langCompl L) := by
  rcases h with ⟨M, poolGen, hdec, hpool⟩
  exact ⟨M.compl, poolGen, fun x => by rw [M.compl_accepts, hdec x]; rfl,
    fun x y hy q hq => hpool x y hy q hq⟩

/-- Unrelativized `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Lang} (h : InP L) : InNP L := by
  rcases h with ⟨p, hof, hdec⟩
  refine ⟨⟨0, 0, .bComp p (.fst .id)⟩, by simp [IsOracleFreeB, IsOracleFreeW, hof], fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [NDetOracleMachine.accepts_eq_true_iff]
  constructor
  · rintro ⟨w, _, hw⟩
    simpa [evalB, evalW, hdec x] using hw
  · intro hx
    exact ⟨[], by simp [NDetOracleMachine.wBound], by simpa [evalB, evalW, hdec x] using hx⟩

/-- Unrelativized `P ⊆ co-NP`. -/
theorem inP_subset_inCoNP {L : Lang} (h : InP L) : InCoNP L :=
  inP_subset_inNP (inP_compl h)

/-- Relativized `P^A ⊆ NP^A` for every oracle `A`. -/
theorem inPRel_subset_inNPRel {A : Oracle} {L : Lang} (h : InPRel A L) : InNPRel A L := by
  rcases h with ⟨p, hdec⟩
  refine ⟨⟨0, 0, .bComp p (.fst .id)⟩, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [NDetOracleMachine.accepts_eq_true_iff]
  constructor
  · rintro ⟨w, _, hw⟩
    simpa [evalB, evalW, hdec x] using hw
  · intro hx
    exact ⟨[], by simp [NDetOracleMachine.wBound], by simpa [evalB, evalW, hdec x] using hx⟩

/-- Relativized `P^A ⊆ co-NP^A` for every oracle `A`. -/
theorem inPRel_subset_inCoNPRel {A : Oracle} {L : Lang} (h : InPRel A L) : InCoNPRel A L :=
  inPRel_subset_inNPRel (inPRel_compl h)

/-- Non-adaptive `P_{||}^A ⊆ NP_{||}^A` for every oracle `A`. -/
theorem inPNonAdapt_subset_inNPNonAdapt {A : Oracle} {L : Lang} (h : InPNonAdapt A L) :
    InNPNonAdapt A L := by
  rcases h with ⟨qGen, post, hq, hp, hdec⟩
  refine ⟨qGen, ⟨0, 0, .bComp post (.fst .id)⟩, hq, by simp [IsOracleFreeB, IsOracleFreeW, hp],
    fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [NDetOracleMachine.accepts_eq_true_iff]
  constructor
  · rintro ⟨w, _, hw⟩
    simpa [evalB, evalW, hdec x] using hw
  · intro hx
    exact ⟨[], by simp [NDetOracleMachine.wBound], by simpa [evalB, evalW, hdec x] using hx⟩

/-- Monotone non-adaptive `P_{||,+}^A ⊆ NP_{||,+}^A` for every oracle `A`. -/
theorem inPNonAdaptPos_subset_inNPNonAdaptPos {A : Oracle} {L : Lang} (h : InPNonAdaptPos A L) :
    InNPNonAdaptPos A L := by
  rcases h with ⟨qGen, post, hq, hp, hmono, hdec⟩
  let M : NDetOracleMachine := ⟨0, 0, .bComp post (.fst .id)⟩
  have hM : ∀ y, M.accepts emptyOracle y = evalB emptyOracle post y := fun y => by
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff]
    constructor
    · rintro ⟨_, _, hw⟩; simpa [M, evalB, evalW] using hw
    · intro hy; exact ⟨[], by simp [M, NDetOracleMachine.wBound], by simpa [M, evalB, evalW] using hy⟩
  refine ⟨qGen, M, hq, by simp [M, IsOracleFreeB, IsOracleFreeW, hp],
    fun A₁ A₂ hsub x hx => by rw [hM] at hx ⊢; exact hmono A₁ A₂ hsub x hx,
    fun x => by rw [hM, hdec x]⟩

/-- Deterministic-pool `P^A_{det-pool} ⊆ NP^A_{det-pool}` for every oracle `A`. -/
theorem inPDetPool_subset_inNPDetPool {A : Oracle} {L : Lang} (h : InPDetPool A L) :
    InNPDetPool A L := by
  rcases h with ⟨p, poolGen, hdec, hpool⟩
  refine ⟨⟨0, 0, .bComp p (.fst .id)⟩, poolGen, fun x => ?_, fun x w _ q hq => ?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff]
    constructor
    · rintro ⟨w, _, hw⟩
      simpa [evalB, evalW, hdec x] using hw
    · intro hx
      exact ⟨[], by simp [NDetOracleMachine.wBound], by simpa [evalB, evalW, hdec x] using hx⟩
  · simp only [queriesB, queriesW, List.nil_append, evalW, fstWord_pairWord] at hq
    exact hpool x q hq

/-- Deterministic-pool `P^A_{det-pool}` coincides with `P^A` for EVERY oracle `A`. -/
theorem inPRel_iff_inPDetPool (A : Oracle) (L : Lang) :
    InPRel A L ↔ InPDetPool A L := by
  constructor
  · rintro ⟨p, hdec⟩
    obtain ⟨g, hg⟩ := exists_queryCollector.2 p
    refine ⟨p, g, hdec, fun x q hq => ?_⟩
    obtain ⟨qs, hge, hmem⟩ := hg A x
    rw [hge, wordListDecode_encode]
    exact hmem q hq
  · rintro ⟨p, _, hdec, _⟩
    exact ⟨p, hdec⟩

/-- Every non-adaptive deterministic language `P_{||}^A` belongs to `P^A`. -/
theorem inPNonAdapt_subset_inPRel {A : Oracle} {L : Lang} (h : InPNonAdapt A L) :
    InPRel A L := by
  rcases h with ⟨qGen, post, hq, hp, hdec⟩
  refine ⟨.bComp post (.pair .id (.mapOracleList qGen)), fun x => ?_⟩
  simp only [evalB, evalW]
  rw [evalW_of_oracleFree hq A emptyOracle x, evalB_of_oracleFree hp A emptyOracle]
  exact hdec x

/-- Every monotone non-adaptive deterministic language `P_{||,+}^A` belongs to `P_+^A`. -/
theorem inPNonAdaptPos_subset_inPPos {A : Oracle} {L : Lang} (h : InPNonAdaptPos A L) :
    InPPos A L := by
  rcases h with ⟨qGen, post, hq, hp, hmono, hdec⟩
  let p : OracleBoolProg := .bComp post (.pair .id (.mapOracleList qGen))
  have hpEval : ∀ O x, evalB O p x = evalB emptyOracle post (QualNonAdaptive qGen O x) := fun O x => by
    simp only [p, evalB, evalW, QualNonAdaptive]
    rw [evalW_of_oracleFree hq O emptyOracle x, evalB_of_oracleFree hp O emptyOracle]
  exact ⟨p, fun A₁ A₂ hsub x hx => by rw [hpEval] at hx ⊢; exact hmono A₁ A₂ hsub x hx,
    fun x => by rw [hpEval, hdec x]⟩

/-- Every deterministic-pool `NP^A_{det-pool}` language belongs to unrestricted `NP^A`. -/
theorem inNPDetPool_subset_inNPRel {A : Oracle} {L : Lang} (h : InNPDetPool A L) :
    InNPRel A L := by
  rcases h with ⟨M, _, hdec, _⟩
  exact ⟨M, hdec⟩

/-- Every deterministic-pool `PSPACE^A_{det-pool}` language belongs to unrestricted `PSPACE^A`. -/
theorem inPSPACEDetPool_subset_inPSPACERel {A : Oracle} {L : Lang} (h : InPSPACEDetPool A L) :
    InPSPACERel A L := by
  rcases h with ⟨M, _, hdec, _⟩
  exact ⟨M, hdec⟩

/-- Every non-adaptive `NP_{||}^A` language belongs to `NP^A_{det-pool}`. -/
theorem inNPNonAdapt_subset_inNPDetPool {A : Oracle} {L : Lang} (h : InNPNonAdapt A L) :
    InNPDetPool A L := by
  rcases h with ⟨qGen, post, hq, hp, hdec⟩
  let ver : OracleBoolProg :=
    .bComp post.verifier
      (.pair (.pair (.fst .id) (.mapOracleList (.comp qGen (.fst .id)))) (.snd .id))
  let envOut := ((PolyEnv.linear 2).add (progBoundsW qGen).outEnv).add (PolyEnv.const 1)
  let wEnv := (⟨post.wCoeff, post.wDeg⟩ : PolyEnv).comp envOut
  let M : NDetOracleMachine :=
    ⟨wEnv.coeff, wEnv.deg,
      .bIte (.leLen (.snd .id) (.polyPad post.wCoeff post.wDeg
        (.pair (.fst .id) (.mapOracleList (.comp qGen (.fst .id))))))
        ver (.bConst false)⟩
  refine ⟨M, qGen, fun x => ?_, fun x w _ q hmem => ?_⟩
  · have hqlen : (QualNonAdaptive qGen A x).length ≤ envOut.eval x.length := by
      have h1 := (oracleProg_poly_bounds_sound.1 qGen emptyOracle x).1
      have h2 := wordListDecode_length_le (evalW emptyOracle qGen x)
      have h3 : 2 * (x.length + 1) + (wordListDecode (evalW emptyOracle qGen x)).length ≤
          ((PolyEnv.linear 2).add (progBoundsW qGen).outEnv).eval x.length :=
        PolyEnv.eval_add_le (by simp [PolyEnv.eval_linear]) (Nat.le_trans h2 h1)
      have h4 := PolyEnv.eval_add_const_le h3
      simp only [QualNonAdaptive, pairWord_length, List.length_map, envOut] at h4 ⊢
      omega
    have hwle : post.wBound (QualNonAdaptive qGen A x).length ≤ M.wBound x.length := by
      change (⟨post.wCoeff, post.wDeg⟩ : PolyEnv).eval (QualNonAdaptive qGen A x).length ≤
        wEnv.eval x.length
      exact PolyEnv.eval_comp_mono_le hqlen
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff, ← hdec x, NDetOracleMachine.accepts_eq_true_iff]
    constructor
    · rintro ⟨w, _, hw⟩
      simp only [M, evalB, evalW, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
        evalW_of_oracleFree hq A emptyOracle x, ver, evalB_of_oracleFree hp A emptyOracle] at hw
      split_ifs at hw with hle
      exact ⟨w, decide_eq_true_eq.mp hle, hw⟩
    · rintro ⟨w, hwl, hw⟩
      refine ⟨w, Nat.le_trans hwl hwle, ?_⟩
      simp only [M, evalB, evalW, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
        evalW_of_oracleFree hq A emptyOracle x, ver, evalB_of_oracleFree hp A emptyOracle]
      have hcond : decide (w.length ≤ post.wCoeff *
          ((pairWord x ((wordListDecode (evalW emptyOracle qGen x)).map A)).length + 1) ^
            post.wDeg) = true :=
        decide_eq_true hwl
      rw [hcond]
      exact hw
  · rw [evalW_of_oracleFree hq A emptyOracle x]
    simp only [M, ver, queriesB, queriesW, evalW, fstWord_pairWord, sndWord_pairWord,
      queriesW_of_oracleFree hq A, queriesB_of_oracleFree hp A,
      evalW_of_oracleFree hq A emptyOracle, List.nil_append, List.append_nil] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact h1
    · split_ifs at h2
      · simpa using h2
      · simp at h2

/-- Every non-adaptive `PSPACE_{||}^A` language belongs to `PSPACE^A_{det-pool}`. -/
theorem inPSPACENonAdapt_subset_inPSPACEDetPool {A : Oracle} {L : Lang}
    (h : InPSPACENonAdapt A L) : InPSPACEDetPool A L := by
  rcases h with ⟨qGen, post, hq, hp, hdec⟩
  let envProg : OracleWordProg := .pair (.fst .id) (.mapOracleList (.comp qGen (.fst .id)))
  let envOut := ((PolyEnv.linear 2).add (progBoundsW qGen).outEnv).add (PolyEnv.const 1)
  let dEnv := (⟨post.dCoeff, post.dDeg⟩ : PolyEnv).comp envOut
  let M : AltPolyMachine :=
    ⟨post.startExist, dEnv.coeff, dEnv.deg,
      .bComp post.leaf (.pair envProg (.takeLen (.snd .id)
        (.polyPad post.dCoeff post.dDeg envProg)))⟩
  refine ⟨M, qGen, fun x => ?_, fun x y _ q hmem => ?_⟩
  · have hqlen : (QualNonAdaptive qGen A x).length ≤ envOut.eval x.length := by
      have h1 := (oracleProg_poly_bounds_sound.1 qGen emptyOracle x).1
      have h2 := wordListDecode_length_le (evalW emptyOracle qGen x)
      have h3 : 2 * (x.length + 1) + (wordListDecode (evalW emptyOracle qGen x)).length ≤
          ((PolyEnv.linear 2).add (progBoundsW qGen).outEnv).eval x.length :=
        PolyEnv.eval_add_le (by simp [PolyEnv.eval_linear]) (Nat.le_trans h2 h1)
      have h4 := PolyEnv.eval_add_const_le h3
      simp only [QualNonAdaptive, pairWord_length, List.length_map, envOut] at h4 ⊢
      omega
    have hdle : post.dBound (QualNonAdaptive qGen A x).length ≤ M.dBound x.length := by
      change (⟨post.dCoeff, post.dDeg⟩ : PolyEnv).eval (QualNonAdaptive qGen A x).length ≤
        dEnv.eval x.length
      exact PolyEnv.eval_comp_mono_le hqlen
    rw [← hdec x, AltPolyMachine.accepts, AltPolyMachine.accepts]
    exact altEval_extend_depth post.startExist (post.dBound (QualNonAdaptive qGen A x).length)
      (M.dBound x.length) [] hdle (fun y _ => by
        simp only [M, envProg, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
          evalW_of_oracleFree hq A emptyOracle x, evalB_of_oracleFree hp A emptyOracle,
          List.length_replicate, List.length_nil, Nat.zero_add, QualNonAdaptive,
          AltPolyMachine.dBound])
  · rw [evalW_of_oracleFree hq A emptyOracle x]
    simp only [M, envProg, queriesB, queriesW, evalW, fstWord_pairWord, sndWord_pairWord,
      queriesW_of_oracleFree hq A, queriesB_of_oracleFree hp A,
      evalW_of_oracleFree hq A emptyOracle, List.nil_append, List.append_nil,
      List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact h1
    · exact h2

/-- Even-length prefix distributivity of `evenBits`. -/
theorem evenBits_append_of_even {a b : Word} (ha : a.length % 2 = 0) :
    evenBits (a ++ b) = evenBits a ++ evenBits b := by
  induction a using evenBits.induct with
  | case1 => rfl
  | case2 _ => simp at ha
  | case3 x y rest ih =>
    simp only [List.length_cons] at ha
    have hrest : rest.length % 2 = 0 := by omega
    simp [evenBits, ih hrest]

/-- Exact characterization of `evenBits`-projected alternating evaluation of depth `2 * m` as
existential quantification over length-`m` binary words. -/
theorem altEval_evenBits_iff (A : Oracle) (inner : OracleBoolProg) (x : Word) :
    ∀ (m : Nat) (acc : Word), acc.length % 2 = 0 →
      (altEval A (.bComp inner (.pair (.fst .id) (.evenBits (.snd .id)))) x true (2 * m) acc =
        true ↔
        ∃ z : Word, z.length = m ∧
          evalB A inner (pairWord x (evenBits acc ++ z)) = true) := by
  intro m
  induction m with
  | zero =>
    intro acc _
    simp only [altEval, evalB, evalW, fstWord_pairWord, sndWord_pairWord]
    constructor
    · intro h; exact ⟨[], rfl, by simpa using h⟩
    · rintro ⟨z, hz, h⟩
      have hnil : z = [] := List.eq_nil_of_length_eq_zero hz
      subst hnil; simpa using h
  | succ m ih =>
    intro acc hacc
    have hlen_f0 : (acc ++ [false] ++ [false]).length % 2 = 0 := by simp; omega
    have hlen_f1 : (acc ++ [false] ++ [true]).length % 2 = 0 := by simp; omega
    have hlen_t0 : (acc ++ [true] ++ [false]).length % 2 = 0 := by simp; omega
    have hlen_t1 : (acc ++ [true] ++ [true]).length % 2 = 0 := by simp; omega
    have hev_f0 : evenBits (acc ++ [false] ++ [false]) = evenBits acc ++ [false] := by
      rw [List.append_assoc, evenBits_append_of_even hacc]; rfl
    have hev_f1 : evenBits (acc ++ [false] ++ [true]) = evenBits acc ++ [false] := by
      rw [List.append_assoc, evenBits_append_of_even hacc]; rfl
    have hev_t0 : evenBits (acc ++ [true] ++ [false]) = evenBits acc ++ [true] := by
      rw [List.append_assoc, evenBits_append_of_even hacc]; rfl
    have hev_t1 : evenBits (acc ++ [true] ++ [true]) = evenBits acc ++ [true] := by
      rw [List.append_assoc, evenBits_append_of_even hacc]; rfl
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2m]
    simp only [altEval, Bool.or_eq_true, Bool.and_eq_true,
      ih (acc ++ [false] ++ [false]) hlen_f0, ih (acc ++ [false] ++ [true]) hlen_f1,
      ih (acc ++ [true] ++ [false]) hlen_t0, ih (acc ++ [true] ++ [true]) hlen_t1,
      hev_f0, hev_f1, hev_t0, hev_t1, and_self]
    constructor
    · rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
      · exact ⟨false :: z, by simp [hz], by simpa [List.append_assoc] using h⟩
      · exact ⟨true :: z, by simp [hz], by simpa [List.append_assoc] using h⟩
    · rintro ⟨z, hz, h⟩
      cases z with
      | nil => simp at hz
      | cons b rest =>
        cases b
        · exact Or.inl ⟨rest, by simpa using hz, by simpa [List.append_assoc] using h⟩
        · exact Or.inr ⟨rest, by simpa using hz, by simpa [List.append_assoc] using h⟩

/-- Concrete compilation of any `NDetOracleMachine` into an equivalent `AltPolyMachine` preserving
acceptance on every oracle, oracle-freeness, and deterministic query-pool containment. -/
def ndetToAlt (M : NDetOracleMachine) : AltPolyMachine :=
  ⟨true, 4 * M.wCoeff + 2, M.wDeg,
    .bComp
      (.bIte (.leLen (.fst (.snd .id)) (.polyPad M.wCoeff M.wDeg (.fst .id)))
        (.bComp M.verifier (.pair (.fst .id) (.fst (.snd .id))))
        (.bConst false))
      (.pair (.fst .id) (.evenBits (.snd .id)))⟩

/-- `ndetToAlt M` accepts the exact same language as `M` relative to EVERY oracle `A`. -/
theorem ndetToAlt_accepts (M : NDetOracleMachine) (A : Oracle) (x : Word) :
    (ndetToAlt M).accepts A x = M.accepts A x := by
  let m := (2 * M.wCoeff + 1) * (x.length + 1) ^ M.wDeg
  have hd : (ndetToAlt M).dBound x.length = 2 * m := by
    simp only [ndetToAlt, AltPolyMachine.dBound, m]
    ring
  apply Bool.eq_iff_iff.mpr
  rw [AltPolyMachine.accepts, hd]
  dsimp only [ndetToAlt]
  rw [altEval_evenBits_iff A _ x m [] (by simp), NDetOracleMachine.accepts_eq_true_iff]
  constructor
  · rintro ⟨z, _, hz⟩
    simp only [evenBits, List.nil_append, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
      List.length_replicate] at hz
    split_ifs at hz with hle
    exact ⟨fstWord z, decide_eq_true_eq.mp hle, hz⟩
  · rintro ⟨w, hwl, hw⟩
    have hpow : 1 ≤ (x.length + 1) ^ M.wDeg := Nat.one_le_pow _ _ (by omega)
    have hm : 2 * w.length + 1 ≤ m := by
      have : w.length ≤ M.wCoeff * (x.length + 1) ^ M.wDeg := hwl
      dsimp only [m]
      nlinarith
    let z := pairWord w (List.replicate (m - (2 * w.length + 1)) false)
    refine ⟨z, by simp only [z, pairWord_length, List.length_replicate]; omega, ?_⟩
    simp only [evenBits, List.nil_append, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
      List.length_replicate, z]
    simp only [NDetOracleMachine.wBound] at hwl
    rw [decide_eq_true hwl]
    exact hw

/-- `ndetToAlt` preserves syntactic oracle-freeness. -/
theorem isOracleFree_ndetToAlt {M : NDetOracleMachine} (h : IsOracleFreeB M.verifier = true) :
    IsOracleFreeB (ndetToAlt M).leaf = true := by
  simp [ndetToAlt, IsOracleFreeB, IsOracleFreeW, h]

/-- `ndetToAlt` preserves deterministic query-pool containment `QualDetPool`. -/
theorem qualDetPool_ndetToAlt {A : Oracle} {poolGen : OracleWordProg} {M : NDetOracleMachine}
    (h : QualDetPool A poolGen M) :
    QualDetPoolAlt A poolGen (ndetToAlt M) := by
  intro x y _ q hq
  simp only [ndetToAlt, queriesB, queriesW, evalW, evalB, fstWord_pairWord, sndWord_pairWord,
    List.nil_append, List.append_nil, List.length_replicate] at hq
  split_ifs at hq with hle
  · exact h x (fstWord (evenBits y)) (decide_eq_true_eq.mp hle) q hq
  · simp at hq

/-- Unrelativized `NP ⊆ PSPACE`. -/
theorem inNP_subset_inPSPACE {L : Lang} (h : InNP L) : InPSPACE L := by
  rcases h with ⟨M, hof, hdec⟩
  exact ⟨ndetToAlt M, isOracleFree_ndetToAlt hof, fun x => by rw [ndetToAlt_accepts, hdec x]⟩

/-- Unrelativized `P ⊆ PSPACE`. -/
theorem inP_subset_inPSPACE {L : Lang} (h : InP L) : InPSPACE L :=
  inNP_subset_inPSPACE (inP_subset_inNP h)

/-- Unrelativized `co-NP ⊆ PSPACE`. -/
theorem inCoNP_subset_inPSPACE {L : Lang} (h : InCoNP L) : InPSPACE L := by
  have := inPSPACE_compl (inNP_subset_inPSPACE h)
  simpa using this

/-- Relativized `NP^A ⊆ PSPACE^A` for every oracle `A`. -/
theorem inNPRel_subset_inPSPACERel {A : Oracle} {L : Lang} (h : InNPRel A L) :
    InPSPACERel A L := by
  rcases h with ⟨M, hdec⟩
  exact ⟨ndetToAlt M, fun x => by rw [ndetToAlt_accepts, hdec x]⟩

/-- Relativized `P^A ⊆ PSPACE^A` for every oracle `A`. -/
theorem inPRel_subset_inPSPACERel {A : Oracle} {L : Lang} (h : InPRel A L) :
    InPSPACERel A L :=
  inNPRel_subset_inPSPACERel (inPRel_subset_inNPRel h)

/-- Relativized `co-NP^A ⊆ PSPACE^A` for every oracle `A`. -/
theorem inCoNPRel_subset_inPSPACERel {A : Oracle} {L : Lang} (h : InCoNPRel A L) :
    InPSPACERel A L := by
  have := inPSPACERel_compl (inNPRel_subset_inPSPACERel h)
  simpa using this

/-- Non-adaptive `NP_{||}^A ⊆ PSPACE_{||}^A` for every oracle `A`. -/
theorem inNPNonAdapt_subset_inPSPACENonAdapt {A : Oracle} {L : Lang} (h : InNPNonAdapt A L) :
    InPSPACENonAdapt A L := by
  rcases h with ⟨qGen, post, hq, hp, hdec⟩
  exact ⟨qGen, ndetToAlt post, hq, isOracleFree_ndetToAlt hp,
    fun x => by rw [ndetToAlt_accepts, hdec x]⟩

/-- Non-adaptive `P_{||}^A ⊆ PSPACE_{||}^A` for every oracle `A`. -/
theorem inPNonAdapt_subset_inPSPACENonAdapt {A : Oracle} {L : Lang} (h : InPNonAdapt A L) :
    InPSPACENonAdapt A L :=
  inNPNonAdapt_subset_inPSPACENonAdapt (inPNonAdapt_subset_inNPNonAdapt h)

/-- Deterministic-pool `NP^A_{det-pool} ⊆ PSPACE^A_{det-pool}` for every oracle `A`. -/
theorem inNPDetPool_subset_inPSPACEDetPool {A : Oracle} {L : Lang} (h : InNPDetPool A L) :
    InPSPACEDetPool A L := by
  rcases h with ⟨M, poolGen, hdec, hpool⟩
  exact ⟨ndetToAlt M, poolGen, fun x => by rw [ndetToAlt_accepts, hdec x],
    qualDetPool_ndetToAlt hpool⟩

/-- Deterministic-pool `P^A_{det-pool} ⊆ PSPACE^A_{det-pool}` for every oracle `A`. -/
theorem inPDetPool_subset_inPSPACEDetPool {A : Oracle} {L : Lang} (h : InPDetPool A L) :
    InPSPACEDetPool A L :=
  inNPDetPool_subset_inPSPACEDetPool (inPDetPool_subset_inNPDetPool h)

/-- Empty-oracle coincidence `P = P^∅`. -/
theorem inP_iff_inPRel_emptyOracle (L : Lang) : InP L ↔ InPRel emptyOracle L := by
  constructor
  · rintro ⟨p, _, hdec⟩; exact ⟨p, hdec⟩
  · rintro ⟨p, hdec⟩
    refine ⟨inlineOracleB (.bConst false) p, (isOracleFree_inlineOracle (.bConst false) rfl).2 p,
      fun x => ?_⟩
    rw [(eval_inlineOracle (A := emptyOracle) (fun _ => rfl)).2 p x, hdec x]

/-- Empty-oracle coincidence `NP = NP^∅`. -/
theorem inNP_iff_inNPRel_emptyOracle (L : Lang) : InNP L ↔ InNPRel emptyOracle L := by
  constructor
  · rintro ⟨M, _, hdec⟩; exact ⟨M, hdec⟩
  · rintro ⟨M, hdec⟩
    refine ⟨⟨M.wCoeff, M.wDeg, inlineOracleB (.bConst false) M.verifier⟩,
      (isOracleFree_inlineOracle (.bConst false) rfl).2 M.verifier, fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff, ← hdec x, NDetOracleMachine.accepts_eq_true_iff]
    constructor <;> rintro ⟨w, hwl, hw⟩ <;> refine ⟨w, hwl, ?_⟩
    · rwa [(eval_inlineOracle (A := emptyOracle) (fun _ => rfl)).2 M.verifier] at hw
    · rwa [(eval_inlineOracle (A := emptyOracle) (fun _ => rfl)).2 M.verifier]

/-- Empty-oracle coincidence `co-NP = co-NP^∅`. -/
theorem inCoNP_iff_inCoNPRel_emptyOracle (L : Lang) : InCoNP L ↔ InCoNPRel emptyOracle L :=
  inNP_iff_inNPRel_emptyOracle (langCompl L)

/-- Empty-oracle coincidence `PSPACE = PSPACE^∅`. -/
theorem inPSPACE_iff_inPSPACERel_emptyOracle (L : Lang) :
    InPSPACE L ↔ InPSPACERel emptyOracle L := by
  constructor
  · rintro ⟨M, _, hdec⟩; exact ⟨M, hdec⟩
  · rintro ⟨M, hdec⟩
    refine ⟨⟨M.startExist, M.dCoeff, M.dDeg, inlineOracleB (.bConst false) M.leaf⟩,
      (isOracleFree_inlineOracle (.bConst false) rfl).2 M.leaf, fun x => ?_⟩
    rw [← hdec x, AltPolyMachine.accepts, AltPolyMachine.accepts]
    exact altEval_congr M.startExist (M.dBound x.length) [] (fun y _ =>
      (eval_inlineOracle (A := emptyOracle) (fun _ => rfl)).2 M.leaf (pairWord x y))

/-- Empty-oracle coincidence `P = P_{||}^∅`. -/
theorem inP_iff_inPNonAdapt_emptyOracle (L : Lang) : InP L ↔ InPNonAdapt emptyOracle L := by
  constructor
  · rintro ⟨p, hof, hdec⟩
    exact ⟨.const [], .bComp p (.fst .id), rfl, by simp [IsOracleFreeB, IsOracleFreeW, hof],
      fun x => by simp [evalB, evalW, QualNonAdaptive, hdec x]⟩
  · intro h
    exact (inP_iff_inPRel_emptyOracle L).mpr (inPNonAdapt_subset_inPRel h)

/-- Empty-oracle coincidence `P = P_{||,+}^∅`. -/
theorem inP_iff_inPNonAdaptPos_emptyOracle (L : Lang) :
    InP L ↔ InPNonAdaptPos emptyOracle L := by
  constructor
  · rintro ⟨p, hof, hdec⟩
    exact ⟨.const [], .bComp p (.fst .id), rfl, by simp [IsOracleFreeB, IsOracleFreeW, hof],
      fun _ _ _ x hx => by simpa [evalB, evalW, QualNonAdaptive] using hx,
      fun x => by simp [evalB, evalW, QualNonAdaptive, hdec x]⟩
  · rintro ⟨qGen, post, hq, hp, _, hdec⟩
    exact (inP_iff_inPNonAdapt_emptyOracle L).mpr ⟨qGen, post, hq, hp, hdec⟩

/-- Empty-oracle coincidence `NP = NP_{||}^∅`. -/
theorem inNP_iff_inNPNonAdapt_emptyOracle (L : Lang) : InNP L ↔ InNPNonAdapt emptyOracle L := by
  constructor
  · rintro ⟨M, hof, hdec⟩
    let M' : NDetOracleMachine :=
      ⟨M.wCoeff, M.wDeg,
        .bIte (.leLen (.snd .id) (.polyPad M.wCoeff M.wDeg (.fst (.fst .id))))
          (.bComp M.verifier (.pair (.fst (.fst .id)) (.snd .id)))
          (.bConst false)⟩
    refine ⟨.const [], M', rfl, by simp [M', IsOracleFreeB, IsOracleFreeW, hof], fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff, ← hdec x, NDetOracleMachine.accepts_eq_true_iff]
    constructor
    · rintro ⟨w, _, hw⟩
      simp only [M', QualNonAdaptive, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
        List.length_replicate] at hw
      split_ifs at hw with hle
      exact ⟨w, decide_eq_true_eq.mp hle, hw⟩
    · rintro ⟨w, hwl, hw⟩
      have hlen : x.length ≤ (QualNonAdaptive (.const []) emptyOracle x).length := by
        simp [QualNonAdaptive, pairWord_length]; omega
      have hwb : M.wBound x.length ≤ M'.wBound (QualNonAdaptive (.const []) emptyOracle x).length :=
        Nat.mul_le_mul_left M.wCoeff (Nat.pow_le_pow_left (by omega) M.wDeg)
      refine ⟨w, Nat.le_trans hwl hwb, ?_⟩
      simp only [M', QualNonAdaptive, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
        List.length_replicate]
      simp only [NDetOracleMachine.wBound] at hwl
      rw [decide_eq_true hwl]
      exact hw
  · intro h
    exact (inNP_iff_inNPRel_emptyOracle L).mpr
      (inNPDetPool_subset_inNPRel (inNPNonAdapt_subset_inNPDetPool h))

/-- Empty-oracle coincidence `NP = NP_{||,+}^∅`. -/
theorem inNP_iff_inNPNonAdaptPos_emptyOracle (L : Lang) :
    InNP L ↔ InNPNonAdaptPos emptyOracle L := by
  constructor
  · rintro ⟨M, hof, hdec⟩
    let M' : NDetOracleMachine :=
      ⟨M.wCoeff, M.wDeg,
        .bIte (.leLen (.snd .id) (.polyPad M.wCoeff M.wDeg (.fst (.fst .id))))
          (.bComp M.verifier (.pair (.fst (.fst .id)) (.snd .id)))
          (.bConst false)⟩
    have hM' : ∀ O x, M'.accepts emptyOracle (QualNonAdaptive (.const []) O x) =
        M.accepts emptyOracle x := fun O x => by
      apply Bool.eq_iff_iff.mpr
      rw [NDetOracleMachine.accepts_eq_true_iff, NDetOracleMachine.accepts_eq_true_iff]
      constructor
      · rintro ⟨w, _, hw⟩
        simp only [M', QualNonAdaptive, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
          List.length_replicate] at hw
        split_ifs at hw with hle
        exact ⟨w, decide_eq_true_eq.mp hle, hw⟩
      · rintro ⟨w, hwl, hw⟩
        have hlen : x.length ≤ (QualNonAdaptive (.const []) O x).length := by
          simp [QualNonAdaptive, pairWord_length]; omega
        have hwb : M.wBound x.length ≤ M'.wBound (QualNonAdaptive (.const []) O x).length :=
          Nat.mul_le_mul_left M.wCoeff (Nat.pow_le_pow_left (by omega) M.wDeg)
        refine ⟨w, Nat.le_trans hwl hwb, ?_⟩
        simp only [M', QualNonAdaptive, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
          List.length_replicate]
        simp only [NDetOracleMachine.wBound] at hwl
        rw [decide_eq_true hwl]
        exact hw
    exact ⟨.const [], M', rfl, by simp [M', IsOracleFreeB, IsOracleFreeW, hof],
      fun A₁ A₂ _ x hx => by rwa [hM', ← hM' A₁],
      fun x => by rw [hM', hdec x]⟩
  · rintro ⟨qGen, post, hq, hp, _, hdec⟩
    exact (inNP_iff_inNPNonAdapt_emptyOracle L).mpr ⟨qGen, post, hq, hp, hdec⟩

/-- Empty-oracle coincidence `co-NP = co-NP_{||}^∅`. -/
theorem inCoNP_iff_inCoNPNonAdapt_emptyOracle (L : Lang) :
    InCoNP L ↔ InCoNPNonAdapt emptyOracle L :=
  inNP_iff_inNPNonAdapt_emptyOracle (langCompl L)

/-- Empty-oracle coincidence `PSPACE = PSPACE_{||}^∅`. -/
theorem inPSPACE_iff_inPSPACENonAdapt_emptyOracle (L : Lang) :
    InPSPACE L ↔ InPSPACENonAdapt emptyOracle L := by
  constructor
  · rintro ⟨M, hof, hdec⟩
    let M' : AltPolyMachine :=
      ⟨M.startExist, M.dCoeff, M.dDeg,
        .bComp M.leaf (.pair (.fst (.fst .id))
          (.takeLen (.snd .id) (.polyPad M.dCoeff M.dDeg (.fst (.fst .id)))))⟩
    refine ⟨.const [], M', rfl, by simp [M', IsOracleFreeB, IsOracleFreeW, hof], fun x => ?_⟩
    have hlen : x.length ≤ (QualNonAdaptive (.const []) emptyOracle x).length := by
      simp [QualNonAdaptive, pairWord_length]; omega
    have hdle : M.dBound x.length ≤ M'.dBound (QualNonAdaptive (.const []) emptyOracle x).length :=
      Nat.mul_le_mul_left M.dCoeff (Nat.pow_le_pow_left (by omega) M.dDeg)
    rw [← hdec x, AltPolyMachine.accepts, AltPolyMachine.accepts]
    exact altEval_extend_depth M.startExist (M.dBound x.length)
      (M'.dBound (QualNonAdaptive (.const []) emptyOracle x).length) [] hdle (fun y _ => by
        simp [M', QualNonAdaptive, evalB, evalW, AltPolyMachine.dBound])
  · intro h
    exact (inPSPACE_iff_inPSPACERel_emptyOracle L).mpr
      (inPSPACEDetPool_subset_inPSPACERel (inPSPACENonAdapt_subset_inPSPACEDetPool h))

/-- Empty-oracle coincidence `P = P^∅_{det-pool}`. -/
theorem inP_iff_inPDetPool_emptyOracle (L : Lang) : InP L ↔ InPDetPool emptyOracle L :=
  (inP_iff_inPRel_emptyOracle L).trans (inPRel_iff_inPDetPool emptyOracle L)

/-- Empty-oracle coincidence `NP = NP^∅_{det-pool}`. -/
theorem inNP_iff_inNPDetPool_emptyOracle (L : Lang) : InNP L ↔ InNPDetPool emptyOracle L := by
  constructor
  · intro h
    exact inNPNonAdapt_subset_inNPDetPool ((inNP_iff_inNPNonAdapt_emptyOracle L).mp h)
  · intro h
    exact (inNP_iff_inNPRel_emptyOracle L).mpr (inNPDetPool_subset_inNPRel h)

/-- Empty-oracle coincidence `co-NP = co-NP^∅_{det-pool}`. -/
theorem inCoNP_iff_inCoNPDetPool_emptyOracle (L : Lang) :
    InCoNP L ↔ InCoNPDetPool emptyOracle L :=
  inNP_iff_inNPDetPool_emptyOracle (langCompl L)

/-- Empty-oracle coincidence `PSPACE = PSPACE^∅_{det-pool}`. -/
theorem inPSPACE_iff_inPSPACEDetPool_emptyOracle (L : Lang) :
    InPSPACE L ↔ InPSPACEDetPool emptyOracle L := by
  constructor
  · intro h
    exact inPSPACENonAdapt_subset_inPSPACEDetPool ((inPSPACE_iff_inPSPACENonAdapt_emptyOracle L).mp h)
  · intro h
    exact (inPSPACE_iff_inPSPACERel_emptyOracle L).mpr (inPSPACEDetPool_subset_inPSPACERel h)

/-- Empty-oracle coincidence `P = P_+^∅`. -/
theorem inP_iff_inPPos_emptyOracle (L : Lang) : InP L ↔ InPPos emptyOracle L := by
  constructor
  · rintro ⟨p, hof, hdec⟩
    exact ⟨p, fun A B _ x h => by rwa [evalB_of_oracleFree hof B A x], hdec⟩
  · rintro ⟨p, _, hdec⟩
    exact (inP_iff_inPRel_emptyOracle L).mpr ⟨p, hdec⟩

/-- Empty-oracle coincidence `NP = NP_+^∅`. -/
theorem inNP_iff_inNPPos_emptyOracle (L : Lang) : InNP L ↔ InNPPos emptyOracle L := by
  constructor
  · rintro ⟨M, hof, hdec⟩
    exact ⟨M, fun A B _ x h => by rwa [evalB_of_oracleFree hof B A x], hdec⟩
  · rintro ⟨M, _, hdec⟩
    exact (inNP_iff_inNPRel_emptyOracle L).mpr ⟨M, hdec⟩

/-! ## Section 2: `P`-Oracle Inlining, Tally Collapse, and `NP ∩ co-NP` Oracle Closure -/

/-- Relativizing to any `A ∈ P` collapses `P^A = P`. -/
theorem inPRel_iff_inP_of_inP_oracle {A : Oracle} (hA : InP A) (L : Lang) :
    InPRel A L ↔ InP L := by
  constructor
  · rintro ⟨p, hdec⟩
    rcases hA with ⟨pA, hofA, hdecA⟩
    refine ⟨inlineOracleB pA p, (isOracleFree_inlineOracle pA hofA).2 p, fun x => ?_⟩
    rw [(eval_inlineOracle hdecA).2 p x, hdec x]
  · rintro ⟨p, hof, hdec⟩
    exact ⟨p, fun x => by rw [evalB_of_oracleFree hof A emptyOracle x, hdec x]⟩

/-- Relativizing to any `A ∈ P` collapses `NP^A = NP`. -/
theorem inNPRel_iff_inNP_of_inP_oracle {A : Oracle} (hA : InP A) (L : Lang) :
    InNPRel A L ↔ InNP L := by
  constructor
  · rintro ⟨M, hdec⟩
    rcases hA with ⟨pA, hofA, hdecA⟩
    refine ⟨⟨M.wCoeff, M.wDeg, inlineOracleB pA M.verifier⟩,
      (isOracleFree_inlineOracle pA hofA).2 M.verifier, fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff, ← hdec x, NDetOracleMachine.accepts_eq_true_iff]
    constructor <;> rintro ⟨w, hwl, hw⟩ <;> refine ⟨w, hwl, ?_⟩
    · rwa [(eval_inlineOracle hdecA).2 M.verifier] at hw
    · rwa [(eval_inlineOracle hdecA).2 M.verifier]
  · rintro ⟨M, hof, hdec⟩
    refine ⟨M, fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff, ← hdec x, NDetOracleMachine.accepts_eq_true_iff]
    constructor <;> rintro ⟨w, hwl, hw⟩ <;> refine ⟨w, hwl, ?_⟩
    · rwa [evalB_of_oracleFree hof A emptyOracle] at hw
    · rwa [evalB_of_oracleFree hof A emptyOracle]

/-- Relativizing to any `A ∈ P` collapses `PSPACE^A = PSPACE`. -/
theorem inPSPACERel_iff_inPSPACE_of_inP_oracle {A : Oracle} (hA : InP A) (L : Lang) :
    InPSPACERel A L ↔ InPSPACE L := by
  constructor
  · rintro ⟨M, hdec⟩
    rcases hA with ⟨pA, hofA, hdecA⟩
    refine ⟨⟨M.startExist, M.dCoeff, M.dDeg, inlineOracleB pA M.leaf⟩,
      (isOracleFree_inlineOracle pA hofA).2 M.leaf, fun x => ?_⟩
    rw [← hdec x, AltPolyMachine.accepts, AltPolyMachine.accepts]
    exact altEval_congr M.startExist (M.dBound x.length) [] (fun y _ =>
      (eval_inlineOracle hdecA).2 M.leaf (pairWord x y))
  · rintro ⟨M, hof, hdec⟩
    refine ⟨M, fun x => ?_⟩
    rw [← hdec x, AltPolyMachine.accepts, AltPolyMachine.accepts]
    exact altEval_congr M.startExist (M.dBound x.length) [] (fun y _ =>
      evalB_of_oracleFree hof A emptyOracle (pairWord x y))

/-- Every tally oracle `T` collapses adaptive `P^T` unconditionally to non-adaptive `P_{||}^T`. -/
theorem inPRel_iff_inPNonAdapt_of_isTally {T : Oracle} (hT : IsTally T) (L : Lang) :
    InPRel T L ↔ InPNonAdapt T L := by
  constructor
  · rintro ⟨p, hdec⟩
    let qE := (progBoundsB p).qLenEnv
    let queryGen : OracleWordProg := .tallyPoolEnc qE.coeff qE.deg .id
    let post : OracleBoolProg :=
      .bComp (substPoolB p)
        (.pair (.pair (.tallyPoolEnc qE.coeff qE.deg (.fst .id)) (.snd .id)) (.fst .id))
    refine ⟨queryGen, post, rfl,
      by simp [post, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.2], fun x => ?_⟩
    simp only [post, QualNonAdaptive, queryGen, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
      wordListDecode_encode]
    rw [(eval_substPool_eq (A := T)).2 p x (fun q hq => ?_), hdec x]
    rw [wordListDecode_encode]
    exact poolLookupList_tallyPool_eq hT ((oracleProg_poly_bounds_sound.2 p T x).2.2 q hq)
  · exact inPNonAdapt_subset_inPRel

/-- Every tally oracle `T` collapses adaptive `NP^T` unconditionally to non-adaptive `NP_{||}^T`. -/
theorem inNPRel_iff_inNPNonAdapt_of_isTally {T : Oracle} (hT : IsTally T) (L : Lang) :
    InNPRel T L ↔ InNPNonAdapt T L := by
  constructor
  · rintro ⟨M, hdec⟩
    let argE := (PolyEnv.linear 2).add ⟨M.wCoeff, M.wDeg⟩
    let mE := (progBoundsB M.verifier).qLenEnv.comp argE
    let queryGen : OracleWordProg := .tallyPoolEnc mE.coeff mE.deg .id
    let ver : OracleBoolProg :=
      .bIte (.leLen (.snd .id) (.polyPad M.wCoeff M.wDeg (.fst (.fst .id))))
        (.bComp (substPoolB M.verifier)
          (.pair
            (.pair (.tallyPoolEnc mE.coeff mE.deg (.fst (.fst .id))) (.snd (.fst .id)))
            (.pair (.fst (.fst .id)) (.snd .id))))
        (.bConst false)
    let post : NDetOracleMachine := ⟨M.wCoeff, M.wDeg, ver⟩
    refine ⟨queryGen, post, rfl,
      by simp [post, ver, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.2], fun x => ?_⟩
    have hq_ok : ∀ w : Word, w.length ≤ M.wBound x.length →
        ∀ q ∈ queriesB T M.verifier (pairWord x w),
          poolLookupList (wordListDecode (wordListEncode (tallyPool (mE.coeff * (x.length + 1) ^ mE.deg))))
            ((tallyPool (mE.coeff * (x.length + 1) ^ mE.deg)).map T) q = T q := by
      intro w hwl q hq
      rw [wordListDecode_encode]
      have harg : (pairWord x w).length ≤ argE.eval x.length := by
        have h1 : 2 * (x.length + 1) + w.length ≤ argE.eval x.length :=
          PolyEnv.eval_add_le (by simp [PolyEnv.eval_linear]) hwl
        simp only [pairWord_length]
        omega
      have hql := Nat.le_trans ((oracleProg_poly_bounds_sound.2 M.verifier T (pairWord x w)).2.2 q hq)
        (PolyEnv.eval_comp_mono_le harg)
      exact poolLookupList_tallyPool_eq hT hql
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff, ← hdec x, NDetOracleMachine.accepts_eq_true_iff]
    constructor
    · rintro ⟨w, _, hw⟩
      simp only [post, ver, QualNonAdaptive, queryGen, evalB, evalW, fstWord_pairWord,
        sndWord_pairWord, List.length_replicate, wordListDecode_encode] at hw
      split_ifs at hw with hle
      have hwl : w.length ≤ M.wBound x.length := decide_eq_true_eq.mp hle
      rw [(eval_substPool_eq (A := T)).2 M.verifier (pairWord x w) (hq_ok w hwl)] at hw
      exact ⟨w, hwl, hw⟩
    · rintro ⟨w, hwl, hw⟩
      have hlen : x.length ≤ (QualNonAdaptive queryGen T x).length := by
        simp [QualNonAdaptive, pairWord_length]; omega
      have hwb : M.wBound x.length ≤ post.wBound (QualNonAdaptive queryGen T x).length :=
        Nat.mul_le_mul_left M.wCoeff (Nat.pow_le_pow_left (by omega) M.wDeg)
      refine ⟨w, Nat.le_trans hwl hwb, ?_⟩
      simp only [post, ver, QualNonAdaptive, queryGen, evalB, evalW, fstWord_pairWord,
        sndWord_pairWord, List.length_replicate, wordListDecode_encode]
      have hwl' : w.length ≤ M.wCoeff * (x.length + 1) ^ M.wDeg := hwl
      rw [decide_eq_true hwl', (eval_substPool_eq (A := T)).2 M.verifier (pairWord x w) (hq_ok w hwl)]
      exact hw
  · intro h
    exact inNPDetPool_subset_inNPRel (inNPNonAdapt_subset_inNPDetPool h)

/-- Every tally oracle `T` collapses adaptive `PSPACE^T` unconditionally to `PSPACE_{||}^T`. -/
theorem inPSPACERel_iff_inPSPACENonAdapt_of_isTally {T : Oracle} (hT : IsTally T) (L : Lang) :
    InPSPACERel T L ↔ InPSPACENonAdapt T L := by
  constructor
  · rintro ⟨M, hdec⟩
    let argE := (PolyEnv.linear 2).add ⟨M.dCoeff, M.dDeg⟩
    let mE := (progBoundsB M.leaf).qLenEnv.comp argE
    let queryGen : OracleWordProg := .tallyPoolEnc mE.coeff mE.deg .id
    let leaf' : OracleBoolProg :=
      .bComp (substPoolB M.leaf)
        (.pair
          (.pair (.tallyPoolEnc mE.coeff mE.deg (.fst (.fst .id))) (.snd (.fst .id)))
          (.pair (.fst (.fst .id))
            (.takeLen (.snd .id) (.polyPad M.dCoeff M.dDeg (.fst (.fst .id))))))
    let post : AltPolyMachine := ⟨M.startExist, M.dCoeff, M.dDeg, leaf'⟩
    refine ⟨queryGen, post, rfl,
      by simp [post, leaf', IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.2], fun x => ?_⟩
    have hlen : x.length ≤ (QualNonAdaptive queryGen T x).length := by
      simp [QualNonAdaptive, pairWord_length]; omega
    have hdle : M.dBound x.length ≤ post.dBound (QualNonAdaptive queryGen T x).length :=
      Nat.mul_le_mul_left M.dCoeff (Nat.pow_le_pow_left (by omega) M.dDeg)
    rw [← hdec x, AltPolyMachine.accepts, AltPolyMachine.accepts]
    exact altEval_extend_depth M.startExist (M.dBound x.length)
      (post.dBound (QualNonAdaptive queryGen T x).length) [] hdle (fun y hy => by
        simp only [post, leaf', QualNonAdaptive, queryGen, evalB, evalW, fstWord_pairWord,
          sndWord_pairWord, List.length_replicate, wordListDecode_encode, List.length_nil,
          Nat.zero_add, AltPolyMachine.dBound]
        apply (eval_substPool_eq (A := T)).2 M.leaf
        intro q hq
        rw [wordListDecode_encode]
        have htake : (y.take (M.dBound x.length)).length ≤ M.dBound x.length := by simp
        have harg : (pairWord x (y.take (M.dBound x.length))).length ≤ argE.eval x.length := by
          have h1 : 2 * (x.length + 1) + (y.take (M.dBound x.length)).length ≤ argE.eval x.length :=
            PolyEnv.eval_add_le (by simp [PolyEnv.eval_linear]) htake
          simp only [pairWord_length]
          omega
        have hql := Nat.le_trans
          ((oracleProg_poly_bounds_sound.2 M.leaf T (pairWord x (y.take (M.dBound x.length)))).2.2 q hq)
          (PolyEnv.eval_comp_mono_le harg)
        exact poolLookupList_tallyPool_eq hT hql)
  · intro h
    exact inPSPACEDetPool_subset_inPSPACERel (inPSPACENonAdapt_subset_inPSPACEDetPool h)

/-- Oracle-free membership test checking `evalW emptyOracle eq u ∈ wordListDecode (evalW emptyOracle ep u)`. -/
def memPoolProg (ep eq : OracleWordProg) : OracleBoolProg :=
  .bNot (.allListEnv (.bNot (.eqWord (.fst .id) (.snd .id))) eq ep)

/-- `memPoolProg` is oracle-free whenever `ep` and `eq` are oracle-free. -/
theorem isOracleFree_memPoolProg {ep eq : OracleWordProg}
    (hp : IsOracleFreeW ep = true) (hq : IsOracleFreeW eq = true) :
    IsOracleFreeB (memPoolProg ep eq) = true := by
  simp [memPoolProg, IsOracleFreeB, IsOracleFreeW, hp, hq]

/-- Exact semantics of `memPoolProg`: returns `true` iff the query word belongs to the decoded pool. -/
theorem evalB_memPoolProg (ep eq : OracleWordProg) (u : Word) :
    evalB emptyOracle (memPoolProg ep eq) u = true ↔
      evalW emptyOracle eq u ∈ wordListDecode (evalW emptyOracle ep u) := by
  simp only [memPoolProg, evalB, evalW, fstWord_pairWord, sndWord_pairWord, Bool.not_eq_true',
    List.all_eq_false]
  constructor
  · rintro ⟨q, hq, heq⟩
    have hEq : evalW emptyOracle eq u = q := by simpa using heq
    exact hEq ▸ hq
  · intro h
    exact ⟨evalW emptyOracle eq u, h, by simp⟩

mutual
  /-- Oracle-free syntactic pool-coverage checker for `OracleWordProg`.
  Takes `pairWord (pairWord poolEnc ansBits) u` and returns `true` iff every oracle query issued
  when simulating `w` on `u` against `(poolEnc, ansBits)` belongs to `wordListDecode poolEnc`. -/
  def checkPoolW : OracleWordProg → OracleBoolProg
    | .id => .bConst true
    | .const _ => .bConst true
    | .fst e | .snd e | .cons _ e | .tail e | .evenBits e | .normList e
      | .polyPad _ _ e | .tallyPoolEnc _ _ e => checkPoolW e
    | .pair e₁ e₂ | .append e₁ e₂ | .takeLen e₁ e₂ => .bAnd (checkPoolW e₁) (checkPoolW e₂)
    | .zipCerts ep ea ec => .bAnd (.bAnd (checkPoolW ep) (checkPoolW ea)) (checkPoolW ec)
    | .ite c t f => .bAnd (checkPoolB c) (.bIte (substPoolB c) (checkPoolW t) (checkPoolW f))
    | .comp f g => .bAnd (checkPoolW g) (.bComp (checkPoolW f) (.pair (.fst .id) (substPoolW g)))
    | .iter cnt base cap step =>
      let argStep : OracleWordProg :=
        .pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd (.snd .id)))
      let loopStep : OracleWordProg :=
        .pair
          (.ite (.bAnd (.headIsTrue (.fst (.snd .id))) (.bComp (checkPoolW step) argStep))
            (.const [true]) (.const []))
          (.takeLen (.comp (substPoolW step) argStep) (.comp (substPoolW cap) (.fst .id)))
      let loopCap : OracleWordProg := .append (substPoolW cap) (.const [true, true, true])
      .bAnd (.bAnd (.bAnd (checkPoolW cnt) (checkPoolW base)) (checkPoolW cap))
        (.headIsTrue (.fst (.iter (substPoolW cnt) (.pair (.const [true]) (substPoolW base))
          loopCap loopStep)))
    | .mapOracleList g =>
      .bAnd (checkPoolW g)
        (.allListEnv (memPoolProg (.fst .id) (.snd .id)) (.fst (.fst .id)) (substPoolW g))
    | .mapListEnv p env g =>
      .bAnd (.bAnd (checkPoolW env) (checkPoolW g))
        (.allListEnv
          (.bComp (checkPoolB p)
            (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))))
          (.pair (.fst .id) (substPoolW env)) (substPoolW g))

  /-- Oracle-free syntactic pool-coverage checker for `OracleBoolProg`. -/
  def checkPoolB : OracleBoolProg → OracleBoolProg
    | .bConst _ => .bConst true
    | .bNot p => checkPoolB p
    | .bAnd p q | .bOr p q => .bAnd (checkPoolB p) (checkPoolB q)
    | .bIte c t f => .bAnd (checkPoolB c) (.bIte (substPoolB c) (checkPoolB t) (checkPoolB f))
    | .headIsTrue e | .isEmpty e | .isTally e => checkPoolW e
    | .eqWord e₁ e₂ | .leLen e₁ e₂ => .bAnd (checkPoolW e₁) (checkPoolW e₂)
    | .poolLookup ep ea eq => .bAnd (.bAnd (checkPoolW ep) (checkPoolW ea)) (checkPoolW eq)
    | .allListEnv p env g =>
      .bAnd (.bAnd (checkPoolW env) (checkPoolW g))
        (.allListEnv
          (.bComp (checkPoolB p)
            (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))))
          (.pair (.fst .id) (substPoolW env)) (substPoolW g))
    | .query e => .bAnd (checkPoolW e) (memPoolProg (.fst (.fst .id)) (substPoolW e))
    | .bComp p g => .bAnd (checkPoolW g) (.bComp (checkPoolB p) (.pair (.fst .id) (substPoolW g)))
end

/-- `checkPoolW` and `checkPoolB` always produce syntactically oracle-free programs. -/
theorem isOracleFree_checkPool :
    (∀ w, IsOracleFreeB (checkPoolW w) = true) ∧
    (∀ p, IsOracleFreeB (checkPoolB p) = true) := ⟨goW, goB⟩
where
  goW (w : OracleWordProg) : IsOracleFreeB (checkPoolW w) = true := by
    cases w with
    | id | const _ => rfl
    | fst e | snd e | cons _ e | tail e | evenBits e | normList e
      | polyPad _ _ e | tallyPoolEnc _ _ e => exact goW e
    | pair e₁ e₂ | append e₁ e₂ | takeLen e₁ e₂ =>
      simp [checkPoolW, IsOracleFreeB, goW e₁, goW e₂]
    | zipCerts ep ea ec =>
      simp [checkPoolW, IsOracleFreeB, goW ep, goW ea, goW ec]
    | ite c t f =>
      simp [checkPoolW, IsOracleFreeB, isOracleFree_substPool.2, goB c, goW t, goW f]
    | comp f g =>
      simp [checkPoolW, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.1, goW f, goW g]
    | iter cnt base cap step =>
      simp [checkPoolW, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.1,
        goW cnt, goW base, goW cap, goW step]
    | mapOracleList g =>
      simp [checkPoolW, memPoolProg, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.1, goW g]
    | mapListEnv p env g =>
      simp [checkPoolW, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.1,
        goB p, goW env, goW g]
  goB (p : OracleBoolProg) : IsOracleFreeB (checkPoolB p) = true := by
    cases p with
    | bConst _ => rfl
    | bNot q => exact goB q
    | bAnd q r | bOr q r => simp [checkPoolB, IsOracleFreeB, goB q, goB r]
    | bIte c t f =>
      simp [checkPoolB, IsOracleFreeB, isOracleFree_substPool.2, goB c, goB t, goB f]
    | headIsTrue e | isEmpty e | isTally e => exact goW e
    | eqWord e₁ e₂ | leLen e₁ e₂ => simp [checkPoolB, IsOracleFreeB, goW e₁, goW e₂]
    | poolLookup ep ea eq => simp [checkPoolB, IsOracleFreeB, goW ep, goW ea, goW eq]
    | allListEnv q env g =>
      simp [checkPoolB, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.1,
        goB q, goW env, goW g]
    | query e =>
      simp [checkPoolB, memPoolProg, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.1, goW e]
    | bComp q g =>
      simp [checkPoolB, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.1, goB q, goW g]

private theorem iterLoop_checkPool_iff (A : Oracle) (poolEnc : Word)
    (step : OracleWordProg) (u : Word) (capLen : Nat)
    (hstep : ∀ acc : Word,
      evalB emptyOracle (checkPoolW step)
        (pairWord (pairWord poolEnc ((wordListDecode poolEnc).map A)) (pairWord u acc)) = true ↔
      ∀ q ∈ queriesW A step (pairWord u acc), q ∈ wordListDecode poolEnc)
    (hsubst : ∀ acc : Word,
      (∀ q ∈ queriesW A step (pairWord u acc), q ∈ wordListDecode poolEnc) →
      evalW emptyOracle (substPoolW step)
        (pairWord (pairWord poolEnc ((wordListDecode poolEnc).map A)) (pairWord u acc)) =
      evalW A step (pairWord u acc)) :
    ∀ (n : Nat) (flag : Bool) (acc : Word),
      ((iterLoop n (capLen + 3)
        (fun st =>
          pairWord
            (if ((fstWord st).headD false &&
              evalB emptyOracle (checkPoolW step)
                (pairWord (pairWord poolEnc ((wordListDecode poolEnc).map A))
                  (pairWord u (sndWord st)))) = true then [true] else [])
            ((evalW emptyOracle (substPoolW step)
              (pairWord (pairWord poolEnc ((wordListDecode poolEnc).map A))
                (pairWord u (sndWord st)))).take capLen))
        (pairWord (if flag then [true] else []) acc)) |> fstWord |>.headD false) = true ↔
      (flag = true ∧
        ∀ q ∈ iterLoopQueries n capLen (fun a => evalW A step (pairWord u a))
          (fun a => queriesW A step (pairWord u a)) acc,
          q ∈ wordListDecode poolEnc) := by
  intro n
  induction n with
  | zero =>
    intro flag acc
    cases flag <;> simp [iterLoop, iterLoopQueries]
  | succ n ih =>
    intro flag acc
    let env := pairWord poolEnc ((wordListDecode poolEnc).map A)
    let okNow : Bool := flag && evalB emptyOracle (checkPoolW step) (pairWord env (pairWord u acc))
    let accNext : Word := (evalW emptyOracle (substPoolW step) (pairWord env (pairWord u acc))).take capLen
    have hfit : (pairWord (if okNow then [true] else []) accNext).length ≤ capLen + 3 := by
      have hfl : (if okNow then [true] else []).length ≤ 1 := by cases okNow <;> simp
      have hal : accNext.length ≤ capLen := by simp [accNext]
      simp only [pairWord_length]
      omega
    have hhead : ((if flag then [true] else []).headD false) = flag := by cases flag <;> rfl
    simp only [iterLoop, fstWord_pairWord, sndWord_pairWord, hhead]
    change (fstWord (iterLoop n (capLen + 3) _
      ((pairWord (if okNow then [true] else []) accNext).take (capLen + 3)))).headD false = true ↔ _
    rw [List.take_of_length_le hfit, ih okNow accNext]
    simp only [okNow, Bool.and_eq_true, iterLoopQueries, List.mem_append]
    constructor
    · rintro ⟨⟨rfl, hchk⟩, hrest⟩
      have hcur := (hstep acc).mp hchk
      have heq : accNext = (evalW A step (pairWord u acc)).take capLen := by
        simp [accNext, env, hsubst acc hcur]
      rw [heq] at hrest
      refine ⟨rfl, fun q hq => ?_⟩
      rcases hq with hq | hq
      · exact hcur q hq
      · exact hrest q hq
    · rintro ⟨rfl, hall⟩
      have hcur : ∀ q ∈ queriesW A step (pairWord u acc), q ∈ wordListDecode poolEnc :=
        fun q hq => hall q (Or.inl hq)
      have heq : accNext = (evalW A step (pairWord u acc)).take capLen := by
        simp [accNext, env, hsubst acc hcur]
      refine ⟨⟨rfl, (hstep acc).mpr hcur⟩, ?_⟩
      rw [heq]
      exact fun q hq => hall q (Or.inr hq)

/-- Exact soundness AND completeness of `checkPoolW` / `checkPoolB`: whenever `ansBits` is the
true oracle answer vector `(wordListDecode poolEnc).map A`, `checkPool` returns `true` iff every
query issued during execution under `A` belongs to `wordListDecode poolEnc`. -/
theorem checkPool_iff_queries_subset (A : Oracle) (poolEnc : Word) :
    (∀ (w : OracleWordProg) (u : Word),
      evalB emptyOracle (checkPoolW w)
        (pairWord (pairWord poolEnc ((wordListDecode poolEnc).map A)) u) = true ↔
        ∀ q ∈ queriesW A w u, q ∈ wordListDecode poolEnc) ∧
    (∀ (p : OracleBoolProg) (u : Word),
      evalB emptyOracle (checkPoolB p)
        (pairWord (pairWord poolEnc ((wordListDecode poolEnc).map A)) u) = true ↔
        ∀ q ∈ queriesB A p u, q ∈ wordListDecode poolEnc) :=
  ⟨goW, goB⟩
where
  goW (w : OracleWordProg) (u : Word) :
      evalB emptyOracle (checkPoolW w)
        (pairWord (pairWord poolEnc ((wordListDecode poolEnc).map A)) u) = true ↔
        ∀ q ∈ queriesW A w u, q ∈ wordListDecode poolEnc := by
    let env := pairWord poolEnc ((wordListDecode poolEnc).map A)
    cases w with
    | id | const _ => simp [checkPoolW, evalB, queriesW]
    | fst e | snd e | cons _ e | tail e | evenBits e | normList e
      | polyPad _ _ e | tallyPoolEnc _ _ e => exact goW e u
    | pair e₁ e₂ | append e₁ e₂ | takeLen e₁ e₂ =>
      simp only [checkPoolW, evalB, Bool.and_eq_true, goW e₁ u, goW e₂ u, queriesW, List.mem_append]
      exact ⟨fun ⟨h1, h2⟩ q hq => hq.elim (h1 q) (h2 q),
        fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩⟩
    | zipCerts ep ea ec =>
      simp only [checkPoolW, evalB, Bool.and_eq_true, goW ep u, goW ea u, goW ec u, queriesW,
        List.mem_append]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩ q ((hq | hq) | hq)
        · exact h1 q hq
        · exact h2 q hq
        · exact h3 q hq
      · intro h
        exact ⟨⟨fun q hq => h q (Or.inl (Or.inl hq)), fun q hq => h q (Or.inl (Or.inr hq))⟩,
          fun q hq => h q (Or.inr hq)⟩
    | ite c t f =>
      simp only [checkPoolW, evalB, Bool.and_eq_true, goB c u, queriesW, List.mem_append]
      constructor
      · rintro ⟨hc, hbr⟩
        have hce : evalB emptyOracle (substPoolB c) (pairWord env u) = evalB A c u :=
          eval_substPool_eq.2 c u (fun q hq => poolLookupList_map_eq A _ (hc q hq))
        rw [hce] at hbr
        intro q hq
        rcases hq with hq | hq
        · exact hc q hq
        · cases hval : evalB A c u
          · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hbr hq
            exact (goW f u).mp hbr q hq
          · simp only [hval, ↓reduceIte] at hbr hq
            exact (goW t u).mp hbr q hq
      · intro h
        have hc : ∀ q ∈ queriesB A c u, q ∈ wordListDecode poolEnc := fun q hq => h q (Or.inl hq)
        have hce : evalB emptyOracle (substPoolB c) (pairWord env u) = evalB A c u :=
          eval_substPool_eq.2 c u (fun q hq => poolLookupList_map_eq A _ (hc q hq))
        refine ⟨hc, ?_⟩
        rw [hce]
        cases hval : evalB A c u
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (goW f u).mpr (fun q hq => h q (Or.inr (by simp [hval, hq])))
        · simp only [↓reduceIte]
          exact (goW t u).mpr (fun q hq => h q (Or.inr (by simp [hval, hq])))
    | comp f g =>
      simp only [checkPoolW, evalB, evalW, fstWord_pairWord, Bool.and_eq_true, goW g u, queriesW,
        List.mem_append]
      constructor
      · rintro ⟨hg, hf⟩
        have hge : evalW emptyOracle (substPoolW g) (pairWord env u) = evalW A g u :=
          eval_substPool_eq.1 g u (fun q hq => poolLookupList_map_eq A _ (hg q hq))
        rw [hge] at hf
        intro q hq
        rcases hq with hq | hq
        · exact hg q hq
        · exact (goW f (evalW A g u)).mp hf q hq
      · intro h
        have hg : ∀ q ∈ queriesW A g u, q ∈ wordListDecode poolEnc := fun q hq => h q (Or.inl hq)
        have hge : evalW emptyOracle (substPoolW g) (pairWord env u) = evalW A g u :=
          eval_substPool_eq.1 g u (fun q hq => poolLookupList_map_eq A _ (hg q hq))
        refine ⟨hg, ?_⟩
        rw [hge]
        exact (goW f (evalW A g u)).mpr (fun q hq => h q (Or.inr hq))
    | iter cnt base cap step =>
      have hsubst : ∀ acc : Word,
          (∀ q ∈ queriesW A step (pairWord u acc), q ∈ wordListDecode poolEnc) →
          evalW emptyOracle (substPoolW step) (pairWord env (pairWord u acc)) =
          evalW A step (pairWord u acc) := fun acc hq =>
        eval_substPool_eq.1 step (pairWord u acc) (fun q h => poolLookupList_map_eq A _ (hq q h))
      have hEvalCheck : evalB emptyOracle (checkPoolW (.iter cnt base cap step)) (pairWord env u) =
          true ↔
          ((evalB emptyOracle (checkPoolW cnt) (pairWord env u) = true ∧
            evalB emptyOracle (checkPoolW base) (pairWord env u) = true) ∧
            evalB emptyOracle (checkPoolW cap) (pairWord env u) = true) ∧
          (fstWord (iterLoop (evalW emptyOracle (substPoolW cnt) (pairWord env u)).length
            ((evalW emptyOracle (substPoolW cap) (pairWord env u)).length + 3)
            (fun st =>
              pairWord
                (if ((fstWord st).headD false &&
                  evalB emptyOracle (checkPoolW step) (pairWord env (pairWord u (sndWord st)))) =
                    true then [true] else [])
                ((evalW emptyOracle (substPoolW step) (pairWord env (pairWord u (sndWord st)))).take
                  (evalW emptyOracle (substPoolW cap) (pairWord env u)).length))
            (pairWord [true] (evalW emptyOracle (substPoolW base) (pairWord env u))))).headD false =
            true := by
        simp only [checkPoolW, evalB, evalW, fstWord_pairWord, sndWord_pairWord, List.length_append]
        simp only [Bool.and_eq_true]
        rfl
      rw [hEvalCheck, goW cnt u, goW base u, goW cap u]
      simp only [queriesW, List.mem_append]
      constructor
      · rintro ⟨⟨⟨hcnt, hbase⟩, hcap⟩, hloop⟩
        have he_cnt : evalW emptyOracle (substPoolW cnt) (pairWord env u) = evalW A cnt u :=
          eval_substPool_eq.1 cnt u (fun q hq => poolLookupList_map_eq A _ (hcnt q hq))
        have he_base : evalW emptyOracle (substPoolW base) (pairWord env u) = evalW A base u :=
          eval_substPool_eq.1 base u (fun q hq => poolLookupList_map_eq A _ (hbase q hq))
        have he_cap : evalW emptyOracle (substPoolW cap) (pairWord env u) = evalW A cap u :=
          eval_substPool_eq.1 cap u (fun q hq => poolLookupList_map_eq A _ (hcap q hq))
        rw [he_cnt, he_base, he_cap] at hloop
        have hloop' := (iterLoop_checkPool_iff A poolEnc step u (evalW A cap u).length
          (fun acc => goW step (pairWord u acc)) hsubst (evalW A cnt u).length true
          (evalW A base u)).mp hloop
        intro q hq
        rcases hq with ((hq | hq) | hq) | hq
        · exact hcnt q hq
        · exact hbase q hq
        · exact hcap q hq
        · exact hloop'.2 q hq
      · intro h
        have hcnt : ∀ q ∈ queriesW A cnt u, q ∈ wordListDecode poolEnc :=
          fun q hq => h q (Or.inl (Or.inl (Or.inl hq)))
        have hbase : ∀ q ∈ queriesW A base u, q ∈ wordListDecode poolEnc :=
          fun q hq => h q (Or.inl (Or.inl (Or.inr hq)))
        have hcap : ∀ q ∈ queriesW A cap u, q ∈ wordListDecode poolEnc :=
          fun q hq => h q (Or.inl (Or.inr hq))
        have hrem : ∀ q ∈ iterLoopQueries (evalW A cnt u).length (evalW A cap u).length
            (fun a => evalW A step (pairWord u a)) (fun a => queriesW A step (pairWord u a))
            (evalW A base u), q ∈ wordListDecode poolEnc := fun q hq => h q (Or.inr hq)
        have he_cnt : evalW emptyOracle (substPoolW cnt) (pairWord env u) = evalW A cnt u :=
          eval_substPool_eq.1 cnt u (fun q hq => poolLookupList_map_eq A _ (hcnt q hq))
        have he_base : evalW emptyOracle (substPoolW base) (pairWord env u) = evalW A base u :=
          eval_substPool_eq.1 base u (fun q hq => poolLookupList_map_eq A _ (hbase q hq))
        have he_cap : evalW emptyOracle (substPoolW cap) (pairWord env u) = evalW A cap u :=
          eval_substPool_eq.1 cap u (fun q hq => poolLookupList_map_eq A _ (hcap q hq))
        refine ⟨⟨⟨hcnt, hbase⟩, hcap⟩, ?_⟩
        rw [he_cnt, he_base, he_cap]
        exact (iterLoop_checkPool_iff A poolEnc step u (evalW A cap u).length
          (fun acc => goW step (pairWord u acc)) hsubst (evalW A cnt u).length true
          (evalW A base u)).mpr ⟨rfl, hrem⟩
    | mapOracleList g =>
      simp only [checkPoolW, evalB, evalW, fstWord_pairWord, Bool.and_eq_true,
        goW g u, List.all_eq_true, queriesW, List.mem_append]
      constructor
      · rintro ⟨hg, hall⟩
        have hge : evalW emptyOracle (substPoolW g) (pairWord env u) = evalW A g u :=
          eval_substPool_eq.1 g u (fun q hq => poolLookupList_map_eq A _ (hg q hq))
        rw [hge] at hall
        intro q hq
        rcases hq with hq | hq
        · exact hg q hq
        · have hmem := (evalB_memPoolProg (.fst .id) (.snd .id) (pairWord poolEnc q)).mp (hall q hq)
          simpa [evalW] using hmem
      · intro h
        have hg : ∀ q ∈ queriesW A g u, q ∈ wordListDecode poolEnc := fun q hq => h q (Or.inl hq)
        have hge : evalW emptyOracle (substPoolW g) (pairWord env u) = evalW A g u :=
          eval_substPool_eq.1 g u (fun q hq => poolLookupList_map_eq A _ (hg q hq))
        refine ⟨hg, ?_⟩
        rw [hge]
        intro q hq
        exact (evalB_memPoolProg (.fst .id) (.snd .id) (pairWord poolEnc q)).mpr
          (by simpa [evalW] using h q (Or.inr hq))
    | mapListEnv p ev g =>
      simp only [checkPoolW, evalB, evalW, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        goW ev u, goW g u, List.all_eq_true, queriesW, List.mem_append, List.mem_flatMap]
      constructor
      · rintro ⟨⟨hev, hg⟩, hall⟩
        have he_ev : evalW emptyOracle (substPoolW ev) (pairWord env u) = evalW A ev u :=
          eval_substPool_eq.1 ev u (fun q hq => poolLookupList_map_eq A _ (hev q hq))
        have he_g : evalW emptyOracle (substPoolW g) (pairWord env u) = evalW A g u :=
          eval_substPool_eq.1 g u (fun q hq => poolLookupList_map_eq A _ (hg q hq))
        rw [he_ev, he_g] at hall
        intro q hq
        rcases hq with (hq | hq) | ⟨r, hr, hqr⟩
        · exact hev q hq
        · exact hg q hq
        · exact (goB p (pairWord (evalW A ev u) r)).mp (hall r hr) q hqr
      · intro h
        have hev : ∀ q ∈ queriesW A ev u, q ∈ wordListDecode poolEnc :=
          fun q hq => h q (Or.inl (Or.inl hq))
        have hg : ∀ q ∈ queriesW A g u, q ∈ wordListDecode poolEnc :=
          fun q hq => h q (Or.inl (Or.inr hq))
        have he_ev : evalW emptyOracle (substPoolW ev) (pairWord env u) = evalW A ev u :=
          eval_substPool_eq.1 ev u (fun q hq => poolLookupList_map_eq A _ (hev q hq))
        have he_g : evalW emptyOracle (substPoolW g) (pairWord env u) = evalW A g u :=
          eval_substPool_eq.1 g u (fun q hq => poolLookupList_map_eq A _ (hg q hq))
        refine ⟨⟨hev, hg⟩, ?_⟩
        rw [he_ev, he_g]
        intro r hr
        exact (goB p (pairWord (evalW A ev u) r)).mpr (fun q hqr => h q (Or.inr ⟨r, hr, hqr⟩))
  goB (p : OracleBoolProg) (u : Word) :
      evalB emptyOracle (checkPoolB p)
        (pairWord (pairWord poolEnc ((wordListDecode poolEnc).map A)) u) = true ↔
        ∀ q ∈ queriesB A p u, q ∈ wordListDecode poolEnc := by
    let env := pairWord poolEnc ((wordListDecode poolEnc).map A)
    cases p with
    | bConst _ => simp [checkPoolB, evalB, queriesB]
    | bNot q => exact goB q u
    | bAnd q r | bOr q r =>
      simp only [checkPoolB, evalB, Bool.and_eq_true, goB q u, goB r u, queriesB, List.mem_append]
      exact ⟨fun ⟨h1, h2⟩ q hq => hq.elim (h1 q) (h2 q),
        fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩⟩
    | bIte c t f =>
      simp only [checkPoolB, evalB, Bool.and_eq_true, goB c u, queriesB, List.mem_append]
      constructor
      · rintro ⟨hc, hbr⟩
        have hce : evalB emptyOracle (substPoolB c) (pairWord env u) = evalB A c u :=
          eval_substPool_eq.2 c u (fun q hq => poolLookupList_map_eq A _ (hc q hq))
        rw [hce] at hbr
        intro q hq
        rcases hq with hq | hq
        · exact hc q hq
        · cases hval : evalB A c u
          · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hbr hq
            exact (goB f u).mp hbr q hq
          · simp only [hval, ↓reduceIte] at hbr hq
            exact (goB t u).mp hbr q hq
      · intro h
        have hc : ∀ q ∈ queriesB A c u, q ∈ wordListDecode poolEnc := fun q hq => h q (Or.inl hq)
        have hce : evalB emptyOracle (substPoolB c) (pairWord env u) = evalB A c u :=
          eval_substPool_eq.2 c u (fun q hq => poolLookupList_map_eq A _ (hc q hq))
        refine ⟨hc, ?_⟩
        rw [hce]
        cases hval : evalB A c u
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (goB f u).mpr (fun q hq => h q (Or.inr (by simp [hval, hq])))
        · simp only [↓reduceIte]
          exact (goB t u).mpr (fun q hq => h q (Or.inr (by simp [hval, hq])))
    | headIsTrue e | isEmpty e | isTally e => exact goW e u
    | eqWord e₁ e₂ | leLen e₁ e₂ =>
      simp only [checkPoolB, evalB, Bool.and_eq_true, goW e₁ u, goW e₂ u, queriesB, List.mem_append]
      exact ⟨fun ⟨h1, h2⟩ q hq => hq.elim (h1 q) (h2 q),
        fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩⟩
    | poolLookup ep ea eq =>
      simp only [checkPoolB, evalB, Bool.and_eq_true, goW ep u, goW ea u, goW eq u, queriesB,
        List.mem_append]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩ q ((hq | hq) | hq)
        · exact h1 q hq
        · exact h2 q hq
        · exact h3 q hq
      · intro h
        exact ⟨⟨fun q hq => h q (Or.inl (Or.inl hq)), fun q hq => h q (Or.inl (Or.inr hq))⟩,
          fun q hq => h q (Or.inr hq)⟩
    | allListEnv q ev g =>
      simp only [checkPoolB, evalB, evalW, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        goW ev u, goW g u, List.all_eq_true, queriesB, List.mem_append, List.mem_flatMap]
      constructor
      · rintro ⟨⟨hev, hg⟩, hall⟩
        have he_ev : evalW emptyOracle (substPoolW ev) (pairWord env u) = evalW A ev u :=
          eval_substPool_eq.1 ev u (fun r hr => poolLookupList_map_eq A _ (hev r hr))
        have he_g : evalW emptyOracle (substPoolW g) (pairWord env u) = evalW A g u :=
          eval_substPool_eq.1 g u (fun r hr => poolLookupList_map_eq A _ (hg r hr))
        rw [he_ev, he_g] at hall
        intro r hr
        rcases hr with (hr | hr) | ⟨s, hs, hrs⟩
        · exact hev r hr
        · exact hg r hr
        · exact (goB q (pairWord (evalW A ev u) s)).mp (hall s hs) r hrs
      · intro h
        have hev : ∀ r ∈ queriesW A ev u, r ∈ wordListDecode poolEnc :=
          fun r hr => h r (Or.inl (Or.inl hr))
        have hg : ∀ r ∈ queriesW A g u, r ∈ wordListDecode poolEnc :=
          fun r hr => h r (Or.inl (Or.inr hr))
        have he_ev : evalW emptyOracle (substPoolW ev) (pairWord env u) = evalW A ev u :=
          eval_substPool_eq.1 ev u (fun r hr => poolLookupList_map_eq A _ (hev r hr))
        have he_g : evalW emptyOracle (substPoolW g) (pairWord env u) = evalW A g u :=
          eval_substPool_eq.1 g u (fun r hr => poolLookupList_map_eq A _ (hg r hr))
        refine ⟨⟨hev, hg⟩, ?_⟩
        rw [he_ev, he_g]
        intro s hs
        exact (goB q (pairWord (evalW A ev u) s)).mpr (fun r hrs => h r (Or.inr ⟨s, hs, hrs⟩))
    | query e =>
      simp only [checkPoolB, evalB, Bool.and_eq_true, goW e u, evalB_memPoolProg, evalW,
        fstWord_pairWord, queriesB, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨he, hmem⟩
        have hee : evalW emptyOracle (substPoolW e) (pairWord env u) = evalW A e u :=
          eval_substPool_eq.1 e u (fun r hr => poolLookupList_map_eq A _ (he r hr))
        rw [hee] at hmem
        intro r hr
        rcases hr with hr | rfl
        · exact he r hr
        · exact hmem
      · intro h
        have he : ∀ r ∈ queriesW A e u, r ∈ wordListDecode poolEnc := fun r hr => h r (Or.inl hr)
        have hee : evalW emptyOracle (substPoolW e) (pairWord env u) = evalW A e u :=
          eval_substPool_eq.1 e u (fun r hr => poolLookupList_map_eq A _ (he r hr))
        exact ⟨he, by rw [hee]; exact h _ (Or.inr rfl)⟩
    | bComp q g =>
      simp only [checkPoolB, evalB, evalW, fstWord_pairWord, Bool.and_eq_true, goW g u, queriesB,
        List.mem_append]
      constructor
      · rintro ⟨hg, hq⟩
        have hge : evalW emptyOracle (substPoolW g) (pairWord env u) = evalW A g u :=
          eval_substPool_eq.1 g u (fun r hr => poolLookupList_map_eq A _ (hg r hr))
        rw [hge] at hq
        intro r hr
        rcases hr with hr | hr
        · exact hg r hr
        · exact (goB q (evalW A g u)).mp hq r hr
      · intro h
        have hg : ∀ r ∈ queriesW A g u, r ∈ wordListDecode poolEnc := fun r hr => h r (Or.inl hr)
        have hge : evalW emptyOracle (substPoolW g) (pairWord env u) = evalW A g u :=
          eval_substPool_eq.1 g u (fun r hr => poolLookupList_map_eq A _ (hg r hr))
        refine ⟨hg, ?_⟩
        rw [hge]
        exact (goB q (evalW A g u)).mpr (fun r hr => h r (Or.inr hr))

/-- **Classical `NP^{NP ∩ co-NP} = NP` Collapse (Book–Long–Selman 1985):**
Relativizing `NP` to any oracle `A ∈ NP ∩ co-NP` adds no power beyond unrelativized `NP`. -/
theorem inNPRel_iff_inNP_of_inNP_cap_inCoNP {A : Oracle} (hNP : InNP A) (hCoNP : InCoNP A)
    (L : Lang) : InNPRel A L ↔ InNP L := by
  constructor
  · rintro ⟨M, hdec⟩
    rcases hNP with ⟨Mp, hofP, hdecP⟩
    rcases hCoNP with ⟨Mn, hofN, hdecN⟩
    obtain ⟨gV, hgV⟩ := exists_queryCollector.2 M.verifier
    -- Witness layout: `bigW = pairWord w (pairWord (pairWord poolEnc ansBits) certsEnc)`.
    let xP : OracleWordProg := .fst .id
    let bigW : OracleWordProg := .snd .id
    let wP : OracleWordProg := .fst bigW
    let restW : OracleWordProg := .snd bigW
    let envW : OracleWordProg := .fst restW
    let poolW : OracleWordProg := .fst envW
    let ansW : OracleWordProg := .snd envW
    let certsW : OracleWordProg := .snd restW
    let zippedW : OracleWordProg := .zipCerts poolW ansW certsW
    -- Entry check on `pairWord [] (pairWord [b] (pairWord q c))`:
    let entryB : OracleWordProg := .fst (.snd .id)
    let entryQC : OracleWordProg := .snd (.snd .id)
    let entryQ : OracleWordProg := .fst entryQC
    let entryC : OracleWordProg := .snd entryQC
    let entryCheck : OracleBoolProg :=
      .bIte (.headIsTrue entryB)
        (.bAnd (.leLen entryC (.polyPad Mp.wCoeff Mp.wDeg entryQ))
          (.bComp Mp.verifier entryQC))
        (.bAnd (.leLen entryC (.polyPad Mn.wCoeff Mn.wDeg entryQ))
          (.bComp Mn.verifier entryQC))
    let ver : OracleBoolProg :=
      .bAnd (.leLen wP (.polyPad M.wCoeff M.wDeg xP))
        (.bAnd (.headIsTrue zippedW)
          (.bAnd (.allListEnv entryCheck (.const []) (.tail zippedW))
            (.bAnd (.bComp (checkPoolB M.verifier) (.pair (.pair poolW ansW) (.pair xP wP)))
              (.bComp (substPoolB M.verifier) (.pair (.pair poolW ansW) (.pair xP wP))))))
    have hofVer : IsOracleFreeB ver = true := by
      simp [ver, entryCheck, entryB, entryQC, entryQ, entryC, zippedW, poolW, ansW, certsW, envW,
        restW, wP, bigW, xP, IsOracleFreeB, IsOracleFreeW, hofP, hofN, isOracleFree_checkPool.2,
        isOracleFree_substPool.2]
    let argE : PolyEnv := (PolyEnv.linear 2).add ⟨M.wCoeff, M.wDeg⟩
    let poolE : PolyEnv := (progBoundsW gV).outEnv.comp argE
    let certLenE : PolyEnv :=
      ((⟨Mp.wCoeff, Mp.wDeg⟩ : PolyEnv).add ⟨Mn.wCoeff, Mn.wDeg⟩).comp poolE
    let certsEncE : PolyEnv := poolE.mul (((PolyEnv.const 2).mul certLenE).add (PolyEnv.const 1))
    let envE : PolyEnv := ((PolyEnv.const 2).mul poolE).add (poolE.add (PolyEnv.const 1))
    let restE : PolyEnv := ((PolyEnv.const 2).mul envE).add (certsEncE.add (PolyEnv.const 1))
    let bigE : PolyEnv :=
      ((PolyEnv.const 2).mul ⟨M.wCoeff, M.wDeg⟩).add (restE.add (PolyEnv.const 1))
    refine ⟨⟨bigE.coeff, bigE.deg, ver⟩, hofVer, fun x => ?_⟩
    have hEntrySound : ∀ (b : Bool) (q c : Word),
        evalB emptyOracle entryCheck (pairWord [] (pairWord [b] (pairWord q c))) = true →
        A q = b := by
      intro b q c hok
      cases b with
      | true =>
        simp only [entryCheck, entryB, entryQC, entryQ, entryC, evalB, evalW, fstWord_pairWord,
          sndWord_pairWord, List.headD_cons, ↓reduceIte, Bool.and_eq_true,
          List.length_replicate, decide_eq_true_eq] at hok
        have hacc : Mp.accepts emptyOracle q = true :=
          (NDetOracleMachine.accepts_eq_true_iff Mp emptyOracle q).mpr ⟨c, hok.1, hok.2⟩
        rw [← hdecP q, hacc]
      | false =>
        simp only [entryCheck, entryB, entryQC, entryQ, entryC, evalB, evalW, fstWord_pairWord,
          sndWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          List.length_replicate, decide_eq_true_eq] at hok
        have hacc : Mn.accepts emptyOracle q = true :=
          (NDetOracleMachine.accepts_eq_true_iff Mn emptyOracle q).mpr ⟨c, hok.1, hok.2⟩
        have hcomp : langCompl A q = true := by rw [← hdecN q]; exact hacc
        simpa [langCompl] using hcomp
    have hExistsCert : ∀ q : Word, ∃ c : Word,
        c.length ≤ Mp.wBound q.length + Mn.wBound q.length ∧
        evalB emptyOracle entryCheck (pairWord [] (pairWord [A q] (pairWord q c))) = true := by
      intro q
      cases hAq : A q with
      | true =>
        have hacc : Mp.accepts emptyOracle q = true := by rw [hdecP q, hAq]
        obtain ⟨c, hcl, hc⟩ := (NDetOracleMachine.accepts_eq_true_iff Mp emptyOracle q).mp hacc
        refine ⟨c, by omega, ?_⟩
        simp only [entryCheck, entryB, entryQC, entryQ, entryC, evalB, evalW, fstWord_pairWord,
          sndWord_pairWord, List.headD_cons, ↓reduceIte, Bool.and_eq_true, List.length_replicate,
          decide_eq_true_eq]
        exact ⟨hcl, hc⟩
      | false =>
        have hacc : Mn.accepts emptyOracle q = true := by rw [hdecN q]; simp [langCompl, hAq]
        obtain ⟨c, hcl, hc⟩ := (NDetOracleMachine.accepts_eq_true_iff Mn emptyOracle q).mp hacc
        refine ⟨c, by omega, ?_⟩
        simp only [entryCheck, entryB, entryQC, entryQ, entryC, evalB, evalW, fstWord_pairWord,
          sndWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          List.length_replicate, decide_eq_true_eq]
        exact ⟨hcl, hc⟩
    have hCertsList : ∀ qs : List Word, ∃ cs : List Word,
        cs.length = qs.length ∧
        (∀ i (hi : i < qs.length),
          (cs.getD i []).length ≤ Mp.wBound qs[i].length + Mn.wBound qs[i].length ∧
          evalB emptyOracle entryCheck
            (pairWord [] (pairWord [A qs[i]] (pairWord qs[i] (cs.getD i [])))) = true) := by
      intro qs
      induction qs with
      | nil => exact ⟨[], rfl, fun _ hi => by simp at hi⟩
      | cons q rest ih =>
        obtain ⟨c, hcl, hc⟩ := hExistsCert q
        obtain ⟨cs, hlen, hrest⟩ := ih
        refine ⟨c :: cs, by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using And.intro hcl hc
        | succ i => exact hrest i (Nat.lt_of_succ_lt_succ hi)
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff, ← hdec x, NDetOracleMachine.accepts_eq_true_iff]
    constructor
    · rintro ⟨bw, _, hbw⟩
      simp only [ver, xP, bigW, wP, restW, envW, poolW, ansW, certsW, zippedW, evalB, evalW,
        fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, List.length_replicate,
        decide_eq_true_eq] at hbw
      rcases hbw with ⟨hwl, hhead, hall, hchk, hsub⟩
      set w := fstWord bw
      set pE := fstWord (fstWord (sndWord bw))
      set aB := sndWord (fstWord (sndWord bw))
      set cE := sndWord (sndWord bw)
      have hzip : ∃ entries : List Word,
          zipCertsRaw (wordListDecode pE) aB (wordListDecode cE) = some entries := by
        unfold zipCertWord at hhead
        cases hz : zipCertsRaw (wordListDecode pE) aB (wordListDecode cE) with
        | none => rw [hz] at hhead; simp at hhead
        | some entries => exact ⟨entries, rfl⟩
      obtain ⟨entries, hzipEq⟩ := hzip
      have htail : (zipCertWord pE aB cE).tail = wordListEncode entries := by
        simp [zipCertWord, hzipEq]
      rw [htail, wordListDecode_encode] at hall
      have haB : aB = (wordListDecode pE).map A :=
        zipCertsRaw_all_implies_map A (fun e => evalB emptyOracle entryCheck (pairWord [] e))
          hEntrySound _ _ _ entries hzipEq hall
      rw [haB] at hchk hsub
      have hcov : ∀ q ∈ queriesB A M.verifier (pairWord x w), q ∈ wordListDecode pE :=
        (checkPool_iff_queries_subset A pE).2 M.verifier (pairWord x w) |>.mp hchk
      have hev := (eval_substPool_eq (A := A) (poolEnc := pE) (ansBits := (wordListDecode pE).map A)).2
        M.verifier (pairWord x w) (fun q hq => poolLookupList_map_eq A _ (hcov q hq))
      rw [hev] at hsub
      exact ⟨w, hwl, hsub⟩
    · rintro ⟨w, hwl, hw⟩
      obtain ⟨qs, hpoolEq, hqmem⟩ := hgV A (pairWord x w)
      let poolEnc := evalW A gV (pairWord x w)
      have hdecPool : wordListDecode poolEnc = qs := by
        simp only [poolEnc, hpoolEq, wordListDecode_encode]
      let ansBits := qs.map A
      obtain ⟨cs, hcsLen, hcsSpec⟩ := hCertsList qs
      obtain ⟨entries, hzipEq, hentriesAll⟩ := zipCertsRaw_of_certs A
        (fun e => evalB emptyOracle entryCheck (pairWord [] e)) qs cs hcsLen
        (fun i hi => (hcsSpec i hi).2)
      let certsEnc := wordListEncode cs
      let bw := pairWord w (pairWord (pairWord poolEnc ansBits) certsEnc)
      have harg : (pairWord x w).length ≤ argE.eval x.length := by
        have h1 : 2 * (x.length + 1) + w.length ≤ argE.eval x.length :=
          PolyEnv.eval_add_le (by simp [PolyEnv.eval_linear]) hwl
        simp only [pairWord_length]
        omega
      have hpoolLen : poolEnc.length ≤ poolE.eval x.length :=
        Nat.le_trans (oracleProg_poly_bounds_sound.1 gV A (pairWord x w)).1
          (PolyEnv.eval_comp_mono_le harg)
      have hqsLen : qs.length ≤ poolE.eval x.length := by
        rw [← hdecPool]
        exact Nat.le_trans (wordListDecode_length_le poolEnc) hpoolLen
      have hcsMemLen : ∀ c ∈ cs, c.length ≤ certLenE.eval x.length := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        have hiq : i < qs.length := hcsLen ▸ hi
        have hget : cs.getD i [] = cs[i] := by simp [List.getD, hi]
        have h1 := (hcsSpec i hiq).1
        rw [hget] at h1
        have hqlen : qs[i].length ≤ poolE.eval x.length := by
          have hmem : qs[i] ∈ wordListDecode poolEnc := by rw [hdecPool]; exact List.getElem_mem hiq
          exact Nat.le_trans (mem_wordListDecode_length_le hmem) hpoolLen
        have h2 : Mp.wBound qs[i].length + Mn.wBound qs[i].length ≤
            ((⟨Mp.wCoeff, Mp.wDeg⟩ : PolyEnv).add ⟨Mn.wCoeff, Mn.wDeg⟩).eval qs[i].length :=
          PolyEnv.eval_le_add ⟨Mp.wCoeff, Mp.wDeg⟩ ⟨Mn.wCoeff, Mn.wDeg⟩ qs[i].length
        exact Nat.le_trans h1 (Nat.le_trans h2 (PolyEnv.eval_comp_mono_le hqlen))
      have hcertsLen : certsEnc.length ≤ certsEncE.eval x.length := by
        have h1 := wordListEncode_length_le cs (certLenE.eval x.length) hcsMemLen
        have h2 : cs.length * (2 * certLenE.eval x.length + 1) ≤ certsEncE.eval x.length :=
          PolyEnv.eval_mul_le (hcsLen ▸ hqsLen)
            (PolyEnv.eval_add_const_le (PolyEnv.eval_const_mul_le 2 (Nat.le_refl _)))
        exact Nat.le_trans h1 h2
      have henvLen : (pairWord poolEnc ansBits).length ≤ envE.eval x.length := by
        have h1 : 2 * poolEnc.length + (ansBits.length + 1) ≤ envE.eval x.length :=
          PolyEnv.eval_add_le (PolyEnv.eval_const_mul_le 2 hpoolLen)
            (PolyEnv.eval_add_const_le (by simpa [ansBits] using hqsLen))
        simp only [pairWord_length]
        omega
      have hrestLen : (pairWord (pairWord poolEnc ansBits) certsEnc).length ≤ restE.eval x.length := by
        have h1 : 2 * (pairWord poolEnc ansBits).length + (certsEnc.length + 1) ≤ restE.eval x.length :=
          PolyEnv.eval_add_le (PolyEnv.eval_const_mul_le 2 henvLen)
            (PolyEnv.eval_add_const_le hcertsLen)
        simp only [pairWord_length] at h1 ⊢
        omega
      have hbwLen : bw.length ≤ bigE.eval x.length := by
        have h1 : 2 * w.length + ((pairWord (pairWord poolEnc ansBits) certsEnc).length + 1) ≤
            bigE.eval x.length :=
          PolyEnv.eval_add_le (PolyEnv.eval_const_mul_le 2 hwl)
            (PolyEnv.eval_add_const_le hrestLen)
        simp only [bw, pairWord_length] at h1 ⊢
        omega
      refine ⟨bw, hbwLen, ?_⟩
      simp only [ver, xP, bigW, wP, restW, envW, poolW, ansW, certsW, zippedW, bw, evalB, evalW,
        fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, List.length_replicate,
        decide_eq_true_eq]
      have hzipW : zipCertWord poolEnc ansBits certsEnc = true :: wordListEncode entries := by
        simp [zipCertWord, hdecPool, certsEnc, ansBits, wordListDecode_encode, hzipEq]
      have hchk : evalB emptyOracle (checkPoolB M.verifier)
          (pairWord (pairWord poolEnc ansBits) (pairWord x w)) = true := by
        have hans : ansBits = (wordListDecode poolEnc).map A := by simp [ansBits, hdecPool]
        rw [hans]
        exact (checkPool_iff_queries_subset A poolEnc).2 M.verifier (pairWord x w) |>.mpr
          (fun q hq => by rw [hdecPool]; exact hqmem q hq)
      have hsub : evalB emptyOracle (substPoolB M.verifier)
          (pairWord (pairWord poolEnc ansBits) (pairWord x w)) = true := by
        rw [(eval_substPool_eq (A := A)).2 M.verifier (pairWord x w) (fun q hq => by
          rw [hdecPool]
          exact poolLookupList_map_eq A qs (hqmem q hq))]
        exact hw
      have hwl' : w.length ≤ M.wCoeff * (x.length + 1) ^ M.wDeg := hwl
      exact ⟨hwl', by rw [hzipW]; rfl, by rw [hzipW]; simpa [wordListDecode_encode] using hentriesAll,
        hchk, hsub⟩
  · rintro ⟨M, hof, hdec⟩
    refine ⟨M, fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff, ← hdec x, NDetOracleMachine.accepts_eq_true_iff]
    constructor <;> rintro ⟨w, hwl, hw⟩ <;> refine ⟨w, hwl, ?_⟩
    · rwa [evalB_of_oracleFree hof A emptyOracle] at hw
    · rwa [evalB_of_oracleFree hof A emptyOracle]

/-- Corollary: `P^{NP ∩ co-NP} ⊆ NP ∩ co-NP` (hence `P^{NP ∩ co-NP} = NP ∩ co-NP`). -/
theorem inPRel_subset_inNP_cap_inCoNP {A : Oracle} (hNP : InNP A) (hCoNP : InCoNP A)
    {L : Lang} (hL : InPRel A L) : InNP L ∧ InCoNP L :=
  ⟨(inNPRel_iff_inNP_of_inNP_cap_inCoNP hNP hCoNP L).mp (inPRel_subset_inNPRel hL),
   (inNPRel_iff_inNP_of_inNP_cap_inCoNP hNP hCoNP (langCompl L)).mp
     (inPRel_subset_inNPRel (inPRel_compl hL))⟩

/-! ## Section 3: Qualitative Relativization Equivalences (Flagship Theorem 1 & Companions) -/

/-- If `P = NP`, then `NP^A_{det-pool} = P^A_{det-pool}` for EVERY oracle `A`. -/
theorem inNPDetPool_iff_inPDetPool_of_pEqNP (h : PEqNP) (A : Oracle) (L : Lang) :
    InNPDetPool A L ↔ InPDetPool A L := by
  constructor
  · rintro ⟨M, poolGen, hdec, hpool⟩
    let verAux : OracleBoolProg :=
      .bIte (.leLen (.snd .id) (.polyPad M.wCoeff M.wDeg (.snd (.fst .id))))
        (.bComp (substPoolB M.verifier)
          (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))))
        (.bConst false)
    let Maux : NDetOracleMachine := ⟨M.wCoeff, M.wDeg, verAux⟩
    have hAuxNP : InNP (Maux.accepts emptyOracle) :=
      ⟨Maux, by simp [Maux, verAux, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.2],
        fun _ => rfl⟩
    obtain ⟨pAux, hofAux, hdecAux⟩ := (h _).mp hAuxNP
    let p : OracleBoolProg := .bComp pAux (.pair (.pair poolGen (.mapOracleList poolGen)) .id)
    have hpDec : ∀ x, evalB A p x = L x := fun x => by
      simp only [p, evalB, evalW, evalB_of_oracleFree hofAux A emptyOracle, hdecAux]
      apply Bool.eq_iff_iff.mpr
      rw [NDetOracleMachine.accepts_eq_true_iff, ← hdec x, NDetOracleMachine.accepts_eq_true_iff]
      let poolEnc := evalW A poolGen x
      let ansBits := (wordListDecode poolEnc).map A
      have hlen : x.length ≤ (pairWord (pairWord poolEnc ansBits) x).length := by
        simp [pairWord_length]; omega
      have hwb : M.wBound x.length ≤ Maux.wBound (pairWord (pairWord poolEnc ansBits) x).length :=
        Nat.mul_le_mul_left M.wCoeff (Nat.pow_le_pow_left (by omega) M.wDeg)
      constructor
      · rintro ⟨w, _, hw⟩
        simp only [Maux, verAux, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
          List.length_replicate] at hw
        split_ifs at hw with hle
        have hwl : w.length ≤ M.wBound x.length := decide_eq_true_eq.mp hle
        rw [(eval_substPool_eq (A := A)).2 M.verifier (pairWord x w) (fun q hq =>
          poolLookupList_map_eq A _ (hpool x w hwl q hq))] at hw
        exact ⟨w, hwl, hw⟩
      · rintro ⟨w, hwl, hw⟩
        refine ⟨w, Nat.le_trans hwl hwb, ?_⟩
        simp only [Maux, verAux, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
          List.length_replicate]
        have hwl' : w.length ≤ M.wCoeff * (x.length + 1) ^ M.wDeg := hwl
        rw [decide_eq_true hwl', (eval_substPool_eq (A := A)).2 M.verifier (pairWord x w) (fun q hq =>
          poolLookupList_map_eq A _ (hpool x w hwl q hq))]
        exact hw
    exact (inPRel_iff_inPDetPool A L).mp ⟨p, hpDec⟩
  · exact inPDetPool_subset_inNPDetPool

/-- If `P = NP`, then `NP_{||}^A = P_{||}^A` for EVERY oracle `A`. -/
theorem inNPNonAdapt_iff_inPNonAdapt_of_pEqNP (h : PEqNP) (A : Oracle) (L : Lang) :
    InNPNonAdapt A L ↔ InPNonAdapt A L := by
  constructor
  · rintro ⟨qGen, post, hq, hp, hdec⟩
    obtain ⟨pPost, hofPost, hdecPost⟩ := (h (post.accepts emptyOracle)).mp ⟨post, hp, fun _ => rfl⟩
    exact ⟨qGen, pPost, hq, hofPost, fun x => by rw [hdecPost, hdec x]⟩
  · exact inPNonAdapt_subset_inNPNonAdapt

/-- If `P = NP`, then monotone non-adaptive `NP_{||,+}^A = P_{||,+}^A` for EVERY oracle `A`. -/
theorem inNPNonAdaptPos_iff_inPNonAdaptPos_of_pEqNP (h : PEqNP) (A : Oracle) (L : Lang) :
    InNPNonAdaptPos A L ↔ InPNonAdaptPos A L := by
  constructor
  · rintro ⟨qGen, post, hq, hp, hmono, hdec⟩
    obtain ⟨pPost, hofPost, hdecPost⟩ := (h (post.accepts emptyOracle)).mp ⟨post, hp, fun _ => rfl⟩
    exact ⟨qGen, pPost, hq, hofPost,
      fun A₁ A₂ hsub x hx => by rw [hdecPost] at hx ⊢; exact hmono A₁ A₂ hsub x hx,
      fun x => by rw [hdecPost, hdec x]⟩
  · exact inPNonAdaptPos_subset_inNPNonAdaptPos

/-- **Flagship Theorem 1 (Book–Long–Selman 1985 — Qualitative `P = NP` Equivalence):**
`P = NP` holds in the unrelativized world IF AND ONLY IF every qualitative relativization
collapses across all oracles in its class:
1. Deterministic-pool qualitative relativization `∀ A, NP^A_{det-pool} = P^A_{det-pool}`,
2. Non-adaptive parallel truth-table relativization `∀ A, NP_{||}^A = P_{||}^A`,
3. Monotone non-adaptive positive relativization `∀ A, NP_{||,+}^A = P_{||,+}^A`,
4. Tally-oracle relativization `∀ T ∈ TALLY, NP^T = P^T`,
5. `P`-oracle relativization `∀ A ∈ P, NP^A = P^A`, AND
6. `NP ∩ co-NP`-oracle relativization `∀ A ∈ NP ∩ co-NP, NP^A = P^A`. -/
theorem bls85_qual_p_eq_np_iff_pos_or_nonadapt_rel :
    PEqNP ↔
      ((∀ A L, InNPDetPool A L ↔ InPDetPool A L) ∧
       (∀ A L, InNPNonAdapt A L ↔ InPNonAdapt A L) ∧
       (∀ A L, InNPNonAdaptPos A L ↔ InPNonAdaptPos A L) ∧
       (∀ T, IsTally T → ∀ L, InNPRel T L ↔ InPRel T L) ∧
       (∀ A, InP A → ∀ L, InNPRel A L ↔ InPRel A L) ∧
       (∀ A, InNP A → InCoNP A → ∀ L, InNPRel A L ↔ InPRel A L)) := by
  constructor
  · intro h
    refine ⟨inNPDetPool_iff_inPDetPool_of_pEqNP h,
      inNPNonAdapt_iff_inPNonAdapt_of_pEqNP h,
      inNPNonAdaptPos_iff_inPNonAdaptPos_of_pEqNP h,
      fun T hT L => by
        rw [inNPRel_iff_inNPNonAdapt_of_isTally hT, inPRel_iff_inPNonAdapt_of_isTally hT]
        exact inNPNonAdapt_iff_inPNonAdapt_of_pEqNP h T L,
      fun A hA L => by
        rw [inNPRel_iff_inNP_of_inP_oracle hA, inPRel_iff_inP_of_inP_oracle hA]
        exact h L,
      fun A hNP hCoNP L => by
        have hA : InP A := (h A).mp hNP
        rw [inNPRel_iff_inNP_of_inP_oracle hA, inPRel_iff_inP_of_inP_oracle hA]
        exact h L⟩
  · rintro ⟨hDet, _, _, _, _, _⟩ L
    rw [inNP_iff_inNPDetPool_emptyOracle, inP_iff_inPDetPool_emptyOracle]
    exact hDet emptyOracle L

/-- Individual `Iff`: `P = NP ↔ ∀ A, NP^A_{det-pool} = P^A_{det-pool}`. -/
theorem bls85_p_eq_np_iff_detPool :
    PEqNP ↔ ∀ A L, InNPDetPool A L ↔ InPDetPool A L :=
  ⟨inNPDetPool_iff_inPDetPool_of_pEqNP, fun h L => by
    rw [inNP_iff_inNPDetPool_emptyOracle, inP_iff_inPDetPool_emptyOracle]
    exact h emptyOracle L⟩

/-- Individual `Iff`: `P = NP ↔ ∀ A, NP_{||}^A = P_{||}^A`. -/
theorem bls85_p_eq_np_iff_nonAdapt :
    PEqNP ↔ ∀ A L, InNPNonAdapt A L ↔ InPNonAdapt A L :=
  ⟨inNPNonAdapt_iff_inPNonAdapt_of_pEqNP, fun h L => by
    rw [inNP_iff_inNPNonAdapt_emptyOracle, inP_iff_inPNonAdapt_emptyOracle]
    exact h emptyOracle L⟩

/-- Individual `Iff`: `P = NP ↔ ∀ A, NP_{||,+}^A = P_{||,+}^A`. -/
theorem bls85_p_eq_np_iff_nonAdaptPos :
    PEqNP ↔ ∀ A L, InNPNonAdaptPos A L ↔ InPNonAdaptPos A L :=
  ⟨inNPNonAdaptPos_iff_inPNonAdaptPos_of_pEqNP, fun h L => by
    rw [inNP_iff_inNPNonAdaptPos_emptyOracle, inP_iff_inPNonAdaptPos_emptyOracle]
    exact h emptyOracle L⟩

/-- Individual `Iff`: `P = NP ↔ ∀ T ∈ TALLY, NP^T = P^T`. -/
theorem bls85_p_eq_np_iff_tallyOracles :
    PEqNP ↔ ∀ T, IsTally T → ∀ L, InNPRel T L ↔ InPRel T L :=
  ⟨fun h T hT L => (bls85_qual_p_eq_np_iff_pos_or_nonadapt_rel.mp h).2.2.2.1 T hT L,
   fun h L => by
     rw [inNP_iff_inNPRel_emptyOracle, inP_iff_inPRel_emptyOracle]
     exact h emptyOracle emptyOracle_isTally L⟩

/-- If `NP = co-NP`, then `NP^A_{det-pool} = co-NP^A_{det-pool}` for EVERY oracle `A`. -/
theorem inNPDetPool_iff_inCoNPDetPool_of_npEqCoNP (h : NPEqCoNP) (A : Oracle) (L : Lang) :
    InNPDetPool A L ↔ InCoNPDetPool A L := by
  have fwd : ∀ L' : Lang, InNPDetPool A L' → InCoNPDetPool A L' := by
    intro L' ⟨M, poolGen, hdec, hpool⟩
    let verAux : OracleBoolProg :=
      .bIte (.leLen (.snd .id) (.polyPad M.wCoeff M.wDeg (.snd (.fst .id))))
        (.bComp (substPoolB M.verifier)
          (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))))
        (.bConst false)
    let Maux : NDetOracleMachine := ⟨M.wCoeff, M.wDeg, verAux⟩
    have hAuxNP : InNP (Maux.accepts emptyOracle) :=
      ⟨Maux, by simp [Maux, verAux, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.2],
        fun _ => rfl⟩
    obtain ⟨Mc, hofC, hdecC⟩ := (h _).mp hAuxNP
    let envProg : OracleWordProg := .pair (.pair poolGen (.mapOracleList poolGen)) .id
    let envOut : PolyEnv := (progBoundsW envProg).outEnv
    let wEnv : PolyEnv := (⟨Mc.wCoeff, Mc.wDeg⟩ : PolyEnv).comp envOut
    let verC : OracleBoolProg :=
      .bIte (.leLen (.snd .id) (.polyPad Mc.wCoeff Mc.wDeg (.comp envProg (.fst .id))))
        (.bComp Mc.verifier (.pair (.comp envProg (.fst .id)) (.snd .id)))
        (.bConst false)
    let Mres : NDetOracleMachine := ⟨wEnv.coeff, wEnv.deg, verC⟩
    obtain ⟨gEnv, hgEnv⟩ := exists_queryCollector.1 envProg
    refine ⟨Mres, gEnv, fun x => ?_, fun x w _ q hq => ?_⟩
    · have hEnvLen : (evalW A envProg x).length ≤ envOut.eval x.length :=
        (oracleProg_poly_bounds_sound.1 envProg A x).1
      have hwb : Mc.wBound (evalW A envProg x).length ≤ Mres.wBound x.length := by
        change (⟨Mc.wCoeff, Mc.wDeg⟩ : PolyEnv).eval (evalW A envProg x).length ≤ wEnv.eval x.length
        exact PolyEnv.eval_comp_mono_le hEnvLen
      have hAuxEq : Maux.accepts emptyOracle (evalW A envProg x) = L' x := by
        apply Bool.eq_iff_iff.mpr
        rw [NDetOracleMachine.accepts_eq_true_iff, ← hdec x, NDetOracleMachine.accepts_eq_true_iff]
        let poolEnc := evalW A poolGen x
        let ansBits := (wordListDecode poolEnc).map A
        have hlen : x.length ≤ (pairWord (pairWord poolEnc ansBits) x).length := by
          simp [pairWord_length]; omega
        have hwbM : M.wBound x.length ≤ Maux.wBound (pairWord (pairWord poolEnc ansBits) x).length :=
          Nat.mul_le_mul_left M.wCoeff (Nat.pow_le_pow_left (by omega) M.wDeg)
        constructor
        · rintro ⟨w, _, hw⟩
          simp only [Maux, verAux, envProg, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
            List.length_replicate] at hw
          split_ifs at hw with hle
          have hwl : w.length ≤ M.wBound x.length := decide_eq_true_eq.mp hle
          rw [(eval_substPool_eq (A := A)).2 M.verifier (pairWord x w) (fun q hq =>
            poolLookupList_map_eq A _ (hpool x w hwl q hq))] at hw
          exact ⟨w, hwl, hw⟩
        · rintro ⟨w, hwl, hw⟩
          refine ⟨w, Nat.le_trans hwl hwbM, ?_⟩
          simp only [Maux, verAux, envProg, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
            List.length_replicate]
          have hwl' : w.length ≤ M.wCoeff * (x.length + 1) ^ M.wDeg := hwl
          rw [decide_eq_true hwl', (eval_substPool_eq (A := A)).2 M.verifier (pairWord x w) (fun q hq =>
            poolLookupList_map_eq A _ (hpool x w hwl q hq))]
          exact hw
      apply Bool.eq_iff_iff.mpr
      have hComp : Mc.accepts emptyOracle (evalW A envProg x) = langCompl L' x := by
        rw [hdecC, langCompl, langCompl, hAuxEq]
      rw [NDetOracleMachine.accepts_eq_true_iff, ← hComp, NDetOracleMachine.accepts_eq_true_iff]
      constructor
      · rintro ⟨w, _, hw⟩
        simp only [Mres, verC, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
          List.length_replicate, evalB_of_oracleFree hofC A emptyOracle] at hw
        split_ifs at hw with hle
        exact ⟨w, decide_eq_true_eq.mp hle, hw⟩
      · rintro ⟨w, hwl, hw⟩
        refine ⟨w, Nat.le_trans hwl hwb, ?_⟩
        simp only [Mres, verC, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
          List.length_replicate, evalB_of_oracleFree hofC A emptyOracle]
        have hwl' : w.length ≤ Mc.wCoeff * ((evalW A envProg x).length + 1) ^ Mc.wDeg := hwl
        rw [decide_eq_true hwl']
        exact hw
    · obtain ⟨qs, hge, hmem⟩ := hgEnv A x
      rw [hge, wordListDecode_encode]
      simp only [Mres, verC, queriesB, queriesW, evalW, fstWord_pairWord, sndWord_pairWord,
        queriesB_of_oracleFree hofC A, List.nil_append, List.append_nil, List.mem_append] at hq
      rcases hq with h1 | h2
      · exact hmem q h1
      · split_ifs at h2
        · exact hmem q h2
        · simp at h2
  exact ⟨fwd L, fun hCo => by simpa [InCoNPDetPool] using fwd (langCompl L) hCo⟩

/-- Qualitative relativization equivalence for `NP = co-NP`. -/
theorem bls85_qual_np_eq_conp_iff :
    NPEqCoNP ↔
      ((∀ A L, InNPDetPool A L ↔ InCoNPDetPool A L) ∧
       (∀ A L, InNPNonAdapt A L ↔ InCoNPNonAdapt A L) ∧
       (∀ T, IsTally T → ∀ L, InNPRel T L ↔ InCoNPRel T L) ∧
       (∀ A, InP A → ∀ L, InNPRel A L ↔ InCoNPRel A L) ∧
       (∀ A, InNP A → InCoNP A → ∀ L, InNPRel A L ↔ InCoNPRel A L)) := by
  constructor
  · intro h
    have hNA : ∀ A L, InNPNonAdapt A L ↔ InCoNPNonAdapt A L := fun A L => by
      have fwd : ∀ L', InNPNonAdapt A L' → InCoNPNonAdapt A L' := by
        intro L' ⟨qGen, post, hq, hp, hdec⟩
        obtain ⟨postC, hofC, hdecC⟩ := (h (post.accepts emptyOracle)).mp ⟨post, hp, fun _ => rfl⟩
        exact ⟨qGen, postC, hq, hofC, fun x => by rw [hdecC, langCompl, langCompl, hdec x]⟩
      exact ⟨fwd L, fun hC => by simpa [InCoNPNonAdapt] using fwd (langCompl L) hC⟩
    refine ⟨inNPDetPool_iff_inCoNPDetPool_of_npEqCoNP h, hNA,
      fun T hT L => by
        rw [inNPRel_iff_inNPNonAdapt_of_isTally hT, InCoNPRel,
          inNPRel_iff_inNPNonAdapt_of_isTally hT]
        exact hNA T L,
      fun A hA L => by
        rw [inNPRel_iff_inNP_of_inP_oracle hA, InCoNPRel, inNPRel_iff_inNP_of_inP_oracle hA]
        exact h L,
      fun A hNP hCoNP L => by
        rw [inNPRel_iff_inNP_of_inNP_cap_inCoNP hNP hCoNP, InCoNPRel,
          inNPRel_iff_inNP_of_inNP_cap_inCoNP hNP hCoNP]
        exact h L⟩
  · rintro ⟨hDet, _, _, _, _⟩ L
    rw [inNP_iff_inNPDetPool_emptyOracle, inCoNP_iff_inCoNPDetPool_emptyOracle]
    exact hDet emptyOracle L

/-- If `P = PSPACE`, then `PSPACE^A_{det-pool} = P^A_{det-pool}` for EVERY oracle `A`. -/
theorem inPSPACEDetPool_iff_inPDetPool_of_pEqPSPACE (h : PEqPSPACE) (A : Oracle) (L : Lang) :
    InPSPACEDetPool A L ↔ InPDetPool A L := by
  constructor
  · rintro ⟨M, poolGen, hdec, hpool⟩
    let leafAux : OracleBoolProg :=
      .bComp (substPoolB M.leaf)
        (.pair (.fst (.fst .id))
          (.pair (.snd (.fst .id))
            (.takeLen (.snd .id) (.polyPad M.dCoeff M.dDeg (.snd (.fst .id))))))
    let Maux : AltPolyMachine := ⟨M.startExist, M.dCoeff, M.dDeg, leafAux⟩
    have hAuxPS : InPSPACE (Maux.accepts emptyOracle) :=
      ⟨Maux, by simp [Maux, leafAux, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.2],
        fun _ => rfl⟩
    obtain ⟨pAux, hofAux, hdecAux⟩ := (h _).mp hAuxPS
    let p : OracleBoolProg := .bComp pAux (.pair (.pair poolGen (.mapOracleList poolGen)) .id)
    have hpDec : ∀ x, evalB A p x = L x := fun x => by
      simp only [p, evalB, evalW, evalB_of_oracleFree hofAux A emptyOracle, hdecAux]
      let poolEnc := evalW A poolGen x
      let ansBits := (wordListDecode poolEnc).map A
      let z := pairWord (pairWord poolEnc ansBits) x
      have hlen : x.length ≤ z.length := by simp [z, pairWord_length]; omega
      have hdle : M.dBound x.length ≤ Maux.dBound z.length :=
        Nat.mul_le_mul_left M.dCoeff (Nat.pow_le_pow_left (by omega) M.dDeg)
      rw [← hdec x, AltPolyMachine.accepts, AltPolyMachine.accepts]
      exact altEval_extend_depth M.startExist (M.dBound x.length) (Maux.dBound z.length) [] hdle
        (fun y hy => by
          simp only [Maux, leafAux, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
            List.length_replicate, List.length_nil, Nat.zero_add, AltPolyMachine.dBound]
          have htakeLen : (y.take (M.dBound x.length)).length = M.dBound x.length := by
            simp [List.length_take]; omega
          exact (eval_substPool_eq (A := A)).2 M.leaf (pairWord x (y.take (M.dBound x.length)))
            (fun q hq => poolLookupList_map_eq A _ (hpool x _ htakeLen q hq)))
    exact (inPRel_iff_inPDetPool A L).mp ⟨p, hpDec⟩
  · exact inPDetPool_subset_inPSPACEDetPool

/-- Qualitative relativization equivalence for `P = PSPACE`. -/
theorem bls85_qual_p_eq_pspace_iff :
    PEqPSPACE ↔
      ((∀ A L, InPSPACEDetPool A L ↔ InPDetPool A L) ∧
       (∀ A L, InPSPACENonAdapt A L ↔ InPNonAdapt A L) ∧
       (∀ T, IsTally T → ∀ L, InPSPACERel T L ↔ InPRel T L) ∧
       (∀ A, InP A → ∀ L, InPSPACERel A L ↔ InPRel A L)) := by
  constructor
  · intro h
    have hNA : ∀ A L, InPSPACENonAdapt A L ↔ InPNonAdapt A L := fun A L =>
      ⟨fun ⟨qGen, post, hq, hp, hdec⟩ =>
         let ⟨pPost, hofP, hdecP⟩ := (h (post.accepts emptyOracle)).mp ⟨post, hp, fun _ => rfl⟩
         ⟨qGen, pPost, hq, hofP, fun x => by rw [hdecP, hdec x]⟩,
       inPNonAdapt_subset_inPSPACENonAdapt⟩
    refine ⟨inPSPACEDetPool_iff_inPDetPool_of_pEqPSPACE h, hNA,
      fun T hT L => by
        rw [inPSPACERel_iff_inPSPACENonAdapt_of_isTally hT, inPRel_iff_inPNonAdapt_of_isTally hT]
        exact hNA T L,
      fun A hA L => by
        rw [inPSPACERel_iff_inPSPACE_of_inP_oracle hA, inPRel_iff_inP_of_inP_oracle hA]
        exact h L⟩
  · rintro ⟨hDet, _, _, _⟩ L
    rw [inPSPACE_iff_inPSPACEDetPool_emptyOracle, inP_iff_inPDetPool_emptyOracle]
    exact hDet emptyOracle L

/-- Qualitative relativization equivalence for `NP = PSPACE`. -/
theorem bls85_qual_np_eq_pspace_iff :
    NPEqPSPACE ↔
      ((∀ A L, InPSPACEDetPool A L ↔ InNPDetPool A L) ∧
       (∀ A L, InPSPACENonAdapt A L ↔ InNPNonAdapt A L) ∧
       (∀ T, IsTally T → ∀ L, InPSPACERel T L ↔ InNPRel T L) ∧
       (∀ A, InP A → ∀ L, InPSPACERel A L ↔ InNPRel A L)) := by
  constructor
  · intro h
    have hNA : ∀ A L, InPSPACENonAdapt A L ↔ InNPNonAdapt A L := fun A L =>
      ⟨fun ⟨qGen, post, hq, hp, hdec⟩ =>
         let ⟨postN, hofN, hdecN⟩ := (h (post.accepts emptyOracle)).mp ⟨post, hp, fun _ => rfl⟩
         ⟨qGen, postN, hq, hofN, fun x => by rw [hdecN, hdec x]⟩,
       inNPNonAdapt_subset_inPSPACENonAdapt⟩
    have hDet : ∀ A L, InPSPACEDetPool A L ↔ InNPDetPool A L := fun A L => by
      constructor
      · rintro ⟨M, poolGen, hdec, hpool⟩
        let leafAux : OracleBoolProg :=
          .bComp (substPoolB M.leaf)
            (.pair (.fst (.fst .id))
              (.pair (.snd (.fst .id))
                (.takeLen (.snd .id) (.polyPad M.dCoeff M.dDeg (.snd (.fst .id))))))
        let Maux : AltPolyMachine := ⟨M.startExist, M.dCoeff, M.dDeg, leafAux⟩
        have hAuxPS : InPSPACE (Maux.accepts emptyOracle) :=
          ⟨Maux, by simp [Maux, leafAux, IsOracleFreeB, IsOracleFreeW, isOracleFree_substPool.2],
            fun _ => rfl⟩
        obtain ⟨Mn, hofN, hdecN⟩ := (h _).mp hAuxPS
        let envProg : OracleWordProg := .pair (.pair poolGen (.mapOracleList poolGen)) .id
        let envOut : PolyEnv := (progBoundsW envProg).outEnv
        let wEnv : PolyEnv := (⟨Mn.wCoeff, Mn.wDeg⟩ : PolyEnv).comp envOut
        let verN : OracleBoolProg :=
          .bIte (.leLen (.snd .id) (.polyPad Mn.wCoeff Mn.wDeg (.comp envProg (.fst .id))))
            (.bComp Mn.verifier (.pair (.comp envProg (.fst .id)) (.snd .id)))
            (.bConst false)
        let Mres : NDetOracleMachine := ⟨wEnv.coeff, wEnv.deg, verN⟩
        obtain ⟨gEnv, hgEnv⟩ := exists_queryCollector.1 envProg
        refine ⟨Mres, gEnv, fun x => ?_, fun x w _ q hq => ?_⟩
        · have hEnvLen : (evalW A envProg x).length ≤ envOut.eval x.length :=
            (oracleProg_poly_bounds_sound.1 envProg A x).1
          have hwb : Mn.wBound (evalW A envProg x).length ≤ Mres.wBound x.length := by
            change (⟨Mn.wCoeff, Mn.wDeg⟩ : PolyEnv).eval (evalW A envProg x).length ≤ wEnv.eval x.length
            exact PolyEnv.eval_comp_mono_le hEnvLen
          have hAuxEq : Maux.accepts emptyOracle (evalW A envProg x) = L x := by
            let poolEnc := evalW A poolGen x
            let ansBits := (wordListDecode poolEnc).map A
            let z := pairWord (pairWord poolEnc ansBits) x
            have hlen : x.length ≤ z.length := by simp [z, pairWord_length]; omega
            have hdle : M.dBound x.length ≤ Maux.dBound z.length :=
              Nat.mul_le_mul_left M.dCoeff (Nat.pow_le_pow_left (by omega) M.dDeg)
            rw [← hdec x, AltPolyMachine.accepts, AltPolyMachine.accepts]
            exact altEval_extend_depth M.startExist (M.dBound x.length) (Maux.dBound z.length)
              [] hdle (fun y hy => by
                simp only [Maux, leafAux, envProg, evalB, evalW, fstWord_pairWord,
                  sndWord_pairWord, List.length_replicate, List.length_nil, Nat.zero_add,
                  AltPolyMachine.dBound]
                have htakeLen : (y.take (M.dBound x.length)).length = M.dBound x.length := by
                  simp [List.length_take]; omega
                exact (eval_substPool_eq (A := A)).2 M.leaf (pairWord x (y.take (M.dBound x.length)))
                  (fun q hq => poolLookupList_map_eq A _ (hpool x _ htakeLen q hq)))
          apply Bool.eq_iff_iff.mpr
          have hComp : Mn.accepts emptyOracle (evalW A envProg x) = L x := by
            rw [hdecN, hAuxEq]
          rw [NDetOracleMachine.accepts_eq_true_iff, ← hComp, NDetOracleMachine.accepts_eq_true_iff]
          constructor
          · rintro ⟨w, _, hw⟩
            simp only [Mres, verN, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
              List.length_replicate, evalB_of_oracleFree hofN A emptyOracle] at hw
            split_ifs at hw with hle
            exact ⟨w, decide_eq_true_eq.mp hle, hw⟩
          · rintro ⟨w, hwl, hw⟩
            refine ⟨w, Nat.le_trans hwl hwb, ?_⟩
            simp only [Mres, verN, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
              List.length_replicate, evalB_of_oracleFree hofN A emptyOracle]
            have hwl' : w.length ≤ Mn.wCoeff * ((evalW A envProg x).length + 1) ^ Mn.wDeg := hwl
            rw [decide_eq_true hwl']
            exact hw
        · obtain ⟨qs, hge, hmem⟩ := hgEnv A x
          rw [hge, wordListDecode_encode]
          simp only [Mres, verN, queriesB, queriesW, evalW, fstWord_pairWord, sndWord_pairWord,
            queriesB_of_oracleFree hofN A, List.nil_append, List.append_nil, List.mem_append] at hq
          rcases hq with h1 | h2
          · exact hmem q h1
          · split_ifs at h2
            · exact hmem q h2
            · simp at h2
      · exact inNPDetPool_subset_inPSPACEDetPool
    refine ⟨hDet, hNA,
      fun T hT L => by
        rw [inPSPACERel_iff_inPSPACENonAdapt_of_isTally hT, inNPRel_iff_inNPNonAdapt_of_isTally hT]
        exact hNA T L,
      fun A hA L => by
        rw [inPSPACERel_iff_inPSPACE_of_inP_oracle hA, inNPRel_iff_inNP_of_inP_oracle hA]
        exact h L⟩
  · rintro ⟨hDet, _, _, _⟩ L
    rw [inPSPACE_iff_inPSPACEDetPool_emptyOracle, inNP_iff_inNPDetPool_emptyOracle]
    exact hDet emptyOracle L

/-! ## Section 4: Computable Gödel Coding & Unrestricted Oracles `sepOracle` and `colOracle` -/

/-- Computable injective Gödel encoding of binary words into `Nat`. -/
def encodeWord : Word → Nat
  | [] => 0
  | b :: rest => Nat.pair (if b then 1 else 0) (encodeWord rest) + 1

/-- Computable inverse decoder for `encodeWord`. -/
def decodeWord : Nat → Word
  | 0 => []
  | n + 1 =>
    let p := Nat.unpair n
    have : p.2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
    (p.1 != 0) :: decodeWord p.2
termination_by n => n

/-- Exact round-trip law: `decodeWord (encodeWord w) = w`. -/
@[simp] theorem decodeWord_encodeWord (w : Word) : decodeWord (encodeWord w) = w := by
  induction w with
  | nil => simp [encodeWord, decodeWord]
  | cons b rest ih =>
    rw [encodeWord, decodeWord]
    cases b <;> simp [ih]

private theorem unpair_snd_lt_succ (n : Nat) : (Nat.unpair n).2 < n + 1 :=
  Nat.lt_succ_of_le (Nat.unpair_right_le n)

mutual
  /-- Computable injective Gödel encoding of `OracleWordProg` into `Nat`. -/
  def encodeW : OracleWordProg → Nat
    | .id => Nat.pair 0 0 + 1
    | .const w => Nat.pair 1 (encodeWord w) + 1
    | .fst e => Nat.pair 2 (encodeW e) + 1
    | .snd e => Nat.pair 3 (encodeW e) + 1
    | .pair e₁ e₂ => Nat.pair 4 (Nat.pair (encodeW e₁) (encodeW e₂)) + 1
    | .cons b e => Nat.pair 5 (Nat.pair (if b then 1 else 0) (encodeW e)) + 1
    | .tail e => Nat.pair 6 (encodeW e) + 1
    | .evenBits e => Nat.pair 7 (encodeW e) + 1
    | .append e₁ e₂ => Nat.pair 8 (Nat.pair (encodeW e₁) (encodeW e₂)) + 1
    | .takeLen e₁ e₂ => Nat.pair 9 (Nat.pair (encodeW e₁) (encodeW e₂)) + 1
    | .normList e => Nat.pair 10 (encodeW e) + 1
    | .polyPad c k e => Nat.pair 11 (Nat.pair c (Nat.pair k (encodeW e))) + 1
    | .tallyPoolEnc c k e => Nat.pair 12 (Nat.pair c (Nat.pair k (encodeW e))) + 1
    | .zipCerts e₁ e₂ e₃ => Nat.pair 13 (Nat.pair (encodeW e₁) (Nat.pair (encodeW e₂) (encodeW e₃))) + 1
    | .ite c t f => Nat.pair 14 (Nat.pair (encodeB c) (Nat.pair (encodeW t) (encodeW f))) + 1
    | .comp f g => Nat.pair 15 (Nat.pair (encodeW f) (encodeW g)) + 1
    | .iter c b k s =>
      Nat.pair 16 (Nat.pair (encodeW c) (Nat.pair (encodeW b) (Nat.pair (encodeW k) (encodeW s)))) + 1
    | .mapOracleList g => Nat.pair 17 (encodeW g) + 1
    | .mapListEnv p e g => Nat.pair 18 (Nat.pair (encodeB p) (Nat.pair (encodeW e) (encodeW g))) + 1

  /-- Computable injective Gödel encoding of `OracleBoolProg` into `Nat`. -/
  def encodeB : OracleBoolProg → Nat
    | .bConst b => Nat.pair 0 (if b then 1 else 0) + 1
    | .bNot p => Nat.pair 1 (encodeB p) + 1
    | .bAnd p q => Nat.pair 2 (Nat.pair (encodeB p) (encodeB q)) + 1
    | .bOr p q => Nat.pair 3 (Nat.pair (encodeB p) (encodeB q)) + 1
    | .bIte c t f => Nat.pair 4 (Nat.pair (encodeB c) (Nat.pair (encodeB t) (encodeB f))) + 1
    | .headIsTrue e => Nat.pair 5 (encodeW e) + 1
    | .isEmpty e => Nat.pair 6 (encodeW e) + 1
    | .isTally e => Nat.pair 7 (encodeW e) + 1
    | .eqWord e₁ e₂ => Nat.pair 8 (Nat.pair (encodeW e₁) (encodeW e₂)) + 1
    | .leLen e₁ e₂ => Nat.pair 9 (Nat.pair (encodeW e₁) (encodeW e₂)) + 1
    | .poolLookup e₁ e₂ e₃ =>
      Nat.pair 10 (Nat.pair (encodeW e₁) (Nat.pair (encodeW e₂) (encodeW e₃))) + 1
    | .allListEnv p e g =>
      Nat.pair 11 (Nat.pair (encodeB p) (Nat.pair (encodeW e) (encodeW g))) + 1
    | .query e => Nat.pair 12 (encodeW e) + 1
    | .bComp p g => Nat.pair 13 (Nat.pair (encodeB p) (encodeW g)) + 1
end

/-- Unified computable left-inverse decoder for `encodeW` (`isBool = false`) and `encodeB`
(`isBool = true`), terminating strictly on the code `n`. -/
def decodeProg (isBool : Bool) : Nat → Option (Sum OracleWordProg OracleBoolProg)
  | 0 => none
  | n + 1 =>
    let tag := (Nat.unpair n).1
    let pay := (Nat.unpair n).2
    have hpay : pay < n + 1 := unpair_snd_lt_succ n
    have h1 : (Nat.unpair pay).1 < n + 1 := Nat.lt_of_le_of_lt (Nat.unpair_left_le pay) hpay
    have h2 : (Nat.unpair pay).2 < n + 1 := Nat.lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
    have h21 : (Nat.unpair (Nat.unpair pay).2).1 < n + 1 :=
      Nat.lt_of_le_of_lt (Nat.unpair_left_le _) h2
    have h22 : (Nat.unpair (Nat.unpair pay).2).2 < n + 1 :=
      Nat.lt_of_le_of_lt (Nat.unpair_right_le _) h2
    have h221 : (Nat.unpair (Nat.unpair (Nat.unpair pay).2).2).1 < n + 1 :=
      Nat.lt_of_le_of_lt (Nat.unpair_left_le _) h22
    have h222 : (Nat.unpair (Nat.unpair (Nat.unpair pay).2).2).2 < n + 1 :=
      Nat.lt_of_le_of_lt (Nat.unpair_right_le _) h22
    let getW (m : Nat) (_hm : m < n + 1) : Option OracleWordProg :=
      (decodeProg false m).bind fun s => match s with | .inl w => some w | .inr _ => none
    let getB (m : Nat) (_hm : m < n + 1) : Option OracleBoolProg :=
      (decodeProg true m).bind fun s => match s with | .inr p => some p | .inl _ => none
    if isBool then
      match tag with
      | 0 => some (.inr (.bConst (pay != 0)))
      | 1 => (getB pay hpay).map (.inr ∘ .bNot)
      | 2 => (getB (Nat.unpair pay).1 h1).bind fun a =>
          (getB (Nat.unpair pay).2 h2).map fun b => .inr (.bAnd a b)
      | 3 => (getB (Nat.unpair pay).1 h1).bind fun a =>
          (getB (Nat.unpair pay).2 h2).map fun b => .inr (.bOr a b)
      | 4 => (getB (Nat.unpair pay).1 h1).bind fun c =>
          (getB (Nat.unpair (Nat.unpair pay).2).1 h21).bind fun t =>
          (getB (Nat.unpair (Nat.unpair pay).2).2 h22).map fun f => .inr (.bIte c t f)
      | 5 => (getW pay hpay).map (.inr ∘ .headIsTrue)
      | 6 => (getW pay hpay).map (.inr ∘ .isEmpty)
      | 7 => (getW pay hpay).map (.inr ∘ .isTally)
      | 8 => (getW (Nat.unpair pay).1 h1).bind fun a =>
          (getW (Nat.unpair pay).2 h2).map fun b => .inr (.eqWord a b)
      | 9 => (getW (Nat.unpair pay).1 h1).bind fun a =>
          (getW (Nat.unpair pay).2 h2).map fun b => .inr (.leLen a b)
      | 10 => (getW (Nat.unpair pay).1 h1).bind fun a =>
          (getW (Nat.unpair (Nat.unpair pay).2).1 h21).bind fun b =>
          (getW (Nat.unpair (Nat.unpair pay).2).2 h22).map fun c => .inr (.poolLookup a b c)
      | 11 => (getB (Nat.unpair pay).1 h1).bind fun p =>
          (getW (Nat.unpair (Nat.unpair pay).2).1 h21).bind fun e =>
          (getW (Nat.unpair (Nat.unpair pay).2).2 h22).map fun g => .inr (.allListEnv p e g)
      | 12 => (getW pay hpay).map (.inr ∘ .query)
      | 13 => (getB (Nat.unpair pay).1 h1).bind fun p =>
          (getW (Nat.unpair pay).2 h2).map fun g => .inr (.bComp p g)
      | _ => none
    else
      match tag with
      | 0 => some (.inl .id)
      | 1 => some (.inl (.const (decodeWord pay)))
      | 2 => (getW pay hpay).map (.inl ∘ .fst)
      | 3 => (getW pay hpay).map (.inl ∘ .snd)
      | 4 => (getW (Nat.unpair pay).1 h1).bind fun a =>
          (getW (Nat.unpair pay).2 h2).map fun b => .inl (.pair a b)
      | 5 => (getW (Nat.unpair pay).2 h2).map fun e =>
          .inl (.cons ((Nat.unpair pay).1 != 0) e)
      | 6 => (getW pay hpay).map (.inl ∘ .tail)
      | 7 => (getW pay hpay).map (.inl ∘ .evenBits)
      | 8 => (getW (Nat.unpair pay).1 h1).bind fun a =>
          (getW (Nat.unpair pay).2 h2).map fun b => .inl (.append a b)
      | 9 => (getW (Nat.unpair pay).1 h1).bind fun a =>
          (getW (Nat.unpair pay).2 h2).map fun b => .inl (.takeLen a b)
      | 10 => (getW pay hpay).map (.inl ∘ .normList)
      | 11 => (getW (Nat.unpair (Nat.unpair pay).2).2 h22).map fun e =>
          .inl (.polyPad (Nat.unpair pay).1 (Nat.unpair (Nat.unpair pay).2).1 e)
      | 12 => (getW (Nat.unpair (Nat.unpair pay).2).2 h22).map fun e =>
          .inl (.tallyPoolEnc (Nat.unpair pay).1 (Nat.unpair (Nat.unpair pay).2).1 e)
      | 13 => (getW (Nat.unpair pay).1 h1).bind fun a =>
          (getW (Nat.unpair (Nat.unpair pay).2).1 h21).bind fun b =>
          (getW (Nat.unpair (Nat.unpair pay).2).2 h22).map fun c => .inl (.zipCerts a b c)
      | 14 => (getB (Nat.unpair pay).1 h1).bind fun c =>
          (getW (Nat.unpair (Nat.unpair pay).2).1 h21).bind fun t =>
          (getW (Nat.unpair (Nat.unpair pay).2).2 h22).map fun f => .inl (.ite c t f)
      | 15 => (getW (Nat.unpair pay).1 h1).bind fun a =>
          (getW (Nat.unpair pay).2 h2).map fun b => .inl (.comp a b)
      | 16 => (getW (Nat.unpair pay).1 h1).bind fun a =>
          (getW (Nat.unpair (Nat.unpair pay).2).1 h21).bind fun b =>
          (getW (Nat.unpair (Nat.unpair (Nat.unpair pay).2).2).1 h221).bind fun c =>
          (getW (Nat.unpair (Nat.unpair (Nat.unpair pay).2).2).2 h222).map fun s =>
            .inl (.iter a b c s)
      | 17 => (getW pay hpay).map (.inl ∘ .mapOracleList)
      | 18 => (getB (Nat.unpair pay).1 h1).bind fun p =>
          (getW (Nat.unpair (Nat.unpair pay).2).1 h21).bind fun e =>
          (getW (Nat.unpair (Nat.unpair pay).2).2 h22).map fun g => .inl (.mapListEnv p e g)
      | _ => none
termination_by n => n

/-- Computable left-inverse decoder for `OracleWordProg`. -/
def decodeW (n : Nat) : Option OracleWordProg :=
  (decodeProg false n).bind fun s => match s with | .inl w => some w | .inr _ => none

/-- Computable left-inverse decoder for `OracleBoolProg`. -/
def decodeB (n : Nat) : Option OracleBoolProg :=
  (decodeProg true n).bind fun s => match s with | .inr p => some p | .inl _ => none

/-- Exact Gödel round-trip theorem for `OracleWordProg` and `OracleBoolProg`. -/
theorem decode_encode_prog :
    (∀ w : OracleWordProg, decodeW (encodeW w) = some w) ∧
    (∀ p : OracleBoolProg, decodeB (encodeB p) = some p) :=
  ⟨fun w => by simp [decodeW, goW w], fun p => by simp [decodeB, goB p]⟩
where
  goW (w : OracleWordProg) : decodeProg false (encodeW w) = some (.inl w) := by
    cases w with
    | id => rw [encodeW, decodeProg]; simp
    | const c => rw [encodeW, decodeProg]; simp
    | fst e => rw [encodeW, decodeProg]; simp [goW e]
    | snd e => rw [encodeW, decodeProg]; simp [goW e]
    | pair e₁ e₂ => rw [encodeW, decodeProg]; simp [goW e₁, goW e₂]
    | cons b e => rw [encodeW, decodeProg]; cases b <;> simp [goW e]
    | tail e => rw [encodeW, decodeProg]; simp [goW e]
    | evenBits e => rw [encodeW, decodeProg]; simp [goW e]
    | append e₁ e₂ => rw [encodeW, decodeProg]; simp [goW e₁, goW e₂]
    | takeLen e₁ e₂ => rw [encodeW, decodeProg]; simp [goW e₁, goW e₂]
    | normList e => rw [encodeW, decodeProg]; simp [goW e]
    | polyPad c k e => rw [encodeW, decodeProg]; simp [goW e]
    | tallyPoolEnc c k e => rw [encodeW, decodeProg]; simp [goW e]
    | zipCerts e₁ e₂ e₃ => rw [encodeW, decodeProg]; simp [goW e₁, goW e₂, goW e₃]
    | ite c t f => rw [encodeW, decodeProg]; simp [goB c, goW t, goW f]
    | comp f g => rw [encodeW, decodeProg]; simp [goW f, goW g]
    | iter c b k s => rw [encodeW, decodeProg]; simp [goW c, goW b, goW k, goW s]
    | mapOracleList g => rw [encodeW, decodeProg]; simp [goW g]
    | mapListEnv p e g => rw [encodeW, decodeProg]; simp [goB p, goW e, goW g]
  goB (p : OracleBoolProg) : decodeProg true (encodeB p) = some (.inr p) := by
    cases p with
    | bConst b => rw [encodeB, decodeProg]; cases b <;> simp
    | bNot q => rw [encodeB, decodeProg]; simp [goB q]
    | bAnd q r => rw [encodeB, decodeProg]; simp [goB q, goB r]
    | bOr q r => rw [encodeB, decodeProg]; simp [goB q, goB r]
    | bIte c t f => rw [encodeB, decodeProg]; simp [goB c, goB t, goB f]
    | headIsTrue e => rw [encodeB, decodeProg]; simp [goW e]
    | isEmpty e => rw [encodeB, decodeProg]; simp [goW e]
    | isTally e => rw [encodeB, decodeProg]; simp [goW e]
    | eqWord e₁ e₂ => rw [encodeB, decodeProg]; simp [goW e₁, goW e₂]
    | leLen e₁ e₂ => rw [encodeB, decodeProg]; simp [goW e₁, goW e₂]
    | poolLookup e₁ e₂ e₃ => rw [encodeB, decodeProg]; simp [goW e₁, goW e₂, goW e₃]
    | allListEnv q e g => rw [encodeB, decodeProg]; simp [goB q, goW e, goW g]
    | query e => rw [encodeB, decodeProg]; simp [goW e]
    | bComp q g => rw [encodeB, decodeProg]; simp [goB q, goW g]

/-- Computable Gödel encoding of `NDetOracleMachine`. -/
def encodeNDet (M : NDetOracleMachine) : Nat :=
  Nat.pair M.wCoeff (Nat.pair M.wDeg (encodeB M.verifier))

/-- Computable decoder for `NDetOracleMachine`. -/
def decodeNDet (n : Nat) : Option NDetOracleMachine :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  (decodeB q.2).map fun v => ⟨p.1, q.1, v⟩

/-- Round-trip law for `decodeNDet (encodeNDet M) = some M`. -/
@[simp] theorem decodeNDet_encodeNDet (M : NDetOracleMachine) :
    decodeNDet (encodeNDet M) = some M := by
  simp [encodeNDet, decodeNDet, decode_encode_prog.2]

/-- Computable Gödel encoding of `AltPolyMachine`. -/
def encodeAlt (M : AltPolyMachine) : Nat :=
  Nat.pair (if M.startExist then 1 else 0)
    (Nat.pair M.dCoeff (Nat.pair M.dDeg (encodeB M.leaf)))

/-- Computable decoder for `AltPolyMachine`. -/
def decodeAlt (n : Nat) : Option AltPolyMachine :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  let r := Nat.unpair q.2
  (decodeB r.2).map fun l => ⟨p.1 != 0, q.1, r.1, l⟩

/-- Round-trip law for `decodeAlt (encodeAlt M) = some M`. -/
@[simp] theorem decodeAlt_encodeAlt (M : AltPolyMachine) :
    decodeAlt (encodeAlt M) = some M := by
  cases M with
  | mk se c d l =>
    cases se <;> simp [encodeAlt, decodeAlt, decode_encode_prog.2]

/-- Elementary quadratic-below-exponential bound `t * t ≤ 2 ^ t` for all `t ≥ 4`. -/
theorem sq_le_two_pow {t : Nat} (ht : 4 ≤ t) : t * t ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h4 : t < 4
    · have : t = 3 := by omega
      subst this
      decide
    · have hih := ih (by omega)
      have h2t : 2 * t + 1 ≤ t * t := by nlinarith
      rw [Nat.pow_succ]
      nlinarith

/-- Computable diagonalization length `expDomLen c k m ≥ m` guaranteeing
`c * (n + 1) ^ k < 2 ^ n`. -/
def expDomLen (c k m : Nat) : Nat := (k + 1) * max m (c + k + 4)

/-- `expDomLen c k m` is at least `m`. -/
theorem expDomLen_ge (c k m : Nat) : m ≤ expDomLen c k m := by
  unfold expDomLen
  have h1 : m ≤ max m (c + k + 4) := Nat.le_max_left _ _
  have h2 : 1 * max m (c + k + 4) ≤ (k + 1) * max m (c + k + 4) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Strict exponential domination: `c * (expDomLen c k m + 1) ^ k < 2 ^ expDomLen c k m`. -/
theorem poly_lt_two_pow_expDomLen (c k m : Nat) :
    c * (expDomLen c k m + 1) ^ k < 2 ^ expDomLen c k m := by
  set t := max m (c + k + 4)
  have ht4 : 4 ≤ t := by omega
  have hct : c < t := by omega
  have hkt : k + 2 ≤ t := by omega
  have hsq : t * t ≤ 2 ^ t := sq_le_two_pow ht4
  have hlt : t < 2 ^ t := Nat.lt_two_pow_self
  have hc2 : c < 2 ^ t := Nat.lt_trans hct hlt
  have hn1 : expDomLen c k m + 1 ≤ 2 ^ t := by
    have h1 : (k + 1) * t + 1 ≤ (k + 2) * t := by nlinarith
    have h2 : (k + 2) * t ≤ t * t := Nat.mul_le_mul_right t hkt
    exact Nat.le_trans h1 (Nat.le_trans h2 hsq)
  have hpow : (expDomLen c k m + 1) ^ k ≤ (2 ^ t) ^ k := Nat.pow_le_pow_left hn1 k
  have hpos : 0 < (2 ^ t) ^ k := Nat.pos_of_ne_zero (by positivity)
  have hmul1 : c * (expDomLen c k m + 1) ^ k ≤ c * (2 ^ t) ^ k := Nat.mul_le_mul_left c hpow
  have hmul2 : c * (2 ^ t) ^ k < 2 ^ t * (2 ^ t) ^ k := Nat.mul_lt_mul_of_pos_right hc2 hpos
  have hpowEq : 2 ^ t * (2 ^ t) ^ k = 2 ^ expDomLen c k m := by
    calc
      2 ^ t * (2 ^ t) ^ k = (2 ^ t) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ = 2 ^ (t * (k + 1)) := by rw [← Nat.pow_mul]
      _ = 2 ^ expDomLen c k m := by rw [Nat.mul_comm]; rfl
  omega

/-- Computably finds the first word of length `n` not occurring in `forbid`. -/
def findFreshWord (n : Nat) (forbid : List Word) : Option Word :=
  (wordsOfLen n).find? (fun w => !forbid.contains w)

/-- Whenever `forbid.length < 2 ^ n`, `findFreshWord n forbid` succeeds and returns a length-`n`
word outside `forbid`. -/
theorem findFreshWord_spec {n : Nat} {forbid : List Word} (h : forbid.length < 2 ^ n) :
    ∃ z : Word, findFreshWord n forbid = some z ∧ z.length = n ∧ z ∉ forbid := by
  have hex : ∃ w ∈ wordsOfLen n, (!forbid.contains w) = true := by
    by_contra hnone
    push Not at hnone
    have hsub : (wordsOfLen n).toFinset ⊆ forbid.toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw ⊢
      have hfalse := hnone w hw
      simpa using hfalse
    have hcard1 : (wordsOfLen n).toFinset.card = 2 ^ n := by
      rw [List.toFinset_card_of_nodup (wordsOfLen_nodup n), wordsOfLen_length]
    have hcard2 : forbid.toFinset.card ≤ forbid.length := List.toFinset_card_le forbid
    have hle := Finset.card_le_card hsub
    omega
  cases hf : findFreshWord n forbid with
  | none =>
    exfalso
    rcases hex with ⟨w, hw, hok⟩
    have hnone := (List.find?_eq_none.mp hf) w hw
    exact hnone hok
  | some z =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    refine ⟨z, rfl, mem_wordsOfLen_iff.mp hmem, ?_⟩
    simpa using hpred

/-- Stage state for the computable Baker–Gill–Solovay diagonal oracle `sepOracle`. -/
structure SepState where
  nextBound : Nat
  posSet : List Word

/-- Computable stage-by-stage construction of `sepOracle`.
Even stages `2 * k` diagonalize `InNPDetPool` against `(M, poolGen)` decoded from `Nat.unpair k`;
odd stages `2 * k + 1` diagonalize `InCoNPRel` against `M` decoded from `k`. -/
def sepStage : Nat → SepState
  | 0 => ⟨0, []⟩
  | s + 1 =>
    let st := sepStage s
    let O : Oracle := fun q => st.posSet.contains q
    if s % 2 == 0 then
      let k := s / 2
      let kp := Nat.unpair k
      match decodeNDet kp.1, decodeW kp.2 with
      | some M, some poolGen =>
        let qEnv := (progBoundsW poolGen).outEnv.add (progBoundsW poolGen).qCountEnv
        let n := expDomLen qEnv.coeff qEnv.deg st.nextBound
        let x := List.replicate n false
        let argE := (PolyEnv.linear 2).add ⟨M.wCoeff, M.wDeg⟩
        let mQ := max ((progBoundsW poolGen).qLenEnv.eval n)
          (((progBoundsB M.verifier).qLenEnv.comp argE).eval n)
        let nextB := max (st.nextBound + 1) (max (n + 1) (mQ + 1))
        if M.accepts O x then
          ⟨nextB, st.posSet⟩
        else
          let forbid := wordListDecode (evalW O poolGen x) ++ queriesW O poolGen x
          match findFreshWord n forbid with
          | some z => ⟨nextB, z :: st.posSet⟩
          | none => ⟨nextB, st.posSet⟩
      | _, _ => ⟨st.nextBound + 1, st.posSet⟩
    else
      let k := s / 2
      match decodeNDet k with
      | some M =>
        let argE := (PolyEnv.linear 2).add ⟨M.wCoeff, M.wDeg⟩
        let qCE := (progBoundsB M.verifier).qCountEnv.comp argE
        let qLE := (progBoundsB M.verifier).qLenEnv.comp argE
        let n := expDomLen qCE.coeff qCE.deg st.nextBound
        let x := List.replicate n false
        let nextB := max (st.nextBound + 1) (max (n + 1) (qLE.eval n + 1))
        match (wordsUpTo (M.wBound n)).find? (fun w => evalB O M.verifier (pairWord x w)) with
        | none => ⟨nextB, st.posSet⟩
        | some w₀ =>
          let forbid := queriesB O M.verifier (pairWord x w₀)
          match findFreshWord n forbid with
          | some z => ⟨nextB, z :: st.posSet⟩
          | none => ⟨nextB, st.posSet⟩
      | none => ⟨st.nextBound + 1, st.posSet⟩

/-- Computable Baker–Gill–Solovay diagonal separating oracle `sepOracle`. -/
def sepOracle (w : Word) : Bool := (sepStage (w.length + 1)).posSet.contains w

/-- Unary-witness test language `sepLang A x = (∃ w ∈ {0,1}^|x|, A w = true)`. -/
def sepLang (A : Oracle) : Lang := fun x => (wordsOfLen x.length).any A

/-- `sepStage` strictly increases `nextBound` at every step, preserves all prior strings in
`posSet`, and only adds strings of length `≥ (sepStage s).nextBound` and `< (sepStage (s+1)).nextBound`. -/
theorem sepStage_step_invariants (s : Nat) :
    (sepStage s).nextBound + 1 ≤ (sepStage (s + 1)).nextBound ∧
    (∀ q ∈ (sepStage s).posSet, q ∈ (sepStage (s + 1)).posSet) ∧
    (∀ q ∈ (sepStage (s + 1)).posSet,
      q ∈ (sepStage s).posSet ∨
        ((sepStage s).nextBound ≤ q.length ∧ q.length < (sepStage (s + 1)).nextBound)) := by
  simp only [sepStage]
  split_ifs with hev
  · cases hM : decodeNDet (Nat.unpair (s / 2)).1 with
    | none => exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => Or.inl h⟩
    | some M =>
      cases hP : decodeW (Nat.unpair (s / 2)).2 with
      | none => exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => Or.inl h⟩
      | some poolGen =>
        dsimp only []
        split_ifs with hacc
        · exact ⟨Nat.le_max_left _ _, fun _ h => h, fun _ h => Or.inl h⟩
        · cases hf : findFreshWord _ _ with
          | none => exact ⟨Nat.le_max_left _ _, fun _ h => h, fun _ h => Or.inl h⟩
          | some z =>
            have hzLen : z.length = expDomLen _ _ (sepStage s).nextBound :=
              mem_wordsOfLen_iff.mp (List.mem_of_find?_eq_some hf)
            have hzGe : (sepStage s).nextBound ≤ z.length := hzLen ▸ expDomLen_ge _ _ _
            refine ⟨Nat.le_max_left _ _, fun q hq => List.Mem.tail z hq, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · refine Or.inr ⟨hzGe, ?_⟩
              dsimp only []
              rw [hzLen]
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · exact Or.inl hq
  · cases hM : decodeNDet (s / 2) with
    | none => exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => Or.inl h⟩
    | some M =>
      dsimp only []
      cases hw : (wordsUpTo (M.wBound _)).find? _ with
      | none => exact ⟨Nat.le_max_left _ _, fun _ h => h, fun _ h => Or.inl h⟩
      | some w₀ =>
        dsimp only []
        cases hf : findFreshWord _ _ with
        | none => exact ⟨Nat.le_max_left _ _, fun _ h => h, fun _ h => Or.inl h⟩
        | some z =>
          have hzLen : z.length = expDomLen _ _ (sepStage s).nextBound :=
            mem_wordsOfLen_iff.mp (List.mem_of_find?_eq_some hf)
          have hzGe : (sepStage s).nextBound ≤ z.length := hzLen ▸ expDomLen_ge _ _ _
          refine ⟨Nat.le_max_left _ _, fun q hq => List.Mem.tail z hq, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · refine Or.inr ⟨hzGe, ?_⟩
            dsimp only []
            rw [hzLen]
            exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          · exact Or.inl hq

/-- Lower bound: `s ≤ (sepStage s).nextBound` for every stage `s`. -/
theorem sepStage_nextBound_ge (s : Nat) : s ≤ (sepStage s).nextBound := by
  induction s with
  | zero => simp [sepStage]
  | succ s ih =>
    have h := (sepStage_step_invariants s).1
    omega

/-- Monotonicity of `nextBound` across stages `s₁ ≤ s₂`. -/
theorem sepStage_nextBound_mono {s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    (sepStage s₁).nextBound ≤ (sepStage s₂).nextBound := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have hm := (sepStage_step_invariants m).1
    exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hm))

/-- Stage stability: once `q.length < (sepStage s).nextBound`, membership of `q` in `posSet` never
changes at any later stage `t ≥ s`. -/
theorem sepStage_stable {s t : Nat} (hst : s ≤ t) {q : Word} (hq : q.length < (sepStage s).nextBound) :
    (sepStage t).posSet.contains q = (sepStage s).posSet.contains q := by
  induction hst with
  | refl => rfl
  | @step m hsm ih =>
    have hmono := sepStage_nextBound_mono hsm
    have hinv := sepStage_step_invariants m
    rw [← ih]
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    constructor
    · intro hmem
      rcases hinv.2.2 q hmem with h | ⟨hge, _⟩
      · exact h
      · omega
    · exact hinv.2.1 q

/-- Exact agreement between `sepOracle` and stage `s` on every word shorter than
`(sepStage s).nextBound`. -/
theorem sepOracle_eq_stage {s : Nat} {q : Word} (hq : q.length < (sepStage s).nextBound) :
    sepOracle q = (sepStage s).posSet.contains q := by
  unfold sepOracle
  by_cases hle : s ≤ q.length + 1
  · exact sepStage_stable hle hq
  · have hlt : q.length + 1 ≤ s := by omega
    have hq' : q.length < (sepStage (q.length + 1)).nextBound :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (sepStage_nextBound_ge (q.length + 1))
    exact (sepStage_stable hlt hq').symm

/-- Every string in `(sepStage s).posSet` has length strictly less than `(sepStage s).nextBound`. -/
theorem sepStage_posSet_lt (s : Nat) :
    ∀ q ∈ (sepStage s).posSet, q.length < (sepStage s).nextBound := by
  induction s with
  | zero => intro q hq; simp [sepStage] at hq
  | succ s ih =>
    intro q hq
    have hinv := sepStage_step_invariants s
    rcases hinv.2.2 q hq with h | ⟨_, hlt⟩
    · exact Nat.lt_of_lt_of_le (ih q h) (by omega)
    · exact hlt

/-- For EVERY oracle `A`, `sepLang A` belongs to monotone `InNPPos A` (and hence `InNPRel A`). -/
theorem sepLang_in_inNPPos (A : Oracle) : InNPPos A (sepLang A) := by
  let ver : OracleBoolProg :=
    .bAnd (.bAnd (.leLen (.snd .id) (.fst .id)) (.leLen (.fst .id) (.snd .id))) (.query (.snd .id))
  have hpos : IsPositiveB ver = true := rfl
  refine ⟨⟨1, 1, ver⟩, fun A₁ A₂ hsub x hx => evalB_mono_of_isPositiveB hpos hsub x hx, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [NDetOracleMachine.accepts_eq_true_iff]
  simp only [sepLang, List.any_eq_true, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨w, _, hw⟩
    simp only [ver, evalB, evalW, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      decide_eq_true_eq] at hw
    exact ⟨w, by omega, hw.2⟩
  · rintro ⟨w, hwl, hAw⟩
    refine ⟨w, by simp [NDetOracleMachine.wBound]; omega, ?_⟩
    simp only [ver, evalB, evalW, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, hAw⟩

/-- **Strict Separation of Adaptive `NP` from Deterministic-Pool `NP_{det-pool}`:**
`sepLang sepOracle ∉ InNPDetPool sepOracle` (and hence `∉ InPRel sepOracle` and `∉ InPPos sepOracle`). -/
theorem sepLang_not_inNPDetPool : ¬InNPDetPool sepOracle (sepLang sepOracle) := by
  rintro ⟨M, poolGen, hdec, hpool⟩
  let k := Nat.pair (encodeNDet M) (encodeW poolGen)
  let s := 2 * k
  let st := sepStage s
  let O : Oracle := fun q => st.posSet.contains q
  let qEnv := (progBoundsW poolGen).outEnv.add (progBoundsW poolGen).qCountEnv
  let n := expDomLen qEnv.coeff qEnv.deg st.nextBound
  let x := List.replicate n false
  let argE := (PolyEnv.linear 2).add ⟨M.wCoeff, M.wDeg⟩
  let mQ := max ((progBoundsW poolGen).qLenEnv.eval n)
    (((progBoundsB M.verifier).qLenEnv.comp argE).eval n)
  let nextB := max (st.nextBound + 1) (max (n + 1) (mQ + 1))
  have hxLen : x.length = n := List.length_replicate
  have hMod : s % 2 = 0 := by omega
  have hDiv : s / 2 = k := by omega
  have hDecM : decodeNDet (Nat.unpair (s / 2)).1 = some M := by
    rw [hDiv]; simp [k]
  have hDecP : decodeW (Nat.unpair (s / 2)).2 = some poolGen := by
    rw [hDiv]; simp [k, decode_encode_prog.1]
  have hNextB : (sepStage (s + 1)).nextBound = nextB := by
    simp only [sepStage, hMod, beq_self_eq_true, ↓reduceIte, hDecM, hDecP]
    split_ifs <;> try rfl
    cases findFreshWord _ _ <;> rfl
  have hPoolQLen : ∀ q ∈ queriesW O poolGen x, q.length < nextB := fun q hq => by
    have h1 := (oracleProg_poly_bounds_sound.1 poolGen O x).2.2.2 q hq
    rw [hxLen] at h1
    omega
  have hVerQLen : ∀ (O' : Oracle) (w : Word), w.length ≤ M.wBound n →
      ∀ q ∈ queriesB O' M.verifier (pairWord x w), q.length < nextB := fun O' w hwl q hq => by
    have harg : (pairWord x w).length ≤ argE.eval n := by
      have h1 : 2 * (n + 1) + w.length ≤ argE.eval n :=
        PolyEnv.eval_add_le (by simp [PolyEnv.eval_linear]) hwl
      simp only [pairWord_length, hxLen]
      omega
    have h1 := Nat.le_trans ((oracleProg_poly_bounds_sound.2 M.verifier O' (pairWord x w)).2.2 q hq)
      (PolyEnv.eval_comp_mono_le harg)
    omega
  cases hAcc : M.accepts O x with
  | true =>
    have hPosEq : (sepStage (s + 1)).posSet = st.posSet := by
      simp only [sepStage, hMod, beq_self_eq_true, ↓reduceIte, hDecM, hDecP]
      change (if M.accepts O x = true then ({ nextBound := nextB, posSet := st.posSet } : SepState)
        else _).posSet = st.posSet
      rw [hAcc]
      rfl
    have hAgree : ∀ q : Word, q.length < nextB → sepOracle q = O q := fun q hq => by
      rw [sepOracle_eq_stage (s := s + 1) (hNextB.symm ▸ hq), hPosEq]
    have hNone : sepLang sepOracle x = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      simp only [sepLang, hxLen, List.any_eq_true, mem_wordsOfLen_iff] at htrue
      rcases htrue with ⟨w, hwl, hOw⟩
      have hlt : w.length < nextB := by omega
      rw [hAgree w hlt] at hOw
      have hmem : w ∈ st.posSet := List.contains_iff_mem.mp hOw
      have hltS : w.length < st.nextBound := sepStage_posSet_lt s w hmem
      have hgeS : st.nextBound ≤ n := expDomLen_ge _ _ _
      omega
    have hMAgree : M.accepts sepOracle x = M.accepts O x := by
      apply Bool.eq_iff_iff.mpr
      rw [NDetOracleMachine.accepts_eq_true_iff, NDetOracleMachine.accepts_eq_true_iff]
      constructor <;> rintro ⟨w, hwl, hw⟩ <;> refine ⟨w, hwl, ?_⟩
      · have hev := (evalB_congr_queries (A := O) (B := sepOracle) (p := M.verifier)
          (x := pairWord x w) (fun q hq => hAgree q (hVerQLen O w (hxLen ▸ hwl) q hq))).1
        rwa [hev] at hw
      · have hev := (evalB_congr_queries (A := O) (B := sepOracle) (p := M.verifier)
          (x := pairWord x w) (fun q hq => hAgree q (hVerQLen O w (hxLen ▸ hwl) q hq))).1
        rwa [hev]
    have := hdec x
    rw [hMAgree, hAcc, hNone] at this
    cases this
  | false =>
    let forbid := wordListDecode (evalW O poolGen x) ++ queriesW O poolGen x
    have hForbLen : forbid.length < 2 ^ n := by
      have h1 := Nat.le_trans (wordListDecode_length_le _)
        (oracleProg_poly_bounds_sound.1 poolGen O x).1
      have h2 := (oracleProg_poly_bounds_sound.1 poolGen O x).2.2.1
      rw [hxLen] at h1 h2
      have h3 : forbid.length ≤ qEnv.eval n := by
        simpa [forbid, List.length_append] using PolyEnv.eval_add_le h1 h2
      exact Nat.lt_of_le_of_lt h3 (poly_lt_two_pow_expDomLen qEnv.coeff qEnv.deg st.nextBound)
    obtain ⟨z, hfz, hzLen, hzNotForb⟩ := findFreshWord_spec hForbLen
    have hPosEq : (sepStage (s + 1)).posSet = z :: st.posSet := by
      simp only [sepStage, hMod, beq_self_eq_true, ↓reduceIte, hDecM, hDecP]
      change (if M.accepts O x = true then ({ nextBound := nextB, posSet := st.posSet } : SepState)
        else match findFreshWord n forbid with
          | some z => ({ nextBound := nextB, posSet := z :: st.posSet } : SepState)
          | none => ({ nextBound := nextB, posSet := st.posSet } : SepState)).posSet = z :: st.posSet
      simp [hAcc, hfz]
    have hSepZ : sepOracle z = true := by
      rw [sepOracle_eq_stage (s := s + 1) (by rw [hNextB, hzLen]; omega), hPosEq]
      simp
    have hLTrue : sepLang sepOracle x = true := by
      simp only [sepLang, hxLen, List.any_eq_true, mem_wordsOfLen_iff]
      exact ⟨z, hzLen, hSepZ⟩
    have hAgreeNe : ∀ q : Word, q.length < nextB → q ≠ z → sepOracle q = O q := fun q hq hne => by
      rw [sepOracle_eq_stage (s := s + 1) (hNextB.symm ▸ hq), hPosEq]
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_cons, O]
      exact ⟨fun h => h.elim (fun heq => absurd heq hne) id, Or.inr⟩
    have hPoolAgree : evalW sepOracle poolGen x = evalW O poolGen x :=
      (evalW_congr_queries (fun q hq => hAgreeNe q (hPoolQLen q hq) (fun hqz =>
        hzNotForb (List.mem_append_right _ (hqz ▸ hq))))).1
    have hMAcc : M.accepts sepOracle x = true := by rw [hdec x, hLTrue]
    obtain ⟨w, hwl, hw⟩ := (NDetOracleMachine.accepts_eq_true_iff M sepOracle x).mp hMAcc
    have hBranchAgree : ∀ q ∈ queriesB sepOracle M.verifier (pairWord x w), O q = sepOracle q := by
      intro q hq
      have hmemPool : q ∈ wordListDecode (evalW O poolGen x) := by
        rw [← hPoolAgree]
        exact hpool x w hwl q hq
      have hne : q ≠ z := fun hqz => hzNotForb (List.mem_append_left _ (hqz ▸ hmemPool))
      exact (hAgreeNe q (hVerQLen sepOracle w (hxLen ▸ hwl) q hq) hne).symm
    have hwO : evalB O M.verifier (pairWord x w) = true := by
      rw [(evalB_congr_queries hBranchAgree).1]
      exact hw
    have hMAccO : M.accepts O x = true :=
      (NDetOracleMachine.accepts_eq_true_iff M O x).mpr ⟨w, hwl, hwO⟩
    rw [hAcc] at hMAccO
    cases hMAccO

/-- Baker–Gill–Solovay separation `sepLang sepOracle ∉ P^{sepOracle}`. -/
theorem sepLang_not_inPRel : ¬InPRel sepOracle (sepLang sepOracle) := fun h =>
  sepLang_not_inNPDetPool (inPDetPool_subset_inNPDetPool ((inPRel_iff_inPDetPool _ _).mp h))

/-- Baker–Gill–Solovay separation `sepLang sepOracle ∉ co-NP^{sepOracle}`. -/
theorem sepLang_not_inCoNPRel : ¬InCoNPRel sepOracle (sepLang sepOracle) := by
  rintro ⟨M, hdec⟩
  let k := encodeNDet M
  let s := 2 * k + 1
  let st := sepStage s
  let O : Oracle := fun q => st.posSet.contains q
  let argE := (PolyEnv.linear 2).add ⟨M.wCoeff, M.wDeg⟩
  let qCE := (progBoundsB M.verifier).qCountEnv.comp argE
  let qLE := (progBoundsB M.verifier).qLenEnv.comp argE
  let n := expDomLen qCE.coeff qCE.deg st.nextBound
  let x := List.replicate n false
  let nextB := max (st.nextBound + 1) (max (n + 1) (qLE.eval n + 1))
  have hxLen : x.length = n := List.length_replicate
  have hMod : (s % 2 == 0) = false := by
    have : s % 2 = 1 := by omega
    simp [this]
  have hDiv : s / 2 = k := by omega
  have hDecM : decodeNDet (s / 2) = some M := by
    rw [hDiv]; simp [k]
  have hNextB : (sepStage (s + 1)).nextBound = nextB := by
    simp only [sepStage, hMod, Bool.false_eq_true, ↓reduceIte, hDecM]
    cases (wordsUpTo (M.wBound n)).find? _ with
    | none => rfl
    | some w₀ =>
      dsimp only []
      cases findFreshWord _ _ <;> rfl
  have hVerQLen : ∀ (O' : Oracle) (w : Word), w.length ≤ M.wBound n →
      ∀ q ∈ queriesB O' M.verifier (pairWord x w), q.length < nextB := fun O' w hwl q hq => by
    have harg : (pairWord x w).length ≤ argE.eval n := by
      have h1 : 2 * (n + 1) + w.length ≤ argE.eval n :=
        PolyEnv.eval_add_le (by simp [PolyEnv.eval_linear]) hwl
      simp only [pairWord_length, hxLen]
      omega
    have h1 : q.length ≤ qLE.eval n :=
      Nat.le_trans ((oracleProg_poly_bounds_sound.2 M.verifier O' (pairWord x w)).2.2 q hq)
        (PolyEnv.eval_comp_mono_le harg)
    omega
  cases hFind : (wordsUpTo (M.wBound n)).find? (fun w => evalB O M.verifier (pairWord x w)) with
  | none =>
    have hPosEq : (sepStage (s + 1)).posSet = st.posSet := by
      simp only [sepStage, hMod, Bool.false_eq_true, ↓reduceIte, hDecM]
      change (match (wordsUpTo (M.wBound n)).find? (fun w => evalB O M.verifier (pairWord x w)) with
        | none => ({ nextBound := nextB, posSet := st.posSet } : SepState) | some _ => _).posSet = _
      rw [hFind]
    have hAgree : ∀ q : Word, q.length < nextB → sepOracle q = O q := fun q hq => by
      rw [sepOracle_eq_stage (s := s + 1) (hNextB.symm ▸ hq), hPosEq]
    have hLFalse : sepLang sepOracle x = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      simp only [sepLang, hxLen, List.any_eq_true, mem_wordsOfLen_iff] at htrue
      rcases htrue with ⟨w, hwl, hOw⟩
      rw [hAgree w (by omega)] at hOw
      have hltS : w.length < st.nextBound := sepStage_posSet_lt s w (List.contains_iff_mem.mp hOw)
      have hgeS : st.nextBound ≤ n := expDomLen_ge _ _ _
      omega
    have hMAcc : M.accepts sepOracle x = true := by
      rw [hdec x, langCompl, hLFalse]; rfl
    obtain ⟨w, hwl, hw⟩ := (NDetOracleMachine.accepts_eq_true_iff M sepOracle x).mp hMAcc
    have hwO : evalB O M.verifier (pairWord x w) = true := by
      have hev := (evalB_congr_queries (A := O) (B := sepOracle) (p := M.verifier)
        (x := pairWord x w) (fun q hq => hAgree q (hVerQLen O w (hxLen ▸ hwl) q hq))).1
      rwa [hev] at hw
    have hmem : w ∈ wordsUpTo (M.wBound n) := mem_wordsUpTo_iff.mpr (hxLen ▸ hwl)
    have := (List.find?_eq_none.mp hFind) w hmem
    simp [hwO] at this
  | some w₀ =>
    have hw₀Len : w₀.length ≤ M.wBound n := mem_wordsUpTo_iff.mp (List.mem_of_find?_eq_some hFind)
    have hw₀Acc := List.find?_some hFind
    let forbid := queriesB O M.verifier (pairWord x w₀)
    have hForbLen : forbid.length < 2 ^ n := by
      have harg : (pairWord x w₀).length ≤ argE.eval n := by
        have h1 : 2 * (n + 1) + w₀.length ≤ argE.eval n :=
          PolyEnv.eval_add_le (by simp [PolyEnv.eval_linear]) hw₀Len
        simp only [pairWord_length, hxLen]
        omega
      have h1 := Nat.le_trans (oracleProg_poly_bounds_sound.2 M.verifier O (pairWord x w₀)).2.1
        (PolyEnv.eval_comp_mono_le harg)
      exact Nat.lt_of_le_of_lt h1 (poly_lt_two_pow_expDomLen qCE.coeff qCE.deg st.nextBound)
    obtain ⟨z, hfz, hzLen, hzNotForb⟩ := findFreshWord_spec hForbLen
    have hPosEq : (sepStage (s + 1)).posSet = z :: st.posSet := by
      simp only [sepStage, hMod, Bool.false_eq_true, ↓reduceIte, hDecM]
      change (match (wordsUpTo (M.wBound n)).find? (fun w => evalB O M.verifier (pairWord x w)) with
        | none => ({ nextBound := nextB, posSet := st.posSet } : SepState)
        | some w' => match findFreshWord n (queriesB O M.verifier (pairWord x w')) with
            | some z => ({ nextBound := nextB, posSet := z :: st.posSet } : SepState)
            | none => ({ nextBound := nextB, posSet := st.posSet } : SepState)).posSet = _
      rw [hFind]
      dsimp only []
      rw [hfz]
    have hSepZ : sepOracle z = true := by
      rw [sepOracle_eq_stage (s := s + 1) (by rw [hNextB, hzLen]; omega), hPosEq]
      simp
    have hLTrue : sepLang sepOracle x = true := by
      simp only [sepLang, hxLen, List.any_eq_true, mem_wordsOfLen_iff]
      exact ⟨z, hzLen, hSepZ⟩
    have hAgreeNe : ∀ q : Word, q.length < nextB → q ≠ z → sepOracle q = O q := fun q hq hne => by
      rw [sepOracle_eq_stage (s := s + 1) (hNextB.symm ▸ hq), hPosEq]
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_cons, O]
      exact ⟨fun h => h.elim (fun heq => absurd heq hne) id, Or.inr⟩
    have hw₀Sep : evalB sepOracle M.verifier (pairWord x w₀) = true := by
      rw [(evalB_congr_queries (fun q hq => hAgreeNe q (hVerQLen O w₀ hw₀Len q hq)
        (fun hqz => hzNotForb (hqz ▸ hq)))).1]
      exact hw₀Acc
    have hMAcc : M.accepts sepOracle x = true :=
      (NDetOracleMachine.accepts_eq_true_iff M sepOracle x).mpr ⟨w₀, hxLen.symm ▸ hw₀Len, hw₀Sep⟩
    have := hdec x
    rw [hMAcc, langCompl, hLTrue] at this
    cases this

/-- Computable length-guarded universal `AltPolyMachine` collapsing oracle `colOracle`.
Evaluates encoded alternating machines on strictly shorter oracle queries so `P^{colOracle} =
PSPACE^{colOracle}`. -/
def colOracle (w : Word) : Bool :=
  match unpairWord w with
  | none => false
  | some (codeW, rest) =>
    match parseUnary codeW with
    | some (code, []) =>
      match decodeAlt code with
      | none => false
      | some M =>
        match unpairWord rest with
        | none => false
        | some (x, pad) =>
          let argE := (PolyEnv.linear 2).add ⟨M.dCoeff, M.dDeg⟩
          let padE := (progBoundsB M.leaf).qLenEnv.comp argE
          if padE.eval x.length ≤ pad.length then
            M.accepts (fun q => if _ : q.length < w.length then colOracle q else false) x
          else
            false
    | _ => false
termination_by w.length

/-- Query-specification theorem for `colOracle`: on sufficiently padded encoded queries,
`colOracle` computes `M.accepts colOracle x` in a single deterministic oracle query. -/
theorem colOracle_spec (M : AltPolyMachine) (x : Word) :
    let argE := (PolyEnv.linear 2).add ⟨M.dCoeff, M.dDeg⟩
    let padE := (progBoundsB M.leaf).qLenEnv.comp argE
    colOracle (pairWord (unary (encodeAlt M))
      (pairWord x (List.replicate (padE.eval x.length) true))) = M.accepts colOracle x := by
  intro argE padE
  let pad := List.replicate (padE.eval x.length) true
  let w := pairWord (unary (encodeAlt M)) (pairWord x pad)
  change colOracle w = M.accepts colOracle x
  rw [colOracle]
  have hparse : parseUnary (unary (encodeAlt M)) = some (encodeAlt M, []) := by
    simpa using parseUnary_append (encodeAlt M) []
  simp only [w, unpairWord_pairWord, hparse, decodeAlt_encodeAlt, pad, List.length_replicate]
  dsimp only [padE, argE]
  simp only [Nat.le_refl, ↓reduceIte]
  rw [AltPolyMachine.accepts, AltPolyMachine.accepts]
  apply altEval_congr
  intro y hy
  simp only [List.length_nil, Nat.zero_add] at hy
  refine (evalB_congr_queries (A := colOracle)
    (B := fun q => if _ : q.length < w.length then colOracle q else false) ?_).1
  intro q hq
  have harg : (pairWord x y).length ≤ argE.eval x.length := by
    have hy' : y.length ≤ (⟨M.dCoeff, M.dDeg⟩ : PolyEnv).eval x.length := by
      simpa [AltPolyMachine.dBound, PolyEnv.eval] using Nat.le_of_eq hy
    have h1 : 2 * (x.length + 1) + y.length ≤ argE.eval x.length :=
      PolyEnv.eval_add_le (by simp [PolyEnv.eval_linear]) hy'
    simp only [pairWord_length]
    omega
  have hql : q.length ≤ padE.eval x.length :=
    Nat.le_trans ((oracleProg_poly_bounds_sound.2 M.leaf colOracle (pairWord x y)).2.2 q hq)
      (PolyEnv.eval_comp_mono_le harg)
  have hlt : q.length < w.length := by
    simp only [w, pad, pairWord_length, List.length_replicate]
    omega
  simp [hlt]

/-- **Baker–Gill–Solovay Collapsing Oracle (`P^{colOracle} = PSPACE^{colOracle}`):**
Every `PSPACE^{colOracle}` language is decided in deterministic `P^{colOracle}` via a single
padded universal query. -/
theorem inPSPACERel_iff_inPRel_colOracle (L : Lang) :
    InPSPACERel colOracle L ↔ InPRel colOracle L := by
  constructor
  · rintro ⟨M, hdec⟩
    let argE := (PolyEnv.linear 2).add ⟨M.dCoeff, M.dDeg⟩
    let padE := (progBoundsB M.leaf).qLenEnv.comp argE
    let p : OracleBoolProg :=
      .query (.pair (.const (unary (encodeAlt M))) (.pair .id (.polyPad padE.coeff padE.deg .id)))
    refine ⟨p, fun x => ?_⟩
    simp only [p, evalB, evalW]
    have hspec := colOracle_spec M x
    dsimp only [PolyEnv.eval] at hspec
    rw [hspec, hdec x]
  · exact inPRel_subset_inPSPACERel

/-- Corollary: `NP^{colOracle} = P^{colOracle}` and `co-NP^{colOracle} = P^{colOracle}`. -/
theorem inNPRel_iff_inPRel_colOracle (L : Lang) :
    InNPRel colOracle L ↔ InPRel colOracle L :=
  ⟨fun h => (inPSPACERel_iff_inPRel_colOracle L).mp (inNPRel_subset_inPSPACERel h),
   inPRel_subset_inNPRel⟩

/-! ## Section 5: Flagship Theorems 2 & 3 (BLS85 Multi-Class & Unrestricted-Oracle Contrast) -/

/-- **Flagship Theorem 2 (Book–Long–Selman 1985 — Qualitative `NP = co-NP`, `P = PSPACE`,
Tally/Sparse, `P`-Oracle, and `NP ∩ co-NP` Characterizations):**
1. `NP = co-NP ↔ ∀ A, NP^A_{det-pool} = co-NP^A_{det-pool} ∧ NP_{||}^A = co-NP_{||}^A`,
2. `P = PSPACE ↔ ∀ A, PSPACE^A_{det-pool} = P^A_{det-pool} ∧ PSPACE_{||}^A = P_{||}^A`,
3. Every tally oracle `T ∈ TALLY` (a subclass of `SPARSE`) collapses adaptive queries to
   non-adaptive `P_{||}^T`, `NP_{||}^T`, `PSPACE_{||}^T`; every `A ∈ P` collapses `P^A = P`,
   `NP^A = NP`, `PSPACE^A = PSPACE`; and every `A ∈ NP ∩ co-NP` collapses `NP^A = NP`,
4. Unrestricted oracles witness both `P^A ≠ NP^A` (and `NP^A ≠ co-NP^A`) and `P^B = NP^B = PSPACE^B`. -/
theorem bls85_qual_np_cap_conp_and_sparse :
    (NPEqCoNP ↔
      ((∀ A L, InNPDetPool A L ↔ InCoNPDetPool A L) ∧
       (∀ A L, InNPNonAdapt A L ↔ InCoNPNonAdapt A L))) ∧
    (PEqPSPACE ↔
      ((∀ A L, InPSPACEDetPool A L ↔ InPDetPool A L) ∧
       (∀ A L, InPSPACENonAdapt A L ↔ InPNonAdapt A L))) ∧
    (∀ T : Oracle, IsTally T →
      IsSparse T ∧
      (∀ L, InPRel T L ↔ InPNonAdapt T L) ∧
      (∀ L, InNPRel T L ↔ InNPNonAdapt T L) ∧
      (∀ L, InPSPACERel T L ↔ InPSPACENonAdapt T L)) ∧
    (∀ A : Oracle, InP A →
      (∀ L, InPRel A L ↔ InP L) ∧
      (∀ L, InNPRel A L ↔ InNP L) ∧
      (∀ L, InPSPACERel A L ↔ InPSPACE L)) ∧
    (∀ A : Oracle, InNP A → InCoNP A → ∀ L, InNPRel A L ↔ InNP L) ∧
    (∃ A : Oracle, (∃ L, InNPRel A L ∧ ¬InPRel A L) ∧ (∃ L, InNPRel A L ∧ ¬InCoNPRel A L)) ∧
    (∃ B : Oracle, (∀ L, InNPRel B L ↔ InPRel B L) ∧ (∀ L, InPSPACERel B L ↔ InPRel B L)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hfull := bls85_qual_np_eq_conp_iff.mp h
      exact ⟨hfull.1, hfull.2.1⟩
    · rintro ⟨hDet, _⟩ L
      rw [inNP_iff_inNPDetPool_emptyOracle, inCoNP_iff_inCoNPDetPool_emptyOracle]
      exact hDet emptyOracle L
  · constructor
    · intro h
      have hfull := bls85_qual_p_eq_pspace_iff.mp h
      exact ⟨hfull.1, hfull.2.1⟩
    · rintro ⟨hDet, _⟩ L
      rw [inPSPACE_iff_inPSPACEDetPool_emptyOracle, inP_iff_inPDetPool_emptyOracle]
      exact hDet emptyOracle L
  · intro T hT
    exact ⟨tally_isSparse hT,
      inPRel_iff_inPNonAdapt_of_isTally hT,
      inNPRel_iff_inNPNonAdapt_of_isTally hT,
      inPSPACERel_iff_inPSPACENonAdapt_of_isTally hT⟩
  · intro A hA
    exact ⟨inPRel_iff_inP_of_inP_oracle hA,
      inNPRel_iff_inNP_of_inP_oracle hA,
      inPSPACERel_iff_inPSPACE_of_inP_oracle hA⟩
  · intro A hNP hCoNP
    exact inNPRel_iff_inNP_of_inNP_cap_inCoNP hNP hCoNP
  · exact ⟨sepOracle,
      ⟨sepLang sepOracle, (let ⟨M, _, h⟩ := sepLang_in_inNPPos sepOracle; ⟨M, h⟩),
        sepLang_not_inPRel⟩,
      ⟨sepLang sepOracle, (let ⟨M, _, h⟩ := sepLang_in_inNPPos sepOracle; ⟨M, h⟩),
        sepLang_not_inCoNPRel⟩⟩
  · exact ⟨colOracle, inNPRel_iff_inPRel_colOracle, inPSPACERel_iff_inPRel_colOracle⟩

/-- **Flagship Theorem 3 (Book–Long–Selman 1985 — Unrestricted Oracle Diagonalization vs.
Qualitative Collapse):**
When qualitative query-pool restrictions are lifted, explicit computable oracles `sepOracle` and
`colOracle` prove unconditionally:
1. `∃ A L, InNPPos A L ∧ InNPRel A L ∧ ¬InNPDetPool A L ∧ ¬InPRel A L ∧ ¬InCoNPRel A L`,
2. `∃ B, (∀ L, InNPRel B L ↔ InPRel B L) ∧ (∀ L, InPSPACERel B L ↔ InPRel B L)`,
demonstrating why unrestricted relativizations disagree while qualitative relativizations yield
exact `Iff` characterizations of `P =? NP`, `NP =? co-NP`, and `P =? PSPACE`. -/
theorem bls85_unrestricted_oracle_breaks_qual_collapse :
    (∃ A : Oracle, ∃ L : Lang,
      InNPPos A L ∧ InNPRel A L ∧ ¬InNPDetPool A L ∧ ¬InPRel A L ∧ ¬InCoNPRel A L) ∧
    (∃ B : Oracle,
      (∀ L, InNPRel B L ↔ InPRel B L) ∧ (∀ L, InPSPACERel B L ↔ InPRel B L)) :=
  ⟨⟨sepOracle, sepLang sepOracle, sepLang_in_inNPPos sepOracle,
      (let ⟨M, _, h⟩ := sepLang_in_inNPPos sepOracle; ⟨M, h⟩),
      sepLang_not_inNPDetPool, sepLang_not_inPRel, sepLang_not_inCoNPRel⟩,
   ⟨colOracle, inNPRel_iff_inPRel_colOracle, inPSPACERel_iff_inPRel_colOracle⟩⟩

end PNP.BLS85

