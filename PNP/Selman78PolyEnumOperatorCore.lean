/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Selman78WordMachineCore

/-!
# Selman (1978) Polynomial-Time Enumeration Operators, Reducibilities & `NP` Characterization

Built on the 100%-computable clocked oracle word-machine `WordProg` and complexity classes
(`InP`, `InNP`, `InCoNP`, `InE`, `InComputable`) from `PNP.Selman78WordMachineCore`, this module
formalizes the core operator and reducibility theory of Alan L. Selman,
*"Polynomial Time Enumeration Reducibility"*, *SIAM Journal on Computing* **7**(4):440–457
(Nov 1978), `doi:10.1137/0207035`:

1. **Polynomial-Time Enumeration Operators & Reducibility Definitions (`Section 1`):**
   - `PolyEnumOp` emitting polynomial-bounded finite positive query sets `W ⊆ Word`,
   - `PolyManyOneRed` (`≤_m^p`), `PolyConjRed` (`≤_c^p`), `PolyDisjRed` (`≤_d^p`),
     `PolyPosRed` (`≤_{pos}^p`), `PolyEnumRed` (`≤_e^p`), `PolyTuringRed` (`≤_T^p`), and
     `PolyNPTuringRed` (`≤_T^{NP}`),
   - `IsNPComplete` and completeness of `universalNP` (`universalNP_isNPComplete`).
2. **Reflexivity, Transitivity & Structural Inclusion Chain (`Section 2`):**
   - Reflexivity and transitivity for `≤_m^p`, `≤_c^p`, `≤_{pos}^p`, `≤_e^p`, and `≤_T^p`,
   - Structural inclusions `≤_m^p ⊆ ≤_c^p ⊆ ≤_{pos}^p ⊆ ≤_e^p ⊆ ≤_T^{NP}`,
     `≤_m^p ⊆ ≤_d^p ⊆ ≤_{pos}^p`, and `≤_{pos}^p ⊆ ≤_T^p ⊆ ≤_T^{NP}`,
   - Contrapositive complementation for `≤_{pos}^p` (`polyPosRed_compl`) and 1-negation Turing
     complementation (`compLang_polyTuringRed_self`).
3. **Class Closures & Exact `≤_e^p` Characterization of `NP` (`Section 3`):**
   - Downward closure of `InP` under `≤_T^p`, of `InNP` under `≤_e^p` and `≤_{pos}^p`, and of
     `InCoNP` under `≤_{pos}^p`,
   - Characterization `A ∈ InNP ↔ PolyEnumRed A K` for every `NP`-complete `K` (and indeed every
     `B ∈ InNP`), plus upward/downward `InNP` closure under `≤_{pos}^p` and `≤_e^p`.
-/

set_option autoImplicit false

namespace PNP.Selman78

/-- Convenience helper: `(c + 1) * (n + 1) ≤ polyBound c n`. -/
theorem polyBound_ge_linear (c n : Nat) : (c + 1) * (n + 1) ≤ polyBound c n := by
  unfold polyBound
  have hpow : (n + 1) ^ 1 ≤ (n + 1) ^ (c + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.succ_le_succ (Nat.zero_le c))
  rw [Nat.pow_one] at hpow
  exact Nat.mul_le_mul_left (c + 1) hpow

/-- Taking a `polyBound c |u x|` prefix of `v x` preserves `PolyFn`. -/
theorem polyFn_takeBound (c : Nat) {u v : Word → Word} (hu : PolyFn u) (hv : PolyFn v) :
    PolyFn (fun x => (v x).take (polyBound c (u x).length)) :=
  polyFn_of_eq (polyFn_takeLen (polyFn_comp (polyFn_padBudget c) hu) hv) (fun x => by simp)

/-! ## Section 1: Polynomial-Time Enumeration Operators & Reducibilities -/

/-- A polynomial-time enumeration operator (`PolyEnumOp`) consists of a polynomial-time verifier
`verify`, a polynomial-time positive query-set generator `queries`, and a polynomial witness-length
bound `bound`. On input `x` and oracle `B`, it accepts iff some witness `w` with
`|w| ≤ polyBound bound |x|` satisfies `verify(x, w) = true` and
`decodeWordList (queries(x, w)) ⊆ B`. -/
structure PolyEnumOp where
  -- Polynomial-time verifier predicate on `pairWord x w`.
  verify : Word → Word
  -- Polynomial-time generator emitting an encoded finite positive query set `W ⊆ Word`.
  queries : Word → Word
  -- Polynomial bound index on witness length `w.length ≤ polyBound bound x.length`.
  bound : Nat
  -- Proof that `verify` is polynomial-time computable.
  verify_poly : PolyFn verify
  -- Proof that `queries` is polynomial-time computable.
  queries_poly : PolyFn queries

/-- Positive enumeration semantics of `E : PolyEnumOp` on oracle `B` and input `x`. -/
def evalEnumOp (E : PolyEnumOp) (B : Lang) (x : Word) : Prop :=
  ∃ w : Word, w.length ≤ polyBound E.bound x.length ∧
    wordToBool (E.verify (pairWord x w)) = true ∧
    ∀ q ∈ decodeWordList (E.queries (pairWord x w)), B q = true

/-- Every `PolyEnumOp` is monotone in its oracle `B`. -/
theorem evalEnumOp_mono (E : PolyEnumOp) {B₁ B₂ : Lang} (hLe : OracleLe B₁ B₂) {x : Word}
    (h : evalEnumOp E B₁ x) : evalEnumOp E B₂ x := by
  rcases h with ⟨w, hlen, hV, hQ⟩
  exact ⟨w, hlen, hV, fun q hq => hLe q (hQ q hq)⟩

/-- Polynomial-time many-one (Karp) reducibility `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time conjunctive truth-table reducibility `A ≤_c^p B`. -/
def PolyConjRed (A B : Lang) : Prop :=
  ∃ Q : Word → Word, PolyFn Q ∧
    ∀ x : Word, A x = true ↔ ∀ q ∈ decodeWordList (Q x), B q = true

/-- Polynomial-time disjunctive truth-table reducibility `A ≤_d^p B`. -/
def PolyDisjRed (A B : Lang) : Prop :=
  ∃ Q : Word → Word, PolyFn Q ∧
    ∀ x : Word, A x = true ↔ ∃ q ∈ decodeWordList (Q x), B q = true

/-- Polynomial-time Turing (Cook) reducibility `A ≤_T^p B`. -/
def PolyTuringRed (A B : Lang) : Prop :=
  ∃ (p : WordProg) (c : Nat),
    closedAt 1 p = true ∧
    (∀ (O : Lang) (x : Word), ∃ out s qs, evalProg O p [x] (polyBound c x.length) = some (out, s, qs)) ∧
    (∀ (x out : Word) (s : Nat) (qs : List Word),
      evalProg B p [x] (polyBound c x.length) = some (out, s, qs) → wordToBool out = A x)

/-- Positive polynomial-time Turing reducibility `A ≤_{pos}^p B` (clocked oracle machine whose
acceptance is monotone in the oracle). -/
def PolyPosRed (A B : Lang) : Prop :=
  ∃ (p : WordProg) (c : Nat),
    closedAt 1 p = true ∧
    (∀ (O : Lang) (x : Word), ∃ out s qs, evalProg O p [x] (polyBound c x.length) = some (out, s, qs)) ∧
    (∀ (O₁ O₂ : Lang) (x out₁ out₂ : Word) (s₁ s₂ : Nat) (qs₁ qs₂ : List Word),
      OracleLe O₁ O₂ →
      evalProg O₁ p [x] (polyBound c x.length) = some (out₁, s₁, qs₁) →
      evalProg O₂ p [x] (polyBound c x.length) = some (out₂, s₂, qs₂) →
      wordToBool out₁ = true → wordToBool out₂ = true) ∧
    (∀ (x out : Word) (s : Nat) (qs : List Word),
      evalProg B p [x] (polyBound c x.length) = some (out, s, qs) → wordToBool out = A x)

/-- Polynomial-time enumeration reducibility `A ≤_e^p B` (Selman 1978). -/
def PolyEnumRed (A B : Lang) : Prop :=
  ∃ E : PolyEnumOp, ∀ x : Word, A x = true ↔ evalEnumOp E B x

/-- Unrestricted nondeterministic polynomial-time Turing reducibility `A ≤_T^{NP} B` (`A ∈ NP^B`),
emitting both a positive query set `W⁺ ⊆ B` and a negative query set `W⁻ ⊆ Bᶜ`. -/
def PolyNPTuringRed (A B : Lang) : Prop :=
  ∃ (V Qpos Qneg : Word → Word) (c : Nat),
    PolyFn V ∧ PolyFn Qpos ∧ PolyFn Qneg ∧
    ∀ x : Word, A x = true ↔
      ∃ w : Word, w.length ≤ polyBound c x.length ∧
        wordToBool (V (pairWord x w)) = true ∧
        (∀ q ∈ decodeWordList (Qpos (pairWord x w)), B q = true) ∧
        (∀ q ∈ decodeWordList (Qneg (pairWord x w)), B q = false)

/-- `K` is `≤_m^p`-complete for `NP`. -/
def IsNPComplete (K : Lang) : Prop :=
  InNP K ∧ ∀ A : Lang, InNP A → PolyManyOneRed A K

/-- `universalNP` is `≤_m^p`-complete for `NP`. -/
theorem universalNP_isNPComplete : IsNPComplete universalNP := by
  refine ⟨universalNP_inNP, fun A hA => ?_⟩
  rcases hA with ⟨V, cW, hV, hSpec⟩
  let V' : Word → Word := fun p =>
    V (pairWord (fstWord p) ((sndWord p).take (polyBound cW (fstWord p).length)))
  have hV' : PolyFn V' :=
    polyFn_comp hV (polyFn_pair (polyFn_fst polyFn_id)
      (polyFn_takeBound cW (polyFn_fst polyFn_id) (polyFn_snd polyFn_id)))
  rcases hV' with ⟨pV, cV, _, _, hevV⟩
  obtain ⟨cPair1, hcPair1⟩ := polyBound_add_le 0 cW
  obtain ⟨cPair, hcPair⟩ := polyBound_add_le cPair1 2
  obtain ⟨cPair3, hcPair3⟩ := polyBound_add_le cPair cPair
  obtain ⟨cPair4, hcPair4⟩ := polyBound_add_le cPair3 cPair
  obtain ⟨cRun, hcRun⟩ := polyBound_comp_le cV cPair4
  obtain ⟨cBud, hcBud⟩ := polyBound_add_le cW cRun
  let f : Word → Word := fun x =>
    pairWord (encodeProg pV) (pairWord x (List.replicate (polyBound cBud x.length) true))
  have hf : PolyFn f :=
    polyFn_pair (polyFn_const (encodeProg pV)) (polyFn_pair polyFn_id (polyFn_padBudget cBud))
  refine ⟨f, hf, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hSpec x, universalNP_iff]
  simp only [f, fstWord_pairWord, sndWord_pairWord, decodeProg_encodeProg, List.length_replicate]
  constructor
  · rintro ⟨w, hwlen, hacc⟩
    obtain ⟨s, hs⟩ := hevV (pairWord x w)
    have hplen : (pairWord x w).length ≤ polyBound cPair4 x.length := by
      simp only [pairWord_length]
      have := le_polyBound 0 x.length; have := hcPair1 x.length
      have := const_le_polyBound 2 x.length; have := hcPair x.length
      have := hcPair3 x.length; have := hcPair4 x.length; omega
    have hfuel : polyBound cV (pairWord x w).length ≤ polyBound cBud x.length := by
      have h1 := (polyBound_mono_n cV hplen).trans (hcRun x.length)
      have := hcBud x.length; omega
    have htk : w.take (polyBound cW x.length) = w := List.take_of_length_le hwlen
    refine ⟨w, hwlen.trans (by have := hcBud x.length; omega), V' (pairWord x w), s, [],
      evalProg_fuel_mono hfuel hs, ?_⟩
    simpa [V', htk] using hacc
  · rintro ⟨w, _, out, s, qs, hev, hout⟩
    obtain ⟨s', hs'⟩ := hevV (pairWord x w)
    have hdet := evalProg_det hev hs'
    simp only [Prod.mk.injEq] at hdet; rcases hdet with ⟨rfl, _, _⟩
    refine ⟨w.take (polyBound cW x.length), by simp, ?_⟩
    simpa [V'] using hout

/-! ## Section 2: Preorder Laws, Structural Inclusion Chain & Complementation -/

/-- Reflexivity of `≤_m^p`. -/
theorem polyManyOneRed_refl (A : Lang) : PolyManyOneRed A A :=
  ⟨fun x => x, polyFn_id, fun _ => rfl⟩

/-- Transitivity of `≤_m^p`. -/
theorem polyManyOneRed_trans {A B C : Lang} (hAB : PolyManyOneRed A B) (hBC : PolyManyOneRed B C) :
    PolyManyOneRed A C := by
  rcases hAB with ⟨f, hf, h1⟩; rcases hBC with ⟨g, hg, h2⟩
  exact ⟨fun x => g (f x), polyFn_comp hg hf, fun x => by rw [h1, h2]⟩

/-- Reflexivity of `≤_c^p`. -/
theorem polyConjRed_refl (A : Lang) : PolyConjRed A A :=
  ⟨fun x => encodeWordList [x],
    polyFn_of_eq (polyFn_consTrue (polyFn_pair polyFn_id (polyFn_const []))) (fun _ => rfl),
    fun x => by simp [decodeWordList_encodeWordList]⟩

/-- Reflexivity of `≤_e^p`. -/
theorem polyEnumRed_refl (A : Lang) : PolyEnumRed A A :=
  ⟨{ verify := fun _ => [true]
     queries := fun p => encodeWordList [fstWord p]
     bound := 0
     verify_poly := polyFn_const [true]
     queries_poly := polyFn_of_eq
       (polyFn_consTrue (polyFn_pair (polyFn_fst polyFn_id) (polyFn_const []))) (fun _ => rfl) },
    fun x => by
      simp only [evalEnumOp, fstWord_pairWord, wordToBool_singleton, decodeWordList_encodeWordList,
        List.mem_singleton, forall_eq, true_and]
      exact ⟨fun hx => ⟨[], Nat.zero_le _, hx⟩, fun ⟨_, _, hx⟩ => hx⟩⟩

/-- Reflexivity of `≤_{pos}^p`. -/
theorem polyPosRed_refl (A : Lang) : PolyPosRed A A := by
  have hev : ∀ (O : Lang) (x : Word),
      evalProg O (.oracleQuery (.var 0)) [x] (polyBound 4 x.length) =
        some ([O x], 1 + x.length + 2, [x]) := fun O x => by
    have hge : x.length + 4 ≤ polyBound 4 x.length := by
      have := polyBound_ge_linear 4 x.length; omega
    have hsplit : polyBound 4 x.length = (polyBound 4 x.length - 1) + 1 := by omega
    have hvar : evalProg O (.var 0) [x] (polyBound 4 x.length - 1) = some (x, 1, []) := by
      have h2 : polyBound 4 x.length - 1 = (polyBound 4 x.length - 2) + 1 := by omega
      rw [h2]; simp only [evalProg]; simp
    rw [hsplit]; simp only [evalProg, hvar, List.nil_append,
      show 1 + x.length + 2 ≤ polyBound 4 x.length - 1 + 1 by omega, ↓reduceIte]
  refine ⟨.oracleQuery (.var 0), 4, rfl, fun O x => ⟨[O x], 1 + x.length + 2, [x], hev O x⟩,
    fun O₁ O₂ x o₁ o₂ s₁ s₂ qs₁ qs₂ hLe h1 h2 hAcc => ?_, fun x out s qs h => ?_⟩
  · rw [hev O₁ x] at h1; rw [hev O₂ x] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, _, _⟩; rcases h2 with ⟨rfl, _, _⟩
    exact hLe x hAcc
  · rw [hev A x] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩; rfl

/-- Inclusion `≤_{pos}^p ⊆ ≤_T^p`. -/
theorem polyPosRed_imp_turing {A B : Lang} (h : PolyPosRed A B) : PolyTuringRed A B := by
  rcases h with ⟨p, c, hcl, hHalt, _, hDec⟩
  exact ⟨p, c, hcl, hHalt, hDec⟩

/-- Reflexivity of `≤_T^p`. -/
theorem polyTuringRed_refl (A : Lang) : PolyTuringRed A A :=
  polyPosRed_imp_turing (polyPosRed_refl A)

/-- Inclusion `≤_m^p ⊆ ≤_c^p`. -/
theorem polyManyOneRed_imp_conj {A B : Lang} (h : PolyManyOneRed A B) : PolyConjRed A B := by
  rcases h with ⟨f, hf, hEq⟩
  exact ⟨fun x => encodeWordList [f x],
    polyFn_of_eq (polyFn_consTrue (polyFn_pair hf (polyFn_const []))) (fun _ => rfl),
    fun x => by simp [hEq x, decodeWordList_encodeWordList]⟩

/-- Inclusion `≤_m^p ⊆ ≤_d^p`. -/
theorem polyManyOneRed_imp_disj {A B : Lang} (h : PolyManyOneRed A B) : PolyDisjRed A B := by
  rcases h with ⟨f, hf, hEq⟩
  exact ⟨fun x => encodeWordList [f x],
    polyFn_of_eq (polyFn_consTrue (polyFn_pair hf (polyFn_const []))) (fun _ => rfl),
    fun x => by simp [hEq x, decodeWordList_encodeWordList]⟩

/-- Inclusion `≤_e^p ⊆ ≤_T^{NP}`. -/
theorem polyEnumRed_imp_npTuring {A B : Lang} (h : PolyEnumRed A B) : PolyNPTuringRed A B := by
  rcases h with ⟨E, hSpec⟩
  exact ⟨E.verify, E.queries, fun _ => [], E.bound, E.verify_poly, E.queries_poly, polyFn_const [],
    fun x => by simp [hSpec x, evalEnumOp]⟩

/-- Reflexivity of `≤_T^{NP}`. -/
theorem polyNPTuringRed_refl (A : Lang) : PolyNPTuringRed A A :=
  polyEnumRed_imp_npTuring (polyEnumRed_refl A)

/-- Every `L ∈ InNP` is `≤_e^p`-reducible to every oracle `B` (emitting empty positive query set). -/
theorem inNP_imp_polyEnumRed_any {A : Lang} (hA : InNP A) (B : Lang) : PolyEnumRed A B := by
  rcases hA with ⟨V, c, hV, hSpec⟩
  let E : PolyEnumOp :=
    { verify := V
      queries := fun _ => []
      bound := c
      verify_poly := hV
      queries_poly := polyFn_const [] }
  exact ⟨E, fun x => by simp [E, hSpec x, evalEnumOp]⟩

/-- Unconditional 1-query negated Turing reduction `Bᶜ ≤_T^p B`. -/
theorem compLang_polyTuringRed_self (B : Lang) : PolyTuringRed (compLang B) B := by
  have hev : ∀ (O : Lang) (x : Word),
      evalProg O (.unary .notBit (.oracleQuery (.var 0))) [x] (polyBound 10 x.length) =
        some ([!O x], 1 + x.length + 2 + 2 + 1, [x]) := fun O x => by
    have hge : x.length + 10 ≤ polyBound 10 x.length := by
      have := polyBound_ge_linear 10 x.length; omega
    have h1 : polyBound 10 x.length = (polyBound 10 x.length - 1) + 1 := by omega
    have h2 : polyBound 10 x.length - 1 = (polyBound 10 x.length - 2) + 1 := by omega
    have h3 : polyBound 10 x.length - 2 = (polyBound 10 x.length - 3) + 1 := by omega
    have hvar : evalProg O (.var 0) [x] (polyBound 10 x.length - 2) = some (x, 1, []) := by
      rw [h3]; simp only [evalProg]; simp
    have hq : evalProg O (.oracleQuery (.var 0)) [x] (polyBound 10 x.length - 1) =
        some ([O x], 1 + x.length + 2, [x]) := by
      rw [h2]; simp only [evalProg, hvar, List.nil_append,
        show 1 + x.length + 2 ≤ polyBound 10 x.length - 2 + 1 by omega, ↓reduceIte]
    rw [h1]; simp only [evalProg, hq, evalUnary, unaryCost, wordToBool_singleton,
      List.length_singleton,
      show 1 + x.length + 2 + (1 + 1) + 1 ≤ polyBound 10 x.length - 1 + 1 by omega, ↓reduceIte]
  refine ⟨.unary .notBit (.oracleQuery (.var 0)), 10, rfl,
    fun O x => ⟨[!O x], 1 + x.length + 2 + 2 + 1, [x], hev O x⟩, fun x out s qs h => ?_⟩
  rw [hev B x] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _, _⟩; rfl

/-- Step program folding oracle queries over an encoded word list (`isConj = true` for `≤_c^p`,
`isConj = false` for `≤_d^p`). Expects `env = [rem, pairWord cur [accBit], x]`. -/
def listOracleStep (isConj : Bool) : WordProg :=
  .letE (.unary .fst (.var 1))
    (.ite (.var 0)
      (.letE (.unary .tail (.var 0))
        (.binary .pair (.unary .snd (.var 0))
          (.binary (if isConj then .andBit else .orBit)
            (.unary .snd (.var 3))
            (.oracleQuery (.unary .fst (.var 0))))))
      (.var 2))

private theorem closedAt_listOracleStep (isConj : Bool) :
    closedAt 3 (listOracleStep isConj) = true := by
  cases isConj <;> rfl

private theorem evalProg_listOracleStep (isConj : Bool) (O : Lang) (rem cur x : Word) (b : Bool)
    (M : Nat) (hcur : cur.length ≤ M) :
    ∃ s qs, s ≤ 12 * M + 40 ∧
      evalProg O (listOracleStep isConj) [rem, pairWord cur [b], x] (12 * M + 40) =
        match cur with
        | true :: body =>
            let b' := if isConj then b && O (fstWord body) else b || O (fstWord body)
            some (pairWord (sndWord body) [b'], s, qs)
        | _ => some (pairWord cur [b], s, qs) := by
  set F := 12 * M + 40
  have hstLen : (pairWord cur [b]).length = 2 * cur.length + 2 := by simp
  have hv1 : ∀ k, 1 ≤ k → evalProg O (.var 1) [rem, pairWord cur [b], x] k =
      some (pairWord cur [b], 1, []) := fun k hk => by
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk']; simp only [evalProg]; simp
  have hfst1 : evalProg O (.unary .fst (.var 1)) [rem, pairWord cur [b], x] (F - 1) =
      some (cur, 1 + unaryCost (pairWord cur [b]) + 1, []) := by
    have hF1 : F - 1 = (F - 2) + 1 := by omega
    rw [hF1]; simp only [evalProg, hv1 (F - 2) (by omega), evalUnary, fstWord_pairWord]
    have hle : 1 + unaryCost (pairWord cur [b]) + 1 ≤ F - 2 + 1 := by unfold unaryCost; omega
    simp only [hle, ↓reduceIte]
  set s0 := 1 + unaryCost (pairWord cur [b]) + 1
  have hs0 : s0 ≤ 2 * M + 5 := by unfold s0 unaryCost; omega
  have hv0 : ∀ (env' : List Word) (k : Nat), 1 ≤ k →
      evalProg O (.var 0) (cur :: env') k = some (cur, 1, []) := fun env' k hk => by
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk']; simp only [evalProg]; simp
  cases cur with
  | nil =>
      have hv2 : evalProg O (.var 2) ([] :: rem :: pairWord [] [b] :: [x]) (F - 1 - s0 - 1 - 1) =
          some (pairWord [] [b], 1, []) := by
        have hk : F - 1 - s0 - 1 - 1 = (F - 1 - s0 - 3) + 1 := by omega
        rw [hk]; simp only [evalProg]; simp
      have hite : evalProg O
          (.ite (.var 0)
            (.letE (.unary .tail (.var 0))
              (.binary .pair (.unary .snd (.var 0))
                (.binary (if isConj then .andBit else .orBit)
                  (.unary .snd (.var 3)) (.oracleQuery (.unary .fst (.var 0))))))
            (.var 2))
          ([] :: rem :: pairWord [] [b] :: [x]) (F - 1 - s0) =
          some (pairWord [] [b], 1 + 1 + 1, []) := by
        have hk : F - 1 - s0 = (F - 1 - s0 - 1) + 1 := by omega
        rw [hk]; simp only [evalProg, hv0 _ (F - 1 - s0 - 1) (by omega), wordToBool,
          Bool.false_eq_true, ↓reduceIte, hv2, List.append_nil,
          show 1 + 1 + 1 ≤ F - 1 - s0 - 1 + 1 by omega]
      refine ⟨s0 + 3 + 1, [], by omega, ?_⟩
      have hF : F = (F - 1) + 1 := by omega
      rw [hF]; dsimp only [listOracleStep]
      simp only [evalProg, hfst1, hite, List.append_nil, show s0 + 3 + 1 ≤ F - 1 + 1 by omega,
        ↓reduceIte]
  | cons c body =>
      cases c with
      | false =>
          have hv2 : evalProg O (.var 2)
              ((false :: body) :: rem :: pairWord (false :: body) [b] :: [x])
              (F - 1 - s0 - 1 - 1) = some (pairWord (false :: body) [b], 1, []) := by
            have hk : F - 1 - s0 - 1 - 1 = (F - 1 - s0 - 3) + 1 := by omega
            rw [hk]; simp only [evalProg]; simp
          have hite : evalProg O
              (.ite (.var 0)
                (.letE (.unary .tail (.var 0))
                  (.binary .pair (.unary .snd (.var 0))
                    (.binary (if isConj then .andBit else .orBit)
                      (.unary .snd (.var 3)) (.oracleQuery (.unary .fst (.var 0))))))
                (.var 2))
              ((false :: body) :: rem :: pairWord (false :: body) [b] :: [x]) (F - 1 - s0) =
              some (pairWord (false :: body) [b], 1 + 1 + 1, []) := by
            have hk : F - 1 - s0 = (F - 1 - s0 - 1) + 1 := by omega
            rw [hk]; simp only [evalProg, hv0 _ (F - 1 - s0 - 1) (by omega), wordToBool,
              Bool.false_eq_true, ↓reduceIte, hv2, List.append_nil,
              show 1 + 1 + 1 ≤ F - 1 - s0 - 1 + 1 by omega]
          refine ⟨s0 + 3 + 1, [], by omega, ?_⟩
          have hF : F = (F - 1) + 1 := by omega
          rw [hF]; dsimp only [listOracleStep]
          simp only [evalProg, hfst1, hite, List.append_nil, show s0 + 3 + 1 ≤ F - 1 + 1 by omega,
            ↓reduceIte]
      | true =>
          have hblen : body.length < M := by simp only [List.length_cons] at hcur; omega
          have hfl := fstWord_length_le body; have hsl := sndWord_length_le body
          set env1 := (true :: body) :: rem :: pairWord (true :: body) [b] :: [x]
          set env2 := body :: env1
          have htail : evalProg O (.unary .tail (.var 0)) env1 (F - 1 - s0 - 1 - 1 - 1) =
              some (body, 1 + unaryCost (true :: body) + 1, []) := by
            have hk : F - 1 - s0 - 1 - 1 - 1 = (F - 1 - s0 - 4) + 1 := by omega
            have hv : evalProg O (.var 0) env1 (F - 1 - s0 - 4) = some (true :: body, 1, []) := by
              have h4 : F - 1 - s0 - 4 = (F - 1 - s0 - 5) + 1 := by omega
              rw [h4]; simp only [evalProg]; simp [env1]
            rw [hk]; simp only [evalProg, hv, evalUnary]
            have hle : 1 + unaryCost (true :: body) + 1 ≤ F - 1 - s0 - 4 + 1 := by
              unfold unaryCost; simp; omega
            simp only [hle, ↓reduceIte]
          set sTail := 1 + unaryCost (true :: body) + 1
          have hsTail : sTail ≤ M + 3 := by unfold sTail unaryCost; simp; omega
          set G := F - 1 - s0 - 1 - 1 - 1 - sTail
          have hG : 8 * M + 28 ≤ G := by omega
          have hsnd0 : evalProg O (.unary .snd (.var 0)) env2 (G - 1) =
              some (sndWord body, 1 + unaryCost body + 1, []) := by
            have hk : G - 1 = (G - 2) + 1 := by omega
            have hv : evalProg O (.var 0) env2 (G - 2) = some (body, 1, []) := by
              have h2 : G - 2 = (G - 3) + 1 := by omega
              rw [h2]; simp only [evalProg]; simp [env2]
            rw [hk]; simp only [evalProg, hv, evalUnary]
            have hle : 1 + unaryCost body + 1 ≤ G - 2 + 1 := by unfold unaryCost; omega
            simp only [hle, ↓reduceIte]
          set sSnd := 1 + unaryCost body + 1
          have hsSnd : sSnd ≤ M + 3 := by unfold sSnd unaryCost; omega
          have hsnd3 : evalProg O (.unary .snd (.var 3)) env2 (G - 1 - sSnd - 1) =
              some ([b], 1 + unaryCost (pairWord (true :: body) [b]) + 1, []) := by
            have hk : G - 1 - sSnd - 1 = (G - 1 - sSnd - 2) + 1 := by omega
            have hv : evalProg O (.var 3) env2 (G - 1 - sSnd - 2) =
                some (pairWord (true :: body) [b], 1, []) := by
              have h2 : G - 1 - sSnd - 2 = (G - 1 - sSnd - 3) + 1 := by omega
              rw [h2]; simp only [evalProg]; simp [env2, env1]
            rw [hk]; simp only [evalProg, hv, evalUnary, sndWord_pairWord]
            have hle : 1 + unaryCost (pairWord (true :: body) [b]) + 1 ≤ G - 1 - sSnd - 2 + 1 := by
              unfold unaryCost; omega
            simp only [hle, ↓reduceIte]
          set sBit := 1 + unaryCost (pairWord (true :: body) [b]) + 1
          have hsBit : sBit ≤ 2 * M + 5 := by unfold sBit unaryCost; omega
          have hqEval : evalProg O (.oracleQuery (.unary .fst (.var 0))) env2
              (G - 1 - sSnd - 1 - sBit) =
              some ([O (fstWord body)], (1 + unaryCost body + 1) + (fstWord body).length + 2,
                [fstWord body]) := by
            have hk : G - 1 - sSnd - 1 - sBit = (G - 1 - sSnd - 1 - sBit - 1) + 1 := by omega
            have hfst : evalProg O (.unary .fst (.var 0)) env2 (G - 1 - sSnd - 1 - sBit - 1) =
                some (fstWord body, 1 + unaryCost body + 1, []) := by
              have hk2 : G - 1 - sSnd - 1 - sBit - 1 = (G - 1 - sSnd - 1 - sBit - 2) + 1 := by omega
              have hv : evalProg O (.var 0) env2 (G - 1 - sSnd - 1 - sBit - 2) = some (body, 1, []) := by
                have hk3 : G - 1 - sSnd - 1 - sBit - 2 = (G - 1 - sSnd - 1 - sBit - 3) + 1 := by omega
                rw [hk3]; simp only [evalProg]; simp [env2]
              rw [hk2]; simp only [evalProg, hv, evalUnary]
              have hle : 1 + unaryCost body + 1 ≤ G - 1 - sSnd - 1 - sBit - 2 + 1 := by
                unfold unaryCost; omega
              simp only [hle, ↓reduceIte]
            rw [hk]; simp only [evalProg, hfst, List.nil_append]
            have hle : 1 + unaryCost body + 1 + (fstWord body).length + 2 ≤
                G - 1 - sSnd - 1 - sBit - 1 + 1 := by unfold unaryCost; omega
            simp only [hle, ↓reduceIte]
          set sQ := (1 + unaryCost body + 1) + (fstWord body).length + 2
          have hsQ : sQ ≤ 2 * M + 5 := by unfold sQ unaryCost; omega
          let b' := if isConj then b && O (fstWord body) else b || O (fstWord body)
          have hcomb : evalProg O
              (.binary (if isConj then .andBit else .orBit) (.unary .snd (.var 3))
                (.oracleQuery (.unary .fst (.var 0))))
              env2 (G - 1 - sSnd) =
              some ([b'], sBit + sQ + binaryCost [b] [O (fstWord body)] + 1, [fstWord body]) := by
            have hk : G - 1 - sSnd = (G - 1 - sSnd - 1) + 1 := by omega
            rw [hk]; simp only [evalProg, hsnd3, hqEval, List.nil_append]
            have hle : sBit + sQ + binaryCost [b] [O (fstWord body)] + 1 ≤ G - 1 - sSnd - 1 + 1 := by
              unfold binaryCost; simp; omega
            have hval : evalBin (if isConj then .andBit else .orBit) [b] [O (fstWord body)] = [b'] := by
              cases isConj <;> rfl
            simp only [hle, ↓reduceIte, hval]
          set sComb := sBit + sQ + binaryCost [b] [O (fstWord body)] + 1
          have hsComb : sComb ≤ 4 * M + 16 := by unfold sComb binaryCost; simp; omega
          have hpair : evalProg O
              (.binary .pair (.unary .snd (.var 0))
                (.binary (if isConj then .andBit else .orBit) (.unary .snd (.var 3))
                  (.oracleQuery (.unary .fst (.var 0)))))
              env2 G =
              some (pairWord (sndWord body) [b'],
                sSnd + sComb + binaryCost (sndWord body) [b'] + 1, [fstWord body]) := by
            have hk : G = (G - 1) + 1 := by omega
            rw [hk]; simp only [evalProg, hsnd0, hcomb, List.nil_append, evalBin]
            have hle : sSnd + sComb + binaryCost (sndWord body) [b'] + 1 ≤ G - 1 + 1 := by
              unfold binaryCost; simp; omega
            simp only [hle, ↓reduceIte]
          set sPair := sSnd + sComb + binaryCost (sndWord body) [b'] + 1
          have hsPair : sPair ≤ 7 * M + 23 := by unfold sPair binaryCost; simp; omega
          have hlet : evalProg O
              (.letE (.unary .tail (.var 0))
                (.binary .pair (.unary .snd (.var 0))
                  (.binary (if isConj then .andBit else .orBit) (.unary .snd (.var 3))
                    (.oracleQuery (.unary .fst (.var 0))))))
              env1 (F - 1 - s0 - 1 - 1) =
              some (pairWord (sndWord body) [b'], sTail + sPair + 1, [fstWord body]) := by
            have hk : F - 1 - s0 - 1 - 1 = (F - 1 - s0 - 1 - 1 - 1) + 1 := by omega
            rw [hk]; simp only [evalProg, htail,
              show body :: env1 = env2 from rfl,
              show F - 1 - s0 - 1 - 1 - 1 - sTail = G from rfl,
              hpair, List.nil_append]
            have hle : sTail + sPair + 1 ≤ F - 1 - s0 - 1 - 1 - 1 + 1 := by omega
            simp only [hle, ↓reduceIte]
          have hite : evalProg O
              (.ite (.var 0)
                (.letE (.unary .tail (.var 0))
                  (.binary .pair (.unary .snd (.var 0))
                    (.binary (if isConj then .andBit else .orBit)
                      (.unary .snd (.var 3)) (.oracleQuery (.unary .fst (.var 0))))))
                (.var 2))
              env1 (F - 1 - s0) =
              some (pairWord (sndWord body) [b'], 1 + (sTail + sPair + 1) + 1, [fstWord body]) := by
            have hk : F - 1 - s0 = (F - 1 - s0 - 1) + 1 := by omega
            have hv0' : evalProg O (.var 0) env1 (F - 1 - s0 - 1) = some (true :: body, 1, []) :=
              hv0 _ (F - 1 - s0 - 1) (by omega)
            rw [hk]; simp only [evalProg, hv0', wordToBool,
              ↓reduceIte, hlet, List.nil_append,
              show 1 + (sTail + sPair + 1) + 1 ≤ F - 1 - s0 - 1 + 1 by omega]
          refine ⟨s0 + (1 + (sTail + sPair + 1) + 1) + 1, [fstWord body], by omega, ?_⟩
          have hF : F = (F - 1) + 1 := by omega
          rw [hF]; dsimp only [listOracleStep]
          simp only [evalProg, hfst1, show (true :: body) :: [rem, pairWord (true :: body) [b], x] =
            env1 from rfl, hite, List.nil_append,
            show s0 + (1 + (sTail + sPair + 1) + 1) + 1 ≤ F - 1 + 1 by omega, ↓reduceIte]
          rfl

private theorem evalLoop_listOracle (isConj : Bool) (O : Lang) (x : Word) (M : Nat) :
    ∀ (fuel cur : Word) (b : Bool), cur.length ≤ M → (decodeWordList cur).length ≤ fuel.length →
      ∃ outEnc s qs, outEnc.length ≤ M ∧ s ≤ (fuel.length + 1) * (12 * M + 42) ∧
        evalLoop O (listOracleStep isConj) [x] fuel (pairWord cur [b])
          ((fuel.length + 1) * (12 * M + 42)) =
          some (pairWord outEnc
            [if isConj then b && (decodeWordList cur).all O else b || (decodeWordList cur).any O],
            s, qs) := by
  intro fuel
  induction fuel with
  | nil =>
      intro cur b hcur hlen
      simp only [List.length_nil, Nat.le_zero] at hlen ⊢
      have hnil := List.eq_nil_of_length_eq_zero hlen
      refine ⟨cur, 1, [], hcur, by omega, ?_⟩
      have hT : (0 + 1) * (12 * M + 42) = (12 * M + 41) + 1 := by omega
      rw [hT]; simp only [evalLoop, hnil, List.all_nil, List.any_nil, Bool.and_true, Bool.or_false]
      cases isConj <;> rfl
  | cons bit bs ih =>
      intro cur b hcur hlen
      obtain ⟨s1, qs1, hs1le, hev1⟩ := evalProg_listOracleStep isConj O (bit :: bs) cur x b M hcur
      cases cur with
      | nil =>
          obtain ⟨outEnc, s2, qs2, houtLen, hs2le, hev2⟩ := ih [] b (by simp) (by simp)
          set T := ((bit :: bs).length + 1) * (12 * M + 42)
          have hmul : T = (bs.length + 1) * (12 * M + 42) + (12 * M + 42) := by
            simp only [T, List.length_cons]; ring
          have hT : T = (T - 1) + 1 := by omega
          refine ⟨outEnc, s1 + s2 + 1, qs1 ++ qs2, houtLen, by omega, ?_⟩
          rw [hT]; simp only [evalLoop, evalProg_fuel_mono (f₂ := T - 1) (by omega) hev1,
            evalLoop_fuel_mono (f₂ := T - 1 - s1) (by omega) hev2,
            show s1 + s2 + 1 ≤ T - 1 + 1 by omega, ↓reduceIte]
      | cons c body =>
          cases c with
          | false =>
              obtain ⟨outEnc, s2, qs2, houtLen, hs2le, hev2⟩ := ih (false :: body) b hcur (by simp)
              set T := ((bit :: bs).length + 1) * (12 * M + 42)
              have hmul : T = (bs.length + 1) * (12 * M + 42) + (12 * M + 42) := by
                simp only [T, List.length_cons]; ring
              have hT : T = (T - 1) + 1 := by omega
              refine ⟨outEnc, s1 + s2 + 1, qs1 ++ qs2, houtLen, by omega, ?_⟩
              rw [hT]; simp only [evalLoop, evalProg_fuel_mono (f₂ := T - 1) (by omega) hev1,
                evalLoop_fuel_mono (f₂ := T - 1 - s1) (by omega) hev2,
                show s1 + s2 + 1 ≤ T - 1 + 1 by omega, ↓reduceIte]
          | true =>
              rw [decodeWordList_cons_true] at hlen ⊢
              simp only [List.length_cons] at hcur hlen
              let b' := if isConj then b && O (fstWord body) else b || O (fstWord body)
              have hsnd : (sndWord body).length ≤ M := (sndWord_length_le body).trans (by omega)
              obtain ⟨outEnc, s2, qs2, houtLen, hs2le, hev2⟩ := ih (sndWord body) b' hsnd (by omega)
              set T := ((bit :: bs).length + 1) * (12 * M + 42)
              have hmul : T = (bs.length + 1) * (12 * M + 42) + (12 * M + 42) := by
                simp only [T, List.length_cons]; ring
              have hT : T = (T - 1) + 1 := by omega
              have hbool :
                  (if isConj then b' && (decodeWordList (sndWord body)).all O
                   else b' || (decodeWordList (sndWord body)).any O) =
                  (if isConj then b && (fstWord body :: decodeWordList (sndWord body)).all O
                   else b || (fstWord body :: decodeWordList (sndWord body)).any O) := by
                cases isConj <;> simp [b', Bool.and_assoc, Bool.or_assoc]
              rw [hbool] at hev2
              dsimp only [b'] at hev2
              refine ⟨outEnc, s1 + s2 + 1, qs1 ++ qs2, houtLen, by omega, ?_⟩
              rw [hT]; simp only [evalLoop, evalProg_fuel_mono (f₂ := T - 1) (by omega) hev1,
                evalLoop_fuel_mono (f₂ := T - 1 - s1) (by omega) hev2,
                show s1 + s2 + 1 ≤ T - 1 + 1 by omega, ↓reduceIte]

private theorem polyListOracle_to_pos (isConj : Bool) {A B : Lang} {Q : Word → Word} (hQ : PolyFn Q)
    (hSpec : ∀ x : Word, A x = true ↔
      if isConj then (decodeWordList (Q x)).all B = true
      else (decodeWordList (Q x)).any B = true) : PolyPosRed A B := by
  rcases hQ with ⟨pQ, cQ, hofQ, hclQ, hevQ⟩
  let pMain : WordProg :=
    .unary .snd
      (.loopBits pQ (.binary .pair pQ (.const [isConj])) (listOracleStep isConj))
  have hclMain : closedAt 1 pMain = true := by
    simp [pMain, closedAt, hclQ, closedAt_listOracleStep]
  obtain ⟨cM, hcM⟩ := polyBound_add_le 0 cQ
  obtain ⟨cM1, hcM1⟩ := polyBound_add_le cM 1
  obtain ⟨c12M, hc12M⟩ := polyBound_mul_le 12 cM
  obtain ⟨cStep, hcStep⟩ := polyBound_add_le c12M 44
  obtain ⟨cLoop, hcLoop⟩ := polyBound_mul_le cM1 cStep
  obtain ⟨c2Q, hc2Q⟩ := polyBound_add_le cQ cQ
  obtain ⟨cSum1, hcSum1⟩ := polyBound_add_le c2Q cLoop
  obtain ⟨cSum2, hcSum2⟩ := polyBound_add_le cSum1 c12M
  obtain ⟨cTot, hcTot⟩ := polyBound_add_le cSum2 20
  have hEval : ∀ (O : Lang) (x : Word), ∃ s qs,
      evalProg O pMain [x] (polyBound cTot x.length) =
        some ([if isConj then (decodeWordList (Q x)).all O else (decodeWordList (Q x)).any O],
          s, qs) := by
    intro O x
    obtain ⟨sQ, hsQ⟩ := hevQ x
    have hsQ_O := evalProg_oracle_irrel (O₂ := O) hofQ hsQ
    have hstQ := evalProg_steps_le hsQ
    have hlQ := evalProg_length_le hsQ; simp only [envMaxLen, Nat.max_zero] at hlQ
    have hM : (Q x).length ≤ polyBound cM x.length := by
      have := le_polyBound 0 x.length; have := hcM x.length; omega
    obtain ⟨outEnc, sL, qsL, houtLen, hsLle, hevL⟩ :=
      evalLoop_listOracle isConj O x (polyBound cM x.length) (Q x) (Q x) isConj hM
        (decodeWordList_length_le (Q x))
    let bitRes := if isConj then (decodeWordList (Q x)).all O else (decodeWordList (Q x)).any O
    have hbitEq :
        (if isConj then isConj && (decodeWordList (Q x)).all O
         else isConj || (decodeWordList (Q x)).any O) = bitRes := by
      cases isConj <;> simp [bitRes]
    rw [hbitEq] at hevL
    have h12 := const_le_polyBound 12 x.length
    have h20 := const_le_polyBound 20 x.length
    have h44 := const_le_polyBound 44 x.length
    have h1 := const_le_polyBound 1 x.length
    have h12M : 12 * polyBound cM x.length ≤ polyBound c12M x.length :=
      (Nat.mul_le_mul_right _ h12).trans (hc12M x.length)
    have hLoopLe : ((Q x).length + 1) * (12 * polyBound cM x.length + 42) ≤
        polyBound cLoop x.length := by
      have ha : (Q x).length + 1 ≤ polyBound cM1 x.length := by have := hcM1 x.length; omega
      have hb : 12 * polyBound cM x.length + 42 ≤ polyBound cStep x.length := by
        have := hcStep x.length; omega
      exact (Nat.mul_le_mul ha hb).trans (hcLoop x.length)
    have h2Q := hc2Q x.length; have hSum1 := hcSum1 x.length
    have hSum2 := hcSum2 x.length; have hTot := hcTot x.length
    set F := polyBound cTot x.length
    have hbc : binaryCost (Q x) [isConj] = 2 * (Q x).length + 3 := by unfold binaryCost; simp
    have huc : unaryCost (pairWord outEnc [bitRes]) = 2 * outEnc.length + 3 := by
      unfold unaryCost; simp
    have hFge : sQ + (sQ + 2 + binaryCost (Q x) [isConj] + 1) + sL + 1 +
        unaryCost (pairWord outEnc [bitRes]) + 10 ≤ F := by omega
    have hF1 : F = (F - 1) + 1 := by omega
    have hF2 : F - 1 = (F - 2) + 1 := by omega
    have hinit : evalProg O (.binary .pair pQ (.const [isConj])) [x] (F - 2 - sQ) =
        some (pairWord (Q x) [isConj], sQ + 2 + binaryCost (Q x) [isConj] + 1, []) := by
      have hk : F - 2 - sQ = (F - 3 - sQ) + 1 := by omega
      have hc : evalProg O (.const [isConj]) [x] (F - 3 - sQ - sQ) = some ([isConj], 2, []) := by
        have hk2 : F - 3 - sQ - sQ = (F - 4 - sQ - sQ) + 1 := by omega
        rw [hk2]; simp only [evalProg, List.length_singleton,
          show 2 ≤ F - 4 - sQ - sQ + 1 by omega, ↓reduceIte]
      rw [hk]; simp only [evalProg, evalProg_fuel_mono (f₂ := F - 3 - sQ) (by omega) hsQ_O,
        hc, List.append_nil, evalBin,
        show sQ + 2 + binaryCost (Q x) [isConj] + 1 ≤ F - 3 - sQ + 1 by omega, ↓reduceIte]
    have hloop : evalProg O (.loopBits pQ (.binary .pair pQ (.const [isConj]))
        (listOracleStep isConj)) [x] (F - 1) =
        some (pairWord outEnc [bitRes],
          sQ + (sQ + 2 + binaryCost (Q x) [isConj] + 1) + sL + 1, qsL) := by
      rw [hF2]; simp only [evalProg, evalProg_fuel_mono (f₂ := F - 2) (by omega) hsQ_O, hinit,
        evalLoop_fuel_mono (f₂ := F - 2 - sQ - (sQ + 2 + binaryCost (Q x) [isConj] + 1))
          (by omega) hevL, List.nil_append,
        show sQ + (sQ + 2 + binaryCost (Q x) [isConj] + 1) + sL + 1 ≤ F - 2 + 1 by omega,
        ↓reduceIte]
    refine ⟨(sQ + (sQ + 2 + binaryCost (Q x) [isConj] + 1) + sL + 1) +
        unaryCost (pairWord outEnc [bitRes]) + 1, qsL, ?_⟩
    dsimp only [pMain]; rw [hF1]
    simp only [evalProg, hloop, evalUnary, sndWord_pairWord,
      show sQ + (sQ + 2 + binaryCost (Q x) [isConj] + 1) + sL + 1 +
        unaryCost (pairWord outEnc [bitRes]) + 1 ≤ F - 1 + 1 by omega, ↓reduceIte]
    rfl
  refine ⟨pMain, cTot, hclMain,
    fun O x => let ⟨s, qs, h⟩ := hEval O x; ⟨_, s, qs, h⟩,
    fun O₁ O₂ x o₁ o₂ s₁ s₂ qs₁ qs₂ hLe h1 h2 hAcc => ?_, fun x out s qs h => ?_⟩
  · obtain ⟨_, _, he1⟩ := hEval O₁ x; obtain ⟨_, _, he2⟩ := hEval O₂ x
    have hd1 := evalProg_det h1 he1; simp only [Prod.mk.injEq] at hd1; rcases hd1 with ⟨rfl, _, _⟩
    have hd2 := evalProg_det h2 he2; simp only [Prod.mk.injEq] at hd2; rcases hd2 with ⟨rfl, _, _⟩
    simp only [wordToBool_singleton] at hAcc ⊢
    cases isConj with
    | true =>
        simp only [↓reduceIte, List.all_eq_true] at hAcc ⊢
        exact fun q hq => hLe q (hAcc q hq)
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hAcc ⊢
        rcases hAcc with ⟨q, hq, hO1⟩; exact ⟨q, hq, hLe q hO1⟩
  · obtain ⟨_, _, heB⟩ := hEval B x
    have hd := evalProg_det h heB; simp only [Prod.mk.injEq] at hd; rcases hd with ⟨rfl, _, _⟩
    apply Bool.eq_iff_iff.mpr
    simp only [wordToBool_singleton]
    cases isConj <;> exact (hSpec x).symm

/-- Inclusion `≤_c^p ⊆ ≤_{pos}^p`. -/
theorem polyConjRed_imp_pos {A B : Lang} (h : PolyConjRed A B) : PolyPosRed A B := by
  rcases h with ⟨Q, hQ, hSpec⟩
  exact polyListOracle_to_pos true hQ fun x => by
    simp only [↓reduceIte, List.all_eq_true]; exact hSpec x

/-- Inclusion `≤_d^p ⊆ ≤_{pos}^p`. -/
theorem polyDisjRed_imp_pos {A B : Lang} (h : PolyDisjRed A B) : PolyPosRed A B := by
  rcases h with ⟨Q, hQ, hSpec⟩
  exact polyListOracle_to_pos false hQ fun x => by
    simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true]; exact hSpec x

/-- Inclusion `≤_{pos}^p ⊆ ≤_e^p` (Selman 1978): a positive oracle machine accepts `x` under `B`
iff there is a polynomial-sized finite positive query table `W ⊆ B` under which it accepts `x`. -/
theorem polyPosRed_imp_enum {A B : Lang} (h : PolyPosRed A B) : PolyEnumRed A B := by
  rcases h with ⟨p, c, _, hHalt, hMono, hDec⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le 0 c
  obtain ⟨c2, hc2⟩ := polyBound_add_le c1 c1
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 2
  obtain ⟨cW, hcW⟩ := polyBound_mul_le c c3
  let V : Word → Word := fun pr =>
    let x := fstWord pr
    let w := sndWord pr
    let bud := List.replicate (polyBound c x.length) true
    let res :=
      match evalProg (tableOracle w) (decodeProg (encodeProg p)) [x] bud.length with
      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
      | none => [false]
    [wordToBool (fstWord res) && wordToBool (fstWord (sndWord res))]
  have hV : PolyFn V := by
    have hX : PolyFn (fun pr => fstWord pr) := polyFn_fst polyFn_id
    have hW : PolyFn (fun pr => sndWord pr) := polyFn_snd polyFn_id
    have hBud : PolyFn (fun pr => List.replicate (polyBound c (fstWord pr).length) true) :=
      polyFn_comp (polyFn_padBudget c) hX
    have hSim := polyFn_simProg (polyFn_const (encodeProg p)) hX hW hBud
    exact polyFn_andBit (polyFn_fst hSim) (polyFn_fst (polyFn_snd hSim))
  let E : PolyEnumOp :=
    { verify := V
      queries := fun pr => sndWord pr
      bound := cW
      verify_poly := hV
      queries_poly := polyFn_snd polyFn_id }
  refine ⟨E, fun x => ?_⟩
  unfold evalEnumOp; dsimp only [E]
  constructor
  · intro hx
    obtain ⟨out, s, qs, hev⟩ := hHalt B x
    have hst := evalProg_steps_le hev
    have hqlen := evalProg_queries_len_le hev
    have hqmax := evalProg_query_length_le hev
    have hout : wordToBool out = true := (hDec x out s qs hev).trans hx
    let posQs := qs.filter B
    let w := encodeWordList posQs
    have hwlen : w.length ≤ polyBound cW x.length := by
      have hEach : ∀ q ∈ posQs, q.length ≤ polyBound c1 x.length := fun q hq => by
        have hql := hqmax q (List.mem_filter.mp hq).1
        simp only [envMaxLen, Nat.max_zero] at hql
        have := le_polyBound 0 x.length; have := hc1 x.length; omega
      have henc := encodeWordList_length_le (polyBound c1 x.length) posQs hEach
      have hflt : posQs.length ≤ polyBound c x.length :=
        (List.length_filter_le B qs).trans (hqlen.trans hst)
      have hbd2 : 2 * polyBound c1 x.length + 2 ≤ polyBound c3 x.length := by
        have := hc2 x.length; have := hc3 x.length; have := const_le_polyBound 2 x.length; omega
      exact henc.trans ((Nat.mul_le_mul hflt hbd2).trans (hcW x.length))
    have hEq : ∀ q ∈ qs, B q = tableOracle w q := fun q hq => by
      apply Bool.eq_iff_iff.mpr; rw [tableOracle_encodeWordList_iff]; simp [posQs, hq]
    have hevW := evalProg_oracle_ext hev hEq
    refine ⟨w, hwlen, ?_, ?_⟩
    · simp [V, decodeProg_encodeProg, List.length_replicate, hevW, hout]
    · intro q hq
      simp only [sndWord_pairWord, w, posQs, decodeWordList_encodeWordList, List.mem_filter] at hq
      exact hq.2
  · rintro ⟨w, _, hacc, hsub⟩
    simp only [V, fstWord_pairWord, sndWord_pairWord, decodeProg_encodeProg, List.length_replicate,
      wordToBool_singleton, Bool.and_eq_true] at hacc
    cases hsim : evalProg (tableOracle w) p [x] (polyBound c x.length) with
    | none => rw [hsim] at hacc; simp [fstWord, parseUnary, wordToBool] at hacc
    | some r =>
        rcases r with ⟨out₁, s₁, qs₁⟩
        rw [hsim] at hacc; simp only [fstWord_pairWord, sndWord_pairWord] at hacc
        obtain ⟨out₂, s₂, qs₂, hevB⟩ := hHalt B x
        have hLe : OracleLe (tableOracle w) B := fun q hq =>
          hsub q (by simpa using (tableOracle_iff_mem_decode w q).mp hq)
        have hout₂ := hMono (tableOracle w) B x out₁ out₂ s₁ s₂ qs₁ qs₂ hLe hsim hevB hacc.2
        rw [← hDec x out₂ s₂ qs₂ hevB]; exact hout₂

/-- Inclusion `≤_T^p ⊆ ≤_T^{NP}`: any polynomial-time oracle machine can be simulated by guessing
finite positive and negative query tables `(W⁺, W⁻)` covering every query asked during execution. -/
theorem polyTuringRed_imp_npTuring {A B : Lang} (h : PolyTuringRed A B) : PolyNPTuringRed A B := by
  rcases h with ⟨p, c, _, hHalt, hDec⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le 0 c
  obtain ⟨c2, hc2⟩ := polyBound_add_le c1 c1
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 2
  obtain ⟨cT, hcT⟩ := polyBound_mul_le c c3
  obtain ⟨c2T, hc2T⟩ := polyBound_add_le cT cT
  obtain ⟨c3T, hc3T⟩ := polyBound_add_le c2T cT
  obtain ⟨cW, hcW⟩ := polyBound_add_le c3T 2
  let simRes : Word → Word := fun pr =>
    let x := fstWord pr
    let wp := fstWord (sndWord pr)
    let bud := List.replicate (polyBound c x.length) true
    match evalProg (tableOracle wp) (decodeProg (encodeProg p)) [x] bud.length with
    | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
    | none => [false]
  have hSimRes : PolyFn simRes :=
    polyFn_simProg (polyFn_const (encodeProg p)) (polyFn_fst polyFn_id)
      (polyFn_fst (polyFn_snd polyFn_id))
      (polyFn_comp (polyFn_padBudget c) (polyFn_fst polyFn_id))
  let coverStep : Word → Word → Word → Word := fun pr q acc =>
    let wp := fstWord (sndWord pr)
    let wn := sndWord (sndWord pr)
    [wordToBool acc && (tableOracle wp q || tableOracle wn q)]
  have hCoverStep : PolyFn (fun z =>
      coverStep (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    let gPr := fun z => fstWord z
    let gQ := fun z => fstWord (sndWord z)
    let gAcc := fun z => sndWord (sndWord z)
    have hPr : PolyFn gPr := polyFn_fst polyFn_id
    have hQ : PolyFn gQ := polyFn_fst (polyFn_snd polyFn_id)
    have hAcc : PolyFn gAcc := polyFn_snd (polyFn_snd polyFn_id)
    exact polyFn_andBit hAcc
      (polyFn_orBit (polyFn_tableMem (polyFn_fst (polyFn_snd hPr)) hQ)
        (polyFn_tableMem (polyFn_snd (polyFn_snd hPr)) hQ))
  have hCoverFold : ∀ pr qs b,
      wordToBool (wordListFold coverStep pr qs [b]) =
        (b && qs.all (fun q => tableOracle (fstWord (sndWord pr)) q ||
          tableOracle (sndWord (sndWord pr)) q)) := by
    intro pr qs
    induction qs with
    | nil => intro b; simp [wordListFold]
    | cons q qs ih =>
        intro b
        simp only [wordListFold, coverStep, wordToBool_singleton, ih, List.all_cons, Bool.and_assoc]
  have hCoverLen : ∀ pr qs b, (wordListFold coverStep pr qs [b]).length = 1 := by
    intro pr qs
    induction qs with
    | nil => intro b; rfl
    | cons q qs ih => intro b; simp only [wordListFold, coverStep]; exact ih _
  let allCovered : Word → Word := fun pr =>
    wordListFold coverStep pr (decodeWordList (sndWord (sndWord (simRes pr)))) [true]
  have hAllCov : PolyFn allCovered :=
    polyFn_wordListFold (cAcc := 1) (polyFn_snd (polyFn_snd hSimRes)) (polyFn_const [true])
      hCoverStep fun pr pref _ => by rw [hCoverLen]; exact const_le_polyBound 1 pr.length
  let V : Word → Word := fun pr =>
    [wordToBool (fstWord (simRes pr)) &&
      wordToBool (fstWord (sndWord (simRes pr))) && wordToBool (allCovered pr)]
  have hV : PolyFn V :=
    polyFn_andBit (polyFn_andBit (polyFn_fst hSimRes) (polyFn_fst (polyFn_snd hSimRes))) hAllCov
  refine ⟨V, fun pr => fstWord (sndWord pr), fun pr => sndWord (sndWord pr), cW,
    hV, polyFn_fst (polyFn_snd polyFn_id), polyFn_snd (polyFn_snd polyFn_id), fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨out, s, qs, hev⟩ := hHalt B x
    have hst := evalProg_steps_le hev
    have hqlen := evalProg_queries_len_le hev
    have hqmax := evalProg_query_length_le hev
    have hout : wordToBool out = true := (hDec x out s qs hev).trans hx
    let wp := encodeWordList (qs.filter B)
    let wn := encodeWordList (qs.filter (fun q => !B q))
    have hEach : ∀ q ∈ qs, q.length ≤ polyBound c1 x.length := fun q hq => by
      have hql := hqmax q hq; simp only [envMaxLen, Nat.max_zero] at hql
      have := le_polyBound 0 x.length; have := hc1 x.length; omega
    have hbd2 : 2 * polyBound c1 x.length + 2 ≤ polyBound c3 x.length := by
      have := hc2 x.length; have := hc3 x.length; have := const_le_polyBound 2 x.length; omega
    have hwpLe : wp.length ≤ polyBound cT x.length := by
      have henc := encodeWordList_length_le (polyBound c1 x.length) (qs.filter B)
        (fun q hq => hEach q (List.mem_filter.mp hq).1)
      have hflt : (qs.filter B).length ≤ polyBound c x.length :=
        (List.length_filter_le B qs).trans (hqlen.trans hst)
      exact henc.trans ((Nat.mul_le_mul hflt hbd2).trans (hcT x.length))
    have hwnLe : wn.length ≤ polyBound cT x.length := by
      have henc := encodeWordList_length_le (polyBound c1 x.length) (qs.filter (fun q => !B q))
        (fun q hq => hEach q (List.mem_filter.mp hq).1)
      have hflt : (qs.filter (fun q => !B q)).length ≤ polyBound c x.length :=
        (List.length_filter_le _ qs).trans (hqlen.trans hst)
      exact henc.trans ((Nat.mul_le_mul hflt hbd2).trans (hcT x.length))
    have hEq : ∀ q ∈ qs, B q = tableOracle wp q := fun q hq => by
      apply Bool.eq_iff_iff.mpr; rw [tableOracle_encodeWordList_iff]; simp [hq]
    have hevW := evalProg_oracle_ext hev hEq
    refine ⟨pairWord wp wn, ?_, ?_, ?_, ?_⟩
    · simp only [pairWord_length]
      have := hc2T x.length; have := hc3T x.length; have := hcW x.length
      have := const_le_polyBound 2 x.length; omega
    · simp only [V, wordToBool_singleton, allCovered, hCoverFold, Bool.true_and,
        fstWord_pairWord, sndWord_pairWord, simRes, decodeProg_encodeProg, List.length_replicate,
        hevW, decodeWordList_encodeWordList, hout, List.all_eq_true, Bool.or_eq_true]
      intro q hq
      cases hBq : B q with
      | true => left; rw [tableOracle_encodeWordList_iff]; exact List.mem_filter.mpr ⟨hq, hBq⟩
      | false => right; rw [tableOracle_encodeWordList_iff]; exact List.mem_filter.mpr ⟨hq, by simp [hBq]⟩
    · intro q hq
      simp only [fstWord_pairWord, sndWord_pairWord, wp, decodeWordList_encodeWordList,
        List.mem_filter] at hq
      exact hq.2
    · intro q hq
      simp only [sndWord_pairWord, wn, decodeWordList_encodeWordList,
        List.mem_filter, Bool.not_eq_true'] at hq
      exact hq.2
  · rintro ⟨w, _, hacc, hpos, hneg⟩
    simp only [V, wordToBool_singleton, Bool.and_eq_true, allCovered, hCoverFold, Bool.true_and,
      fstWord_pairWord, sndWord_pairWord, simRes, decodeProg_encodeProg,
      List.length_replicate] at hacc
    cases hsim : evalProg (tableOracle (fstWord w)) p [x] (polyBound c x.length) with
    | none => rw [hsim] at hacc; simp [fstWord, parseUnary, wordToBool] at hacc
    | some r =>
        rcases r with ⟨out, s, qs⟩
        rw [hsim] at hacc
        simp only [fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList,
          List.all_eq_true, Bool.or_eq_true] at hacc
        have hEq : ∀ q ∈ qs, tableOracle (fstWord w) q = B q := fun q hq => by
          rcases hacc.2 q hq with hp | hn
          · rw [hp]; exact (hpos q (by simpa using (tableOracle_iff_mem_decode _ q).mp hp)).symm
          · have hBf : B q = false := hneg q (by simpa using (tableOracle_iff_mem_decode _ q).mp hn)
            cases htw : tableOracle (fstWord w) q with
            | false => exact hBf.symm
            | true =>
                have hBt := hpos q (by simpa using (tableOracle_iff_mem_decode _ q).mp htw)
                rw [hBt] at hBf; cases hBf
        have hevB := evalProg_oracle_ext hsim hEq
        rw [← hDec x out s qs hevB]; exact hacc.1.2

private theorem evalProg_ite_bool {O : Lang} {p : WordProg} {env : List Word} {out : Word}
    {f s : Nat} {qs : List Word} (h : evalProg O p env f = some (out, s, qs)) :
    evalProg O (.ite p (.const [true]) (.const [false])) env (f + 4) =
      some ([wordToBool out], s + 3, qs) := by
  have hs := evalProg_steps_le h
  have h1 := evalProg_fuel_mono (f₂ := f + 3) (by omega) h
  have hbr : ∀ b : Bool, evalProg O (.const [b]) env (f + 3 - s) = some ([b], 2, []) := fun b => by
    have hp : f + 3 - s = (f + 2 - s) + 1 := by omega
    rw [hp]; simp only [evalProg, List.length_singleton, show 2 ≤ f + 2 - s + 1 by omega, ↓reduceIte]
  have hf4 : f + 4 = (f + 3) + 1 := rfl
  rw [hf4]; simp only [evalProg, h1]
  cases hb : wordToBool out <;> simp [hbr, show s + 2 + 1 ≤ f + 3 + 1 by omega]

private theorem inline_oracle_compose {p₁ p₂ : WordProg} {c₁ c₂ : Nat}
    (hcl₁ : closedAt 1 p₁ = true) (hcl₂ : closedAt 1 p₂ = true)
    (hHalt₁ : ∀ (O : Lang) (x : Word), ∃ out s qs,
      evalProg O p₁ [x] (polyBound c₁ x.length) = some (out, s, qs))
    (hHalt₂ : ∀ (O : Lang) (x : Word), ∃ out s qs,
      evalProg O p₂ [x] (polyBound c₂ x.length) = some (out, s, qs)) :
    ∃ (pComp : WordProg) (cTot : Nat),
      closedAt 1 pComp = true ∧
      ∀ (O : Lang) (x : Word), ∃ out s' qs',
        evalProg O pComp [x] (polyBound cTot x.length) = some (out, s', qs') ∧
        ∃ s₁ qs₁,
          evalProg (fun q => match evalProg O p₂ [q] (polyBound c₂ q.length) with
            | some (r, _, _) => wordToBool r | none => false)
            p₁ [x] (polyBound c₁ x.length) = some (out, s₁, qs₁) := by
  let qBody : WordProg := .ite p₂ (.const [true]) (.const [false])
  have hclQ : closedAt 1 qBody = true := by simp [qBody, closedAt, hcl₂]
  let pComp : WordProg := inlineOracle qBody p₁
  have hclComp : closedAt 1 pComp = true := closedAt_inlineOracle hclQ 1 p₁ hcl₁
  obtain ⟨cQmax, hcQmax⟩ := polyBound_add_le 0 c₁
  obtain ⟨cBq1, hcBq1⟩ := polyBound_comp_le c₂ cQmax
  obtain ⟨cBq, hcBq⟩ := polyBound_add_le cBq1 6
  obtain ⟨cTot, hcTot⟩ := polyBound_mul_le c₁ cBq
  refine ⟨pComp, cTot, hclComp, fun O x => ?_⟩
  let simO : Lang := fun q =>
    match evalProg O p₂ [q] (polyBound c₂ q.length) with
    | some (r, _, _) => wordToBool r | none => false
  obtain ⟨out, s₁, qs₁, hev₁⟩ := hHalt₁ simO x
  have hs₁ := evalProg_steps_le hev₁
  have hqMax : ∀ q ∈ qs₁, q.length ≤ polyBound cQmax x.length := fun q hq => by
    have hql := evalProg_query_length_le hev₁ q hq; simp only [envMaxLen, Nat.max_zero] at hql
    have := le_polyBound 0 x.length; have := hcQmax x.length; omega
  have hQ : ∀ q : Word, q.length ≤ polyBound cQmax x.length →
      ∃ sq qsq, sq ≤ polyBound cBq1 x.length + 4 ∧
        evalProg O qBody [q] (polyBound cBq1 x.length + 4) = some ([simO q], sq, qsq) := by
    intro q hq
    obtain ⟨out₂, s₂, qs₂, hev₂⟩ := hHalt₂ O q
    have hs₂ := evalProg_steps_le hev₂
    have hmono : polyBound c₂ q.length ≤ polyBound cBq1 x.length :=
      (polyBound_mono_n c₂ hq).trans (hcBq1 x.length)
    have hite := evalProg_ite_bool (evalProg_fuel_mono hmono hev₂)
    have hso : simO q = wordToBool out₂ := by simp [simO, hev₂]
    rw [← hso] at hite
    exact ⟨s₂ + 3, qs₂, by omega, hite⟩
  obtain ⟨s', qs', _, hevC⟩ := evalProg_inlineOracle hclQ hQ hev₁ hqMax
  have hBqLe : polyBound cBq1 x.length + 4 + 2 ≤ polyBound cBq x.length := by
    have := hcBq x.length; have := const_le_polyBound 6 x.length; omega
  have hFuel : s₁ * (polyBound cBq1 x.length + 4 + 2) ≤ polyBound cTot x.length :=
    (Nat.mul_le_mul hs₁ hBqLe).trans (hcTot x.length)
  exact ⟨out, s', qs', evalProg_fuel_mono hFuel hevC, s₁, qs₁, hev₁⟩

/-- Transitivity of `≤_T^p`. -/
theorem polyTuringRed_trans {A B C : Lang} (hAB : PolyTuringRed A B) (hBC : PolyTuringRed B C) :
    PolyTuringRed A C := by
  rcases hAB with ⟨p₁, c₁, hcl₁, hHalt₁, hDec₁⟩
  rcases hBC with ⟨p₂, c₂, hcl₂, hHalt₂, hDec₂⟩
  obtain ⟨pComp, cTot, hclComp, hSim⟩ := inline_oracle_compose hcl₁ hcl₂ hHalt₁ hHalt₂
  refine ⟨pComp, cTot, hclComp, fun O x => let ⟨out, s', qs', h, _⟩ := hSim O x; ⟨out, s', qs', h⟩,
    fun x out s qs h => ?_⟩
  obtain ⟨out', s', qs', h', s₁, qs₁, hev₁⟩ := hSim C x
  have hdet := evalProg_det h h'; simp only [Prod.mk.injEq] at hdet; rcases hdet with ⟨rfl, _, _⟩
  have hEqB : (fun q => match evalProg C p₂ [q] (polyBound c₂ q.length) with
      | some (r, _, _) => wordToBool r | none => false) = B := by
    funext q; obtain ⟨o₂, s₂, qs₂, hev₂⟩ := hHalt₂ C q; simp [hev₂, hDec₂ q o₂ s₂ qs₂ hev₂]
  rw [hEqB] at hev₁; exact hDec₁ x out s₁ qs₁ hev₁

/-- Transitivity of `≤_{pos}^p`. -/
theorem polyPosRed_trans {A B C : Lang} (hAB : PolyPosRed A B) (hBC : PolyPosRed B C) :
    PolyPosRed A C := by
  rcases hAB with ⟨p₁, c₁, hcl₁, hHalt₁, hMono₁, hDec₁⟩
  rcases hBC with ⟨p₂, c₂, hcl₂, hHalt₂, hMono₂, hDec₂⟩
  obtain ⟨pComp, cTot, hclComp, hSim⟩ := inline_oracle_compose hcl₁ hcl₂ hHalt₁ hHalt₂
  refine ⟨pComp, cTot, hclComp, fun O x => let ⟨out, s', qs', h, _⟩ := hSim O x; ⟨out, s', qs', h⟩,
    fun O₁ O₂ x out₁ out₂ s₁ s₂ qs₁ qs₂ hLe h1 h2 hAcc => ?_, fun x out s qs h => ?_⟩
  · obtain ⟨o1', _, _, he1, t1, q1, hp1⟩ := hSim O₁ x
    obtain ⟨o2', _, _, he2, t2, q2, hp2⟩ := hSim O₂ x
    have hd1 := evalProg_det h1 he1; simp only [Prod.mk.injEq] at hd1; rcases hd1 with ⟨rfl, _, _⟩
    have hd2 := evalProg_det h2 he2; simp only [Prod.mk.injEq] at hd2; rcases hd2 with ⟨rfl, _, _⟩
    have hSimLe : OracleLe
        (fun q => match evalProg O₁ p₂ [q] (polyBound c₂ q.length) with
          | some (r, _, _) => wordToBool r | none => false)
        (fun q => match evalProg O₂ p₂ [q] (polyBound c₂ q.length) with
          | some (r, _, _) => wordToBool r | none => false) := fun q hq => by
      obtain ⟨r1, sr1, qr1, hr1⟩ := hHalt₂ O₁ q; obtain ⟨r2, sr2, qr2, hr2⟩ := hHalt₂ O₂ q
      simp only [hr1] at hq; simp only [hr2]
      exact hMono₂ O₁ O₂ q r1 r2 sr1 sr2 qr1 qr2 hLe hr1 hr2 hq
    exact hMono₁ _ _ x out₁ out₂ t1 t2 q1 q2 hSimLe hp1 hp2 hAcc
  · obtain ⟨out', s', qs', h', s₁, qs₁, hev₁⟩ := hSim C x
    have hdet := evalProg_det h h'; simp only [Prod.mk.injEq] at hdet; rcases hdet with ⟨rfl, _, _⟩
    have hEqB : (fun q => match evalProg C p₂ [q] (polyBound c₂ q.length) with
        | some (r, _, _) => wordToBool r | none => false) = B := by
      funext q; obtain ⟨o₂, s₂, qs₂, hev₂⟩ := hHalt₂ C q; simp [hev₂, hDec₂ q o₂ s₂ qs₂ hev₂]
    rw [hEqB] at hev₁; exact hDec₁ x out s₁ qs₁ hev₁

/-- Contrapositive complementation of `≤_{pos}^p`: `A ≤_{pos}^p B → Aᶜ ≤_{pos}^p Bᶜ`. -/
theorem polyPosRed_compl {A B : Lang} (h : PolyPosRed A B) :
    PolyPosRed (compLang A) (compLang B) := by
  rcases h with ⟨p, c, hcl, hHalt, hMono, hDec⟩
  let qBody : WordProg := .unary .notBit (.oracleQuery (.var 0))
  have hclQ : closedAt 1 qBody = true := rfl
  let pInl : WordProg := inlineOracle qBody p
  let pComp : WordProg := .unary .notBit pInl
  have hclComp : closedAt 1 pComp = true := closedAt_inlineOracle hclQ 1 p hcl
  obtain ⟨cQmax, hcQmax⟩ := polyBound_add_le 0 c
  obtain ⟨cBq, hcBq⟩ := polyBound_add_le cQmax 10
  obtain ⟨cMul, hcMul⟩ := polyBound_mul_le c cBq
  obtain ⟨c2Mul, hc2Mul⟩ := polyBound_add_le cMul cMul
  obtain ⟨cTot1, hcTot1⟩ := polyBound_add_le c2Mul 0
  obtain ⟨cTot, hcTot⟩ := polyBound_add_le cTot1 6
  have hSim : ∀ (O : Lang) (x : Word), ∃ out s' qs',
      evalProg O pComp [x] (polyBound cTot x.length) = some ([!wordToBool out], s', qs') ∧
      ∃ s₁ qs₁, evalProg (compLang O) p [x] (polyBound c x.length) = some (out, s₁, qs₁) := by
    intro O x
    obtain ⟨out, s₁, qs₁, hev₁⟩ := hHalt (compLang O) x
    have hs₁ := evalProg_steps_le hev₁
    have hqMax : ∀ q ∈ qs₁, q.length ≤ polyBound cQmax x.length := fun q hq => by
      have hql := evalProg_query_length_le hev₁ q hq; simp only [envMaxLen, Nat.max_zero] at hql
      have := le_polyBound 0 x.length; have := hcQmax x.length; omega
    have hQ : ∀ q : Word, q.length ≤ polyBound cQmax x.length →
        ∃ sq qsq, sq ≤ polyBound cQmax x.length + 8 ∧
          evalProg O qBody [q] (polyBound cQmax x.length + 8) = some ([compLang O q], sq, qsq) := by
      intro q hq
      set Q := polyBound cQmax x.length + 8
      have h1 : Q = (Q - 1) + 1 := by omega
      have h2 : Q - 1 = (Q - 2) + 1 := by omega
      have h3 : Q - 2 = (Q - 3) + 1 := by omega
      have hvar : evalProg O (.var 0) [q] (Q - 2) = some (q, 1, []) := by
        rw [h3]; simp only [evalProg]; simp
      have hqr : evalProg O (.oracleQuery (.var 0)) [q] (Q - 1) =
          some ([O q], 1 + q.length + 2, [q]) := by
        rw [h2]; simp only [evalProg, hvar, List.nil_append,
          show 1 + q.length + 2 ≤ Q - 2 + 1 by omega, ↓reduceIte]
      refine ⟨1 + q.length + 2 + unaryCost [O q] + 1, [q], by unfold unaryCost; simp; omega, ?_⟩
      rw [h1]; dsimp only [qBody]; simp only [evalProg, hqr, evalUnary, unaryCost,
        wordToBool_singleton, List.length_singleton, compLang,
        show 1 + q.length + 2 + (1 + 1) + 1 ≤ Q - 1 + 1 by omega, ↓reduceIte]
    obtain ⟨s', qs', hs', hevInl⟩ := evalProg_inlineOracle hclQ hQ hev₁ hqMax
    have hlenOut := evalProg_length_le hevInl; simp only [envMaxLen, Nat.max_zero] at hlenOut
    have hBqLe : polyBound cQmax x.length + 8 + 2 ≤ polyBound cBq x.length := by
      have := hcBq x.length; have := const_le_polyBound 10 x.length; omega
    have hFuelInl : s₁ * (polyBound cQmax x.length + 8 + 2) ≤ polyBound cMul x.length :=
      (Nat.mul_le_mul hs₁ hBqLe).trans (hcMul x.length)
    have htotGe : polyBound cMul x.length + (x.length + polyBound cMul x.length) + 4 ≤
        polyBound cTot x.length := by
      have := hc2Mul x.length; have := hcTot1 x.length; have := hcTot x.length
      have := le_polyBound 0 x.length; have := const_le_polyBound 6 x.length; omega
    have hsp : polyBound cTot x.length = (polyBound cTot x.length - 1) + 1 := by
      have := polyBound_pos cTot x.length; omega
    refine ⟨out, s' + unaryCost out + 1, qs', ?_, s₁, qs₁, hev₁⟩
    dsimp only [pComp, pInl]; rw [hsp]
    simp only [evalProg, evalProg_fuel_mono (f₂ := polyBound cTot x.length - 1) (by omega) hevInl,
      evalUnary, show s' + unaryCost out + 1 ≤ polyBound cTot x.length - 1 + 1 by
        unfold unaryCost; omega, ↓reduceIte]
  refine ⟨pComp, cTot, hclComp, fun O x => let ⟨out, s', qs', h, _⟩ := hSim O x; ⟨_, s', qs', h⟩,
    fun O₁ O₂ x out₁ out₂ s₁ s₂ qs₁ qs₂ hLe h1 h2 hAcc => ?_, fun x out s qs h => ?_⟩
  · obtain ⟨o1, _, _, he1, t1, q1, hp1⟩ := hSim O₁ x
    obtain ⟨o2, _, _, he2, t2, q2, hp2⟩ := hSim O₂ x
    have hd1 := evalProg_det h1 he1; simp only [Prod.mk.injEq] at hd1; rcases hd1 with ⟨rfl, _, _⟩
    have hd2 := evalProg_det h2 he2; simp only [Prod.mk.injEq] at hd2; rcases hd2 with ⟨rfl, _, _⟩
    simp only [wordToBool_singleton, Bool.not_eq_true'] at hAcc ⊢
    cases h2b : wordToBool o2 with
    | false => rfl
    | true =>
        have hRev : OracleLe (compLang O₂) (compLang O₁) := fun q hq => by
          simp only [compLang, Bool.not_eq_true'] at hq ⊢
          cases h1q : O₁ q with
          | false => rfl
          | true => rw [hLe q h1q] at hq; cases hq
        have := hMono (compLang O₂) (compLang O₁) x o2 o1 t2 t1 q2 q1 hRev hp2 hp1 h2b
        rw [hAcc] at this; cases this
  · obtain ⟨o1, _, _, he1, t1, q1, hp1⟩ := hSim (compLang B) x
    have hd1 := evalProg_det h he1; simp only [Prod.mk.injEq] at hd1; rcases hd1 with ⟨rfl, _, _⟩
    rw [compLang_compLang] at hp1
    simp [compLang, hDec x o1 t1 q1 hp1]

/-- Reverse-prepend all elements of `decodeWordList enc1` onto encoded list `enc2`. -/
def revAppendWordList (enc1 enc2 : Word) : Word :=
  wordListFold (fun _ q acc => true :: pairWord q acc) [] (decodeWordList enc1) enc2

private theorem decodeWordList_revAppend_aux :
    ∀ (qs : List Word) (acc : Word) (r : Word),
      r ∈ decodeWordList (wordListFold (fun _ q a => true :: pairWord q a) [] qs acc) ↔
        r ∈ qs ∨ r ∈ decodeWordList acc
  | [], acc, r => by simp [wordListFold]
  | q :: qs, acc, r => by
      simp only [wordListFold, decodeWordList_revAppend_aux qs, decodeWordList_cons_true,
        fstWord_pairWord, sndWord_pairWord, List.mem_cons]
      tauto

/-- Membership specification of `revAppendWordList`. -/
theorem mem_decodeWordList_revAppend (enc1 enc2 r : Word) :
    r ∈ decodeWordList (revAppendWordList enc1 enc2) ↔
      r ∈ decodeWordList enc1 ∨ r ∈ decodeWordList enc2 :=
  decodeWordList_revAppend_aux (decodeWordList enc1) enc2 r

private theorem length_revAppend_aux :
    ∀ (qs : List Word) (acc : Word),
      (wordListFold (fun _ q a => true :: pairWord q a) [] qs acc).length ≤
        (encodeWordList qs).length + acc.length
  | [], acc => by simp [wordListFold, encodeWordList]
  | q :: qs, acc => by
      have ih := length_revAppend_aux qs (true :: pairWord q acc)
      simp only [wordListFold, encodeWordList, List.length_cons, pairWord_length] at ih ⊢
      omega

private theorem parseUnary_length_eq :
    ∀ {w tail : Word} {n : Nat}, parseUnary w = some (n, tail) → n + 1 + tail.length = w.length
  | [], _, _, h => by simp [parseUnary] at h
  | false :: rest, tail, n, h => by
      simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp; omega
  | true :: rest, tail, n, h => by
      simp only [parseUnary] at h
      cases h' : parseUnary rest with
      | none => rw [h'] at h; cases h
      | some p =>
          rw [h'] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih := parseUnary_length_eq h'
          simp only [List.length_cons]; omega

private theorem encodeWordList_prefix_length_le :
    ∀ {pref ws : List Word}, pref <+: ws → (encodeWordList pref).length ≤ (encodeWordList ws).length
  | [], _, _ => by simp [encodeWordList]
  | _ :: _, [], hp => by cases hp with | intro t ht => cases ht
  | a :: ps, b :: ws, hp => by
      rcases List.cons_prefix_cons.mp hp with ⟨rfl, htl⟩
      have ih := encodeWordList_prefix_length_le htl
      simp only [encodeWordList, List.length_cons, pairWord_length]; omega

private theorem encodeWordList_decode_length_le (enc : Word) :
    (encodeWordList (decodeWordList enc)).length ≤ 2 * enc.length := by
  match enc with
  | [] => simp [encodeWordList]
  | false :: _ => simp [encodeWordList]
  | true :: rest =>
      have : (sndWord rest).length < (true :: rest).length := by
        have := sndWord_length_le rest; simp only [List.length_cons]; omega
      rw [decodeWordList_cons_true, encodeWordList]
      have ih := encodeWordList_decode_length_le (sndWord rest)
      have hpr : 2 * (fstWord rest).length + 2 * (sndWord rest).length + 2 ≤
          2 * (rest.length + 1) := by
        unfold fstWord sndWord
        cases hp : parseUnary rest with
        | none => simp
        | some p =>
            rcases p with ⟨n, tail⟩
            have heq := parseUnary_length_eq hp
            simp only [List.length_take, List.length_drop]
            omega
      simp only [List.length_cons, pairWord_length]; omega
termination_by enc.length

private theorem polyFn_revAppendWordList :
    PolyFn (fun p => revAppendWordList (fstWord p) (sndWord p)) := by
  have hIndep : ∀ (p : Word) (qs : List Word) (acc : Word),
      wordListFold (fun _ q a => true :: pairWord q a) p qs acc =
        wordListFold (fun _ q a => true :: pairWord q a) [] qs acc := by
    intro p qs; induction qs with
    | nil => intro _; rfl
    | cons q qs ih => intro acc; simp only [wordListFold]; exact ih _
  have hFold := polyFn_wordListFold (cAcc := 4) (polyFn_fst polyFn_id) (polyFn_snd polyFn_id)
    (polyFn_consTrue (polyFn_pair (polyFn_fst (polyFn_snd polyFn_id))
      (polyFn_snd (polyFn_snd polyFn_id))))
    fun p pref hpref => by
      rw [hIndep]
      have h1 := length_revAppend_aux pref (sndWord p)
      have h2 := (encodeWordList_prefix_length_le hpref).trans
        (encodeWordList_decode_length_le (fstWord p))
      have hf := fstWord_length_le p; have hs := sndWord_length_le p
      have h4 := polyBound_ge_linear 4 p.length
      omega
  exact polyFn_of_eq hFold fun p => hIndep p _ _

private theorem wordListFold_revAppend_mem (Q₂ : Word → Word) :
    ∀ (qs : List Word) (acc r : Word),
      r ∈ decodeWordList (wordListFold (fun _ q a => revAppendWordList (Q₂ q) a) [] qs acc) ↔
        (∃ q ∈ qs, r ∈ decodeWordList (Q₂ q)) ∨ r ∈ decodeWordList acc
  | [], acc, r => by simp [wordListFold]
  | q :: qs, acc, r => by
      simp only [wordListFold, wordListFold_revAppend_mem Q₂ qs, mem_decodeWordList_revAppend,
        List.mem_cons]
      constructor
      · rintro (⟨q', hq', hr⟩ | hr | hr)
        · exact Or.inl ⟨q', Or.inr hq', hr⟩
        · exact Or.inl ⟨q, Or.inl rfl, hr⟩
        · exact Or.inr hr
      · rintro (⟨q', rfl | hq', hr⟩ | hr)
        · exact Or.inr (Or.inl hr)
        · exact Or.inl ⟨q', hq', hr⟩
        · exact Or.inr (Or.inr hr)

private theorem wordListFold_revAppend_len (Q₂ : Word → Word) (M : Nat) :
    ∀ (qs : List Word) (acc : Word), (∀ q ∈ qs, (Q₂ q).length ≤ M) →
      (wordListFold (fun _ q a => revAppendWordList (Q₂ q) a) [] qs acc).length ≤
        qs.length * (2 * M) + acc.length
  | [], acc, _ => by simp [wordListFold]
  | q :: qs, acc, hM => by
      have ih := wordListFold_revAppend_len Q₂ M qs (revAppendWordList (Q₂ q) acc)
        (fun u hu => hM u (List.mem_cons_of_mem _ hu))
      have h1 : (revAppendWordList (Q₂ q) acc).length ≤
          (encodeWordList (decodeWordList (Q₂ q))).length + acc.length :=
        length_revAppend_aux (decodeWordList (Q₂ q)) acc
      have h2 := encodeWordList_decode_length_le (Q₂ q)
      have hq := hM q (List.mem_cons_self ..)
      have hmul : (qs.length + 1) * (2 * M) = qs.length * (2 * M) + 2 * M := by ring
      simp only [wordListFold, List.length_cons, hmul]
      change (wordListFold (fun _ q a => revAppendWordList (Q₂ q) a) [] qs
        (revAppendWordList (Q₂ q) acc)).length ≤ _
      omega

/-- Transitivity of `≤_c^p`. -/
theorem polyConjRed_trans {A B C : Lang} (hAB : PolyConjRed A B) (hBC : PolyConjRed B C) :
    PolyConjRed A C := by
  rcases hAB with ⟨Q₁, hQ₁, h1⟩; rcases hBC with ⟨Q₂, hQ₂, h2⟩
  obtain ⟨cQ1, hcQ1⟩ := polyFn_length_bound hQ₁
  obtain ⟨cQ2, hcQ2⟩ := polyFn_length_bound hQ₂
  obtain ⟨cQ2m, hcQ2m⟩ := polyBound_comp_le cQ2 cQ1
  obtain ⟨c2Q2, hc2Q2⟩ := polyBound_add_le cQ2m cQ2m
  obtain ⟨cAcc, hcAcc⟩ := polyBound_mul_le cQ1 c2Q2
  let fStep : Word → Word → Word → Word := fun _ q acc => revAppendWordList (Q₂ q) acc
  have hfStep : PolyFn (fun z => fStep (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
    polyFn_of_eq (polyFn_comp polyFn_revAppendWordList
      (polyFn_pair (polyFn_comp hQ₂ (polyFn_fst (polyFn_snd polyFn_id)))
        (polyFn_snd (polyFn_snd polyFn_id))))
      (fun _ => by simp [fStep])
  have hIndepF : ∀ (x : Word) (qs : List Word) (acc : Word),
      wordListFold fStep x qs acc = wordListFold fStep [] qs acc := by
    intro x qs; induction qs with
    | nil => intro _; rfl
    | cons q qs ih => intro acc; simp only [wordListFold, fStep]; exact ih _
  let Qcomp : Word → Word := fun x =>
    wordListFold fStep [] (decodeWordList (Q₁ x)) []
  have hQcomp : PolyFn Qcomp := by
    have hF := polyFn_wordListFold (cAcc := cAcc) hQ₁ (polyFn_const []) hfStep
      fun x pref hpref => by
        rw [hIndepF]
        have hEach : ∀ q ∈ pref, (Q₂ q).length ≤ polyBound cQ2m x.length := fun q hq => by
          have hmem : q ∈ decodeWordList (Q₁ x) := hpref.subset hq
          have hql := (mem_decodeWordList_length_le _ q hmem).trans (hcQ1 x)
          exact (hcQ2 q).trans ((polyBound_mono_n cQ2 hql).trans (hcQ2m x.length))
        have hlen := wordListFold_revAppend_len Q₂ (polyBound cQ2m x.length) pref [] hEach
        have hpl : pref.length ≤ polyBound cQ1 x.length :=
          hpref.length_le.trans ((decodeWordList_length_le _).trans (hcQ1 x))
        have h2 : 2 * polyBound cQ2m x.length ≤ polyBound c2Q2 x.length := by
          have := hc2Q2 x.length; omega
        simp only [List.length_nil, Nat.add_zero] at hlen
        exact hlen.trans ((Nat.mul_le_mul hpl h2).trans (hcAcc x.length))
    exact polyFn_of_eq hF fun x => hIndepF x _ _
  refine ⟨Qcomp, hQcomp, fun x => ?_⟩
  rw [h1 x]
  simp only [Qcomp, fStep, wordListFold_revAppend_mem, decodeWordList_nil, List.not_mem_nil,
    or_false]
  constructor
  · intro hAll r hr
    rcases hr with ⟨q, hq, hrq⟩
    exact (h2 q).mp (hAll q hq) r hrq
  · intro hAll q hq
    exact (h2 q).mpr fun r hr => hAll r ⟨q, hq, hr⟩

/-- Transitivity of `≤_e^p` (Selman 1978): polynomial-time enumeration reducibility is a preorder. -/
theorem polyEnumRed_trans {A B C : Lang} (hAB : PolyEnumRed A B) (hBC : PolyEnumRed B C) :
    PolyEnumRed A C := by
  rcases hAB with ⟨E₁, h1⟩; rcases hBC with ⟨E₂, h2⟩
  obtain ⟨cQ1, hcQ1⟩ := polyFn_length_bound E₁.queries_poly
  obtain ⟨cQ2, hcQ2⟩ := polyFn_length_bound E₂.queries_poly
  obtain ⟨cPr1, hcPr1⟩ := polyBound_add_le 0 E₁.bound
  obtain ⟨cPr2, hcPr2⟩ := polyBound_add_le cPr1 cPr1
  obtain ⟨cPr3, hcPr3⟩ := polyBound_add_le cPr2 cPr1
  obtain ⟨cPr, hcPr⟩ := polyBound_add_le cPr3 2
  obtain ⟨cQ1m, hcQ1m⟩ := polyBound_comp_le cQ1 cPr
  obtain ⟨cBw, hcBw⟩ := polyBound_comp_le E₂.bound cQ1m
  obtain ⟨c2Bw, hc2Bw⟩ := polyBound_add_le cBw cBw
  obtain ⟨c2Bw2, hc2Bw2⟩ := polyBound_add_le c2Bw 2
  obtain ⟨cUs, hcUs⟩ := polyBound_mul_le cQ1m c2Bw2
  obtain ⟨cU1, hcU1⟩ := polyBound_add_le E₁.bound cUs
  obtain ⟨cU2, hcU2⟩ := polyBound_add_le cU1 cU1
  obtain ⟨cU3, hcU3⟩ := polyBound_add_le cU2 cU1
  obtain ⟨cU, hcU⟩ := polyBound_add_le cU3 2
  -- Witness-list verifier step over `decodeWordList (E₁.queries (x, w₁))`
  let stepChk : Word → Word → Word → Word := fun _ q st =>
    let ok := wordToBool (fstWord st)
    let remUs := sndWord st
    if wordToBool remUs then
      let body := evalUnary .tail remUs
      let vi := (fstWord body).take (polyBound E₂.bound q.length)
      pairWord [ok && wordToBool (E₂.verify (pairWord q vi))] (sndWord body)
    else pairWord [false] []
  have hStepChkPoly : PolyFn (fun z =>
      stepChk (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    let gQ := fun z => fstWord (sndWord z)
    let gSt := fun z => sndWord (sndWord z)
    let gOk := fun z => fstWord (gSt z)
    let gRem := fun z => sndWord (gSt z)
    let gBody := fun z => evalUnary .tail (gRem z)
    have hQ : PolyFn gQ := polyFn_fst (polyFn_snd polyFn_id)
    have hSt : PolyFn gSt := polyFn_snd (polyFn_snd polyFn_id)
    have hOk : PolyFn gOk := polyFn_fst hSt
    have hRem : PolyFn gRem := polyFn_snd hSt
    have hBody : PolyFn gBody := polyFn_tail hRem
    have hVi : PolyFn (fun z => (fstWord (gBody z)).take (polyBound E₂.bound (gQ z).length)) :=
      polyFn_takeBound E₂.bound hQ (polyFn_fst hBody)
    have hV2 : PolyFn (fun z => E₂.verify (pairWord (gQ z)
        ((fstWord (gBody z)).take (polyBound E₂.bound (gQ z).length)))) :=
      polyFn_comp E₂.verify_poly (polyFn_pair hQ hVi)
    exact polyFn_of_eq
      (polyFn_ite hRem (polyFn_pair (polyFn_andBit hOk hV2) (polyFn_snd hBody))
        (polyFn_const (pairWord [false] [])))
      (fun _ => rfl)
  -- Query-set collector step over `decodeWordList (E₁.queries (x, w₁))`
  let stepCol : Word → Word → Word → Word := fun _ q st =>
    let accQ := fstWord st
    let remUs := sndWord st
    if wordToBool remUs then
      let body := evalUnary .tail remUs
      let vi := (fstWord body).take (polyBound E₂.bound q.length)
      pairWord (revAppendWordList (E₂.queries (pairWord q vi)) accQ) (sndWord body)
    else st
  have hStepColPoly : PolyFn (fun z =>
      stepCol (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    let gQ := fun z => fstWord (sndWord z)
    let gSt := fun z => sndWord (sndWord z)
    let gAcc := fun z => fstWord (gSt z)
    let gRem := fun z => sndWord (gSt z)
    let gBody := fun z => evalUnary .tail (gRem z)
    have hQ : PolyFn gQ := polyFn_fst (polyFn_snd polyFn_id)
    have hSt : PolyFn gSt := polyFn_snd (polyFn_snd polyFn_id)
    have hAcc : PolyFn gAcc := polyFn_fst hSt
    have hRem : PolyFn gRem := polyFn_snd hSt
    have hBody : PolyFn gBody := polyFn_tail hRem
    have hVi : PolyFn (fun z => (fstWord (gBody z)).take (polyBound E₂.bound (gQ z).length)) :=
      polyFn_takeBound E₂.bound hQ (polyFn_fst hBody)
    have hEm : PolyFn (fun z => E₂.queries (pairWord (gQ z)
        ((fstWord (gBody z)).take (polyBound E₂.bound (gQ z).length)))) :=
      polyFn_comp E₂.queries_poly (polyFn_pair hQ hVi)
    have hRev : PolyFn (fun z => revAppendWordList
        (E₂.queries (pairWord (gQ z) ((fstWord (gBody z)).take (polyBound E₂.bound (gQ z).length))))
        (gAcc z)) :=
      polyFn_of_eq (polyFn_comp polyFn_revAppendWordList (polyFn_pair hEm hAcc))
        (fun _ => by simp)
    exact polyFn_of_eq (polyFn_ite hRem (polyFn_pair hRev (polyFn_snd hBody)) hSt) (fun _ => rfl)
  have hChkLen : ∀ pr qs ok remUs,
      (wordListFold stepChk pr qs (pairWord [ok] remUs)).length ≤ remUs.length + 3 := by
    intro pr qs; induction qs with
    | nil => intro ok remUs; simp only [wordListFold, pairWord_length, List.length_singleton]; omega
    | cons q qs ih =>
        intro ok remUs
        rw [wordListFold]
        cases remUs with
        | nil =>
            have hst : stepChk pr q (pairWord [ok] []) = pairWord [false] [] := by
              simp [stepChk, wordToBool]
            rw [hst]; exact (ih false []).trans (by simp)
        | cons c rest =>
            cases c with
            | false =>
                have hst : stepChk pr q (pairWord [ok] (false :: rest)) = pairWord [false] [] := by
                  simp [stepChk, wordToBool]
                rw [hst]; exact (ih false []).trans (by simp)
            | true =>
                let ok' := ok && wordToBool (E₂.verify (pairWord q
                  ((fstWord rest).take (polyBound E₂.bound q.length))))
                have hst : stepChk pr q (pairWord [ok] (true :: rest)) =
                    pairWord [ok'] (sndWord rest) := by
                  simp [stepChk, ok', wordToBool, evalUnary]
                rw [hst]
                have h := ih ok' (sndWord rest); have hsnd := sndWord_length_le rest
                simp only [List.length_cons]; omega
  have hColBound : ∀ pr (M : Nat) (qs : List Word) (accQ remUs : Word),
      (∀ q ∈ qs, q.length ≤ M) →
      (wordListFold stepCol pr qs (pairWord accQ remUs)).length ≤
        2 * (accQ.length + qs.length * (2 * polyBound cQ2 (2 * M + 1 + polyBound E₂.bound M))) +
          1 + remUs.length := by
    intro pr M qs
    induction qs with
    | nil =>
        intro accQ remUs _; simp only [wordListFold, pairWord_length, List.length_nil, Nat.zero_mul,
          Nat.add_zero]; omega
    | cons q qs ih =>
        intro accQ remUs hM
        rw [wordListFold]
        set B := 2 * polyBound cQ2 (2 * M + 1 + polyBound E₂.bound M)
        have hmul : (qs.length + 1) * B = qs.length * B + B := by ring
        cases remUs with
        | nil =>
            have hst : stepCol pr q (pairWord accQ []) = pairWord accQ [] := by
              simp [stepCol, wordToBool]
            rw [hst]
            have h := ih accQ [] (fun u hu => hM u (List.mem_cons_of_mem _ hu))
            simp only [List.length_cons, hmul] at h ⊢; omega
        | cons c rest =>
            cases c with
            | false =>
                have hst : stepCol pr q (pairWord accQ (false :: rest)) =
                    pairWord accQ (false :: rest) := by
                  simp [stepCol, wordToBool]
                rw [hst]
                have h := ih accQ (false :: rest) (fun u hu => hM u (List.mem_cons_of_mem _ hu))
                simp only [List.length_cons, hmul] at h ⊢; omega
            | true =>
                let vi := (fstWord rest).take (polyBound E₂.bound q.length)
                have hst : stepCol pr q (pairWord accQ (true :: rest)) =
                    pairWord (revAppendWordList (E₂.queries (pairWord q vi)) accQ) (sndWord rest) := by
                  simp [stepCol, vi, wordToBool, evalUnary]
                rw [hst]
                have hqM : q.length ≤ M := hM q (List.mem_cons_self ..)
                have hviLe : vi.length ≤ polyBound E₂.bound M :=
                  (List.length_take_le _ _).trans (polyBound_mono_n E₂.bound hqM)
                have hprLe : (pairWord q vi).length ≤ 2 * M + 1 + polyBound E₂.bound M := by
                  simp only [pairWord_length]; omega
                have heLe : (E₂.queries (pairWord q vi)).length ≤
                    polyBound cQ2 (2 * M + 1 + polyBound E₂.bound M) :=
                  (hcQ2 _).trans (polyBound_mono_n cQ2 hprLe)
                have hrevLe : (revAppendWordList (E₂.queries (pairWord q vi)) accQ).length ≤
                    B + accQ.length := by
                  have h1 : (revAppendWordList (E₂.queries (pairWord q vi)) accQ).length ≤
                      (encodeWordList (decodeWordList (E₂.queries (pairWord q vi)))).length +
                        accQ.length :=
                    length_revAppend_aux (decodeWordList (E₂.queries (pairWord q vi))) accQ
                  have h2 := encodeWordList_decode_length_le (E₂.queries (pairWord q vi))
                  omega
                have hsnd := sndWord_length_le rest
                have h := ih (revAppendWordList (E₂.queries (pairWord q vi)) accQ) (sndWord rest)
                  (fun u hu => hM u (List.mem_cons_of_mem _ hu))
                simp only [List.length_cons, hmul] at h ⊢; omega
  have hChkFalse : ∀ pr qs remUs,
      wordToBool (fstWord (wordListFold stepChk pr qs (pairWord [false] remUs))) = false := by
    intro pr qs; induction qs with
    | nil => intro remUs; simp [wordListFold]
    | cons q qs ih =>
        intro remUs; rw [wordListFold]
        cases remUs with
        | nil =>
            have hst : stepChk pr q (pairWord [false] []) = pairWord [false] [] := by
              simp [stepChk, wordToBool]
            rw [hst]; exact ih []
        | cons c rest =>
            cases c with
            | false =>
                have hst : stepChk pr q (pairWord [false] (false :: rest)) = pairWord [false] [] := by
                  simp [stepChk, wordToBool]
                rw [hst]; exact ih []
            | true =>
                have hst : stepChk pr q (pairWord [false] (true :: rest)) =
                    pairWord [false] (sndWord rest) := by
                  simp [stepChk, wordToBool, evalUnary]
                rw [hst]; exact ih (sndWord rest)
  have hSound : ∀ pr qs ok accQ remUs,
      wordToBool (fstWord (wordListFold stepChk pr qs (pairWord [ok] remUs))) = true →
      (∀ r ∈ decodeWordList (fstWord (wordListFold stepCol pr qs (pairWord accQ remUs))),
        C r = true) →
      ok = true ∧ (∀ r ∈ decodeWordList accQ, C r = true) ∧ ∀ q ∈ qs, B q = true := by
    intro pr qs
    induction qs with
    | nil =>
        intro ok accQ remUs hOk hC
        simp only [wordListFold, fstWord_pairWord, wordToBool_singleton] at hOk hC
        exact ⟨hOk, hC, by simp⟩
    | cons q qs ih =>
        intro ok accQ remUs hOk hC
        rw [wordListFold] at hOk hC
        cases remUs with
        | nil =>
            have hst : stepChk pr q (pairWord [ok] []) = pairWord [false] [] := by
              simp [stepChk, wordToBool]
            rw [hst, hChkFalse] at hOk; cases hOk
        | cons c rest =>
            cases c with
            | false =>
                have hst : stepChk pr q (pairWord [ok] (false :: rest)) = pairWord [false] [] := by
                  simp [stepChk, wordToBool]
                rw [hst, hChkFalse] at hOk; cases hOk
            | true =>
                let vi := (fstWord rest).take (polyBound E₂.bound q.length)
                let ok' := ok && wordToBool (E₂.verify (pairWord q vi))
                have hst1 : stepChk pr q (pairWord [ok] (true :: rest)) =
                    pairWord [ok'] (sndWord rest) := by
                  simp [stepChk, ok', vi, wordToBool, evalUnary]
                have hst2 : stepCol pr q (pairWord accQ (true :: rest)) =
                    pairWord (revAppendWordList (E₂.queries (pairWord q vi)) accQ) (sndWord rest) := by
                  simp [stepCol, vi, wordToBool, evalUnary]
                rw [hst1] at hOk; rw [hst2] at hC
                obtain ⟨h1, hAccC, htlB⟩ := ih ok' _ (sndWord rest) hOk hC
                simp only [ok', Bool.and_eq_true] at h1
                refine ⟨h1.1, fun r hr => hAccC r ((mem_decodeWordList_revAppend _ _ r).mpr (Or.inr hr)),
                  fun q' hq' => ?_⟩
                rcases List.mem_cons.mp hq' with rfl | hmem
                · exact (h2 q').mpr ⟨vi, List.length_take_le _ _,
                    h1.2, fun r hr => hAccC r ((mem_decodeWordList_revAppend _ _ r).mpr (Or.inl hr))⟩
                · exact htlB q' hmem
  have hComplete : ∀ pr (qs : List Word) (accQ : Word),
      (∀ q ∈ qs, B q = true) → (∀ r ∈ decodeWordList accQ, C r = true) →
      ∃ us : List Word, us.length = qs.length ∧
        (∀ u ∈ us, ∃ q ∈ qs, u.length ≤ polyBound E₂.bound q.length) ∧
        wordToBool (fstWord (wordListFold stepChk pr qs
          (pairWord [true] (encodeWordList us)))) = true ∧
        ∀ r ∈ decodeWordList (fstWord (wordListFold stepCol pr qs
          (pairWord accQ (encodeWordList us)))), C r = true := by
    intro pr qs
    induction qs with
    | nil =>
        intro accQ _ hAccC
        exact ⟨[], rfl, by simp, by simp [wordListFold], by simpa [wordListFold] using hAccC⟩
    | cons q qs ih =>
        intro accQ hB hAccC
        obtain ⟨v, hvLen, hvOk, hvC⟩ := (h2 q).mp (hB q (List.mem_cons_self ..))
        let accQ' := revAppendWordList (E₂.queries (pairWord q v)) accQ
        have hAccC' : ∀ r ∈ decodeWordList accQ', C r = true := fun r hr => by
          rcases (mem_decodeWordList_revAppend _ _ r).mp hr with h1 | h2
          · exact hvC r h1
          · exact hAccC r h2
        obtain ⟨us, husLen, husBd, husOk, husC⟩ :=
          ih accQ' (fun q' hq' => hB q' (List.mem_cons_of_mem _ hq')) hAccC'
        refine ⟨v :: us, by simp [husLen], fun u hu => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact ⟨q, List.mem_cons_self .., hvLen⟩
          · obtain ⟨q', hq', huq'⟩ := husBd u hu'
            exact ⟨q', List.mem_cons_of_mem _ hq', huq'⟩
        · have hstepChk : stepChk pr q (pairWord [true] (encodeWordList (v :: us))) =
              pairWord [true] (encodeWordList us) := by
            simp only [stepChk, encodeWordList, fstWord_pairWord, sndWord_pairWord,
              wordToBool_singleton, show wordToBool (true :: pairWord v (encodeWordList us)) = true
                from rfl, ↓reduceIte, evalUnary, Bool.true_and,
              List.take_of_length_le hvLen, hvOk]
          rw [wordListFold, hstepChk]
          exact husOk
        · have hstepCol : stepCol pr q (pairWord accQ (encodeWordList (v :: us))) =
              pairWord accQ' (encodeWordList us) := by
            simp only [stepCol, encodeWordList, fstWord_pairWord, sndWord_pairWord,
              show wordToBool (true :: pairWord v (encodeWordList us)) = true from rfl,
              ↓reduceIte, evalUnary, List.take_of_length_le hvLen, accQ']
          rw [wordListFold, hstepCol]
          exact husC
  let getW1 : Word → Word := fun pr =>
    (fstWord (sndWord pr)).take (polyBound E₁.bound (fstWord pr).length)
  have hGetW1 : PolyFn getW1 :=
    polyFn_takeBound E₁.bound (polyFn_fst polyFn_id) (polyFn_fst (polyFn_snd polyFn_id))
  let getXW1 : Word → Word := fun pr => pairWord (fstWord pr) (getW1 pr)
  have hGetXW1 : PolyFn getXW1 := polyFn_pair (polyFn_fst polyFn_id) hGetW1
  obtain ⟨cXW, hcXW⟩ := polyFn_length_bound hGetXW1
  obtain ⟨cQm, hcQm⟩ := polyBound_comp_le cQ1 cXW
  obtain ⟨cE2m, hcE2m⟩ := polyBound_comp_le E₂.bound cQm
  obtain ⟨c2Qm, hc2Qm⟩ := polyBound_add_le cQm cQm
  obtain ⟨cArg1, hcArg1⟩ := polyBound_add_le c2Qm cE2m
  obtain ⟨cArg, hcArg⟩ := polyBound_add_le cArg1 2
  obtain ⟨cQ2m, hcQ2m⟩ := polyBound_comp_le cQ2 cArg
  obtain ⟨c2Q2, hc2Q2⟩ := polyBound_add_le cQ2m cQ2m
  obtain ⟨cMul, hcMul⟩ := polyBound_mul_le cQm c2Q2
  obtain ⟨c2Mul, hc2Mul⟩ := polyBound_add_le cMul cMul
  obtain ⟨cCol1, hcCol1⟩ := polyBound_add_le c2Mul 0
  obtain ⟨cColAcc, hcColAcc⟩ := polyBound_add_le cCol1 4
  let runChk : Word → Word := fun pr =>
    wordListFold stepChk pr (decodeWordList (E₁.queries (getXW1 pr)))
      (pairWord [true] (sndWord (sndWord pr)))
  have hRunChk : PolyFn runChk :=
    polyFn_wordListFold (cAcc := 4) (polyFn_comp E₁.queries_poly hGetXW1)
      (polyFn_pair (polyFn_const [true]) (polyFn_snd (polyFn_snd polyFn_id))) hStepChkPoly
      fun pr pref _ => by
        have h1 := hChkLen pr pref true (sndWord (sndWord pr))
        have h2 := (sndWord_length_le _).trans (sndWord_length_le pr)
        have h3 := polyBound_ge_linear 4 pr.length
        omega
  let runCol : Word → Word := fun pr =>
    wordListFold stepCol pr (decodeWordList (E₁.queries (getXW1 pr)))
      (pairWord [] (sndWord (sndWord pr)))
  have hRunCol : PolyFn runCol :=
    polyFn_wordListFold (cAcc := cColAcc) (polyFn_comp E₁.queries_poly hGetXW1)
      (polyFn_pair (polyFn_const []) (polyFn_snd (polyFn_snd polyFn_id))) hStepColPoly
      fun pr pref hpref => by
        have hqLe : (E₁.queries (getXW1 pr)).length ≤ polyBound cQm pr.length :=
          (hcQ1 _).trans ((polyBound_mono_n cQ1 (hcXW pr)).trans (hcQm pr.length))
        have hEach : ∀ q ∈ pref, q.length ≤ polyBound cQm pr.length := fun q hq =>
          (mem_decodeWordList_length_le _ q (hpref.subset hq)).trans hqLe
        have hbd := hColBound pr (polyBound cQm pr.length) pref [] (sndWord (sndWord pr)) hEach
        have hpl : pref.length ≤ polyBound cQm pr.length :=
          hpref.length_le.trans ((decodeWordList_length_le _).trans hqLe)
        have harg : 2 * polyBound cQm pr.length + 1 + polyBound E₂.bound (polyBound cQm pr.length) ≤
            polyBound cArg pr.length := by
          have := hc2Qm pr.length; have := hcE2m pr.length; have := hcArg1 pr.length
          have := hcArg pr.length; have := const_le_polyBound 2 pr.length; omega
        have hq2 : 2 * polyBound cQ2 (2 * polyBound cQm pr.length + 1 +
            polyBound E₂.bound (polyBound cQm pr.length)) ≤ polyBound c2Q2 pr.length := by
          have h := (polyBound_mono_n cQ2 harg).trans (hcQ2m pr.length)
          have := hc2Q2 pr.length; omega
        have hmul : pref.length * (2 * polyBound cQ2 (2 * polyBound cQm pr.length + 1 +
            polyBound E₂.bound (polyBound cQm pr.length))) ≤ polyBound cMul pr.length :=
          (Nat.mul_le_mul hpl hq2).trans (hcMul pr.length)
        have hrem : (sndWord (sndWord pr)).length ≤ pr.length :=
          (sndWord_length_le _).trans (sndWord_length_le pr)
        have := le_polyBound 0 pr.length; have := hc2Mul pr.length
        have := hcCol1 pr.length; have := hcColAcc pr.length
        have := const_le_polyBound 4 pr.length
        simp only [List.length_nil, Nat.zero_add] at hbd; omega
  let Ecomp : PolyEnumOp :=
    { verify := fun pr => [wordToBool (E₁.verify (getXW1 pr)) && wordToBool (fstWord (runChk pr))]
      queries := fun pr => fstWord (runCol pr)
      bound := cU
      verify_poly := polyFn_andBit (polyFn_comp E₁.verify_poly hGetXW1) (polyFn_fst hRunChk)
      queries_poly := polyFn_fst hRunCol }
  refine ⟨Ecomp, fun x => ?_⟩
  rw [h1 x]; unfold evalEnumOp
  constructor
  · rintro ⟨w₁, hw1Len, hV1, hQsB⟩
    obtain ⟨us, husLen, husBd, husOk, husC⟩ :=
      hComplete (pairWord x (pairWord w₁ [])) (decodeWordList (E₁.queries (pairWord x w₁))) []
        hQsB (by simp)
    have hprLe : (pairWord x w₁).length ≤ polyBound cPr x.length := by
      simp only [pairWord_length]
      have := le_polyBound 0 x.length; have := hcPr1 x.length; have := hcPr2 x.length
      have := hcPr3 x.length; have := hcPr x.length; have := const_le_polyBound 2 x.length; omega
    have hqEncLe : (E₁.queries (pairWord x w₁)).length ≤ polyBound cQ1m x.length :=
      (hcQ1 _).trans ((polyBound_mono_n cQ1 hprLe).trans (hcQ1m x.length))
    have husEncLe : (encodeWordList us).length ≤ polyBound cUs x.length := by
      have hEach : ∀ u ∈ us, u.length ≤ polyBound cBw x.length := fun u hu => by
        obtain ⟨q, hq, huq⟩ := husBd u hu
        have hqlen := (mem_decodeWordList_length_le _ q hq).trans hqEncLe
        exact huq.trans ((polyBound_mono_n E₂.bound hqlen).trans (hcBw x.length))
      have henc := encodeWordList_length_le (polyBound cBw x.length) us hEach
      have hlenUs : us.length ≤ polyBound cQ1m x.length := by
        rw [husLen]; exact (decodeWordList_length_le _).trans hqEncLe
      have hbd2 : 2 * polyBound cBw x.length + 2 ≤ polyBound c2Bw2 x.length := by
        have := hc2Bw x.length; have := hc2Bw2 x.length
        have := const_le_polyBound 2 x.length; omega
      exact henc.trans ((Nat.mul_le_mul hlenUs hbd2).trans (hcUs x.length))
    refine ⟨pairWord w₁ (encodeWordList us), ?_, ?_, ?_⟩
    · simp only [Ecomp, pairWord_length]
      have := hcU1 x.length; have := hcU2 x.length; have := hcU3 x.length
      have := hcU x.length; have := const_le_polyBound 2 x.length; omega
    · have htk : w₁.take (polyBound E₁.bound x.length) = w₁ := List.take_of_length_le hw1Len
      have hIndep : ∀ qs st,
          wordListFold stepChk (pairWord x (pairWord w₁ (encodeWordList us))) qs st =
            wordListFold stepChk (pairWord x (pairWord w₁ [])) qs st := by
        intro qs; induction qs with
        | nil => intro _; rfl
        | cons q qs ih => intro st; simp only [wordListFold, stepChk]; exact ih _
      simp only [Ecomp, getXW1, getW1, runChk, fstWord_pairWord, sndWord_pairWord, htk,
        wordToBool_singleton, Bool.and_eq_true, hIndep]
      exact ⟨hV1, husOk⟩
    · have htk : w₁.take (polyBound E₁.bound x.length) = w₁ := List.take_of_length_le hw1Len
      have hIndep : ∀ qs st,
          wordListFold stepCol (pairWord x (pairWord w₁ (encodeWordList us))) qs st =
            wordListFold stepCol (pairWord x (pairWord w₁ [])) qs st := by
        intro qs; induction qs with
        | nil => intro _; rfl
        | cons q qs ih => intro st; simp only [wordListFold, stepCol]; exact ih _
      simp only [Ecomp, getXW1, getW1, runCol, fstWord_pairWord, sndWord_pairWord, htk, hIndep]
      exact husC
  · rintro ⟨u, _, hacc, hC⟩
    simp only [Ecomp, getXW1, getW1, runChk, runCol, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton, Bool.and_eq_true] at hacc hC
    refine ⟨(fstWord u).take (polyBound E₁.bound x.length), by simp, hacc.1,
      (hSound _ _ true [] _ hacc.2 hC).2.2⟩

/-! ## Section 3: Class Closures & Exact `≤_e^p` Characterization of `NP` -/

/-- `P` is closed downward under polynomial-time Turing reducibility `≤_T^p`. -/
theorem inP_closed_downward_under_turing {A B : Lang} (hRed : PolyTuringRed A B) (hB : InP B) :
    InP A := by
  rcases hRed with ⟨p₁, c₁, hcl₁, hHalt₁, hDec₁⟩
  rcases hB with ⟨fB, ⟨p₂, c₂, hof₂, hcl₂, hev₂⟩, hDecB⟩
  let qBody : WordProg := .ite p₂ (.const [true]) (.const [false])
  have hofQ : oracleFree qBody = true := by simp [qBody, oracleFree, hof₂]
  have hclQ : closedAt 1 qBody = true := by simp [qBody, closedAt, hcl₂]
  let pComp : WordProg := inlineOracle qBody p₁
  have hofComp : oracleFree pComp = true := oracleFree_inlineOracle hofQ p₁
  have hclComp : closedAt 1 pComp = true := closedAt_inlineOracle hclQ 1 p₁ hcl₁
  obtain ⟨cQmax, hcQmax⟩ := polyBound_add_le 0 c₁
  obtain ⟨cBq1, hcBq1⟩ := polyBound_comp_le c₂ cQmax
  obtain ⟨cBq, hcBq⟩ := polyBound_add_le cBq1 6
  obtain ⟨cTot, hcTot⟩ := polyBound_mul_le c₁ cBq
  let fA : Word → Word := fun x =>
    match evalProg emptyOracle pComp [x] (polyBound cTot x.length) with
    | some (out, _, _) => out
    | none => []
  have hEval : ∀ x : Word, ∃ out s,
      evalProg emptyOracle pComp [x] (polyBound cTot x.length) = some (out, s, []) ∧
      wordToBool out = A x := by
    intro x
    obtain ⟨out, s₁, qs₁, hev₁⟩ := hHalt₁ B x
    have hs₁ := evalProg_steps_le hev₁
    have hqMax : ∀ q ∈ qs₁, q.length ≤ polyBound cQmax x.length := fun q hq => by
      have hql := evalProg_query_length_le hev₁ q hq; simp only [envMaxLen, Nat.max_zero] at hql
      have := le_polyBound 0 x.length; have := hcQmax x.length; omega
    have hQ : ∀ q : Word, q.length ≤ polyBound cQmax x.length →
        ∃ sq qsq, sq ≤ polyBound cBq1 x.length + 4 ∧
          evalProg emptyOracle qBody [q] (polyBound cBq1 x.length + 4) = some ([B q], sq, qsq) := by
      intro q hq
      obtain ⟨s₂, hevQ⟩ := hev₂ q
      have hs₂ := evalProg_steps_le hevQ
      have hmono : polyBound c₂ q.length ≤ polyBound cBq1 x.length :=
        (polyBound_mono_n c₂ hq).trans (hcBq1 x.length)
      have hite := evalProg_ite_bool (evalProg_fuel_mono hmono hevQ)
      rw [hDecB q] at hite
      exact ⟨s₂ + 3, [], by omega, hite⟩
    obtain ⟨s', qs', _, hevC⟩ := evalProg_inlineOracle hclQ hQ hev₁ hqMax
    have hqs' := evalProg_oracleFree_queries hofComp hevC; subst hqs'
    have hBqLe : polyBound cBq1 x.length + 4 + 2 ≤ polyBound cBq x.length := by
      have := hcBq x.length; have := const_le_polyBound 6 x.length; omega
    have hFuel : s₁ * (polyBound cBq1 x.length + 4 + 2) ≤ polyBound cTot x.length :=
      (Nat.mul_le_mul hs₁ hBqLe).trans (hcTot x.length)
    exact ⟨out, s', evalProg_fuel_mono hFuel hevC, hDec₁ x out s₁ qs₁ hev₁⟩
  refine ⟨fA, ⟨pComp, cTot, hofComp, hclComp, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨out, s, hev, _⟩ := hEval x; exact ⟨s, by simp [fA, hev]⟩
  · obtain ⟨out, _, hev, hDec⟩ := hEval x; simp [fA, hev, hDec]

/-- `NP` is unconditionally closed downward under `≤_e^p` (`PolyEnumRed`). -/
theorem inNP_closed_downward_under_enum {A B : Lang} (hRed : PolyEnumRed A B) (hB : InNP B) :
    InNP A := by
  rcases hRed with ⟨E, hE⟩
  rcases hB with ⟨VB, cB, hVB, hSpecB⟩
  obtain ⟨cQ, hcQ⟩ := polyFn_length_bound E.queries_poly
  obtain ⟨cPr1, hcPr1⟩ := polyBound_add_le 0 E.bound
  obtain ⟨cPr2, hcPr2⟩ := polyBound_add_le cPr1 cPr1
  obtain ⟨cPr3, hcPr3⟩ := polyBound_add_le cPr2 cPr1
  obtain ⟨cPr, hcPr⟩ := polyBound_add_le cPr3 2
  obtain ⟨cQmax, hcQmax⟩ := polyBound_comp_le cQ cPr
  obtain ⟨cBw, hcBw⟩ := polyBound_comp_le cB cQmax
  obtain ⟨c2Bw, hc2Bw⟩ := polyBound_add_le cBw cBw
  obtain ⟨c2Bw2, hc2Bw2⟩ := polyBound_add_le c2Bw 2
  obtain ⟨cUs, hcUs⟩ := polyBound_mul_le cQmax c2Bw2
  obtain ⟨cU1, hcU1⟩ := polyBound_add_le E.bound cUs
  obtain ⟨cU2, hcU2⟩ := polyBound_add_le cU1 cU1
  obtain ⟨cU3, hcU3⟩ := polyBound_add_le cU2 cU1
  obtain ⟨cU, hcU⟩ := polyBound_add_le cU3 2
  let stepCheck : Word → Word → Word → Word := fun pr q st =>
    let ok := wordToBool (fstWord st)
    let remUs := sndWord st
    if wordToBool remUs then
      let body := evalUnary .tail remUs
      let wi := (fstWord body).take (polyBound cB q.length)
      pairWord [ok && wordToBool (VB (pairWord q wi))] (sndWord body)
    else pairWord [false] []
  have hStepPoly : PolyFn (fun z =>
      stepCheck (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    let gQ := fun z => fstWord (sndWord z)
    let gSt := fun z => sndWord (sndWord z)
    let gOk := fun z => fstWord (gSt z)
    let gRem := fun z => sndWord (gSt z)
    let gBody := fun z => evalUnary .tail (gRem z)
    have hQ : PolyFn gQ := polyFn_fst (polyFn_snd polyFn_id)
    have hSt : PolyFn gSt := polyFn_snd (polyFn_snd polyFn_id)
    have hOk : PolyFn gOk := polyFn_fst hSt
    have hRem : PolyFn gRem := polyFn_snd hSt
    have hBody : PolyFn gBody := polyFn_tail hRem
    have hWi : PolyFn (fun z => (fstWord (gBody z)).take (polyBound cB (gQ z).length)) :=
      polyFn_takeBound cB hQ (polyFn_fst hBody)
    have hVcall : PolyFn (fun z => VB (pairWord (gQ z)
        ((fstWord (gBody z)).take (polyBound cB (gQ z).length)))) :=
      polyFn_comp hVB (polyFn_pair hQ hWi)
    exact polyFn_of_eq
      (polyFn_ite hRem (polyFn_pair (polyFn_andBit hOk hVcall) (polyFn_snd hBody))
        (polyFn_const (pairWord [false] [])))
      (fun _ => rfl)
  have hFoldLen : ∀ pr qs ok remUs,
      (wordListFold stepCheck pr qs (pairWord [ok] remUs)).length ≤ remUs.length + 3 := by
    intro pr qs
    induction qs with
    | nil => intro ok remUs; simp only [wordListFold, pairWord_length, List.length_singleton]; omega
    | cons q qs ih =>
        intro ok remUs
        rw [wordListFold]
        cases remUs with
        | nil =>
            have hst : stepCheck pr q (pairWord [ok] []) = pairWord [false] [] := by
              simp [stepCheck, wordToBool]
            rw [hst]; exact (ih false []).trans (by simp)
        | cons c rest =>
            cases c with
            | false =>
                have hst : stepCheck pr q (pairWord [ok] (false :: rest)) = pairWord [false] [] := by
                  simp [stepCheck, wordToBool]
                rw [hst]; exact (ih false []).trans (by simp)
            | true =>
                let ok' := ok && wordToBool (VB (pairWord q
                  ((fstWord rest).take (polyBound cB q.length))))
                have hst : stepCheck pr q (pairWord [ok] (true :: rest)) =
                    pairWord [ok'] (sndWord rest) := by
                  simp [stepCheck, ok', wordToBool, evalUnary]
                rw [hst]
                have h := ih ok' (sndWord rest)
                have hsnd := sndWord_length_le rest
                simp only [List.length_cons]; omega
  have hFoldSpec : ∀ pr qs ok remUs,
      wordToBool (fstWord (wordListFold stepCheck pr qs (pairWord [ok] remUs))) = true →
      ok = true ∧ ∀ q ∈ qs, B q = true := by
    intro pr qs
    induction qs with
    | nil =>
        intro ok remUs h
        simp only [wordListFold, fstWord_pairWord, wordToBool_singleton] at h
        exact ⟨h, by simp⟩
    | cons q qs ih =>
        intro ok remUs h
        rw [wordListFold] at h
        cases remUs with
        | nil =>
            have hst : stepCheck pr q (pairWord [ok] []) = pairWord [false] [] := by
              simp [stepCheck, wordToBool]
            rw [hst] at h
            have h0 := (ih false [] h).1; cases h0
        | cons c rest =>
            cases c with
            | false =>
                have hst : stepCheck pr q (pairWord [ok] (false :: rest)) = pairWord [false] [] := by
                  simp [stepCheck, wordToBool]
                rw [hst] at h
                have h0 := (ih false [] h).1; cases h0
            | true =>
                let ok' := ok && wordToBool (VB (pairWord q
                  ((fstWord rest).take (polyBound cB q.length))))
                have hst : stepCheck pr q (pairWord [ok] (true :: rest)) =
                    pairWord [ok'] (sndWord rest) := by
                  simp [stepCheck, ok', wordToBool, evalUnary]
                rw [hst] at h
                obtain ⟨h1, htl⟩ := ih ok' (sndWord rest) h
                simp only [ok', Bool.and_eq_true] at h1
                refine ⟨h1.1, fun r hr => ?_⟩
                rcases List.mem_cons.mp hr with rfl | hmem
                · exact (hSpecB r).mpr ⟨(fstWord rest).take (polyBound cB r.length),
                    List.length_take_le _ _, h1.2⟩
                · exact htl r hmem
  have hFoldComplete : ∀ pr (qs : List Word), (∀ q ∈ qs, B q = true) →
      ∃ us : List Word, us.length = qs.length ∧
        (∀ u ∈ us, ∃ q ∈ qs, u.length ≤ polyBound cB q.length) ∧
        wordToBool (fstWord (wordListFold stepCheck pr qs
          (pairWord [true] (encodeWordList us)))) = true := by
    intro pr qs
    induction qs with
    | nil => intro _; exact ⟨[], rfl, by simp, by simp [wordListFold]⟩
    | cons q qs ih =>
        intro hall
        obtain ⟨u, hulen, huV⟩ := (hSpecB q).mp (hall q (List.mem_cons_self ..))
        obtain ⟨us, husLen, husBd, husOk⟩ := ih (fun r hr => hall r (List.mem_cons_of_mem _ hr))
        refine ⟨u :: us, by simp [husLen], fun v hv => ?_, ?_⟩
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨q, List.mem_cons_self .., hulen⟩
          · obtain ⟨r, hr, hvr⟩ := husBd v hv'
            exact ⟨r, List.mem_cons_of_mem _ hr, hvr⟩
        · have hstep : stepCheck pr q (pairWord [true] (encodeWordList (u :: us))) =
              pairWord [true] (encodeWordList us) := by
            simp only [stepCheck, encodeWordList, fstWord_pairWord, sndWord_pairWord,
              wordToBool_singleton, show wordToBool (true :: pairWord u (encodeWordList us)) = true
                from rfl, ↓reduceIte, evalUnary, Bool.true_and,
              List.take_of_length_le hulen, huV]
          rw [wordListFold, hstep]
          exact husOk
  let getW : Word → Word := fun pr =>
    (fstWord (sndWord pr)).take (polyBound E.bound (fstWord pr).length)
  have hGetW : PolyFn getW :=
    polyFn_takeBound E.bound (polyFn_fst polyFn_id) (polyFn_fst (polyFn_snd polyFn_id))
  let getXW : Word → Word := fun pr => pairWord (fstWord pr) (getW pr)
  have hGetXW : PolyFn getXW := polyFn_pair (polyFn_fst polyFn_id) hGetW
  let runFold : Word → Word := fun pr =>
    wordListFold stepCheck pr (decodeWordList (E.queries (getXW pr)))
      (pairWord [true] (sndWord (sndWord pr)))
  have hRunFold : PolyFn runFold :=
    polyFn_wordListFold (cAcc := 4) (polyFn_comp E.queries_poly hGetXW)
      (polyFn_pair (polyFn_const [true]) (polyFn_snd (polyFn_snd polyFn_id))) hStepPoly
      fun pr pref _ => by
        have h1 := hFoldLen pr pref true (sndWord (sndWord pr))
        have h2 := (sndWord_length_le _).trans (sndWord_length_le pr)
        have h3 := polyBound_ge_linear 4 pr.length
        omega
  let VA : Word → Word := fun pr =>
    [wordToBool (E.verify (getXW pr)) && wordToBool (fstWord (runFold pr))]
  have hVA : PolyFn VA :=
    polyFn_andBit (polyFn_comp E.verify_poly hGetXW) (polyFn_fst hRunFold)
  refine ⟨VA, cU, hVA, fun x => ?_⟩
  rw [hE x]; unfold evalEnumOp
  constructor
  · rintro ⟨w, hwlen, hVok, hQs⟩
    obtain ⟨us, husLen, husBd, husOk⟩ :=
      hFoldComplete (pairWord x (pairWord w [])) (decodeWordList (E.queries (pairWord x w))) hQs
    have hprLe : (pairWord x w).length ≤ polyBound cPr x.length := by
      simp only [pairWord_length]
      have := le_polyBound 0 x.length; have := hcPr1 x.length; have := hcPr2 x.length
      have := hcPr3 x.length; have := hcPr x.length; have := const_le_polyBound 2 x.length; omega
    have hqEncLe : (E.queries (pairWord x w)).length ≤ polyBound cQmax x.length :=
      (hcQ (pairWord x w)).trans ((polyBound_mono_n cQ hprLe).trans (hcQmax x.length))
    have husEncLe : (encodeWordList us).length ≤ polyBound cUs x.length := by
      have hEach : ∀ u ∈ us, u.length ≤ polyBound cBw x.length := fun u hu => by
        obtain ⟨q, hq, huq⟩ := husBd u hu
        have hqlen := (mem_decodeWordList_length_le _ q hq).trans hqEncLe
        exact huq.trans ((polyBound_mono_n cB hqlen).trans (hcBw x.length))
      have henc := encodeWordList_length_le (polyBound cBw x.length) us hEach
      have hlenUs : us.length ≤ polyBound cQmax x.length := by
        rw [husLen]; exact (decodeWordList_length_le _).trans hqEncLe
      have hbd2 : 2 * polyBound cBw x.length + 2 ≤ polyBound c2Bw2 x.length := by
        have := hc2Bw x.length; have := hc2Bw2 x.length
        have := const_le_polyBound 2 x.length; omega
      exact henc.trans ((Nat.mul_le_mul hlenUs hbd2).trans (hcUs x.length))
    refine ⟨pairWord w (encodeWordList us), ?_, ?_⟩
    · simp only [pairWord_length]
      have := hcU1 x.length; have := hcU2 x.length; have := hcU3 x.length
      have := hcU x.length; have := const_le_polyBound 2 x.length; omega
    · have htk : w.take (polyBound E.bound x.length) = w := List.take_of_length_le hwlen
      simp only [VA, getXW, getW, runFold, fstWord_pairWord, sndWord_pairWord, htk,
        wordToBool_singleton, Bool.and_eq_true]
      have hIndep : ∀ qs st,
          wordListFold stepCheck (pairWord x (pairWord w (encodeWordList us))) qs st =
            wordListFold stepCheck (pairWord x (pairWord w [])) qs st := by
        intro qs; induction qs with
        | nil => intro _; rfl
        | cons q qs ih => intro st; simp only [wordListFold, stepCheck]; exact ih _
      rw [hIndep]
      exact ⟨hVok, husOk⟩
  · rintro ⟨u, _, hacc⟩
    simp only [VA, getXW, getW, runFold, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
      Bool.and_eq_true] at hacc
    refine ⟨(fstWord u).take (polyBound E.bound x.length), by simp, hacc.1,
      (hFoldSpec _ _ true _ hacc.2).2⟩

/-- `NP` is unconditionally closed downward under `≤_{pos}^p`. -/
theorem inNP_closed_downward_under_pos {A B : Lang} (hRed : PolyPosRed A B) (hB : InNP B) :
    InNP A :=
  inNP_closed_downward_under_enum (polyPosRed_imp_enum hRed) hB

/-- `co-NP` is unconditionally closed downward under `≤_{pos}^p`. -/
theorem inCoNP_closed_downward_under_pos {A B : Lang} (hRed : PolyPosRed A B) (hB : InCoNP B) :
    InCoNP A :=
  inNP_closed_downward_under_pos (polyPosRed_compl hRed) hB

/-- Exact `≤_e^p` characterization of `NP` relative to any `B ∈ InNP`: `A ∈ NP ↔ A ≤_e^p B`. -/
theorem inNP_iff_polyEnumRed_of_inNP {B : Lang} (hB : InNP B) (A : Lang) :
    InNP A ↔ PolyEnumRed A B :=
  ⟨fun hA => inNP_imp_polyEnumRed_any hA B, fun hRed => inNP_closed_downward_under_enum hRed hB⟩

/-- Exact `≤_e^p` characterization of `NP` via any `NP`-complete language `K`:
`A ∈ NP ↔ A ≤_e^p K`. -/
theorem inNP_iff_polyEnumRed_complete {K : Lang} (hK : IsNPComplete K) (A : Lang) :
    InNP A ↔ PolyEnumRed A K :=
  inNP_iff_polyEnumRed_of_inNP hK.1 A

/-- Structural inclusion chain theorem uniting the polynomial-time reducibilities in Selman (1978):
`≤_m^p ⊆ ≤_c^p ⊆ ≤_{pos}^p ⊆ ≤_e^p ⊆ ≤_T^{NP}`, `≤_m^p ⊆ ≤_d^p ⊆ ≤_{pos}^p`, and
`≤_{pos}^p ⊆ ≤_T^p ⊆ ≤_T^{NP}`. -/
theorem selman78_reducibility_inclusion_chain (A B : Lang) :
    (PolyManyOneRed A B → PolyConjRed A B) ∧
    (PolyConjRed A B → PolyPosRed A B) ∧
    (PolyManyOneRed A B → PolyDisjRed A B) ∧
    (PolyDisjRed A B → PolyPosRed A B) ∧
    (PolyPosRed A B → PolyEnumRed A B) ∧
    (PolyPosRed A B → PolyTuringRed A B) ∧
    (PolyEnumRed A B → PolyNPTuringRed A B) ∧
    (PolyTuringRed A B → PolyNPTuringRed A B) :=
  ⟨polyManyOneRed_imp_conj, polyConjRed_imp_pos, polyManyOneRed_imp_disj, polyDisjRed_imp_pos,
   polyPosRed_imp_enum, polyPosRed_imp_turing, polyEnumRed_imp_npTuring, polyTuringRed_imp_npTuring⟩

end PNP.Selman78
