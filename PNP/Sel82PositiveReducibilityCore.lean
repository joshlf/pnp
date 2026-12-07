/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Sel82OracleMachineCore

/-!
# Selman (1982) Positive Polynomial-Time Reducibilities, Lattice & `NP` Downward Closure

This module formalizes the positive polynomial-time reducibility theory of Alan L. Selman,
*"Analogues of semirecursive sets and effective reducibilities to the study of NP complexity"*,
*Information and Control* **52**(1):36–51, 1982 (`doi:10.1016/s0019-9958(82)80084-3`), built on
the concrete clocked oracle word machine `OracleProg` from `PNP.Sel82OracleMachineCore`:

1. **Positive Reducibility Lattice (`Section 1`):**
   - Formalizes `PolyManyOneRed` (`≤_m^p`), `PolyDisjRed` (`≤_d^p`), `PolyConjRed` (`≤_c^p`),
     `PolyTTRed` (`≤_{tt}^p`), `PolyPosTTRed` (`≤_{pos-tt}^p`), `PolyTuringRed` (`≤_T^p`), and
     `PolyPosTuringRed` (`≤_pos^p`).
   - Compiles truth-table reductions to clocked oracle machines (`tt_to_oracleProg`) and proves
     the complete inclusion lattice `sel82_reducibility_inclusion_lattice`:
     `≤_m^p ⊆ ≤_d^p ⊆ ≤_{pos-tt}^p ⊆ ≤_pos^p ⊆ ≤_T^p`,
     `≤_m^p ⊆ ≤_c^p ⊆ ≤_{pos-tt}^p ⊆ ≤_{tt}^p ⊆ ≤_T^p`.
2. **Reflexivity, Transitivity & Complementation (`Section 2`):**
   - Proves reflexivity and transitivity for all seven reducibilities (`≤_m^p`, `≤_d^p`, `≤_c^p`,
     `≤_{pos-tt}^p`, `≤_{tt}^p`, `≤_pos^p`, `≤_T^p`), unconditional 1-negation complement
     reductions (`compLang_polyTTRed_self`, `compLang_polyTuringRed_self`), and contrapositive
     complementation for `≤_pos^p` (`polyPosTuringRed_compl`).
3. **Flagship Theorem 1 — Downward Closure of `NP` under `≤_pos^p` (`Section 3`):**
   - `sel82_np_closed_downward_under_pos_turing`: `∀ A B, PolyPosTuringRed A B → InNP B → InNP A`,
     proved via Selman's positive-answer witness-table simulation (`simProg` + monotonicity).
   - Immediate downward closure of `co-NP` under `≤_pos^p` and of `NP` under `≤_{pos-tt}^p`,
     `≤_d^p`, `≤_c^p`, and `≤_m^p`.
4. **Positive Join Lift, `P^{NP ∩ co-NP} ⊆ NP`, & `NP = co-NP` Equivalence (`Section 4`):**
   - `polyTuringRed_imp_posTuringRed_join`: `A ≤_T^p B → A ≤_pos^p (disjJoin B Bᶜ)` via a
     3-valued short-circuiting oracle lift (`posLift`), yielding
     `sel82_turing_red_np_inter_conp_in_np` (`P^{NP ∩ co-NP} ⊆ NP`).
   - Concrete `≤_m^p`-complete `NP` language `universalNP` (`universalNP_inNP`,
     `universalNP_isNPComplete`).
   - Exact structural equivalence `sel82_pos_eq_turing_on_np_iff_np_eq_conp`:
     `NP = co-NP ↔ Kᶜ ≤_pos^p K ↔ K ≤_pos^p Kᶜ ↔ (∀ A, A ≤_T^p K → A ≤_pos^p K) ↔
      (∀ A, A ≤_T^p K → InNP A)` for every `NP`-complete language `K` (and specifically
     `universalNP`).
-/

set_option autoImplicit false

namespace PNP.Sel82

/-! ## Section 1: Positive Polynomial-Time Reducibilities & Inclusion Lattice -/

/-- Polynomial-time many-one reducibility (`A ≤_m^p B`). -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time disjunctive truth-table reducibility (`A ≤_d^p B`). -/
def PolyDisjRed (A B : Lang) : Prop :=
  ∃ qf : Word → Word, PolyFn qf ∧ ∀ x : Word, A x = (decodeWordList (qf x)).any B

/-- Polynomial-time conjunctive truth-table reducibility (`A ≤_c^p B`). -/
def PolyConjRed (A B : Lang) : Prop :=
  ∃ qf : Word → Word, PolyFn qf ∧ ∀ x : Word, A x = (decodeWordList (qf x)).all B

/-- Polynomial-time general truth-table reducibility (`A ≤_{tt}^p B`). -/
def PolyTTRed (A B : Lang) : Prop :=
  ∃ qf ev : Word → Word, PolyFn qf ∧ PolyFn ev ∧
    ∀ x : Word, A x = wordToBool (ev (pairWord x ((decodeWordList (qf x)).map B)))

/-- Polynomial-time positive truth-table reducibility (`A ≤_{pos-tt}^p B`, Selman 1982):
truth-table reduction whose polynomial-time Boolean evaluator is monotone in the oracle answer
vector under pointwise `BitwiseLe`. -/
def PolyPosTTRed (A B : Lang) : Prop :=
  ∃ qf ev : Word → Word, PolyFn qf ∧ PolyFn ev ∧
    (∀ x v₁ v₂, v₁.length = (decodeWordList (qf x)).length → BitwiseLe v₁ v₂ →
      wordToBool (ev (pairWord x v₁)) = true → wordToBool (ev (pairWord x v₂)) = true) ∧
    (∀ x : Word, A x = wordToBool (ev (pairWord x ((decodeWordList (qf x)).map B))))

/-- Clocked polynomial-time adaptive Turing reducibility (`A ≤_T^p B`):
the oracle machine halts within `polyBound c |x|` steps on every oracle and decides `A` with
oracle `B`. -/
def PolyTuringRed (A B : Lang) : Prop :=
  ∃ (p : OracleProg) (c : Nat),
    closedAt 1 p = true ∧
    (∀ (O : Lang) (x : Word), ∃ out s qs,
      evalProg O p [x] (polyBound c x.length) = some (out, s, qs)) ∧
    (∀ (x out : Word) (s : Nat) (qs : List Word),
      evalProg B p [x] (polyBound c x.length) = some (out, s, qs) → wordToBool out = A x)

/-- Polynomial-time positive Turing reducibility (`A ≤_pos^p B`, Selman 1982):
clocked polynomial-time oracle machine halting on every oracle `O`, monotone in `O`
(`O₁ ⊆ O₂ → M^{O₁}(x) = true → M^{O₂}(x) = true`), and deciding `A` with oracle `B`. -/
def PolyPosTuringRed (A B : Lang) : Prop :=
  ∃ (p : OracleProg) (c : Nat),
    closedAt 1 p = true ∧
    (∀ (O : Lang) (x : Word), ∃ out s qs,
      evalProg O p [x] (polyBound c x.length) = some (out, s, qs)) ∧
    (∀ (O₁ O₂ : Lang) (x out₁ out₂ : Word) (s₁ s₂ : Nat) (qs₁ qs₂ : List Word),
      OracleLe O₁ O₂ →
      evalProg O₁ p [x] (polyBound c x.length) = some (out₁, s₁, qs₁) →
      evalProg O₂ p [x] (polyBound c x.length) = some (out₂, s₂, qs₂) →
      wordToBool out₁ = true → wordToBool out₂ = true) ∧
    (∀ (x out : Word) (s : Nat) (qs : List Word),
      evalProg B p [x] (polyBound c x.length) = some (out, s, qs) → wordToBool out = A x)

/-- `≤_m^p ⊆ ≤_d^p`. -/
theorem polyManyOneRed_imp_disj {A B : Lang} (h : PolyManyOneRed A B) : PolyDisjRed A B := by
  rcases h with ⟨f, hf, hEq⟩
  refine ⟨fun x => pairWord (f x) [], polyFn_pair hf (polyFn_const []), fun x => ?_⟩
  have hd : decodeWordList (pairWord (f x) []) = [f x] := by
    simpa [encodeWordList] using decodeWordList_encodeWordList [f x]
  simp [hd, hEq]

/-- `≤_m^p ⊆ ≤_c^p`. -/
theorem polyManyOneRed_imp_conj {A B : Lang} (h : PolyManyOneRed A B) : PolyConjRed A B := by
  rcases h with ⟨f, hf, hEq⟩
  refine ⟨fun x => pairWord (f x) [], polyFn_pair hf (polyFn_const []), fun x => ?_⟩
  have hd : decodeWordList (pairWord (f x) []) = [f x] := by
    simpa [encodeWordList] using decodeWordList_encodeWordList [f x]
  simp [hd, hEq]

/-- `≤_d^p ⊆ ≤_{pos-tt}^p`. -/
theorem polyDisjRed_imp_posTT {A B : Lang} (h : PolyDisjRed A B) : PolyPosTTRed A B := by
  rcases h with ⟨qf, hqf, hEq⟩
  have hEv : PolyFn (fun w => [(sndWord w).any id]) := by
    have hStep : PolyFn (fun w =>
        [wordToBool (sndWord (sndWord w)) || wordToBool (fstWord (sndWord w))]) :=
      polyFn_orBool (polyFn_toBoolWord (polyFn_snd (polyFn_snd polyFn_id)))
        (polyFn_toBoolWord (polyFn_fst (polyFn_snd polyFn_id)))
    have hFold := polyFn_loopFold
      (step := fun _ b acc => [wordToBool acc || b])
      (P := fun _ acc => acc.length = 1) (cA := 1)
      (polyFn_snd polyFn_id) (polyFn_const [false]) hStep
      (fun _ => ⟨rfl, by simp⟩) (fun _ _ _ _ => ⟨rfl, by simp⟩)
    have hL : ∀ (v : Word) (b : Bool), v.foldl (fun acc bit => [wordToBool acc || bit]) [b] =
        [b || v.any id] := by
      intro v; induction v with
      | nil => intro b; simp | cons a as ih => intro b; simp [ih, Bool.or_assoc]
    exact polyFn_of_eq hFold (fun w => by simpa using hL (sndWord w) false)
  refine ⟨qf, fun w => [(sndWord w).any id], hqf, hEv,
    fun _ _ _ _ hle h1 => by simpa using bitwiseLe_any hle (by simpa using h1), fun x => ?_⟩
  simpa [List.any_map] using hEq x

/-- `≤_c^p ⊆ ≤_{pos-tt}^p`. -/
theorem polyConjRed_imp_posTT {A B : Lang} (h : PolyConjRed A B) : PolyPosTTRed A B := by
  rcases h with ⟨qf, hqf, hEq⟩
  have hEv : PolyFn (fun w => [(sndWord w).all id]) := by
    have hStep : PolyFn (fun w =>
        [wordToBool (sndWord (sndWord w)) && wordToBool (fstWord (sndWord w))]) :=
      polyFn_andBool (polyFn_toBoolWord (polyFn_snd (polyFn_snd polyFn_id)))
        (polyFn_toBoolWord (polyFn_fst (polyFn_snd polyFn_id)))
    have hFold := polyFn_loopFold
      (step := fun _ b acc => [wordToBool acc && b])
      (P := fun _ acc => acc.length = 1) (cA := 1)
      (polyFn_snd polyFn_id) (polyFn_const [true]) hStep
      (fun _ => ⟨rfl, by simp⟩) (fun _ _ _ _ => ⟨rfl, by simp⟩)
    have hL : ∀ (v : Word) (b : Bool), v.foldl (fun acc bit => [wordToBool acc && bit]) [b] =
        [b && v.all id] := by
      intro v; induction v with
      | nil => intro b; simp | cons a as ih => intro b; simp [ih, Bool.and_assoc]
    exact polyFn_of_eq hFold (fun w => by simpa using hL (sndWord w) true)
  refine ⟨qf, fun w => [(sndWord w).all id], hqf, hEv,
    fun _ _ _ _ hle h1 => by simpa using bitwiseLe_all hle (by simpa using h1), fun x => ?_⟩
  simpa [List.all_map] using hEq x

/-- `≤_{pos-tt}^p ⊆ ≤_{tt}^p`. -/
theorem polyPosTTRed_imp_tt {A B : Lang} (h : PolyPosTTRed A B) : PolyTTRed A B := by
  rcases h with ⟨qf, ev, hqf, hev, _, hEq⟩; exact ⟨qf, ev, hqf, hev, hEq⟩

/-- `≤_pos^p ⊆ ≤_T^p`. -/
theorem polyPosTuringRed_imp_turing {A B : Lang} (h : PolyPosTuringRed A B) : PolyTuringRed A B := by
  rcases h with ⟨p, c, hcl, hHalt, _, hDec⟩; exact ⟨p, c, hcl, hHalt, hDec⟩

private theorem sel82_evalProg_var {A : Lang} {i f : Nat} {env : List Word} (hf : 1 ≤ f) :
    evalProg A (.var i) env f = some (env.getD i [], 1, []) := by
  cases f with | zero => omega | succ _ => simp [evalProg]

private theorem sel82_decodeWordListAux_none :
    ∀ (k : Nat) (rem : Word), unpairWord rem = none → decodeWordListAux k rem = []
  | 0, _, _ => rfl
  | _ + 1, _, h => by simp [decodeWordListAux, h]

private theorem sel82_unpair_is_pair_iff (rem : Word) :
    (rem == pairWord (fstWord rem) (sndWord rem)) = true ↔
      ∃ u rest, unpairWord rem = some (u, rest) := by
  simp only [beq_iff_eq]
  constructor
  · intro heq; refine ⟨fstWord rem, sndWord rem, ?_⟩
    conv_lhs => rw [heq]; exact unpairWord_pairWord ..
  · rintro ⟨u, rest, hu⟩
    have h1 : fstWord rem = u := by simp [fstWord, hu]
    have h2 : sndWord rem = rest := by simp [sndWord, hu]
    rw [h1, h2]; exact unpairWord_sound hu

private theorem decodeWordList_length_le (w : Word) : (decodeWordList w).length ≤ w.length := by
  have haux : ∀ k rem, (decodeWordListAux k rem).length ≤ k := by
    intro k; induction k with
    | zero => intro _; simp [decodeWordListAux]
    | succ k ih =>
        intro rem; simp only [decodeWordListAux]
        cases unpairWord rem with | none => simp | some p => simp; exact ih p.2
  exact haux w.length w

private theorem sel82_evalProg_let {O : Lang} {e1 e2 : OracleProg} {env : List Word}
    {B f1 f2 s1 s2 : Nat} {v1 v2 : Word} {q1 q2 : List Word}
    (hB : s1 + s2 + 1 ≤ B) (h1 : evalProg O e1 env f1 = some (v1, s1, q1)) (hf1 : f1 ≤ B - 1)
    (h2 : evalProg O e2 (v1 :: env) f2 = some (v2, s2, q2)) (hf2 : f2 ≤ B - 1 - s1) :
    evalProg O (.letE e1 e2) env B = some (v2, s1 + s2 + 1, q1 ++ q2) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
  rw [evalProg, evalProg_fuel_mono (f₂ := b) (by omega) h1]; dsimp only
  rw [evalProg_fuel_mono (f₂ := b - s1) (by omega) h2]
  simp only [show s1 + s2 + 1 ≤ b + 1 by omega, ↓reduceIte]

/-- Universal truth-table-to-oracle-machine compiler: given `PolyFn` `qf` and `ev`, produces a
clocked `OracleProg` halting on every oracle `O` with output
`ev (pairWord x ((decodeWordList (qf x)).map O))`. -/
theorem tt_to_oracleProg {qf ev : Word → Word} (hqf : PolyFn qf) (hev : PolyFn ev) :
    ∃ (p : OracleProg) (c : Nat), closedAt 1 p = true ∧
      ∀ (O : Lang) (x : Word), ∃ s qs,
        evalProg O p [x] (polyBound c x.length) =
          some (ev (pairWord x ((decodeWordList (qf x)).map O)), s, qs) := by
  -- Use PolyFn sub-programs for cond, query extraction, next-state, init, and final eval.
  have hCondFn : PolyFn (fun st =>
      [fstWord st == pairWord (fstWord (fstWord st)) (sndWord (fstWord st))]) :=
    polyFn_eqWord (polyFn_fst polyFn_id)
      (polyFn_pair (polyFn_fst (polyFn_fst polyFn_id)) (polyFn_snd (polyFn_fst polyFn_id)))
  have hQFn : PolyFn (fun st => fstWord (fstWord st)) := polyFn_fst (polyFn_fst polyFn_id)
  have hNextFn : PolyFn (fun w =>
      pairWord (sndWord (fstWord (sndWord w))) (fstWord w ++ sndWord (sndWord w))) :=
    polyFn_pair (polyFn_snd (polyFn_fst (polyFn_snd polyFn_id)))
      (polyFn_append (polyFn_fst polyFn_id) (polyFn_snd (polyFn_snd polyFn_id)))
  have hInitFn : PolyFn (fun qW => pairWord qW []) := polyFn_pair polyFn_id (polyFn_const [])
  have hFinFn : PolyFn (fun w => ev (pairWord (fstWord w) (sndWord (sndWord w)).reverse)) :=
    polyFn_comp hev (polyFn_pair (polyFn_fst polyFn_id)
      (polyFn_of_eq (polyFn_unary .revW (polyFn_snd (polyFn_snd polyFn_id))) (fun _ => rfl)))
  rcases hqf with ⟨pq, cq, hofq, hclq, hevq⟩
  rcases hCondFn with ⟨pC, cC, hofC, hclC, hevC⟩
  rcases hQFn with ⟨pQ, cQ, hofQ, hclQ, hevQ⟩
  rcases hNextFn with ⟨pN, cN, hofN, hclN, hevN⟩
  rcases hInitFn with ⟨pI, cI, hofI, hclI, hevI⟩
  rcases hFinFn with ⟨pF, cF, hofF, hclF, hevF⟩
  obtain ⟨cQL, hcQL⟩ := polyFn_length_bound ⟨pq, cq, hofq, hclq, hevq⟩
  -- stepP runs with env = [b] :: st :: [qW, x]; bind st at var 0 for pC/pQ, then query & pN
  let stepP : OracleProg :=
    .letE (.var 1) (.ite pC (.letE (.oracleQuery pQ) (.letE (.pairE (.var 0) (.var 1)) pN)) (.var 0))
  let loopP : OracleProg := .loopBits (.var 0) pI stepP
  let fullP : OracleProg := .letE pq (.letE loopP (.letE (.pairE (.var 2) (.var 0)) pF))
  have hclFull : closedAt 1 fullP = true := by
    simp only [fullP, loopP, stepP, closedAt, hclq, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨trivial, ⟨⟨by omega, closedAt_mono (by omega : 1 ≤ 2) pI hclI⟩,
      ⟨by omega, ⟨closedAt_mono (by omega : 1 ≤ 5) pC hclC,
        ⟨closedAt_mono (by omega : 1 ≤ 5) pQ hclQ,
          ⟨⟨by omega, by omega⟩, closedAt_mono (by omega : 1 ≤ 7) pN hclN⟩⟩⟩, by omega⟩⟩,
      ⟨⟨by omega, by omega⟩, closedAt_mono (by omega : 1 ≤ 4) pF hclF⟩⟩
  -- Polynomial step bounds
  obtain ⟨cSt1, hcSt1⟩ := polyBound_add_le cQL cQL; obtain ⟨cSt, hcSt⟩ := polyBound_add_le cSt1 1
  obtain ⟨cArg, hcArg⟩ := polyBound_add_le cSt 4
  obtain ⟨cBC, hcBC⟩ := polyBound_comp_le cC cSt; obtain ⟨cBQ, hcBQ⟩ := polyBound_comp_le cQ cSt
  obtain ⟨cBN, hcBN⟩ := polyBound_comp_le cN cArg
  obtain ⟨cB1, hcB1⟩ := polyBound_add_le cBC cBQ; obtain ⟨cB2, hcB2⟩ := polyBound_add_le cB1 cBN
  obtain ⟨cB3, hcB3⟩ := polyBound_add_le cB2 cSt; obtain ⟨cB, hcB⟩ := polyBound_add_le cB3 20
  obtain ⟨cL1, hcL1⟩ := polyBound_mul_le cQL cB; obtain ⟨cL2, hcL2⟩ := polyBound_add_le cL1 cL1
  obtain ⟨cBI, hcBI⟩ := polyBound_comp_le cI cQL
  obtain ⟨cFinIn1, hcFinIn1⟩ := polyBound_add_le 1 1
  obtain ⟨cFinIn2, hcFinIn2⟩ := polyBound_add_le cFinIn1 cSt
  obtain ⟨cFinIn, hcFinIn⟩ := polyBound_add_le cFinIn2 4
  obtain ⟨cBF, hcBF⟩ := polyBound_comp_le cF cFinIn
  obtain ⟨cT1, hcT1⟩ := polyBound_add_le cq cBI; obtain ⟨cT2, hcT2⟩ := polyBound_add_le cT1 cL2
  obtain ⟨cT3, hcT3⟩ := polyBound_add_le cT2 cBF; obtain ⟨cT4, hcT4⟩ := polyBound_add_le cT3 cFinIn
  obtain ⟨cT, hcT⟩ := polyBound_add_le cT4 30
  refine ⟨fullP, cT, hclFull, fun O x => ?_⟩
  set qW := qf x; have hqWlen : qW.length ≤ polyBound cQL x.length := hcQL x
  set B := polyBound cB x.length
  let fStep : Word → Bool → Word := fun st _ =>
    let rem := fstWord st; let acc := sndWord st
    if rem == pairWord (fstWord rem) (sndWord rem) then pairWord (sndWord rem) (O (fstWord rem) :: acc)
    else st
  let Inv : Word → Prop := fun st =>
    ∃ rem acc, st = pairWord rem acc ∧ rem.length + acc.length ≤ qW.length
  have hStLen : ∀ st, Inv st → st.length ≤ polyBound cSt x.length := by
    rintro st ⟨rem, acc, rfl, hle⟩
    have := hcSt1 x.length; have := hcSt x.length; have := polyBound_pos 1 x.length
    simp only [pairWord_length]; omega
  have hStepEv : ∀ (b : Bool) (st : Word), Inv st →
      Inv (fStep st b) ∧ ∃ s qs, s ≤ B ∧
        evalProg O stepP ([b] :: st :: [qW, x]) B = some (fStep st b, s, qs) := by
    intro b st hInv
    have hstB := hStLen st hInv
    rcases hInv with ⟨rem, acc, rfl, hle⟩
    set st := pairWord rem acc
    have hBge : polyBound cC st.length + polyBound cQ st.length +
        polyBound cN (pairWord [O (fstWord rem)] st).length + st.length + 20 ≤ B := by
      have h1 := le_trans (polyBound_mono_n cC hstB) (hcBC x.length)
      have h2 := le_trans (polyBound_mono_n cQ hstB) (hcBQ x.length)
      have hargL : (pairWord [O (fstWord rem)] st).length ≤ polyBound cArg x.length := by
        have := hcArg x.length; have := const_le_polyBound 4 x.length
        simp only [pairWord_length, List.length_singleton]; omega
      have h3 := le_trans (polyBound_mono_n cN hargL) (hcBN x.length)
      have := hcB1 x.length; have := hcB2 x.length; have := hcB3 x.length; have := hcB x.length
      have := const_le_polyBound 20 x.length; omega
    obtain ⟨sC, hsC⟩ := hevC st; have hsC_le := evalProg_steps_le hsC
    have hsC' : evalProg O pC (st :: [b] :: st :: [qW, x]) (polyBound cC st.length) =
        some ([rem == pairWord (fstWord rem) (sndWord rem)], sC, []) := by
      have h1 := (evalProg_oracleFree (B := O) hofC hsC).1
      simpa [st] using (evalProg_closedAt _ O pC [st] ([b] :: st :: [qW, x]) hclC).trans h1
    cases hc : (rem == pairWord (fstWord rem) (sndWord rem)) with
    | false =>
        have hfEq : fStep st b = st := by
          dsimp only [fStep, st]; rw [fstWord_pairWord, sndWord_pairWord, hc]; rfl
        rw [hfEq]
        refine ⟨⟨rem, acc, rfl, hle⟩, 1 + (sC + 1 + 1) + 1, [], by omega, ?_⟩
        dsimp only [stepP]
        refine sel82_evalProg_let (by omega) (sel82_evalProg_var (by omega)) le_rfl ?_ le_rfl
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [show B - 1 - 1 = (B - 3) + 1 by omega, evalProg]
        simp only [evalProg_fuel_mono (f₂ := B - 3) (by omega) hsC', wordToBool_singleton, hc,
          Bool.false_eq_true, ↓reduceIte, sel82_evalProg_var (by omega : 1 ≤ B - 3 - sC),
          List.getD_cons_zero, List.append_nil, show sC + 1 + 1 ≤ B - 3 + 1 by omega]
    | true =>
        obtain ⟨u, rest, hu⟩ := (sel82_unpair_is_pair_iff rem).mp hc
        have h1 : fstWord rem = u := by simp [fstWord, hu]
        have h2 : sndWord rem = rest := by simp [sndWord, hu]
        have hremEq := unpairWord_sound hu
        have hrestLt : rest.length + 1 ≤ rem.length := by rw [hremEq, pairWord_length]; omega
        have hfEq : fStep st b = pairWord rest (O u :: acc) := by
          dsimp only [fStep]; rw [fstWord_pairWord, sndWord_pairWord, hc]; simp [h1, h2]
        rw [hfEq]
        refine ⟨⟨rest, O u :: acc, rfl, by simp; omega⟩, ?_⟩
        obtain ⟨sQ, hsQ⟩ := hevQ st; have hsQ_le := evalProg_steps_le hsQ
        have hsQ' : evalProg O pQ (st :: [b] :: st :: [qW, x]) (polyBound cQ st.length) =
            some (u, sQ, []) := by
          have hq1 := (evalProg_oracleFree (B := O) hofQ hsQ).1
          simpa [st, h1] using (evalProg_closedAt _ O pQ [st] ([b] :: st :: [qW, x]) hclQ).trans hq1
        set argN := pairWord [O u] st
        have hArgEq : argN = pairWord [O (fstWord rem)] st := by simp [argN, h1]
        rw [← hArgEq] at hBge
        obtain ⟨sN, hsN⟩ := hevN argN; have hsN_le := evalProg_steps_le hsN
        have hsN' : evalProg O pN (argN :: [O u] :: st :: [b] :: st :: [qW, x])
            (polyBound cN argN.length) = some (pairWord rest (O u :: acc), sN, []) := by
          have hn1 := (evalProg_oracleFree (B := O) hofN hsN).1
          simpa [argN, st, h2] using
            (evalProg_closedAt _ O pN [argN] ([O u] :: st :: [b] :: st :: [qW, x]) hclN).trans hn1
        set sP := 1 + 1 + (2 * 1 + st.length) + 1
        have hTot : 1 + (sC + ((sQ + 1) + (sP + sN + 1) + 1) + 1) + 1 ≤ B := by
          dsimp only [sP] at *; omega
        refine ⟨1 + (sC + ((sQ + 1) + (sP + sN + 1) + 1) + 1) + 1, [u], hTot, ?_⟩
        have hQev : evalProg O (.oracleQuery pQ) (st :: [b] :: st :: [qW, x]) (B - 4 - sC) =
            some ([O u], sQ + 1, [u]) := by
          rw [show B - 4 - sC = (B - 5 - sC) + 1 by omega, evalProg]
          simp [evalProg_fuel_mono (f₂ := B - 5 - sC) (by omega) hsQ',
            show sQ + 1 ≤ B - 5 - sC + 1 by omega]
        have hPev : evalProg O (.pairE (.var 0) (.var 1)) ([O u] :: st :: [b] :: st :: [qW, x])
            (B - 5 - sC - (sQ + 1)) = some (argN, sP, []) := by
          rw [show B - 5 - sC - (sQ + 1) = (B - 6 - sC - (sQ + 1)) + 1 by omega, evalProg]
          simp [sel82_evalProg_var (by omega : 1 ≤ B - 6 - sC - (sQ + 1)),
            sel82_evalProg_var (by omega : 1 ≤ B - 6 - sC - (sQ + 1) - 1),
            binOpCost, evalBinOp, argN, sP,
            show 1 + 1 + (2 + st.length) + 1 ≤ B - 6 - sC - (sQ + 1) + 1 by omega]
        dsimp only [stepP]
        refine sel82_evalProg_let hTot (sel82_evalProg_var (by omega)) le_rfl ?_ le_rfl
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [show B - 1 - 1 = (B - 3) + 1 by omega, evalProg]
        simp only [evalProg_fuel_mono (f₂ := B - 3) (by omega) hsC', wordToBool_singleton, hc, ↓reduceIte]
        have hLetIn := sel82_evalProg_let
          (by dsimp only [sP] at *; omega : (sQ + 1) + (sP + sN + 1) + 1 ≤ B - 3 - sC)
          hQev (by omega)
          (sel82_evalProg_let (by dsimp only [sP] at *; omega) hPev (by omega) hsN'
            (by dsimp only [sP] at *; omega)) le_rfl
        rw [hLetIn]
        simp only [List.append_nil, List.nil_append,
          show sC + (sQ + 1 + (sP + sN + 1) + 1) + 1 ≤ B - 3 + 1 by omega, ↓reduceIte]
  have hFoldEq : ∀ (xs rem acc : Word),
      sndWord (xs.foldl fStep (pairWord rem acc)) =
        ((decodeWordListAux xs.length rem).map O).reverse ++ acc := by
    intro xs; induction xs with
    | nil => intro rem acc; simp [decodeWordListAux]
    | cons b bs ih =>
        intro rem acc; simp only [List.foldl_cons, List.length_cons, decodeWordListAux]
        cases hu : unpairWord rem with
        | none =>
            have hcf : (rem == pairWord (fstWord rem) (sndWord rem)) = false := by
              cases hb : (rem == pairWord (fstWord rem) (sndWord rem)) with
              | false => rfl
              | true => obtain ⟨u, rest, h⟩ := (sel82_unpair_is_pair_iff rem).mp hb
                        rw [hu] at h; cases h
            have hstep : fStep (pairWord rem acc) b = pairWord rem acc := by
              dsimp only [fStep]; rw [fstWord_pairWord, sndWord_pairWord, hcf]; rfl
            rw [hstep, ih rem acc, sel82_decodeWordListAux_none bs.length rem hu]
        | some p =>
            rcases p with ⟨u, rest⟩
            have hct := (sel82_unpair_is_pair_iff rem).mpr ⟨u, rest, hu⟩
            have h1 : fstWord rem = u := by simp [fstWord, hu]
            have h2 : sndWord rem = rest := by simp [sndWord, hu]
            have hstep : fStep (pairWord rem acc) b = pairWord rest (O u :: acc) := by
              dsimp only [fStep]; rw [fstWord_pairWord, sndWord_pairWord, hct]; simp [h1, h2]
            rw [hstep, ih rest (O u :: acc)]; simp [List.reverse_cons, List.append_assoc]
  obtain ⟨sloop, qsloop, hsloop, hloop⟩ :=
    evalLoop_bound hStepEv qW (pairWord qW []) ⟨qW, [], rfl, by simp⟩
  set stOut := qW.foldl fStep (pairWord qW [])
  have hInvOut : Inv stOut := by
    have hInvRun : ∀ (xs st : Word), Inv st → Inv (xs.foldl fStep st) := by
      intro xs; induction xs with
      | nil => intro st h; exact h | cons b bs ih => intro st h; exact ih _ (hStepEv b st h).1
    exact hInvRun qW (pairWord qW []) ⟨qW, [], rfl, by simp⟩
  have hSndOut : (sndWord stOut).reverse = (decodeWordList qW).map O := by
    have h := hFoldEq qW qW []; simp only [List.append_nil] at h
    rw [show sndWord stOut = ((decodeWordList qW).map O).reverse from h, List.reverse_reverse]
  obtain ⟨sq, hsq⟩ := hevq x; have hsq_le := evalProg_steps_le hsq
  have hsq' := (evalProg_oracleFree (B := O) hofq hsq).1
  obtain ⟨sI, hsI⟩ := hevI qW; have hsI_le := evalProg_steps_le hsI
  have hsI' : evalProg O pI [qW, x] (polyBound cI qW.length) = some (pairWord qW [], sI, []) := by
    have hi1 := (evalProg_oracleFree (B := O) hofI hsI).1
    simpa using (evalProg_closedAt _ O pI [qW] [x] hclI).trans hi1
  set finArg := pairWord x stOut
  have hfinArgL : finArg.length ≤ polyBound cFinIn x.length := by
    have hstB := hStLen stOut hInvOut; have := le_polyBound_one x.length
    have := hcFinIn1 x.length; have := hcFinIn2 x.length; have := hcFinIn x.length
    have := const_le_polyBound 4 x.length; simp only [finArg, pairWord_length]; omega
  obtain ⟨sF, hsF⟩ := hevF finArg; have hsF_le := evalProg_steps_le hsF
  have hsF' : evalProg O pF (finArg :: stOut :: qW :: [x]) (polyBound cF finArg.length) =
      some (ev (pairWord x ((decodeWordList qW).map O)), sF, []) := by
    have hf1 := (evalProg_oracleFree (B := O) hofF hsF).1
    simpa [finArg, hSndOut] using
      (evalProg_closedAt _ O pF [finArg] (stOut :: qW :: [x]) hclF).trans hf1
  have hclq_le : polyBound cQL x.length ≤ polyBound cL1 x.length := by
    have := hcL1 x.length; have := polyBound_pos cB x.length
    have : polyBound cQL x.length * 1 ≤ polyBound cQL x.length * polyBound cB x.length :=
      Nat.mul_le_mul_left _ this
    omega
  have hloopB : qW.length * (B + 1) + 1 ≤ polyBound cL2 x.length + 1 := by
    have hm1 : qW.length * B ≤ polyBound cQL x.length * B := Nat.mul_le_mul_right B hqWlen
    have hm2 : polyBound cQL x.length * B ≤ polyBound cL1 x.length := hcL1 x.length
    have hm3 := hcL2 x.length
    have hmul : qW.length * (B + 1) = qW.length * B + qW.length := by
      simp only [Nat.mul_add, Nat.mul_one]
    omega
  have hsIB : polyBound cI qW.length ≤ polyBound cBI x.length :=
    le_trans (polyBound_mono_n cI hqWlen) (hcBI x.length)
  have hsFB : polyBound cF finArg.length ≤ polyBound cBF x.length :=
    le_trans (polyBound_mono_n cF hfinArgL) (hcBF x.length)
  set F := polyBound cT x.length
  have hFge : polyBound cq x.length + polyBound cBI x.length + polyBound cL2 x.length +
      polyBound cBF x.length + polyBound cFinIn x.length + 30 ≤ F := by
    have := hcT1 x.length; have := hcT2 x.length; have := hcT3 x.length; have := hcT4 x.length
    have := hcT x.length; have := const_le_polyBound 30 x.length; dsimp [F]; omega
  set sLoop := 1 + sI + sloop + 1
  set sPair := 1 + 1 + (2 * x.length + stOut.length) + 1
  have hsPairLe : sPair ≤ polyBound cFinIn x.length + 4 := by
    have : (pairWord x stOut).length = 2 * x.length + stOut.length + 1 := pairWord_length ..
    dsimp [sPair, finArg] at *; omega
  refine ⟨sq + (sLoop + (sPair + sF + 1) + 1) + 1, qsloop, ?_⟩
  have hLoopEv : evalProg O loopP [qW, x] (F - 2 - sq) = some (stOut, sLoop, qsloop) := by
    dsimp only [loopP]; rw [show F - 2 - sq = (F - 3 - sq) + 1 by omega, evalProg]
    simp [sel82_evalProg_var (by omega : 1 ≤ F - 3 - sq),
      evalProg_fuel_mono (f₂ := F - 3 - sq - 1) (by omega) hsI',
      evalLoop_fuel_mono (f₂ := F - 3 - sq - 1 - sI) (by omega) hloop,
      sLoop, show 1 + sI + sloop + 1 ≤ F - 3 - sq + 1 by omega]
  have hPairEv : evalProg O (.pairE (.var 2) (.var 0)) (stOut :: qW :: [x])
      (F - 3 - sq - sLoop) = some (finArg, sPair, []) := by
    rw [show F - 3 - sq - sLoop = (F - 4 - sq - sLoop) + 1 by dsimp [sLoop]; omega, evalProg]
    simp [sel82_evalProg_var (by dsimp [sLoop]; omega : 1 ≤ F - 4 - sq - sLoop),
      sel82_evalProg_var (by dsimp [sLoop]; omega : 1 ≤ F - 4 - sq - sLoop - 1),
      binOpCost, evalBinOp, finArg, sPair,
      show 1 + 1 + (2 * x.length + stOut.length) + 1 ≤ F - 4 - sq - sLoop + 1 by
        dsimp [sLoop, sPair] at *; omega]
  have hMid := sel82_evalProg_let
    (by dsimp [sLoop, sPair] at *; omega : sLoop + (sPair + sF + 1) + 1 ≤ F - 1 - sq)
    hLoopEv (by omega)
    (sel82_evalProg_let
      (by dsimp [sLoop, sPair] at *; omega : sPair + sF + 1 ≤ F - 2 - sq - sLoop)
      hPairEv (by omega) hsF' (by dsimp [sLoop, sPair] at *; omega))
    (by omega)
  dsimp only [fullP]
  simpa only [List.append_nil, List.nil_append] using
    sel82_evalProg_let (by dsimp [sLoop, sPair] at *; omega) hsq' (by omega) hMid le_rfl

/-- `≤_{tt}^p ⊆ ≤_T^p`. -/
theorem polyTTRed_imp_turing {A B : Lang} (h : PolyTTRed A B) : PolyTuringRed A B := by
  rcases h with ⟨qf, ev, hqf, hev, hEq⟩
  obtain ⟨p, c, hcl, hrun⟩ := tt_to_oracleProg hqf hev
  refine ⟨p, c, hcl, fun O x => let ⟨s, qs, h⟩ := hrun O x; ⟨_, s, qs, h⟩, fun x out s qs h1 => ?_⟩
  obtain ⟨s', qs', h1'⟩ := hrun B x
  rw [h1] at h1'
  have he : out = ev (pairWord x ((decodeWordList (qf x)).map B)) :=
    (Prod.mk.inj (Option.some.inj h1')).1
  rw [he]; exact (hEq x).symm

/-- `≤_{pos-tt}^p ⊆ ≤_pos^p`. -/
theorem polyPosTTRed_imp_posTuring {A B : Lang} (h : PolyPosTTRed A B) : PolyPosTuringRed A B := by
  rcases h with ⟨qf, ev, hqf, hev, hMono, hEq⟩
  obtain ⟨p, c, hcl, hrun⟩ := tt_to_oracleProg hqf hev
  refine ⟨p, c, hcl, fun O x => let ⟨s, qs, h⟩ := hrun O x; ⟨_, s, qs, h⟩,
    fun O₁ O₂ x out₁ out₂ s₁ s₂ qs₁ qs₂ hle h1 h2 ho1 => ?_,
    fun x out s qs h1 => ?_⟩
  · obtain ⟨s₁', qs₁', h1'⟩ := hrun O₁ x; obtain ⟨s₂', qs₂', h2'⟩ := hrun O₂ x
    rw [h1] at h1'; rw [h2] at h2'
    have he1 : out₁ = ev (pairWord x ((decodeWordList (qf x)).map O₁)) :=
      (Prod.mk.inj (Option.some.inj h1')).1
    have he2 : out₂ = ev (pairWord x ((decodeWordList (qf x)).map O₂)) :=
      (Prod.mk.inj (Option.some.inj h2')).1
    rw [he1] at ho1; rw [he2]
    exact hMono x _ _ (by simp) (bitwiseLe_map fun q _ => hle q) ho1
  · obtain ⟨s', qs', h1'⟩ := hrun B x
    rw [h1] at h1'
    have he : out = ev (pairWord x ((decodeWordList (qf x)).map B)) :=
      (Prod.mk.inj (Option.some.inj h1')).1
    rw [he]; exact (hEq x).symm

/-- Unified Selman (1982) reducibility inclusion lattice:
`≤_m^p ⊆ ≤_d^p ⊆ ≤_{pos-tt}^p ⊆ ≤_pos^p ⊆ ≤_T^p`, `≤_m^p ⊆ ≤_c^p ⊆ ≤_{pos-tt}^p`, and
`≤_{pos-tt}^p ⊆ ≤_{tt}^p ⊆ ≤_T^p`. -/
theorem sel82_reducibility_inclusion_lattice (A B : Lang) :
    (PolyManyOneRed A B → PolyDisjRed A B) ∧
    (PolyManyOneRed A B → PolyConjRed A B) ∧
    (PolyDisjRed A B → PolyPosTTRed A B) ∧
    (PolyConjRed A B → PolyPosTTRed A B) ∧
    (PolyPosTTRed A B → PolyTTRed A B) ∧
    (PolyPosTTRed A B → PolyPosTuringRed A B) ∧
    (PolyTTRed A B → PolyTuringRed A B) ∧
    (PolyPosTuringRed A B → PolyTuringRed A B) :=
  ⟨polyManyOneRed_imp_disj, polyManyOneRed_imp_conj, polyDisjRed_imp_posTT, polyConjRed_imp_posTT,
   polyPosTTRed_imp_tt, polyPosTTRed_imp_posTuring, polyTTRed_imp_turing,
   polyPosTuringRed_imp_turing⟩

/-! ## Section 2: Reflexivity, Transitivity & Complementation Laws -/

/-- Reflexivity of `≤_m^p`. -/
theorem polyManyOneRed_refl (A : Lang) : PolyManyOneRed A A := ⟨fun x => x, polyFn_id, fun _ => rfl⟩

/-- Transitivity of `≤_m^p`. -/
theorem polyManyOneRed_trans {A B C : Lang} (h1 : PolyManyOneRed A B) (h2 : PolyManyOneRed B C) :
    PolyManyOneRed A C := by
  rcases h1 with ⟨f, hf, hEq1⟩; rcases h2 with ⟨g, hg, hEq2⟩
  exact ⟨fun x => g (f x), polyFn_comp hg hf, fun x => (hEq1 x).trans (hEq2 (f x))⟩

/-- Reflexivity of `≤_d^p`. -/
theorem polyDisjRed_refl (A : Lang) : PolyDisjRed A A :=
  polyManyOneRed_imp_disj (polyManyOneRed_refl A)

/-- Reflexivity of `≤_c^p`. -/
theorem polyConjRed_refl (A : Lang) : PolyConjRed A A :=
  polyManyOneRed_imp_conj (polyManyOneRed_refl A)

/-- Reflexivity of `≤_{pos-tt}^p`. -/
theorem polyPosTTRed_refl (A : Lang) : PolyPosTTRed A A :=
  polyDisjRed_imp_posTT (polyDisjRed_refl A)

/-- Reflexivity of `≤_{tt}^p`. -/
theorem polyTTRed_refl (A : Lang) : PolyTTRed A A :=
  polyPosTTRed_imp_tt (polyPosTTRed_refl A)

/-- Reflexivity of `≤_pos^p`. -/
theorem polyPosTuringRed_refl (A : Lang) : PolyPosTuringRed A A :=
  polyPosTTRed_imp_posTuring (polyPosTTRed_refl A)

/-- Reflexivity of `≤_T^p`. -/
theorem polyTuringRed_refl (A : Lang) : PolyTuringRed A A :=
  polyPosTuringRed_imp_turing (polyPosTuringRed_refl A)

/-- In-order word-list concatenation `appendWordList a b := revAppendList (revAppendList a []) b`. -/
def appendWordList (a b : Word) : Word := revAppendList (revAppendList a []) b

/-- `appendWordList a (encodeWordList bs) = encodeWordList (decodeWordList a ++ bs)`. -/
theorem appendWordList_encodeWordList (a : Word) (bs : List Word) :
    appendWordList a (encodeWordList bs) = encodeWordList (decodeWordList a ++ bs) := by
  unfold appendWordList
  have h1 : revAppendList a [] = encodeWordList (decodeWordList a).reverse := by
    simpa [encodeWordList_nil] using revAppendList_encodeWordList a []
  rw [h1, revAppendList_encodeWordList, decodeWordList_encodeWordList, List.reverse_reverse]

/-- `appendWordList (fstWord w) (sndWord w)` is computable in `PolyFn`. -/
theorem polyFn_appendWordList : PolyFn (fun w => appendWordList (fstWord w) (sndWord w)) :=
  polyFn_of_eq (polyFn_comp polyFn_revAppendList
    (polyFn_pair (polyFn_comp polyFn_revAppendList (polyFn_pair (polyFn_fst polyFn_id)
      (polyFn_const []))) (polyFn_snd polyFn_id))) (fun _ => by simp [appendWordList])

/-- Polynomial-time in-order word-list flattening (`List.flatMap`). -/
theorem polyFn_wordList_flatMap {qf₁ qf₂ : Word → Word} (h1 : PolyFn qf₁) (h2 : PolyFn qf₂) :
    PolyFn (fun x =>
      encodeWordList ((decodeWordList (qf₁ x)).flatMap (fun u => decodeWordList (qf₂ u)))) := by
  have hRev1 := polyFn_wordList_rev h1
  obtain ⟨c1L, hc1L⟩ := polyFn_length_bound hRev1
  obtain ⟨c2L, hc2L⟩ := polyFn_length_bound h2
  obtain ⟨cM, hcM⟩ := polyBound_comp_le c2L c1L
  obtain ⟨cA, hcA⟩ := polyBound_mul_le c1L cM
  have hStep : PolyFn (fun w => appendWordList (qf₂ (fstWord (sndWord w)))
      (sndWord (sndWord w))) :=
    polyFn_of_eq (polyFn_comp polyFn_appendWordList
      (polyFn_pair (polyFn_comp h2 (polyFn_fst (polyFn_snd polyFn_id)))
        (polyFn_snd (polyFn_snd polyFn_id)))) (fun _ => by simp)
  have hEncLen : ∀ w : Word, (encodeWordList (decodeWordList w)).length ≤ w.length := by
    have haux : ∀ k rem, (encodeWordList (decodeWordListAux k rem)).length ≤ rem.length := by
      intro k; induction k with
      | zero => intro _; simp [decodeWordListAux]
      | succ k ih =>
          intro rem; simp only [decodeWordListAux]
          cases hu : unpairWord rem with
          | none => simp
          | some p =>
              rcases p with ⟨u, rest⟩
              have hrem := unpairWord_sound hu
              have hih := ih rest
              rw [hrem]; simp only [encodeWordList_cons, pairWord_length]; omega
    intro w; exact haux w.length w
  have hAppLen : ∀ (a : Word) (bs : List Word),
      (appendWordList a (encodeWordList bs)).length ≤ a.length + (encodeWordList bs).length := by
    intro a bs; rw [appendWordList_encodeWordList]
    have hlen : ∀ (as bs : List Word),
        (encodeWordList (as ++ bs)).length = (encodeWordList as).length + (encodeWordList bs).length :=
      by intro as; induction as with
         | nil => intro _; simp | cons u us ih => intro bs; simp [ih bs]; omega
    rw [hlen]; have := hEncLen a; omega
  have hFold := polyFn_wordList_fold_idx
    (step := fun _ u acc => appendWordList (qf₂ u) acc)
    (P := fun x k _ acc => ∃ ws, acc = encodeWordList ws ∧ acc.length ≤ k * polyBound cM x.length)
    (cA := cA) hRev1 (polyFn_const []) hStep
    (fun _ => ⟨⟨[], rfl, by simp⟩, by simp⟩)
    (fun x k _ u _ acc hlen hsum ⟨ws, hws, hacc⟩ => by
      subst hws
      have huL : u.length ≤ polyBound c1L x.length := by have := hc1L x; omega
      have hq2L : (qf₂ u).length ≤ polyBound cM x.length :=
        le_trans (hc2L u) (le_trans (polyBound_mono_n c2L huL) (hcM x.length))
      have haL := hAppLen (qf₂ u) ws
      have hnew : (appendWordList (qf₂ u) (encodeWordList ws)).length ≤
          (k + 1) * polyBound cM x.length := by
        have hkm : k * polyBound cM x.length + polyBound cM x.length = (k + 1) * polyBound cM x.length := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hk1 : k + 1 ≤ polyBound c1L x.length := by have := hc1L x; omega
      exact ⟨⟨decodeWordList (qf₂ u) ++ ws, appendWordList_encodeWordList _ _, hnew⟩,
        le_trans hnew (le_trans (Nat.mul_le_mul_right _ hk1) (hcA x.length))⟩)
  have hRun : ∀ (ws accWs : List Word),
      ws.reverse.foldl (fun acc u => appendWordList (qf₂ u) acc) (encodeWordList accWs) =
        encodeWordList (ws.flatMap (fun u => decodeWordList (qf₂ u)) ++ accWs) := by
    intro ws; induction ws with
    | nil => intro accWs; simp
    | cons u us ih =>
        intro accWs
        simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih accWs, appendWordList_encodeWordList, List.flatMap_cons, List.append_assoc]
  exact polyFn_of_eq hFold (fun x => by
    have h0 := hRun (decodeWordList (qf₁ x)) []
    simpa [decodeWordList_encodeWordList, encodeWordList_nil] using h0)

/-- Transitivity of `≤_d^p`. -/
theorem polyDisjRed_trans {A B C : Lang} (h1 : PolyDisjRed A B) (h2 : PolyDisjRed B C) :
    PolyDisjRed A C := by
  rcases h1 with ⟨qf₁, hqf₁, hEq1⟩; rcases h2 with ⟨qf₂, hqf₂, hEq2⟩
  refine ⟨fun x => encodeWordList ((decodeWordList (qf₁ x)).flatMap (fun u => decodeWordList (qf₂ u))),
    polyFn_wordList_flatMap hqf₁ hqf₂, fun x => ?_⟩
  rw [decodeWordList_encodeWordList, hEq1 x]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_flatMap]
  constructor
  · rintro ⟨u, hu, hBu⟩
    rw [hEq2 u, List.any_eq_true] at hBu
    rcases hBu with ⟨v, hv, hCv⟩; exact ⟨v, ⟨u, hu, hv⟩, hCv⟩
  · rintro ⟨v, ⟨u, hu, hv⟩, hCv⟩
    refine ⟨u, hu, ?_⟩; rw [hEq2 u, List.any_eq_true]; exact ⟨v, hv, hCv⟩

/-- Transitivity of `≤_c^p`. -/
theorem polyConjRed_trans {A B C : Lang} (h1 : PolyConjRed A B) (h2 : PolyConjRed B C) :
    PolyConjRed A C := by
  rcases h1 with ⟨qf₁, hqf₁, hEq1⟩; rcases h2 with ⟨qf₂, hqf₂, hEq2⟩
  refine ⟨fun x => encodeWordList ((decodeWordList (qf₁ x)).flatMap (fun u => decodeWordList (qf₂ u))),
    polyFn_wordList_flatMap hqf₁ hqf₂, fun x => ?_⟩
  rw [decodeWordList_encodeWordList, hEq1 x]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_flatMap]
  constructor
  · intro hall v ⟨u, hu, hv⟩
    have hBu := hall u hu; rw [hEq2 u, List.all_eq_true] at hBu; exact hBu v hv
  · intro hall u hu
    rw [hEq2 u, List.all_eq_true]; exact fun v hv => hall v ⟨u, hu, hv⟩

/-- Helper evaluator for truth-table composition: given outer query list `us`, inner query
generator `qf₂`, inner evaluator `ev₂`, and flattened answer bitvector `v`, computes the vector
of inner truth-table outputs on `us` by slicing `v` sequentially. -/
def composeTTVec (qf₂ ev₂ : Word → Word) : List Word → Word → Word
  | [], _ => []
  | u :: us, v =>
      let k := (decodeWordList (qf₂ u)).length
      wordToBool (ev₂ (pairWord u (v.take k))) :: composeTTVec qf₂ ev₂ us (v.drop k)

private theorem composeTTVec_map (qf₂ ev₂ : Word → Word) (C : Lang) :
    ∀ (us : List Word) (rest : Word),
      composeTTVec qf₂ ev₂ us ((us.flatMap (fun u => decodeWordList (qf₂ u))).map C ++ rest) =
        us.map (fun u => wordToBool (ev₂ (pairWord u ((decodeWordList (qf₂ u)).map C))))
  | [], _ => rfl
  | u :: us, rest => by
      simp only [composeTTVec, List.flatMap_cons, List.map_append, List.append_assoc, List.map_cons]
      have hlen : ((decodeWordList (qf₂ u)).map C).length = (decodeWordList (qf₂ u)).length := by
        simp
      rw [← hlen, List.take_left, List.drop_left, composeTTVec_map qf₂ ev₂ C us rest]

private theorem composeTTVec_length (qf₂ ev₂ : Word → Word) :
    ∀ (us : List Word) (v : Word), (composeTTVec qf₂ ev₂ us v).length = us.length
  | [], _ => rfl
  | u :: us, v => by simp [composeTTVec, composeTTVec_length qf₂ ev₂ us]

private theorem composeTTVec_mono {qf₂ ev₂ : Word → Word}
    (hMono₂ : ∀ u v₁ v₂, v₁.length = (decodeWordList (qf₂ u)).length → BitwiseLe v₁ v₂ →
      wordToBool (ev₂ (pairWord u v₁)) = true → wordToBool (ev₂ (pairWord u v₂)) = true) :
    ∀ (us : List Word) {v₁ v₂ : Word},
      v₁.length = (us.flatMap (fun u => decodeWordList (qf₂ u))).length →
      BitwiseLe v₁ v₂ →
      BitwiseLe (composeTTVec qf₂ ev₂ us v₁) (composeTTVec qf₂ ev₂ us v₂)
  | [], _, _, _, _ => List.Forall₂.nil
  | u :: us, v₁, v₂, hlen, hle => by
      simp only [List.flatMap_cons, List.length_append] at hlen
      set k := (decodeWordList (qf₂ u)).length
      have htk : (v₁.take k).length = k := by simp [List.length_take]; omega
      have hdr : (v₁.drop k).length = (us.flatMap (fun u => decodeWordList (qf₂ u))).length := by
        simp only [List.length_drop, k]; omega
      exact List.Forall₂.cons (hMono₂ u _ _ htk (bitwiseLe_take hle k))
        (composeTTVec_mono hMono₂ us hdr (bitwiseLe_drop hle k))

private theorem polyFn_composeTTVec {qf₁ qf₂ ev₂ : Word → Word}
    (hqf₁ : PolyFn qf₁) (hqf₂ : PolyFn qf₂) (hev₂ : PolyFn ev₂) :
    PolyFn (fun w => composeTTVec qf₂ ev₂ (decodeWordList (qf₁ (fstWord w))) (sndWord w)) := by
  -- Slice k = (decodeWordList (qf₂ u)).length bits from remV using polyFn_wordList_fold!
  have hTakeDrop : PolyFn (fun p =>
      let k := (decodeWordList (fstWord p)).length
      pairWord ((sndWord p).drop k) ((sndWord p).take k).reverse) := by
    obtain ⟨cA1, hcA1⟩ := polyBound_add_le 1 1; obtain ⟨cA, hcA⟩ := polyBound_add_le cA1 1
    let stepTD : Word → Word → Word → Word := fun _ _ st =>
      let rv := fstWord st; let tk := sndWord st
      match rv with
      | [] => pairWord [] tk
      | b :: bs => pairWord bs (b :: tk)
    have hStepTD : PolyFn (fun w => stepTD (fstWord w) (fstWord (sndWord w))
        (sndWord (sndWord w))) := by
      have hSt := polyFn_snd (polyFn_snd polyFn_id)
      have hRv := polyFn_fst hSt; have hTk := polyFn_snd hSt
      have hNil := polyFn_unary .isNil hRv
      have hElse := polyFn_pair (polyFn_unary .tailW hRv) (polyFn_append (polyFn_unary .headBit hRv) hTk)
      exact polyFn_of_eq (polyFn_ite hNil (polyFn_pair (polyFn_const []) hTk) hElse) (fun w => by
        cases h : fstWord (sndWord (sndWord w)) <;> simp [stepTD, h, evalUnaryOp])
    have hFold := polyFn_wordList_fold
      (step := stepTD)
      (P := fun p st => ∃ rv tk, st = pairWord rv tk ∧ rv.length + tk.length ≤ p.length) (cA := cA)
      (polyFn_fst polyFn_id) (polyFn_pair (polyFn_snd polyFn_id) (polyFn_const [])) hStepTD
      (fun p => ⟨⟨sndWord p, [], rfl, by simp [sndWord_length_le]⟩, by
        have := sndWord_length_le p; have := le_polyBound_one p.length
        have := hcA1 p.length; have := hcA p.length; have := polyBound_pos 1 p.length
        simp only [pairWord_length, List.length_nil]; omega⟩)
      (fun p _ st ⟨rv, tk, hst, hle⟩ _ => by
        subst hst; cases rv with
        | nil =>
            refine ⟨⟨[], tk, by simp [stepTD], by simpa using hle⟩, ?_⟩
            have := le_polyBound_one p.length; have := hcA1 p.length; have := hcA p.length
            have := polyBound_pos 1 p.length
            simp only [stepTD, fstWord_pairWord, sndWord_pairWord, pairWord_length, List.length_nil]
            omega
        | cons b bs =>
            refine ⟨⟨bs, b :: tk, by simp [stepTD], by simp at hle ⊢; omega⟩, ?_⟩
            have := le_polyBound_one p.length; have := hcA1 p.length; have := hcA p.length
            have := polyBound_pos 1 p.length
            simp only [stepTD, fstWord_pairWord, sndWord_pairWord, pairWord_length, List.length_cons]
            simp at hle; omega)
    have hRun : ∀ (p : Word) (ws : List Word) (rv tk : Word),
        ws.foldl (fun st u => stepTD p u st) (pairWord rv tk) =
          pairWord (rv.drop ws.length) ((rv.take ws.length).reverse ++ tk) := by
      intro p ws; induction ws with
      | nil => intro rv tk; simp
      | cons _ us ih =>
          intro rv tk; cases rv with
          | nil => simpa [stepTD] using ih [] tk
          | cons b bs =>
              simp only [List.foldl_cons, stepTD, fstWord_pairWord, sndWord_pairWord, ih bs (b :: tk),
                List.length_cons, List.drop_succ_cons, List.take_succ_cons, List.reverse_cons,
                List.append_assoc, List.singleton_append]
    exact polyFn_of_eq hFold (fun p => by simpa using hRun p (decodeWordList (fstWord p)) (sndWord p) [])
  -- Now fold over decodeWordList (qf₁ (fstWord w)) maintaining pairWord remV outRev
  obtain ⟨cQ1, hcQ1⟩ := polyFn_length_bound hqf₁
  obtain ⟨cA1, hcA1⟩ := polyBound_add_le 1 1
  obtain ⟨cA2, hcA2⟩ := polyBound_add_le cA1 cQ1
  obtain ⟨cA, hcA⟩ := polyBound_add_le cA2 2
  let stepC : Word → Word → Word → Word := fun _ u st =>
    let rv := fstWord st; let outRev := sndWord st
    let k := (decodeWordList (qf₂ u)).length
    pairWord (rv.drop k) (wordToBool (ev₂ (pairWord u (rv.take k))) :: outRev)
  have hStepC : PolyFn (fun w => stepC (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w))) := by
    have hU := polyFn_fst (polyFn_snd polyFn_id)
    have hSt := polyFn_snd (polyFn_snd polyFn_id)
    have hRv := polyFn_fst hSt; have hOut := polyFn_snd hSt
    have hTD := polyFn_comp hTakeDrop (polyFn_pair (polyFn_comp hqf₂ hU) hRv)
    have hTk : PolyFn (fun w =>
        (fstWord (sndWord (sndWord w))).take (decodeWordList (qf₂ (fstWord (sndWord w)))).length) :=
      polyFn_of_eq (polyFn_unary .revW (polyFn_snd hTD)) (fun _ => by simp [evalUnaryOp])
    have hBit := polyFn_toBoolWord (polyFn_comp hev₂ (polyFn_pair hU hTk))
    exact polyFn_of_eq (polyFn_pair (polyFn_fst hTD) (polyFn_append hBit hOut))
      (fun _ => by simp [stepC])
  have hFold := polyFn_wordList_fold_idx
    (step := stepC)
    (P := fun w k _ st => ∃ rv outRev, st = pairWord rv outRev ∧
      rv.length ≤ w.length ∧ outRev.length ≤ k) (cA := cA)
    (polyFn_comp hqf₁ (polyFn_fst polyFn_id))
    (polyFn_pair (polyFn_snd polyFn_id) (polyFn_const [])) hStepC
    (fun w => ⟨⟨sndWord w, [], rfl, sndWord_length_le w, by simp⟩, by
      have := sndWord_length_le w; have := le_polyBound_one w.length
      have := hcA1 w.length; have := hcA2 w.length; have := hcA w.length
      have := const_le_polyBound 2 w.length; simp only [pairWord_length, List.length_nil]; omega⟩)
    (fun w k _ u _ st hlen hsum ⟨rv, outRev, hst, hrvL, houtL⟩ => by
      subst hst
      have hk1 : k + 1 ≤ (qf₁ (fstWord w)).length := by omega
      have hq1B : (qf₁ (fstWord w)).length ≤ polyBound cQ1 w.length :=
        le_trans (hcQ1 (fstWord w)) (polyBound_mono_n cQ1 (fstWord_length_le w))
      refine ⟨⟨rv.drop (decodeWordList (qf₂ u)).length,
        wordToBool (ev₂ (pairWord u (rv.take (decodeWordList (qf₂ u)).length))) :: outRev,
        by simp [stepC], by simp; omega, by simp; omega⟩, ?_⟩
      have := le_polyBound_one w.length; have := hcA1 w.length; have := hcA2 w.length
      have := hcA w.length; have := const_le_polyBound 2 w.length
      simp only [stepC, fstWord_pairWord, sndWord_pairWord, pairWord_length, List.length_drop,
        List.length_cons]; omega)
  have hRun : ∀ (w : Word) (us : List Word) (rv outRev : Word),
      sndWord (us.foldl (fun st u => stepC w u st) (pairWord rv outRev)) =
        (composeTTVec qf₂ ev₂ us rv).reverse ++ outRev := by
    intro w us; induction us with
    | nil => intro rv outRev; simp [composeTTVec]
    | cons u us ih =>
        intro rv outRev
        simp only [List.foldl_cons, stepC, fstWord_pairWord, sndWord_pairWord, ih,
          composeTTVec, List.reverse_cons, List.append_assoc, List.singleton_append]
  exact polyFn_of_eq (polyFn_unary .revW (polyFn_snd hFold)) (fun w => by
    have h0 := hRun w (decodeWordList (qf₁ (fstWord w))) (sndWord w) []
    simp only [List.append_nil] at h0
    simp only [evalUnaryOp, h0, List.reverse_reverse])

/-- Transitivity of `≤_{tt}^p`. -/
theorem polyTTRed_trans {A B C : Lang} (h1 : PolyTTRed A B) (h2 : PolyTTRed B C) :
    PolyTTRed A C := by
  rcases h1 with ⟨qf₁, ev₁, hqf₁, hev₁, hEq1⟩; rcases h2 with ⟨qf₂, ev₂, hqf₂, hev₂, hEq2⟩
  refine ⟨fun x => encodeWordList ((decodeWordList (qf₁ x)).flatMap (fun u => decodeWordList (qf₂ u))),
    fun w => ev₁ (pairWord (fstWord w) (composeTTVec qf₂ ev₂ (decodeWordList (qf₁ (fstWord w)))
      (sndWord w))),
    polyFn_wordList_flatMap hqf₁ hqf₂,
    polyFn_comp hev₁ (polyFn_pair (polyFn_fst polyFn_id) (polyFn_composeTTVec hqf₁ hqf₂ hev₂)),
    fun x => ?_⟩
  simp only [decodeWordList_encodeWordList, fstWord_pairWord, sndWord_pairWord]
  have hVec : composeTTVec qf₂ ev₂ (decodeWordList (qf₁ x))
      (((decodeWordList (qf₁ x)).flatMap (fun u => decodeWordList (qf₂ u))).map C) =
      (decodeWordList (qf₁ x)).map B := by
    have h0 := composeTTVec_map qf₂ ev₂ C (decodeWordList (qf₁ x)) []
    simp only [List.append_nil] at h0; rw [h0]
    exact List.map_congr_left fun u _ => (hEq2 u).symm
  rw [hVec, hEq1 x]

/-- Transitivity of `≤_{pos-tt}^p`. -/
theorem polyPosTTRed_trans {A B C : Lang} (h1 : PolyPosTTRed A B) (h2 : PolyPosTTRed B C) :
    PolyPosTTRed A C := by
  rcases h1 with ⟨qf₁, ev₁, hqf₁, hev₁, hMono₁, hEq1⟩
  rcases h2 with ⟨qf₂, ev₂, hqf₂, hev₂, hMono₂, hEq2⟩
  refine ⟨fun x => encodeWordList ((decodeWordList (qf₁ x)).flatMap (fun u => decodeWordList (qf₂ u))),
    fun w => ev₁ (pairWord (fstWord w) (composeTTVec qf₂ ev₂ (decodeWordList (qf₁ (fstWord w)))
      (sndWord w))),
    polyFn_wordList_flatMap hqf₁ hqf₂,
    polyFn_comp hev₁ (polyFn_pair (polyFn_fst polyFn_id) (polyFn_composeTTVec hqf₁ hqf₂ hev₂)),
    fun x v₁ v₂ hlen hle hEv1 => ?_, fun x => ?_⟩
  · simp only [fstWord_pairWord, sndWord_pairWord] at hEv1 ⊢
    rw [decodeWordList_encodeWordList] at hlen
    exact hMono₁ x _ _ (composeTTVec_length qf₂ ev₂ _ v₁)
      (composeTTVec_mono hMono₂ (decodeWordList (qf₁ x)) hlen hle) hEv1
  · simp only [decodeWordList_encodeWordList, fstWord_pairWord, sndWord_pairWord]
    have hVec : composeTTVec qf₂ ev₂ (decodeWordList (qf₁ x))
        (((decodeWordList (qf₁ x)).flatMap (fun u => decodeWordList (qf₂ u))).map C) =
        (decodeWordList (qf₁ x)).map B := by
      have h0 := composeTTVec_map qf₂ ev₂ C (decodeWordList (qf₁ x)) []
      simp only [List.append_nil] at h0; rw [h0]
      exact List.map_congr_left fun u _ => (hEq2 u).symm
    rw [hVec, hEq1 x]

/-- Helper turning any `OracleProg` returning `out` into one returning `[wordToBool out]`. -/
private def toBoolProg (p : OracleProg) : OracleProg :=
  .ite p (.const [true]) (.const [false])

private theorem evalProg_toBoolProg {O : Lang} {p : OracleProg} {env : List Word} {out : Word}
    {f s : Nat} {qs : List Word} (h : evalProg O p env f = some (out, s, qs)) :
    evalProg O (toBoolProg p) env (f + 4) = some ([wordToBool out], s + 3, qs) := by
  have hs := evalProg_steps_le h
  have h1 := evalProg_fuel_mono (f₂ := f + 3) (by omega) h
  have hbr : ∀ b : Bool, evalProg O (.const [b]) env (f + 3 - s) = some ([b], 2, []) := by
    intro b; have hp : f + 3 - s = (f + 2 - s) + 1 := by omega
    rw [hp, evalProg]; simp [show 2 ≤ f + 2 - s + 1 by omega]
  change evalProg O (toBoolProg p) env ((f + 3) + 1) = _
  rw [toBoolProg, evalProg]
  cases hb : wordToBool out with
  | true => simp [h1, hb, hbr true, show s + 2 + 1 ≤ f + 3 + 1 by omega]
  | false => simp [h1, hb, hbr false, show s + 2 + 1 ≤ f + 3 + 1 by omega]

private theorem closedAt_inlineOracle {qBody : OracleProg} (hclQ : closedAt 1 qBody = true) :
    ∀ (d : Nat) (p : OracleProg), closedAt d p = true →
      closedAt d (inlineOracleAt (fun _ => qBody) d p) = true := by
  intro d p hp; induction p generalizing d with
  | var _ | const _ => exact hp
  | unary _ _ ih => exact ih d hp
  | binary _ _ _ ih₁ ih₂ =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ih₁ d hp.1, ih₂ d hp.2]
  | ite _ _ _ ihc iht ihf =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ihc d hp.1.1, iht d hp.1.2, ihf d hp.2]
  | letE _ _ ihv ihb =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ihv d hp.1, ihb (d + 1) hp.2]
  | loopBits _ _ _ ihx ihi ihs =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ihx d hp.1.1, ihi d hp.1.2, ihs (d + 2) hp.2]
  | oracleQuery _ ih =>
      simp only [closedAt] at hp
      simp [inlineOracleAt, closedAt, ih d hp, closedAt_mono (by omega : 1 ≤ d + 1) qBody hclQ]
  | simProg _ _ _ _ ihc iha iht ihb =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ihc d hp.1.1.1, iha d hp.1.1.2, iht d hp.1.2, ihb d hp.2]

private theorem polyTuringRed_compose_eval {p₁ p₂ : OracleProg} {c₁ c₂ : Nat}
    (hcl₁ : closedAt 1 p₁ = true) (hcl₂ : closedAt 1 p₂ = true)
    (hHalt₁ : ∀ O x, ∃ out s qs, evalProg O p₁ [x] (polyBound c₁ x.length) = some (out, s, qs))
    (hHalt₂ : ∀ O x, ∃ out s qs, evalProg O p₂ [x] (polyBound c₂ x.length) = some (out, s, qs)) :
    let qBody := toBoolProg p₂
    let pComp := inlineOracleAt (fun _ => qBody) 1 p₁
    let midOf : Lang → Lang := fun O q =>
      match evalProg O p₂ [q] (polyBound c₂ q.length) with
      | some (out, _, _) => wordToBool out | none => false
    ∃ cTot, closedAt 1 pComp = true ∧
      ∀ (O : Lang) (x : Word), ∃ out s₁ qs₁ s' qs',
        evalProg (midOf O) p₁ [x] (polyBound c₁ x.length) = some (out, s₁, qs₁) ∧
        evalProg O pComp [x] (polyBound cTot x.length) = some (out, s', qs') := by
  let qBody := toBoolProg p₂
  have hclQ : closedAt 1 qBody = true := by simp [qBody, toBoolProg, closedAt, hcl₂]
  let pComp := inlineOracleAt (fun _ => qBody) 1 p₁
  have hclComp : closedAt 1 pComp = true := closedAt_inlineOracle hclQ 1 p₁ hcl₁
  obtain ⟨cQmax, hcQmax⟩ := polyBound_add_le 1 c₁
  obtain ⟨cBq1, hcBq1⟩ := polyBound_comp_le c₂ cQmax
  obtain ⟨cBq, hcBq⟩ := polyBound_add_le cBq1 6
  obtain ⟨cTot, hcTot⟩ := polyBound_mul_le c₁ cBq
  refine ⟨cTot, hclComp, fun O x => ?_⟩
  let midOf : Lang → Lang := fun O q =>
    match evalProg O p₂ [q] (polyBound c₂ q.length) with
    | some (out, _, _) => wordToBool out | none => false
  obtain ⟨out, s₁, qs₁, hev₁⟩ := hHalt₁ (midOf O) x
  have hs₁ := evalProg_steps_le hev₁
  have hqMax : ∀ q ∈ qs₁, q.length ≤ polyBound cQmax x.length := by
    intro q hq
    have hql := evalProg_query_length_le hev₁ hq
    simp only [envMaxLen_cons, envMaxLen_nil, Nat.max_zero] at hql
    have := le_polyBound_one x.length; have := hcQmax x.length; omega
  set Bq := polyBound cBq1 x.length + 4
  have hQ : ∀ q : Word, q.length ≤ polyBound cQmax x.length →
      ∃ sq qsq, sq ≤ Bq ∧ evalProg O qBody [q] Bq = some ([midOf O q], sq, qsq) := by
    intro q hq
    obtain ⟨outq, sq, qsq, hqev⟩ := hHalt₂ O q
    have hsq := evalProg_steps_le hqev
    have hbq : polyBound c₂ q.length + 4 ≤ Bq := by
      have := le_trans (polyBound_mono_n c₂ hq) (hcBq1 x.length); dsimp [Bq]; omega
    refine ⟨sq + 3, qsq, by omega, ?_⟩
    simpa [midOf, hqev] using evalProg_fuel_mono hbq (evalProg_toBoolProg hqev)
  obtain ⟨s', qs', _, hevComp⟩ := evalProg_inlineOracle hclQ hQ hcl₁ hev₁ hqMax
  have hBqLe : Bq + 2 ≤ polyBound cBq x.length := by
    have := hcBq x.length; have := const_le_polyBound 6 x.length; dsimp [Bq]; omega
  exact ⟨out, s₁, qs₁, s', qs', hev₁,
    evalProg_fuel_mono (le_trans (Nat.mul_le_mul hs₁ hBqLe) (hcTot x.length)) hevComp⟩

/-- Transitivity of `≤_T^p`. -/
theorem polyTuringRed_trans {A B C : Lang} (h1 : PolyTuringRed A B) (h2 : PolyTuringRed B C) :
    PolyTuringRed A C := by
  rcases h1 with ⟨p₁, c₁, hcl₁, hHalt₁, hDec₁⟩
  rcases h2 with ⟨p₂, c₂, hcl₂, hHalt₂, hDec₂⟩
  obtain ⟨cTot, hclComp, hEval⟩ := polyTuringRed_compose_eval hcl₁ hcl₂ hHalt₁ hHalt₂
  refine ⟨_, cTot, hclComp, fun O x => ?_, fun x out s qs hev => ?_⟩
  · obtain ⟨out, _, _, s', qs', _, hcomp⟩ := hEval O x; exact ⟨out, s', qs', hcomp⟩
  · obtain ⟨out', s₁, qs₁, _, _, h1', hcomp⟩ := hEval C x
    rw [hev] at hcomp; have heq : out = out' := (Prod.mk.inj (Option.some.inj hcomp)).1
    have hOeq : (fun q => match evalProg C p₂ [q] (polyBound c₂ q.length) with
        | some (o, _, _) => wordToBool o | none => false) = B := by
      funext q; obtain ⟨oq, sq, qsq, hq⟩ := hHalt₂ C q; simp [hq, hDec₂ q oq sq qsq hq]
    dsimp only at h1'; rw [hOeq] at h1'; rw [heq]; exact hDec₁ x out' s₁ qs₁ h1'

/-- Transitivity of `≤_pos^p`. -/
theorem polyPosTuringRed_trans {A B C : Lang}
    (h1 : PolyPosTuringRed A B) (h2 : PolyPosTuringRed B C) : PolyPosTuringRed A C := by
  rcases h1 with ⟨p₁, c₁, hcl₁, hHalt₁, hMono₁, hDec₁⟩
  rcases h2 with ⟨p₂, c₂, hcl₂, hHalt₂, hMono₂, hDec₂⟩
  obtain ⟨cTot, hclComp, hEval⟩ := polyTuringRed_compose_eval hcl₁ hcl₂ hHalt₁ hHalt₂
  refine ⟨_, cTot, hclComp, fun O x => ?_,
    fun O₁ O₂ x out₁ out₂ s₁ s₂ qs₁ qs₂ hle hEv1 hEv2 ho1 => ?_, fun x out s qs hev => ?_⟩
  · obtain ⟨out, _, _, s', qs', _, hcomp⟩ := hEval O x; exact ⟨out, s', qs', hcomp⟩
  · obtain ⟨o₁, t₁, q₁, _, _, hm1, hc1⟩ := hEval O₁ x
    obtain ⟨o₂, t₂, q₂, _, _, hm2, hc2⟩ := hEval O₂ x
    rw [hEv1] at hc1; rw [hEv2] at hc2
    have he1 : out₁ = o₁ := (Prod.mk.inj (Option.some.inj hc1)).1
    have he2 : out₂ = o₂ := (Prod.mk.inj (Option.some.inj hc2)).1
    have hMidLe : OracleLe (fun q => match evalProg O₁ p₂ [q] (polyBound c₂ q.length) with
        | some (o, _, _) => wordToBool o | none => false)
        (fun q => match evalProg O₂ p₂ [q] (polyBound c₂ q.length) with
        | some (o, _, _) => wordToBool o | none => false) := by
      intro q hq
      obtain ⟨oq1, sq1, qsq1, hq1⟩ := hHalt₂ O₁ q
      obtain ⟨oq2, sq2, qsq2, hq2⟩ := hHalt₂ O₂ q
      simp only [hq1, hq2] at hq ⊢
      exact hMono₂ O₁ O₂ q oq1 oq2 sq1 sq2 qsq1 qsq2 hle hq1 hq2 hq
    rw [he1] at ho1; rw [he2]
    exact hMono₁ _ _ x o₁ o₂ t₁ t₂ q₁ q₂ hMidLe hm1 hm2 ho1
  · obtain ⟨out', s₁, qs₁, _, _, h1', hcomp⟩ := hEval C x
    rw [hev] at hcomp; have heq : out = out' := (Prod.mk.inj (Option.some.inj hcomp)).1
    have hOeq : (fun q => match evalProg C p₂ [q] (polyBound c₂ q.length) with
        | some (o, _, _) => wordToBool o | none => false) = B := by
      funext q; obtain ⟨oq, sq, qsq, hq⟩ := hHalt₂ C q; simp [hq, hDec₂ q oq sq qsq hq]
    dsimp only at h1'; rw [hOeq] at h1'; rw [heq]; exact hDec₁ x out' s₁ qs₁ h1'

/-- Every language's complement reduces to it via `1`-query truth-table negation (`Aᶜ ≤_{tt}^p A`). -/
theorem compLang_polyTTRed_self (A : Lang) : PolyTTRed (compLang A) A := by
  refine ⟨fun x => pairWord x [], fun w => [!wordToBool (sndWord w)],
    polyFn_pair polyFn_id (polyFn_const []),
    polyFn_notBool (polyFn_toBoolWord (polyFn_snd polyFn_id)), fun x => ?_⟩
  have hd : decodeWordList (pairWord x []) = [x] := by
    simpa [encodeWordList] using decodeWordList_encodeWordList [x]
  simp [compLang, hd]

/-- Every language's complement reduces to it via `1`-negation Turing reduction (`Aᶜ ≤_T^p A`). -/
theorem compLang_polyTuringRed_self (A : Lang) : PolyTuringRed (compLang A) A :=
  polyTTRed_imp_turing (compLang_polyTTRed_self A)

/-- Many-one reducibility is preserved under simultaneous complementation (`A ≤_m^p B → Aᶜ ≤_m^p Bᶜ`). -/
theorem polyManyOneRed_compl {A B : Lang} (h : PolyManyOneRed A B) :
    PolyManyOneRed (compLang A) (compLang B) := by
  rcases h with ⟨f, hf, hEq⟩
  exact ⟨f, hf, fun x => by simp [compLang, hEq]⟩

/-- Positive Turing reducibility is preserved under simultaneous complementation
(`A ≤_pos^p B → Aᶜ ≤_pos^p Bᶜ`): negate every oracle answer and negate the final decision. -/
theorem polyPosTuringRed_compl {A B : Lang} (h : PolyPosTuringRed A B) :
    PolyPosTuringRed (compLang A) (compLang B) := by
  rcases h with ⟨p, c, hcl, hHalt, hMono, hDec⟩
  let negQ : OracleProg := .ite (.oracleQuery (.var 0)) (.const [false]) (.const [true])
  have hclQ : closedAt 1 negQ = true := rfl
  let pInl : OracleProg := inlineOracleAt (fun _ => negQ) 1 p
  let pNeg : OracleProg := .ite pInl (.const [false]) (.const [true])
  have hclNeg : closedAt 1 pNeg = true := by
    have h1 := closedAt_inlineOracle hclQ 1 p hcl
    simp [pNeg, pInl, closedAt, h1]
  obtain ⟨cMul, hcMul⟩ := polyBound_mul_le c 10
  obtain ⟨cTot, hcTot⟩ := polyBound_add_le cMul 6
  have hEval : ∀ (O : Lang) (x : Word),
      ∃ out s qs s' qs',
        evalProg (compLang O) p [x] (polyBound c x.length) = some (out, s, qs) ∧
        evalProg O pNeg [x] (polyBound cTot x.length) = some ([!wordToBool out], s', qs') := by
    intro O x
    obtain ⟨out, s, qs, hev⟩ := hHalt (compLang O) x
    have hs := evalProg_steps_le hev
    have hQ : ∀ q : Word, q.length ≤ x.length + s →
        ∃ sq qsq, sq ≤ 6 ∧ evalProg O negQ [q] 6 = some ([compLang O q], sq, qsq) := by
      intro q _
      refine ⟨5, [q], by omega, ?_⟩
      cases hq : O q <;> simp [negQ, compLang, evalProg, hq]
    have hqMax : ∀ q ∈ qs, q.length ≤ x.length + s := by
      intro q hq
      have hql := evalProg_query_length_le hev hq
      simpa [envMaxLen_cons, envMaxLen_nil] using hql
    obtain ⟨sInl, qsInl, hsInl, hevInl⟩ := evalProg_inlineOracle hclQ hQ hcl hev hqMax
    have hBound : s * 8 + 4 ≤ polyBound cTot x.length := by
      have h10 : 8 ≤ polyBound 10 x.length := by have := const_le_polyBound 10 x.length; omega
      have h6 : 4 ≤ polyBound 6 x.length := by have := const_le_polyBound 6 x.length; omega
      have := hcMul x.length; have := hcTot x.length
      have : s * 8 ≤ polyBound c x.length * polyBound 10 x.length := Nat.mul_le_mul hs h10
      omega
    have hPos : polyBound cTot x.length = (polyBound cTot x.length - 1) + 1 := by omega
    have hmInl := evalProg_fuel_mono (f₂ := polyBound cTot x.length - 1) (by omega) hevInl
    have hbr : ∀ b : Bool,
        evalProg O (.const [b]) [x] (polyBound cTot x.length - 1 - sInl) = some ([b], 2, []) := by
      intro b; have hp : polyBound cTot x.length - 1 - sInl =
          (polyBound cTot x.length - 2 - sInl) + 1 := by omega
      rw [hp, evalProg]; simp [show 2 ≤ polyBound cTot x.length - 2 - sInl + 1 by omega]
    refine ⟨out, s, qs, sInl + 2 + 1, qsInl, hev, ?_⟩
    dsimp only [pNeg, pInl]; rw [hPos, evalProg]
    cases hb : wordToBool out with
    | true =>
        simp only [hmInl, hb, ↓reduceIte, hbr false, List.append_nil]
        simp only [show sInl + 2 + 1 ≤ polyBound cTot x.length - 1 + 1 by omega, ↓reduceIte]; rfl
    | false =>
        simp only [hmInl, hb, Bool.false_eq_true, ↓reduceIte, hbr true, List.append_nil]
        simp only [show sInl + 2 + 1 ≤ polyBound cTot x.length - 1 + 1 by omega, ↓reduceIte]; rfl
  refine ⟨pNeg, cTot, hclNeg, fun O x => ?_,
    fun O₁ O₂ x out₁ out₂ s₁ s₂ qs₁ qs₂ hle hEv1 hEv2 ho1 => ?_,
    fun x out s qs hev => ?_⟩
  · obtain ⟨_, _, _, s', qs', _, hne⟩ := hEval O x; exact ⟨_, s', qs', hne⟩
  · obtain ⟨o₁, t₁, q₁, _, _, hm1, hc1⟩ := hEval O₁ x
    obtain ⟨o₂, t₂, q₂, _, _, hm2, hc2⟩ := hEval O₂ x
    rw [hEv1] at hc1; rw [hEv2] at hc2
    have he1 : out₁ = [!wordToBool o₁] := (Prod.mk.inj (Option.some.inj hc1)).1
    have he2 : out₂ = [!wordToBool o₂] := (Prod.mk.inj (Option.some.inj hc2)).1
    rw [he1] at ho1; rw [he2]
    have hCompLe : OracleLe (compLang O₂) (compLang O₁) := by
      intro q hq; simp only [compLang, Bool.not_eq_true'] at hq ⊢
      cases h1 : O₁ q with
      | false => rfl
      | true => have := hle q h1; rw [hq] at this; cases this
    simp only [wordToBool_singleton, Bool.not_eq_true'] at ho1 ⊢
    cases h2 : wordToBool o₂ with
    | false => rfl
    | true =>
        have := hMono _ _ x o₂ o₁ t₂ t₁ q₂ q₁ hCompLe hm2 hm1 h2
        rw [ho1] at this; cases this
  · obtain ⟨o, t, q, _, _, hm, hc⟩ := hEval (compLang B) x
    rw [hev] at hc
    have he : out = [!wordToBool o] := (Prod.mk.inj (Option.some.inj hc)).1
    rw [compLang_compLang] at hm
    rw [he, wordToBool_singleton, hDec x o t q hm]; rfl

/-! ## Section 3: Flagship Theorem 1 — Downward Closure of `NP` & `co-NP` under `≤_pos^p` -/

/-- **Flagship Theorem 1 (Selman 1982, Theorem 1 — `sel82_np_closed_downward_under_pos_turing`):**
`NP` is closed downward under polynomial-time positive Turing reducibility (`≤_pos^p`).

To verify `x ∈ A` given `A ≤_pos^p B` (via monotone clocked machine `p`) and `B ∈ InNP`
(via polynomial verifier `V_B`), nondeterministically guess a finite list `w` of `(q_i, wit_i)`
pairs for the positive queries answered `true`, verify every `q_i ∈ B` via `V_B` with length
bound `|wit_i| ≤ polyBound cW |q_i|`, form the finite oracle table `tblW` of those `q_i`,
and simulate `p` on `x` with oracle `tableOracle tblW`. Completeness follows by guessing the true
positive queries of `p^B(x)` (`evalProg_oracle_ext`); soundness follows because verified
`tableOracle tblW ⊆ B` pointwise (`OracleLe`), so monotonicity of `p` implies `p^B(x) = true`. -/
theorem sel82_np_closed_downward_under_pos_turing {A B : Lang}
    (hRed : PolyPosTuringRed A B) (hB : InNP B) : InNP A := by
  rcases hRed with ⟨p, c, hcl, hHalt, hMono, hDec⟩
  rcases hB with ⟨VB, cW, hVB, hBiff⟩
  -- Witness `w` is an encoded list of `pairWord q wit` pairs.
  -- Check each pair `e` satisfies: `|snd e| ≤ polyBound cW |fst e|` and `VB e = true`.
  have hPairValid : PolyFn (fun e =>
      [decide ((sndWord e).length ≤ (List.replicate (polyBound cW (fstWord e).length) false).length)
        && wordToBool (VB (pairWord (fstWord e) (sndWord e)))]) :=
    polyFn_andBool
      (polyFn_lenLe (polyFn_snd polyFn_id) (polyFn_comp (polyFn_polyRep cW) (polyFn_fst polyFn_id)))
      (polyFn_toBoolWord (polyFn_comp hVB (polyFn_pair (polyFn_fst polyFn_id) (polyFn_snd polyFn_id))))
  have hAllValid : PolyFn (fun u =>
      [(decodeWordList (sndWord u)).all (fun e =>
        decide ((sndWord e).length ≤ polyBound cW (fstWord e).length) &&
          wordToBool (VB (pairWord (fstWord e) (sndWord e))))]) := by
    have hPred : PolyFn (fun w =>
        [decide ((sndWord (sndWord w)).length ≤ polyBound cW (fstWord (sndWord w)).length) &&
          wordToBool (VB (pairWord (fstWord (sndWord w)) (sndWord (sndWord w))))]) :=
      polyFn_of_eq (polyFn_comp hPairValid (polyFn_snd polyFn_id)) (fun w => by simp)
    exact polyFn_wordList_all (polyFn_snd polyFn_id) hPred
  have hTblFn : PolyFn (fun u =>
      encodeWordList ((decodeWordList (sndWord u)).map fstWord).reverse) :=
    polyFn_wordList_mapRev (g := fun _ e => fstWord e) (cG := 1)
      (polyFn_snd polyFn_id) (polyFn_fst (polyFn_snd polyFn_id))
      (fun u e he => le_trans (fstWord_length_le e)
        (le_trans he (le_trans (sndWord_length_le u) (le_polyBound_one u.length))))
  have hSimFn := polyFn_simProg p c (polyFn_fst polyFn_id) hTblFn
  let VA : Word → Word := fun u =>
    [(decodeWordList (sndWord u)).all (fun e =>
        decide ((sndWord e).length ≤ polyBound cW (fstWord e).length) &&
          wordToBool (VB (pairWord (fstWord e) (sndWord e)))) &&
      (let r := match evalProg (tableOracle (encodeWordList
          ((decodeWordList (sndWord u)).map fstWord).reverse)) p [fstWord u]
          (polyBound c u.length) with
        | some (out, _, _) => pairWord [true] out
        | none => pairWord [false] []
       wordToBool (fstWord r) && wordToBool (sndWord r))]
  have hVA : PolyFn VA :=
    polyFn_andBool hAllValid
      (polyFn_andBool (polyFn_toBoolWord (polyFn_fst hSimFn))
        (polyFn_toBoolWord (polyFn_snd hSimFn)))
  -- Compute polynomial witness-length bound for `w`:
  -- ≤ polyBound c |x| queries, each q has |q| ≤ |x| + polyBound c |x|, witness ≤ polyBound cW |q|.
  obtain ⟨cQmax, hcQmax⟩ := polyBound_add_le 1 c
  obtain ⟨cWitMax, hcWitMax⟩ := polyBound_comp_le cW cQmax
  obtain ⟨cE1, hcE1⟩ := polyBound_add_le cQmax cQmax
  obtain ⟨cE2, hcE2⟩ := polyBound_add_le cE1 cWitMax
  obtain ⟨cE, hcE⟩ := polyBound_add_le cE2 1
  obtain ⟨cE2x, hcE2x⟩ := polyBound_add_le cE cE
  obtain ⟨cE2x1, hcE2x1⟩ := polyBound_add_le cE2x 1
  obtain ⟨cWA, hcWA⟩ := polyBound_mul_le c cE2x1
  refine ⟨VA, cWA, hVA, fun x => ?_⟩
  constructor
  · -- Completeness: `A x = true` → guess true positive queries + their `B`-witnesses.
    intro hAx
    obtain ⟨out, s, qs, hevB⟩ := hHalt B x
    have hOutTrue : wordToBool out = true := by rw [hDec x out s qs hevB, hAx]
    have hsLe := evalProg_steps_le hevB
    have hqLen : ∀ q ∈ qs, q.length ≤ polyBound cQmax x.length := by
      intro q hq
      have hql := evalProg_query_length_le hevB hq
      simp only [envMaxLen_cons, envMaxLen_nil, Nat.max_zero] at hql
      have := le_polyBound_one x.length; have := hcQmax x.length; omega
    -- Build the list of valid `(q, wit)` pairs for every `q ∈ qs` with `B q = true`.
    have hBuild : ∀ (l : List Word), (∀ q ∈ l, q.length ≤ polyBound cQmax x.length) →
        ∃ ps : List Word,
          ps.length ≤ l.length ∧
          (∀ e ∈ ps, e.length ≤ polyBound cE x.length ∧
            (sndWord e).length ≤ polyBound cW (fstWord e).length ∧
            wordToBool (VB (pairWord (fstWord e) (sndWord e))) = true) ∧
          (∀ q ∈ l, B q = true → q ∈ ps.map fstWord) := by
      intro l; induction l with
      | nil => intro _; exact ⟨[], by simp, by simp, by simp⟩
      | cons q l' ih =>
          intro hl
          obtain ⟨ps, hpsL, hpsOk, hpsCov⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem q hu))
          cases hBq : B q with
          | false =>
              refine ⟨ps, by simp; omega, hpsOk, fun q' hq' hBq' => ?_⟩
              simp only [List.mem_cons] at hq'
              rcases hq' with rfl | hmem
              · rw [hBq] at hBq'; cases hBq'
              · exact hpsCov q' hmem hBq'
          | true =>
              obtain ⟨wit, hwitL, hVBw⟩ := (hBiff q).mp hBq
              have hqL := hl q (List.mem_cons_self ..)
              have hwitB : wit.length ≤ polyBound cWitMax x.length :=
                le_trans hwitL (le_trans (polyBound_mono_n cW hqL) (hcWitMax x.length))
              have heL : (pairWord q wit).length ≤ polyBound cE x.length := by
                have := hcE1 x.length; have := hcE2 x.length; have := hcE x.length
                have := polyBound_pos 1 x.length; simp only [pairWord_length]; omega
              refine ⟨pairWord q wit :: ps, by simp; omega, fun e he => ?_, fun q' hq' hBq' => ?_⟩
              · simp only [List.mem_cons] at he
                rcases he with rfl | hmem
                · exact ⟨heL, by simpa using hwitL, by simpa using hVBw⟩
                · exact hpsOk e hmem
              · simp only [List.mem_cons] at hq'
                rcases hq' with rfl | hmem
                · simp
                · exact List.mem_cons_of_mem _ (hpsCov q' hmem hBq')
    obtain ⟨ps, hpsLen, hpsOk, hpsCov⟩ := hBuild qs hqLen
    let w := encodeWordList ps
    have hwLen : w.length ≤ polyBound cWA x.length := by
      have h1 := encodeWordList_length_le ps (polyBound cE x.length) (fun e he => (hpsOk e he).1)
      have h2 : ps.length ≤ polyBound c x.length :=
        le_trans hpsLen (le_trans (evalProg_queries_le hevB) hsLe)
      have h3 : 2 * polyBound cE x.length + 1 ≤ polyBound cE2x1 x.length := by
        have := hcE2x x.length; have := hcE2x1 x.length; have := polyBound_pos 1 x.length; omega
      exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h3) (hcWA x.length))
    refine ⟨w, hwLen, ?_⟩
    set tblW := encodeWordList ((decodeWordList w).map fstWord).reverse
    have hAllOk : (decodeWordList w).all (fun e =>
        decide ((sndWord e).length ≤ polyBound cW (fstWord e).length) &&
          wordToBool (VB (pairWord (fstWord e) (sndWord e)))) = true := by
      rw [decodeWordList_encodeWordList, List.all_eq_true]
      intro e he; obtain ⟨_, hl, hv⟩ := hpsOk e he; simp [hl, hv]
    have hTblEq : ∀ q ∈ qs, tableOracle tblW q = B q := by
      intro q hq
      apply Bool.eq_iff_iff.mpr
      simp only [tableOracle, tblW, w, decodeWordList_encodeWordList, List.any_eq_true,
        List.mem_reverse, List.mem_map, beq_iff_eq]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        obtain ⟨_, hl, hv⟩ := hpsOk e he
        exact (hBiff (fstWord e)).mpr ⟨sndWord e, hl, hv⟩
      · intro hBq
        have hmem := hpsCov q hq hBq
        rcases List.mem_map.mp hmem with ⟨e, he, hfe⟩
        exact ⟨q, ⟨e, he, hfe⟩, rfl⟩
    have hevTbl := evalProg_oracle_ext hevB (fun q hq => (hTblEq q hq).symm)
    have hMonoFuel : polyBound c x.length ≤ polyBound c (pairWord x w).length :=
      polyBound_mono_n c (by simp; omega)
    have hevSim := evalProg_fuel_mono hMonoFuel hevTbl
    simp only [VA, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.and_eq_true]
    exact ⟨hAllOk, by rw [hevSim]; simp [hOutTrue]⟩
  · -- Soundness: `VA (pairWord x w) = true` → `tableOracle tblW ⊆ B` → monotonicity gives `A x = true`.
    rintro ⟨w, _, hAcc⟩
    simp only [VA, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.and_eq_true] at hAcc
    rcases hAcc with ⟨hAllOk, hSimOk⟩
    set tblW := encodeWordList ((decodeWordList w).map fstWord).reverse
    have hOsub : OracleLe (tableOracle tblW) B := by
      intro q hq
      simp only [tableOracle, tblW, decodeWordList_encodeWordList, List.any_eq_true,
        List.mem_reverse, List.mem_map, beq_iff_eq] at hq
      rcases hq with ⟨_, ⟨e, he, rfl⟩, rfl⟩
      rw [List.all_eq_true] at hAllOk
      have heOk := hAllOk e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at heOk
      exact (hBiff (fstWord e)).mpr ⟨sndWord e, heOk.1, heOk.2⟩
    simp only [pairWord_length] at hSimOk
    cases hsim : evalProg (tableOracle tblW) p [x] (polyBound c (2 * x.length + w.length + 1)) with
    | none =>
        rw [hsim] at hSimOk; simp at hSimOk
    | some r =>
        rcases r with ⟨out₁, s₁, qs₁⟩
        rw [hsim] at hSimOk
        simp only [fstWord_pairWord, sndWord_pairWord, wordToBool_singleton] at hSimOk
        obtain ⟨out₁', s₁', qs₁', hEv1⟩ := hHalt (tableOracle tblW) x
        have hMonoFuel : polyBound c x.length ≤ polyBound c (2 * x.length + w.length + 1) :=
          polyBound_mono_n c (by omega)
        have hEq1 := evalProg_fuel_mono hMonoFuel hEv1
        rw [hsim] at hEq1
        have houtEq : out₁ = out₁' := (Prod.mk.inj (Option.some.inj hEq1)).1
        subst houtEq
        obtain ⟨out₂, s₂, qs₂, hEv2⟩ := hHalt B x
        have hOut2 := hMono (tableOracle tblW) B x out₁ out₂ s₁' s₂ qs₁' qs₂ hOsub hEv1 hEv2 hSimOk.2
        rw [← hDec x out₂ s₂ qs₂ hEv2]; exact hOut2

/-- `co-NP` is closed downward under polynomial-time positive Turing reducibility (`≤_pos^p`). -/
theorem sel82_conp_closed_downward_under_pos_turing {A B : Lang}
    (hRed : PolyPosTuringRed A B) (hB : InCoNP B) : InCoNP A :=
  sel82_np_closed_downward_under_pos_turing (polyPosTuringRed_compl hRed) hB

/-- `NP` is closed downward under `≤_{pos-tt}^p`. -/
theorem inNP_closed_under_posTT {A B : Lang} (hRed : PolyPosTTRed A B) (hB : InNP B) : InNP A :=
  sel82_np_closed_downward_under_pos_turing (polyPosTTRed_imp_posTuring hRed) hB

/-- `NP` is closed downward under `≤_d^p`. -/
theorem inNP_closed_under_disj {A B : Lang} (hRed : PolyDisjRed A B) (hB : InNP B) : InNP A :=
  inNP_closed_under_posTT (polyDisjRed_imp_posTT hRed) hB

/-- `NP` is closed downward under `≤_c^p`. -/
theorem inNP_closed_under_conj {A B : Lang} (hRed : PolyConjRed A B) (hB : InNP B) : InNP A :=
  inNP_closed_under_posTT (polyConjRed_imp_posTT hRed) hB

/-- `NP` is closed downward under `≤_m^p`. -/
theorem inNP_closed_under_manyOne {A B : Lang} (hRed : PolyManyOneRed A B) (hB : InNP B) : InNP A :=
  inNP_closed_under_disj (polyManyOneRed_imp_disj hRed) hB


/-! ## Section 4: Positive Lifting (`P^{NP ∩ co-NP} ⊆ NP`), Universal `NP`-Complete Set, and `NP = co-NP` -/

/-- Tagged disjoint union of two languages: `false :: q ↦ A q`, `true :: q ↦ B q`, `[] ↦ false`. -/
def disjJoin (A B : Lang) : Lang
  | false :: q => A q
  | true :: q => B q
  | [] => false

/-- If both `A` and `B` belong to `NP`, then their tagged disjoint union `disjJoin A B` belongs
to `NP`. -/
theorem inNP_disjJoin {A B : Lang} (hA : InNP A) (hB : InNP B) : InNP (disjJoin A B) := by
  rcases hA with ⟨VA, cA, hVA, hAiff⟩
  rcases hB with ⟨VB, cB, hVB, hBiff⟩
  let c := max cA cB
  have hTail : PolyFn (fun u => (fstWord u).tail) :=
    polyFn_of_eq (polyFn_unary .tailW (polyFn_fst polyFn_id)) (fun _ => rfl)
  have hCheckA : PolyFn (fun u =>
      [decide ((sndWord u).length ≤ polyBound cA (fstWord u).tail.length) &&
        wordToBool (VA (pairWord (fstWord u).tail (sndWord u)))]) :=
    polyFn_andBool
      (polyFn_of_eq (polyFn_lenLe (polyFn_snd polyFn_id)
        (polyFn_comp (polyFn_polyRep cA) hTail)) (fun u => by simp))
      (polyFn_toBoolWord (polyFn_comp hVA (polyFn_pair hTail (polyFn_snd polyFn_id))))
  have hCheckB : PolyFn (fun u =>
      [decide ((sndWord u).length ≤ polyBound cB (fstWord u).tail.length) &&
        wordToBool (VB (pairWord (fstWord u).tail (sndWord u)))]) :=
    polyFn_andBool
      (polyFn_of_eq (polyFn_lenLe (polyFn_snd polyFn_id)
        (polyFn_comp (polyFn_polyRep cB) hTail)) (fun u => by simp))
      (polyFn_toBoolWord (polyFn_comp hVB (polyFn_pair hTail (polyFn_snd polyFn_id))))
  let V : Word → Word := fun u =>
    if wordToBool [((fstWord u).isEmpty)] then [false]
    else if wordToBool (match fstWord u with | b :: _ => [b] | [] => []) then
      [decide ((sndWord u).length ≤ polyBound cB (fstWord u).tail.length) &&
        wordToBool (VB (pairWord (fstWord u).tail (sndWord u)))]
    else
      [decide ((sndWord u).length ≤ polyBound cA (fstWord u).tail.length) &&
        wordToBool (VA (pairWord (fstWord u).tail (sndWord u)))]
  have hV : PolyFn V :=
    polyFn_ite (polyFn_of_eq (polyFn_unary .isNil (polyFn_fst polyFn_id)) (fun _ => rfl))
      (polyFn_const [false])
      (polyFn_ite (polyFn_of_eq (polyFn_unary .headBit (polyFn_fst polyFn_id))
        (fun u => by cases fstWord u <;> rfl))
        hCheckB hCheckA)
  refine ⟨V, c, hV, fun x => ?_⟩
  cases x with
  | nil =>
      simp only [disjJoin, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _ hAcc; simp [V] at hAcc
  | cons b q =>
      cases b with
      | false =>
          simp only [disjJoin, hAiff q]
          constructor
          · rintro ⟨w, hwl, hwv⟩
            have hle : w.length ≤ polyBound c (false :: q).length :=
              le_trans hwl (le_trans (polyBound_mono_c (Nat.le_max_left cA cB) q.length)
                (polyBound_mono_n c (by simp)))
            refine ⟨w, hle, ?_⟩; simp [V, hwl, hwv]
          · rintro ⟨w, _, hAcc⟩
            simp only [V, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
              Bool.and_eq_true, decide_eq_true_eq] at hAcc
            exact ⟨w, hAcc.1, hAcc.2⟩
      | true =>
          simp only [disjJoin, hBiff q]
          constructor
          · rintro ⟨w, hwl, hwv⟩
            have hle : w.length ≤ polyBound c (true :: q).length :=
              le_trans hwl (le_trans (polyBound_mono_c (Nat.le_max_right cA cB) q.length)
                (polyBound_mono_n c (by simp)))
            refine ⟨w, hle, ?_⟩; simp [V, hwl, hwv]
          · rintro ⟨w, _, hAcc⟩
            simp only [V, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
              Bool.and_eq_true, decide_eq_true_eq] at hAcc
            exact ⟨w, hAcc.1, hAcc.2⟩

/-- Every halting `evalProg` step count is at least `1`, and every halting `evalLoop` step count
is at least `xs.length + 1`. -/
theorem evalProg_steps_pos_and_loop_ge (fuel : Nat) :
    (∀ O p env out s qs, evalProg O p env fuel = some (out, s, qs) → 1 ≤ s) ∧
    (∀ O step env xs acc out s qs,
      evalLoop O step env xs acc fuel = some (out, s, qs) → xs.length + 1 ≤ s) := by
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
      constructor
      · intro O p env out s qs hev
        cases fuel with | zero => simp [evalProg] at hev | succ f =>
            cases p with
            | var _ => simp [evalProg] at hev; omega
            | const w => simp [evalProg] at hev; rcases hev with ⟨_, _, rfl, _⟩; omega
            | unary op e =>
                simp only [evalProg] at hev
                cases h1 : evalProg O e env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨v, s1, q1⟩; simp only [h1] at hev
                    split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev; omega
            | binary op e1 e2 =>
                simp only [evalProg] at hev
                cases h1 : evalProg O e1 env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨v1, s1, q1⟩; simp only [h1] at hev
                    cases h2 : evalProg O e2 env (f - s1) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨v2, s2, q2⟩; simp only [h2] at hev
                        split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev; omega
            | ite c t fbr =>
                simp only [evalProg] at hev
                cases h1 : evalProg O c env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vc, sc, qc⟩; simp only [h1] at hev
                    cases h2 : evalProg O (if wordToBool vc then t else fbr) env (f - sc) with
                    | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨vb, sb, qb⟩; simp only [h2] at hev
                        split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev; omega
            | letE v body =>
                simp only [evalProg] at hev
                cases h1 : evalProg O v env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vv, sv, qv⟩; simp only [h1] at hev
                    cases h2 : evalProg O body (vv :: env) (f - sv) with
                    | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨vb, sb, qb⟩; simp only [h2] at hev
                        split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev; omega
            | loopBits l init step =>
                simp only [evalProg] at hev
                cases h1 : evalProg O l env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vl, sl, ql⟩; simp only [h1] at hev
                    cases h2 : evalProg O init env (f - sl) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨vi, si, qi⟩; simp only [h2] at hev
                        cases h3 : evalLoop O step env vl vi (f - sl - si) with
                        | none => simp [h3] at hev | some r3 =>
                            rcases r3 with ⟨vr, sr, qr⟩; simp only [h3] at hev
                            split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev; omega
            | oracleQuery e =>
                simp only [evalProg] at hev
                cases h1 : evalProg O e env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vq, sq, qq⟩; simp only [h1] at hev
                    split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev; omega
            | simProg cE aE tE bE =>
                simp only [evalProg] at hev
                cases h1 : evalProg O cE env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vc, s1, q1⟩; simp only [h1] at hev
                    cases h2 : evalProg O aE env (f - s1) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨va, s2, q2⟩; simp only [h2] at hev
                        cases h3 : evalProg O tE env (f - s1 - s2) with
                        | none => simp [h3] at hev | some r3 =>
                            rcases r3 with ⟨vt, s3, q3⟩; simp only [h3] at hev
                            cases h4 : evalProg O bE env (f - s1 - s2 - s3) with
                            | none => simp [h4] at hev | some r4 =>
                                rcases r4 with ⟨vb, s4, q4⟩; simp only [h4] at hev
                                split_ifs at hev
                                simp only [Option.some.injEq, Prod.mk.injEq] at hev; omega
      · intro O step env xs acc out s qs hev
        cases fuel with | zero => cases xs <;> simp [evalLoop] at hev | succ f =>
            cases xs with
            | nil => simp [evalLoop] at hev; rcases hev with ⟨_, rfl, _⟩; simp
            | cons b bs =>
                simp only [evalLoop] at hev
                cases h1 : evalProg O step ([b] :: acc :: env) f with
                | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨acc', s1, q1⟩; simp only [h1] at hev
                    cases h2 : evalLoop O step env bs acc' (f - s1) with
                    | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨res, s2, q2⟩; simp only [h2] at hev
                        split_ifs at hev
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        have hs1 := (ih f (by omega)).1 O step _ acc' s1 q1 h1
                        have hs2 := (ih (f - s1) (by omega)).2 O step env bs acc' res s2 q2 h2
                        simp only [List.length_cons]; omega

/-- Renaming de Bruijn variable indices in an `OracleProg` by a function `f : Nat → Nat`. -/
def mapVars (f : Nat → Nat) : OracleProg → OracleProg
  | .var i => .var (f i)
  | .const w => .const w
  | .unary op e => .unary op (mapVars f e)
  | .binary op e1 e2 => .binary op (mapVars f e1) (mapVars f e2)
  | .ite c t fbr => .ite (mapVars f c) (mapVars f t) (mapVars f fbr)
  | .letE v body => .letE (mapVars f v)
      (mapVars (fun | 0 => 0 | n + 1 => f n + 1) body)
  | .loopBits l init step => .loopBits (mapVars f l) (mapVars f init)
      (mapVars (fun | 0 => 0 | 1 => 1 | n + 2 => f n + 2) step)
  | .oracleQuery e => .oracleQuery (mapVars f e)
  | .simProg cE aE tE bE =>
      .simProg (mapVars f cE) (mapVars f aE) (mapVars f tE) (mapVars f bE)

/-- `mapVars` preserves `closedAt` whenever `f` maps indices `< k` to indices `< k'`. -/
theorem closedAt_mapVars {f : Nat → Nat} {k k' : Nat} (p : OracleProg)
    (hf : ∀ i < k, f i < k') (hcl : closedAt k p = true) :
    closedAt k' (mapVars f p) = true := by
  induction p generalizing f k k' with
  | var i => simp [closedAt, mapVars] at hcl ⊢; exact hf i hcl
  | const w => simp [closedAt, mapVars]
  | unary op e ih => simp only [closedAt, mapVars] at hcl ⊢; exact ih hf hcl
  | binary op e1 e2 ih1 ih2 =>
      simp only [closedAt, mapVars, Bool.and_eq_true] at hcl ⊢
      exact ⟨ih1 hf hcl.1, ih2 hf hcl.2⟩
  | ite c t fbr ihc iht ihf =>
      simp only [closedAt, mapVars, Bool.and_eq_true] at hcl ⊢
      exact ⟨⟨ihc hf hcl.1.1, iht hf hcl.1.2⟩, ihf hf hcl.2⟩
  | letE v body ihv ihb =>
      simp only [closedAt, mapVars, Bool.and_eq_true] at hcl ⊢
      refine ⟨ihv hf hcl.1, ihb (fun i hi => ?_) hcl.2⟩
      cases i with | zero => simp | succ n => simp; have := hf n (by omega); omega
  | loopBits l init step ihl ihi ihs =>
      simp only [closedAt, mapVars, Bool.and_eq_true] at hcl ⊢
      refine ⟨⟨ihl hf hcl.1.1, ihi hf hcl.1.2⟩, ihs (fun i hi => ?_) hcl.2⟩
      cases i with
      | zero => simp
      | succ m => cases m with | zero => simp | succ n => simp; have := hf n (by omega); omega
  | oracleQuery e ih => simp only [closedAt, mapVars] at hcl ⊢; exact ih hf hcl
  | simProg cE aE tE bE ihc iha iht ihb =>
      simp only [closedAt, mapVars, Bool.and_eq_true] at hcl ⊢
      exact ⟨⟨⟨ihc hf hcl.1.1.1, iha hf hcl.1.1.2⟩, iht hf hcl.1.2⟩, ihb hf hcl.2⟩

/-- `evalProg` and `evalLoop` commute with `mapVars` whenever `env2[f i] = env1[i]` for all `i`. -/
theorem evalProg_mapVars_and_loop (fuel : Nat) :
    (∀ (O : Lang) (f : Nat → Nat) (p : OracleProg) (env1 env2 : List Word),
      (∀ i, env2.getD (f i) [] = env1.getD i []) →
      evalProg O (mapVars f p) env2 fuel = evalProg O p env1 fuel) ∧
    (∀ (O : Lang) (f : Nat → Nat) (step : OracleProg) (env1 env2 : List Word)
      (xs : List Bool) (acc : Word), (∀ i, env2.getD (f i) [] = env1.getD i []) →
      evalLoop O (mapVars (fun | 0 => 0 | 1 => 1 | n + 2 => f n + 2) step) env2 xs acc fuel =
        evalLoop O step env1 xs acc fuel) := by
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
      constructor
      · intro O f p env1 env2 henv
        cases fuel with | zero => simp [evalProg] | succ g =>
            cases p with
            | var i => simp only [evalProg, mapVars]; rw [henv i]
            | const w => simp [evalProg, mapVars]
            | unary op e =>
                simp only [evalProg, mapVars, (ih g (by omega)).1 O f e env1 env2 henv]
            | binary op e1 e2 =>
                simp only [evalProg, mapVars, (ih g (by omega)).1 O f e1 env1 env2 henv]
                cases h1 : evalProg O e1 env1 g with | none => rfl | some r1 =>
                    rcases r1 with ⟨v1, s1, q1⟩
                    simp only [(ih (g - s1) (by omega)).1 O f e2 env1 env2 henv]
            | ite c t fbr =>
                simp only [evalProg, mapVars, (ih g (by omega)).1 O f c env1 env2 henv]
                cases h1 : evalProg O c env1 g with | none => rfl | some r1 =>
                    rcases r1 with ⟨vc, sc, qc⟩
                    cases hwc : wordToBool vc with
                    | true => simp only [hwc, ↓reduceIte, (ih (g - sc) (by omega)).1 O f t env1 env2 henv]
                    | false => simp only [hwc, Bool.false_eq_true, ↓reduceIte,
                        (ih (g - sc) (by omega)).1 O f fbr env1 env2 henv]
            | letE v body =>
                simp only [evalProg, mapVars, (ih g (by omega)).1 O f v env1 env2 henv]
                cases h1 : evalProg O v env1 g with | none => rfl | some r1 =>
                    rcases r1 with ⟨vv, sv, qv⟩
                    have henv' : ∀ i, (vv :: env2).getD (match i with | 0 => 0 | n + 1 => f n + 1) [] =
                        (vv :: env1).getD i [] := by
                      intro i; cases i with | zero => rfl | succ n => exact henv n
                    simp only [(ih (g - sv) (by omega)).1 O _ body (vv :: env1) (vv :: env2) henv']
            | loopBits l init step =>
                simp only [evalProg, mapVars, (ih g (by omega)).1 O f l env1 env2 henv]
                cases h1 : evalProg O l env1 g with | none => rfl | some r1 =>
                    rcases r1 with ⟨vl, sl, ql⟩
                    simp only [(ih (g - sl) (by omega)).1 O f init env1 env2 henv]
                    cases h2 : evalProg O init env1 (g - sl) with | none => rfl | some r2 =>
                        rcases r2 with ⟨vi, si, qi⟩
                        simp only [(ih (g - sl - si) (by omega)).2 O f step env1 env2 vl vi henv]
            | oracleQuery e =>
                simp only [evalProg, mapVars, (ih g (by omega)).1 O f e env1 env2 henv]
            | simProg cE aE tE bE =>
                simp only [evalProg, mapVars, (ih g (by omega)).1 O f cE env1 env2 henv]
                cases h1 : evalProg O cE env1 g with | none => rfl | some r1 =>
                    rcases r1 with ⟨vc, s1, q1⟩
                    simp only [(ih (g - s1) (by omega)).1 O f aE env1 env2 henv]
                    cases h2 : evalProg O aE env1 (g - s1) with | none => rfl | some r2 =>
                        rcases r2 with ⟨va, s2, q2⟩
                        simp only [(ih (g - s1 - s2) (by omega)).1 O f tE env1 env2 henv]
                        cases h3 : evalProg O tE env1 (g - s1 - s2) with | none => rfl | some r3 =>
                            rcases r3 with ⟨vt, s3, q3⟩
                            simp only [(ih (g - s1 - s2 - s3) (by omega)).1 O f bE env1 env2 henv]
      · intro O f step env1 env2 xs acc henv
        cases fuel with | zero => cases xs <;> simp [evalLoop] | succ g =>
            cases xs with
            | nil => simp [evalLoop]
            | cons b bs =>
                have henv' : ∀ i, ([b] :: acc :: env2).getD
                    (match i with | 0 => 0 | 1 => 1 | n + 2 => f n + 2) [] =
                    ([b] :: acc :: env1).getD i [] := by
                  intro i; cases i with | zero => rfl | succ m => cases m with
                    | zero => rfl | succ n => exact henv n
                simp only [evalLoop,
                  (ih g (by omega)).1 O _ step ([b] :: acc :: env1) ([b] :: acc :: env2) henv']
                cases h1 : evalProg O step ([b] :: acc :: env1) g with | none => rfl | some r1 =>
                    rcases r1 with ⟨acc', s1, q1⟩
                    simp only [(ih (g - s1) (by omega)).2 O f step env1 env2 bs acc' henv]

/-- Convenience projection of `evalProg_mapVars_and_loop` for `evalProg`. -/
theorem evalProg_mapVars {O : Lang} {f : Nat → Nat} {p : OracleProg} {env1 env2 : List Word}
    {fuel : Nat} (henv : ∀ i, env2.getD (f i) [] = env1.getD i []) :
    evalProg O (mapVars f p) env2 fuel = evalProg O p env1 fuel :=
  (evalProg_mapVars_and_loop fuel).1 O f p env1 env2 henv

/-- Three-valued consistency checker along an ordered query trace `qs` against a paired oracle `O`:
returns `some true` at the first over-defined `(true, true)` query, `some false` at the first
under-defined `(false, false)` query, and `none` if every query in `qs` has complementary answers
on `false :: q` and `true :: q`. -/
def checkTrace (O : Lang) : List Word → Option Bool
  | [] => none
  | q :: qs =>
      match O (false :: q), O (true :: q) with
      | true, true => some true
      | false, false => some false
      | _, _ => checkTrace O qs

/-- `checkTrace` distributes sequentially over list concatenation (first inconsistency wins). -/
theorem checkTrace_append (O : Lang) (qs1 qs2 : List Word) :
    checkTrace O (qs1 ++ qs2) =
      match checkTrace O qs1 with
      | some b => some b
      | none => checkTrace O qs2 := by
  induction qs1 with
  | nil => simp [checkTrace]
  | cons q qs ih =>
      simp only [List.cons_append, checkTrace]
      cases O (false :: q) <;> cases O (true :: q) <;> simp [ih]

/-- Against `disjJoin B (compLang B)`, every query has complementary `false`/`true` tags, so
`checkTrace` is always `none`. -/
theorem checkTrace_disjJoin_comp (B : Lang) (qs : List Word) :
    checkTrace (disjJoin B (compLang B)) qs = none := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      simp only [checkTrace, disjJoin, compLang]
      cases B q <;> simp [ih]

/-- Encoded result of a positive-lifted subexpression given normal value `v` and query trace `qs`:
`pairWord v [true]` when consistent, `pairWord [] [false, true]` on over-defined `(true, true)`,
and `pairWord [] [false, false]` on under-defined `(false, false)`. -/
def liftedVal (O : Lang) (v : Word) (qs : List Word) : Word :=
  match checkTrace O qs with
  | none => pairWord v [true]
  | some true => pairWord [] [false, true]
  | some false => pairWord [] [false, false]

/-- Three-valued monotonicity invariant for paired-oracle executions: when `O1 ⊆ O2`, either `O1`
aborts with `(false, false)`, or `O2` aborts with `(true, true)`, or both traces are consistent
with identical outputs. -/
def PosMono (O1 O2 : Lang) (v1 : Word) (qs1 : List Word) (v2 : Word) (qs2 : List Word) : Prop :=
  checkTrace O1 qs1 = some false ∨
  checkTrace O2 qs2 = some true ∨
  (v1 = v2 ∧ checkTrace O1 qs1 = none ∧ checkTrace O2 qs2 = none)

private theorem posMono_bind {O1 O2 : Lang} {a1 a2 b1 b2 r1 r2 : Word}
    {qa1 qa2 qb1 qb2 : List Word}
    (h1 : PosMono O1 O2 a1 qa1 a2 qa2)
    (h2 : a1 = a2 → checkTrace O1 qa1 = none → checkTrace O2 qa2 = none → PosMono O1 O2 b1 qb1 b2 qb2)
    (hr : a1 = a2 → b1 = b2 → r1 = r2) :
    PosMono O1 O2 r1 (qa1 ++ qb1) r2 (qa2 ++ qb2) := by
  rcases h1 with hF | hT | ⟨rfl, hN1, hN2⟩
  · exact Or.inl (by simp [checkTrace_append, hF])
  · exact Or.inr (Or.inl (by simp [checkTrace_append, hT]))
  · rcases h2 rfl hN1 hN2 with hF' | hT' | ⟨rfl, hN1', hN2'⟩
    · exact Or.inl (by simp [checkTrace_append, hN1, hF'])
    · exact Or.inr (Or.inl (by simp [checkTrace_append, hN2, hT']))
    · exact Or.inr (Or.inr ⟨hr rfl rfl, by simp [checkTrace_append, hN1, hN1'],
        by simp [checkTrace_append, hN2, hN2']⟩)

/-- Monotonicity of `evalProg` and `evalLoop` under `OracleLe O1 O2` on `fun q => O (false :: q)`. -/
theorem evalProg_posMono_and_loop (f1 : Nat) :
    (∀ O1 O2 p env f2 v1 s1 qs1 v2 s2 qs2,
      OracleLe O1 O2 →
      evalProg (fun q => O1 (false :: q)) p env f1 = some (v1, s1, qs1) →
      evalProg (fun q => O2 (false :: q)) p env f2 = some (v2, s2, qs2) →
      PosMono O1 O2 v1 qs1 v2 qs2) ∧
    (∀ O1 O2 step env xs acc f2 v1 s1 qs1 v2 s2 qs2,
      OracleLe O1 O2 →
      evalLoop (fun q => O1 (false :: q)) step env xs acc f1 = some (v1, s1, qs1) →
      evalLoop (fun q => O2 (false :: q)) step env xs acc f2 = some (v2, s2, qs2) →
      PosMono O1 O2 v1 qs1 v2 qs2) := by
  induction f1 using Nat.strong_induction_on with
  | _ f1 ih =>
      constructor
      · intro O1 O2 p env f2 v1 s1 qs1 v2 s2 qs2 hle hev1 hev2
        cases f1 with | zero => simp [evalProg] at hev1 | succ g1 =>
          cases f2 with | zero => simp [evalProg] at hev2 | succ g2 =>
            cases p with
            | var i =>
                simp [evalProg] at hev1 hev2
                rcases hev1 with ⟨rfl, _, rfl⟩; rcases hev2 with ⟨rfl, _, rfl⟩
                exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
            | const w =>
                simp [evalProg] at hev1 hev2
                rcases hev1 with ⟨_, rfl, _, rfl⟩; rcases hev2 with ⟨_, rfl, _, rfl⟩
                exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
            | unary op e =>
                simp only [evalProg] at hev1 hev2
                cases h1 : evalProg (fun q => O1 (false :: q)) e env g1 with | none => simp [h1] at hev1 | some r1 =>
                  rcases r1 with ⟨a1, sa1, qa1⟩; simp only [h1] at hev1
                  cases h2 : evalProg (fun q => O2 (false :: q)) e env g2 with | none => simp [h2] at hev2 | some r2 =>
                    rcases r2 with ⟨a2, sa2, qa2⟩; simp only [h2] at hev2
                    split_ifs at hev1; split_ifs at hev2
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev1 hev2
                    rcases hev1 with ⟨rfl, rfl, rfl⟩; rcases hev2 with ⟨rfl, rfl, rfl⟩
                    rcases (ih g1 (by omega)).1 O1 O2 e env g2 a1 sa1 qa1 a2 sa2 qa2 hle h1 h2 with
                      hF | hT | ⟨rfl, hN1, hN2⟩
                    · exact Or.inl hF
                    · exact Or.inr (Or.inl hT)
                    · exact Or.inr (Or.inr ⟨rfl, hN1, hN2⟩)
            | binary op e1 e2 =>
                simp only [evalProg] at hev1 hev2
                cases h1 : evalProg (fun q => O1 (false :: q)) e1 env g1 with | none => simp [h1] at hev1 | some r1 =>
                  rcases r1 with ⟨a1, sa1, qa1⟩; simp only [h1] at hev1
                  cases h1' : evalProg (fun q => O1 (false :: q)) e2 env (g1 - sa1) with
                  | none => simp [h1'] at hev1 | some r1' =>
                    rcases r1' with ⟨b1, sb1, qb1⟩; simp only [h1'] at hev1
                    cases h2 : evalProg (fun q => O2 (false :: q)) e1 env g2 with
                    | none => simp [h2] at hev2 | some r2 =>
                      rcases r2 with ⟨a2, sa2, qa2⟩; simp only [h2] at hev2
                      cases h2' : evalProg (fun q => O2 (false :: q)) e2 env (g2 - sa2) with
                      | none => simp [h2'] at hev2 | some r2' =>
                        rcases r2' with ⟨b2, sb2, qb2⟩; simp only [h2'] at hev2
                        split_ifs at hev1; split_ifs at hev2
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev1 hev2
                        rcases hev1 with ⟨rfl, rfl, rfl⟩; rcases hev2 with ⟨rfl, rfl, rfl⟩
                        exact posMono_bind
                          ((ih g1 (by omega)).1 O1 O2 e1 env g2 a1 sa1 qa1 a2 sa2 qa2 hle h1 h2)
                          (fun _ _ _ => (ih (g1 - sa1) (by omega)).1 O1 O2 e2 env (g2 - sa2)
                            b1 sb1 qb1 b2 sb2 qb2 hle h1' h2')
                          (fun ha hb => by subst ha hb; rfl)
            | ite c t fbr =>
                simp only [evalProg] at hev1 hev2
                cases h1 : evalProg (fun q => O1 (false :: q)) c env g1 with | none => simp [h1] at hev1 | some r1 =>
                  rcases r1 with ⟨c1, sc1, qc1⟩; simp only [h1] at hev1
                  cases h1' : evalProg (fun q => O1 (false :: q)) (if wordToBool c1 then t else fbr) env (g1 - sc1) with
                  | none => simp [h1'] at hev1 | some r1' =>
                    rcases r1' with ⟨b1, sb1, qb1⟩; simp only [h1'] at hev1
                    cases h2 : evalProg (fun q => O2 (false :: q)) c env g2 with
                    | none => simp [h2] at hev2 | some r2 =>
                      rcases r2 with ⟨c2, sc2, qc2⟩; simp only [h2] at hev2
                      cases h2' : evalProg (fun q => O2 (false :: q))
                          (if wordToBool c2 then t else fbr) env (g2 - sc2) with
                      | none => simp [h2'] at hev2 | some r2' =>
                        rcases r2' with ⟨b2, sb2, qb2⟩; simp only [h2'] at hev2
                        split_ifs at hev1; split_ifs at hev2
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev1 hev2
                        rcases hev1 with ⟨rfl, rfl, rfl⟩; rcases hev2 with ⟨rfl, rfl, rfl⟩
                        exact posMono_bind
                          ((ih g1 (by omega)).1 O1 O2 c env g2 c1 sc1 qc1 c2 sc2 qc2 hle h1 h2)
                          (fun hc _ _ => (ih (g1 - sc1) (by omega)).1 O1 O2 _ env (g2 - sc2)
                            b1 sb1 qb1 b2 sb2 qb2 hle h1' (by rw [hc]; exact h2'))
                          (fun _ hb => hb)
            | letE e body =>
                simp only [evalProg] at hev1 hev2
                cases h1 : evalProg (fun q => O1 (false :: q)) e env g1 with | none => simp [h1] at hev1 | some r1 =>
                  rcases r1 with ⟨a1, sa1, qa1⟩; simp only [h1] at hev1
                  cases h1' : evalProg (fun q => O1 (false :: q)) body (a1 :: env) (g1 - sa1) with
                  | none => simp [h1'] at hev1 | some r1' =>
                    rcases r1' with ⟨b1, sb1, qb1⟩; simp only [h1'] at hev1
                    cases h2 : evalProg (fun q => O2 (false :: q)) e env g2 with
                    | none => simp [h2] at hev2 | some r2 =>
                      rcases r2 with ⟨a2, sa2, qa2⟩; simp only [h2] at hev2
                      cases h2' : evalProg (fun q => O2 (false :: q)) body (a2 :: env) (g2 - sa2) with
                      | none => simp [h2'] at hev2 | some r2' =>
                        rcases r2' with ⟨b2, sb2, qb2⟩; simp only [h2'] at hev2
                        split_ifs at hev1; split_ifs at hev2
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev1 hev2
                        rcases hev1 with ⟨rfl, rfl, rfl⟩; rcases hev2 with ⟨rfl, rfl, rfl⟩
                        exact posMono_bind
                          ((ih g1 (by omega)).1 O1 O2 e env g2 a1 sa1 qa1 a2 sa2 qa2 hle h1 h2)
                          (fun ha _ _ => (ih (g1 - sa1) (by omega)).1 O1 O2 body (a1 :: env) (g2 - sa2)
                            b1 sb1 qb1 b2 sb2 qb2 hle h1' (by rw [ha]; exact h2'))
                          (fun _ hb => hb)
            | loopBits l init step =>
                simp only [evalProg] at hev1 hev2
                cases h1 : evalProg (fun q => O1 (false :: q)) l env g1 with | none => simp [h1] at hev1 | some r1 =>
                  rcases r1 with ⟨l1, sl1, ql1⟩; simp only [h1] at hev1
                  cases h1i : evalProg (fun q => O1 (false :: q)) init env (g1 - sl1) with
                  | none => simp [h1i] at hev1 | some r1i =>
                    rcases r1i with ⟨i1, si1, qi1⟩; simp only [h1i] at hev1
                    cases h1L : evalLoop (fun q => O1 (false :: q)) step env l1 i1 (g1 - sl1 - si1) with
                    | none => simp [h1L] at hev1 | some r1L =>
                      rcases r1L with ⟨b1, sb1, qb1⟩; simp only [h1L] at hev1
                      cases h2 : evalProg (fun q => O2 (false :: q)) l env g2 with
                      | none => simp [h2] at hev2 | some r2 =>
                        rcases r2 with ⟨l2, sl2, ql2⟩; simp only [h2] at hev2
                        cases h2i : evalProg (fun q => O2 (false :: q)) init env (g2 - sl2) with
                        | none => simp [h2i] at hev2 | some r2i =>
                          rcases r2i with ⟨i2, si2, qi2⟩; simp only [h2i] at hev2
                          cases h2L : evalLoop (fun q => O2 (false :: q)) step env l2 i2 (g2 - sl2 - si2) with
                          | none => simp [h2L] at hev2 | some r2L =>
                            rcases r2L with ⟨b2, sb2, qb2⟩; simp only [h2L] at hev2
                            split_ifs at hev1; split_ifs at hev2
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev1 hev2
                            rcases hev1 with ⟨rfl, rfl, rfl⟩; rcases hev2 with ⟨rfl, rfl, rfl⟩
                            simp only [List.append_assoc]
                            exact posMono_bind
                              ((ih g1 (by omega)).1 O1 O2 l env g2 l1 sl1 ql1 l2 sl2 ql2 hle h1 h2)
                              (fun hl _ _ => posMono_bind
                                ((ih (g1 - sl1) (by omega)).1 O1 O2 init env (g2 - sl2)
                                  i1 si1 qi1 i2 si2 qi2 hle h1i h2i)
                                (fun hi _ _ => (ih (g1 - sl1 - si1) (by omega)).2 O1 O2 step env l1 i1
                                  (g2 - sl2 - si2) b1 sb1 qb1 b2 sb2 qb2 hle h1L (by rw [hl, hi]; exact h2L))
                                (fun _ hb => hb))
                              (fun _ hb => hb)
            | oracleQuery e =>
                simp only [evalProg] at hev1 hev2
                cases h1 : evalProg (fun q => O1 (false :: q)) e env g1 with | none => simp [h1] at hev1 | some r1 =>
                  rcases r1 with ⟨q1, sq1, qq1⟩; simp only [h1] at hev1
                  cases h2 : evalProg (fun q => O2 (false :: q)) e env g2 with | none => simp [h2] at hev2 | some r2 =>
                    rcases r2 with ⟨q2, sq2, qq2⟩; simp only [h2] at hev2
                    split_ifs at hev1; split_ifs at hev2
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev1 hev2
                    rcases hev1 with ⟨rfl, rfl, rfl⟩; rcases hev2 with ⟨rfl, rfl, rfl⟩
                    rcases (ih g1 (by omega)).1 O1 O2 e env g2 q1 sq1 qq1 q2 sq2 qq2 hle h1 h2 with
                      hF | hT | ⟨rfl, hN1, hN2⟩
                    · exact Or.inl (by simp [checkTrace_append, hF])
                    · exact Or.inr (Or.inl (by simp [checkTrace_append, hT]))
                    · cases h1f : O1 (false :: q1) <;> cases h1t : O1 (true :: q1)
                      · exact Or.inl (by simp [checkTrace_append, hN1, checkTrace, h1f, h1t])
                      · have h2t : O2 (true :: q1) = true := hle _ h1t
                        cases h2f : O2 (false :: q1) with
                        | true => exact Or.inr (Or.inl (by simp [checkTrace_append, hN2, checkTrace, h2f, h2t]))
                        | false => exact Or.inr (Or.inr ⟨rfl,
                            by simp [checkTrace_append, hN1, checkTrace, h1f, h1t],
                            by simp [checkTrace_append, hN2, checkTrace, h2f, h2t]⟩)
                      · have h2f : O2 (false :: q1) = true := hle _ h1f
                        cases h2t : O2 (true :: q1) with
                        | true => exact Or.inr (Or.inl (by simp [checkTrace_append, hN2, checkTrace, h2f, h2t]))
                        | false => exact Or.inr (Or.inr ⟨by simp [h2f],
                            by simp [checkTrace_append, hN1, checkTrace, h1f, h1t],
                            by simp [checkTrace_append, hN2, checkTrace, h2f, h2t]⟩)
                      · have h2f : O2 (false :: q1) = true := hle _ h1f
                        have h2t : O2 (true :: q1) = true := hle _ h1t
                        exact Or.inr (Or.inl (by simp [checkTrace_append, hN2, checkTrace, h2f, h2t]))
            | simProg cE aE tE bE =>
                simp only [evalProg] at hev1 hev2
                cases h1c : evalProg (fun q => O1 (false :: q)) cE env g1 with
                | none => simp [h1c] at hev1 | some r1c =>
                  rcases r1c with ⟨c1, sc1, qc1⟩; simp only [h1c] at hev1
                  cases h1a : evalProg (fun q => O1 (false :: q)) aE env (g1 - sc1) with
                  | none => simp [h1a] at hev1 | some r1a =>
                    rcases r1a with ⟨a1, sa1, qa1⟩; simp only [h1a] at hev1
                    cases h1t : evalProg (fun q => O1 (false :: q)) tE env (g1 - sc1 - sa1) with
                    | none => simp [h1t] at hev1 | some r1t =>
                      rcases r1t with ⟨t1, st1, qt1⟩; simp only [h1t] at hev1
                      cases h1b : evalProg (fun q => O1 (false :: q)) bE env (g1 - sc1 - sa1 - st1) with
                      | none => simp [h1b] at hev1 | some r1b =>
                        rcases r1b with ⟨b1, sb1, qb1⟩; simp only [h1b] at hev1
                        cases h2c : evalProg (fun q => O2 (false :: q)) cE env g2 with
                        | none => simp [h2c] at hev2 | some r2c =>
                          rcases r2c with ⟨c2, sc2, qc2⟩; simp only [h2c] at hev2
                          cases h2a : evalProg (fun q => O2 (false :: q)) aE env (g2 - sc2) with
                          | none => simp [h2a] at hev2 | some r2a =>
                            rcases r2a with ⟨a2, sa2, qa2⟩; simp only [h2a] at hev2
                            cases h2t : evalProg (fun q => O2 (false :: q)) tE env (g2 - sc2 - sa2) with
                            | none => simp [h2t] at hev2 | some r2t =>
                              rcases r2t with ⟨t2, st2, qt2⟩; simp only [h2t] at hev2
                              cases h2b : evalProg (fun q => O2 (false :: q)) bE env (g2 - sc2 - sa2 - st2) with
                              | none => simp [h2b] at hev2 | some r2b =>
                                rcases r2b with ⟨b2, sb2, qb2⟩; simp only [h2b] at hev2
                                split_ifs at hev1; split_ifs at hev2
                                simp only [Option.some.injEq, Prod.mk.injEq] at hev1 hev2
                                rcases hev1 with ⟨rfl, rfl, rfl⟩; rcases hev2 with ⟨rfl, rfl, rfl⟩
                                simp only [List.append_assoc]
                                exact posMono_bind
                                  ((ih g1 (by omega)).1 O1 O2 cE env g2 c1 sc1 qc1 c2 sc2 qc2 hle h1c h2c)
                                  (fun hc _ _ => posMono_bind
                                    ((ih (g1 - sc1) (by omega)).1 O1 O2 aE env (g2 - sc2)
                                      a1 sa1 qa1 a2 sa2 qa2 hle h1a h2a)
                                    (fun ha _ _ => posMono_bind
                                      ((ih (g1 - sc1 - sa1) (by omega)).1 O1 O2 tE env (g2 - sc2 - sa2)
                                        t1 st1 qt1 t2 st2 qt2 hle h1t h2t)
                                      (fun _ _ _ => (ih (g1 - sc1 - sa1 - st1) (by omega)).1 O1 O2 bE env
                                        (g2 - sc2 - sa2 - st2) b1 sb1 qb1 b2 sb2 qb2 hle h1b h2b)
                                      (fun ht hb => by subst hc ha ht hb; rfl))
                                    (fun _ hr => hr))
                                  (fun _ hr => hr)
      · intro O1 O2 step env xs acc f2 v1 s1 qs1 v2 s2 qs2 hle hev1 hev2
        cases f1 with | zero => cases xs <;> simp [evalLoop] at hev1 | succ g1 =>
          cases f2 with | zero => cases xs <;> simp [evalLoop] at hev2 | succ g2 =>
            cases xs with
            | nil =>
                simp [evalLoop] at hev1 hev2
                rcases hev1 with ⟨rfl, rfl, rfl⟩; rcases hev2 with ⟨rfl, rfl, rfl⟩
                exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
            | cons b bs =>
                simp only [evalLoop] at hev1 hev2
                cases h1 : evalProg (fun q => O1 (false :: q)) step ([b] :: acc :: env) g1 with
                | none => simp [h1] at hev1 | some r1 =>
                  rcases r1 with ⟨acc1, s1a, q1a⟩; simp only [h1] at hev1
                  cases h1' : evalLoop (fun q => O1 (false :: q)) step env bs acc1 (g1 - s1a) with
                  | none => simp [h1'] at hev1 | some r1' =>
                    rcases r1' with ⟨res1, s1b, q1b⟩; simp only [h1'] at hev1
                    cases h2 : evalProg (fun q => O2 (false :: q)) step ([b] :: acc :: env) g2 with
                    | none => simp [h2] at hev2 | some r2 =>
                      rcases r2 with ⟨acc2, s2a, q2a⟩; simp only [h2] at hev2
                      cases h2' : evalLoop (fun q => O2 (false :: q)) step env bs acc2 (g2 - s2a) with
                      | none => simp [h2'] at hev2 | some r2' =>
                        rcases r2' with ⟨res2, s2b, q2b⟩; simp only [h2'] at hev2
                        split_ifs at hev1; split_ifs at hev2
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev1 hev2
                        rcases hev1 with ⟨rfl, rfl, rfl⟩; rcases hev2 with ⟨rfl, rfl, rfl⟩
                        exact posMono_bind
                          ((ih g1 (by omega)).1 O1 O2 step ([b] :: acc :: env) g2
                            acc1 s1a q1a acc2 s2a q2a hle h1 h2)
                          (fun ha _ _ => (ih (g1 - s1a) (by omega)).2 O1 O2 step env bs acc1 (g2 - s2a)
                            res1 s1b q1b res2 s2b q2b hle h1' (by rw [ha]; exact h2'))
                          (fun _ hr => hr)

/-- Structural 3-valued positive lifting of an `OracleProg` to a paired oracle `O`: every
subexpression returns `pairWord val [true]` while consistent, short-circuiting to
`pairWord [] [false, true]` at the first `(true, true)` query or `pairWord [] [false, false]`
at the first `(false, false)` query. -/
def posLift : OracleProg → OracleProg
  | .var i => .binary .pairW (.var i) (.const [true])
  | .const w => .const (pairWord w [true])
  | .unary op e =>
      .letE (posLift e)
        (.ite (.unary .sndW (.var 0))
          (.binary .pairW (.unary op (.unary .fstW (.var 0))) (.const [true]))
          (.var 0))
  | .binary op e1 e2 =>
      .letE (posLift e1)
        (.ite (.unary .sndW (.var 0))
          (.letE (mapVars (· + 1) (posLift e2))
            (.ite (.unary .sndW (.var 0))
              (.binary .pairW (.binary op (.unary .fstW (.var 1)) (.unary .fstW (.var 0)))
                (.const [true]))
              (.var 0)))
          (.var 0))
  | .ite c t fbr =>
      .letE (posLift c)
        (.ite (.unary .sndW (.var 0))
          (.ite (.unary .fstW (.var 0))
            (mapVars (· + 1) (posLift t))
            (mapVars (· + 1) (posLift fbr)))
          (.var 0))
  | .letE v body =>
      .letE (posLift v)
        (.ite (.unary .sndW (.var 0))
          (.letE (.unary .fstW (.var 0))
            (mapVars (fun | 0 => 0 | n + 1 => n + 2) (posLift body)))
          (.var 0))
  | .loopBits l init step =>
      .letE (posLift l)
        (.ite (.unary .sndW (.var 0))
          (.letE (mapVars (· + 1) (posLift init))
            (.ite (.unary .sndW (.var 0))
              (.loopBits (.unary .fstW (.var 1)) (.var 0)
                (.ite (.unary .sndW (.var 1))
                  (.letE (.unary .fstW (.var 1))
                    (mapVars (fun | 0 => 1 | 1 => 0 | n + 2 => n + 5) (posLift step)))
                  (.var 1)))
              (.var 0)))
          (.var 0))
  | .oracleQuery e =>
      .letE (posLift e)
        (.ite (.unary .sndW (.var 0))
          (.letE (.unary .fstW (.var 0))
            (.ite (.oracleQuery (.unary (.consBit false) (.var 0)))
              (.ite (.oracleQuery (.unary (.consBit true) (.var 0)))
                (.const (pairWord [] [false, true]))
                (.const (pairWord [true] [true])))
              (.ite (.oracleQuery (.unary (.consBit true) (.var 0)))
                (.const (pairWord [false] [true]))
                (.const (pairWord [] [false, false])))))
          (.var 0))
  | .simProg cE aE tE bE =>
      .letE (posLift cE)
        (.ite (.unary .sndW (.var 0))
          (.letE (mapVars (· + 1) (posLift aE))
            (.ite (.unary .sndW (.var 0))
              (.letE (mapVars (· + 2) (posLift tE))
                (.ite (.unary .sndW (.var 0))
                  (.letE (mapVars (· + 3) (posLift bE))
                    (.ite (.unary .sndW (.var 0))
                      (.binary .pairW
                        (.simProg (.unary .fstW (.var 3)) (.unary .fstW (.var 2))
                          (.unary .fstW (.var 1)) (.unary .fstW (.var 0)))
                        (.const [true]))
                      (.var 0)))
                  (.var 0)))
              (.var 0)))
          (.var 0))

/-- `posLift` preserves `closedAt k`. -/
theorem closedAt_posLift (p : OracleProg) : ∀ k, closedAt k p = true → closedAt k (posLift p) = true := by
  induction p with
  | var i => intro k h; simp [closedAt, posLift] at h ⊢; exact h
  | const w => intro k _; simp [closedAt, posLift]
  | unary op e ih => intro k h; simp [closedAt, posLift] at h ⊢; exact ih k h
  | binary op e1 e2 ih1 ih2 =>
      intro k h; simp only [closedAt, posLift, Bool.and_eq_true] at h ⊢
      refine ⟨ih1 k h.1, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨⟨by omega, ⟨closedAt_mapVars _ (fun i hi => by omega) (ih2 k h.2),
        ⟨⟨by omega, ⟨⟨by omega, by omega⟩, trivial⟩⟩, by omega⟩⟩⟩, by omega⟩
  | ite c t fbr ihc iht ihf =>
      intro k h; simp only [closedAt, posLift, Bool.and_eq_true] at h ⊢
      refine ⟨ihc k h.1.1, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨⟨by omega, ⟨⟨by omega, closedAt_mapVars _ (fun i hi => by omega) (iht k h.1.2)⟩,
        closedAt_mapVars _ (fun i hi => by omega) (ihf k h.2)⟩⟩, by omega⟩
  | letE v body ihv ihb =>
      intro k h; simp only [closedAt, posLift, Bool.and_eq_true] at h ⊢
      refine ⟨ihv k h.1, ?_⟩
      simp only [decide_eq_true_eq]
      refine ⟨⟨by omega, ⟨by omega, closedAt_mapVars _ (fun i hi => ?_) (ihb (k + 1) h.2)⟩⟩, by omega⟩
      cases i with | zero => simp | succ n => simp; omega
  | loopBits l init step ihl ihi ihs =>
      intro k h; simp only [closedAt, posLift, Bool.and_eq_true] at h ⊢
      refine ⟨ihl k h.1.1, ?_⟩
      simp only [decide_eq_true_eq]
      refine ⟨⟨by omega, ⟨closedAt_mapVars _ (fun i hi => by omega) (ihi k h.1.2),
        ⟨⟨by omega, ⟨⟨by omega, by omega⟩, ⟨⟨by omega, ⟨by omega,
          closedAt_mapVars _ (fun i hi => ?_) (ihs (k + 2) h.2)⟩⟩, by omega⟩⟩⟩, by omega⟩⟩⟩, by omega⟩
      cases i with | zero => simp | succ m => cases m with | zero => simp | succ n => simp; omega
  | oracleQuery e ih =>
      intro k h; simp only [closedAt, posLift, Bool.and_eq_true] at h ⊢
      exact ⟨ih k h, by simp⟩
  | simProg cE aE tE bE ihc iha iht ihb =>
      intro k h; simp only [closedAt, posLift, Bool.and_eq_true] at h ⊢
      refine ⟨ihc k h.1.1.1, ?_⟩
      simp only [decide_eq_true_eq]
      refine ⟨⟨by omega, ⟨closedAt_mapVars _ (fun i hi => by omega) (iha k h.1.1.2),
        ⟨⟨by omega, ⟨closedAt_mapVars _ (fun i hi => by omega) (iht k h.1.2),
          ⟨⟨by omega, ⟨closedAt_mapVars _ (fun i hi => by omega) (ihb k h.2),
            ⟨⟨by omega, ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, trivial⟩⟩,
              by omega⟩⟩⟩, by omega⟩⟩⟩, by omega⟩⟩⟩, by omega⟩

/-- Skipping remaining bits in a `posLift`-generated `loopBits` once the accumulator has already
aborted (`accPair = pairWord [] [false, b]`) preserves `accPair` in `≤ 8 * xs.length + 1` steps. -/
theorem evalLoop_posLift_aborted (O : Lang) (body : OracleProg) (env : List Word)
    (xs : List Bool) (fl : Bool) :
    ∀ f, 8 * xs.length + 1 ≤ f →
      ∃ s' qs', s' ≤ 8 * xs.length + 1 ∧
        evalLoop O (.ite (.unary .sndW (.var 1)) body (.var 1)) env xs
          (pairWord [] [false, fl]) f = some (pairWord [] [false, fl], s', qs') := by
  induction xs with
  | nil =>
      intro f hf
      have hf1 : f = (f - 1) + 1 := by omega
      refine ⟨1, [], by simp, ?_⟩; rw [hf1, evalLoop]
  | cons b bs ih =>
      intro f hf
      simp only [List.length_cons] at hf
      have hf1 : f = (f - 1) + 1 := by omega
      have hStep : evalProg O (.ite (.unary .sndW (.var 1)) body (.var 1))
          ([b] :: pairWord [] [false, fl] :: env) (f - 1) =
          some (pairWord [] [false, fl], 7, []) := by
        have h1 : f - 1 = (f - 2) + 1 := by omega
        have h2 : f - 2 = (f - 3) + 1 := by omega
        have h3 : f - 3 = (f - 4) + 1 := by omega
        have h4 : f - 2 - 5 = (f - 8) + 1 := by omega
        rw [h1, evalProg]
        have hcond : evalProg O (.unary .sndW (.var 1))
            ([b] :: pairWord [] [false, fl] :: env) (f - 2) =
            some ([false, fl], 5, []) := by
          rw [h2, evalProg, h3, evalProg]
          simp [evalUnaryOp, unaryOpCost, pairWord_length]; omega
        have hvar : evalProg O (.var 1)
            ([b] :: pairWord [] [false, fl] :: env) (f - 2 - 5) =
            some (pairWord [] [false, fl], 1, []) := by
          rw [h4, evalProg]; simp
        simp only [hcond, wordToBool, Bool.false_eq_true, ↓reduceIte, hvar, List.append_nil]
        simp [show 7 ≤ f - 2 + 1 by omega]
      obtain ⟨s2, qs2, hs2, hTail⟩ := ih (f - 1 - 7) (by omega)
      refine ⟨7 + s2 + 1, qs2, by simp; omega, ?_⟩
      rw [hf1, evalLoop]; simp only [hStep, hTail, List.nil_append]
      simp [show 7 + s2 + 1 ≤ f - 1 + 1 by omega]

private theorem evalProg_var_eq (O : Lang) (env : List Word) (i g : Nat) (hg : 1 ≤ g) :
    evalProg O (.var i) env g = some (env.getD i [], 1, []) := by
  have hp : g = (g - 1) + 1 := by omega
  rw [hp, evalProg]

private theorem evalProg_const_eq (O : Lang) (env : List Word) (w : Word) (g : Nat)
    (hg : w.length + 1 ≤ g) :
    evalProg O (.const w) env g = some (w, w.length + 1, []) := by
  have hp : g = (g - 1) + 1 := by omega
  rw [hp, evalProg]; simp [show w.length + 1 ≤ g - 1 + 1 by omega]

private theorem evalProg_unVar_eq (O : Lang) (env : List Word) (op : UnaryOp) (i g : Nat)
    (hg : unaryOpCost op (env.getD i []) + 2 ≤ g) :
    evalProg O (.unary op (.var i)) env g =
      some (evalUnaryOp op (env.getD i []), unaryOpCost op (env.getD i []) + 2, []) := by
  have hp : g = (g - 1) + 1 := by omega
  rw [hp, evalProg, evalProg_var_eq O env i (g - 1) (by omega)]
  simp only [show 1 + unaryOpCost op (env.getD i []) + 1 ≤ g - 1 + 1 by omega, ↓reduceIte]
  have hAdd : 1 + unaryOpCost op (env.getD i []) + 1 = unaryOpCost op (env.getD i []) + 2 := by omega
  rw [hAdd]

private theorem evalProg_pairTrue_eq (O : Lang) (env : List Word) (e : OracleProg)
    (v : Word) (se g : Nat) (qse : List Word)
    (he : evalProg O e env (g - 1) = some (v, se, qse)) (hg : se + 2 * v.length + 4 ≤ g) :
    evalProg O (.binary .pairW e (.const [true])) env g =
      some (pairWord v [true], se + 2 * v.length + 4, qse) := by
  have hp : g = (g - 1) + 1 := by omega
  rw [hp, evalProg, he]; dsimp only
  rw [evalProg_const_eq O env [true] (g - 1 - se) (by simp; omega)]
  simp only [evalBinOp, binOpCost, List.length_singleton, List.append_nil,
    show se + 2 + (2 * v.length + 1) + 1 ≤ g - 1 + 1 by omega, ↓reduceIte]
  have hAdd : se + 2 + (2 * v.length + 1) + 1 = se + 2 * v.length + 4 := by omega
  rw [hAdd]

private theorem evalProg_letCheck_aborted (O : Lang) (env : List Word) (e t : OracleProg)
    (fl : Bool) (s1 g : Nat) (q1 : List Word)
    (h1 : evalProg O e env (g - 1) = some (pairWord [] [false, fl], s1, q1))
    (hg : s1 + 8 ≤ g) :
    evalProg O (.letE e (.ite (.unary .sndW (.var 0)) t (.var 0))) env g =
      some (pairWord [] [false, fl], s1 + 8, q1) := by
  have hp : g = (g - 1) + 1 := by omega
  have hp2 : g - 1 - s1 = (g - 2 - s1) + 1 := by omega
  rw [hp, evalProg, h1]; dsimp only
  rw [hp2, evalProg,
    evalProg_unVar_eq O _ .sndW 0 (g - 2 - s1) (by simp [unaryOpCost, pairWord_length]; omega)]
  simp only [List.getD_cons_zero, evalUnaryOp, sndWord_pairWord, unaryOpCost, pairWord_length,
    List.length_nil, List.length_cons, wordToBool, Bool.false_eq_true, ↓reduceIte]
  rw [evalProg_var_eq O _ 0 (g - 2 - s1 - (2 * 0 + (0 + 1 + 1) + 1 + 2)) (by omega)]
  simp only [List.getD_cons_zero, List.append_nil]
  simp only [show 2 * 0 + (0 + 1 + 1) + 1 + 2 + 1 + 1 ≤ g - 2 - s1 + 1 by omega, ↓reduceIte]
  simp only [show s1 + (2 * 0 + (0 + 1 + 1) + 1 + 2 + 1 + 1) + 1 ≤ g - 1 + 1 by omega, ↓reduceIte]
  have hAdd : s1 + (2 * 0 + (0 + 1 + 1) + 1 + 2 + 1 + 1) + 1 = s1 + 8 := by omega
  rw [hAdd]; simp

private theorem evalProg_letCheck_ok (O : Lang) (env : List Word) (e t : OracleProg)
    (v out : Word) (s1 s2 g : Nat) (q1 q2 : List Word)
    (h1 : evalProg O e env (g - 1) = some (pairWord v [true], s1, q1))
    (h2 : evalProg O t (pairWord v [true] :: env) (g - 2 - s1 - (2 * v.length + 4)) =
      some (out, s2, q2))
    (hg : s1 + 2 * v.length + s2 + 6 ≤ g) :
    evalProg O (.letE e (.ite (.unary .sndW (.var 0)) t (.var 0))) env g =
      some (out, s1 + 2 * v.length + s2 + 6, q1 ++ q2) := by
  have hp : g = (g - 1) + 1 := by omega
  have hp2 : g - 1 - s1 = (g - 2 - s1) + 1 := by omega
  have hcost : unaryOpCost .sndW (pairWord v [true]) + 2 = 2 * v.length + 4 := by
    simp [unaryOpCost, pairWord_length]
  rw [hp, evalProg, h1]; dsimp only
  rw [hp2, evalProg,
    evalProg_unVar_eq O _ .sndW 0 (g - 2 - s1) (by simp [hcost]; omega)]
  simp only [List.getD_cons_zero, evalUnaryOp, sndWord_pairWord, hcost,
    wordToBool_singleton, ↓reduceIte, h2, List.nil_append]
  simp only [show 2 * v.length + 4 + s2 + 1 ≤ g - 2 - s1 + 1 by omega, ↓reduceIte,
    show s1 + (2 * v.length + 4 + s2 + 1) + 1 ≤ g - 1 + 1 by omega]
  have hAdd : s1 + (2 * v.length + 4 + s2 + 1) + 1 = s1 + 2 * v.length + s2 + 6 := by omega
  rw [hAdd]

private theorem liftedVal_eq_some {O : Lang} {v : Word} {q : List Word} {fl : Bool}
    (h : checkTrace O q = some fl) :
    liftedVal O v q = pairWord [] [false, fl] := by
  cases fl <;> simp [liftedVal, h]

private theorem liftedVal_append_some {O : Lang} {v : Word} {q qR : List Word} {fl : Bool}
    (h : checkTrace O q = some fl) :
    liftedVal O v (q ++ qR) = pairWord [] [false, fl] := by
  cases fl <;> simp [liftedVal, checkTrace_append, h]

private theorem evalProg_letCheck_traceSome (O : Lang) (env : List Word) (e t : OracleProg)
    (a : Word) (s1' f' : Nat) (q q1' : List Word) (fl : Bool)
    (hct : checkTrace O q = some fl)
    (he : evalProg O e env (f' - 1) = some (liftedVal O a q, s1', q1'))
    (hf : s1' + 8 ≤ f') :
    evalProg O (.letE e (.ite (.unary .sndW (.var 0)) t (.var 0))) env f' =
      some (pairWord [] [false, fl], s1' + 8, q1') := by
  cases fl <;> exact evalProg_letCheck_aborted O env e t _ s1' f' q1'
    (by simpa [liftedVal, hct] using he) hf

private theorem evalProg_letCheck_traceNone (O : Lang) (env : List Word) (e t : OracleProg)
    (a out : Word) (s1' s2' g : Nat) (q q1' q2' : List Word)
    (hct : checkTrace O q = none)
    (he : evalProg O e env (g - 1) = some (liftedVal O a q, s1', q1'))
    (ht : evalProg O t (pairWord a [true] :: env) (g - 2 - s1' - (2 * a.length + 4)) =
      some (out, s2', q2'))
    (hg : s1' + 2 * a.length + s2' + 6 ≤ g) :
    evalProg O (.letE e (.ite (.unary .sndW (.var 0)) t (.var 0))) env g =
      some (out, s1' + 2 * a.length + s2' + 6, q1' ++ q2') :=
  evalProg_letCheck_ok O env e t a out s1' s2' g q1' q2'
    (by simpa [liftedVal, hct] using he) ht hg

private theorem sel82_evalProg_unFst {O : Lang} {w : Word} {i f : Nat} {env : List Word}
    (hget : env.getD i [] = pairWord w [true]) (hf : 2 * w.length + 4 ≤ f) :
    evalProg O (.unary .fstW (.var i)) env f = some (w, 2 * w.length + 4, []) := by
  have hcf : unaryOpCost .fstW (pairWord w [true]) + 2 = 2 * w.length + 4 := by
    simp [unaryOpCost, pairWord_length]
  rw [evalProg_unVar_eq O env .fstW i f (by rw [hget, hcf]; exact hf), hget, hcf]
  simp [evalUnaryOp]

private theorem sel82_evalProg_unSnd1 {O : Lang} {w rI rL : Word} {b : Bool} {f : Nat}
    {env : List Word} (hf : 2 * w.length + 4 ≤ f) :
    evalProg O (.unary .sndW (.var 1)) ([b] :: pairWord w [true] :: rI :: rL :: env) f =
      some ([true], 2 * w.length + 4, []) := by
  have hcs : unaryOpCost .sndW (pairWord w [true]) + 2 = 2 * w.length + 4 := by
    simp [unaryOpCost, pairWord_length]
  rw [evalProg_unVar_eq O _ .sndW 1 f (by simpa [hcs] using hf)]
  simp [evalUnaryOp, hcs]

private theorem evalProg_posLift_oQuery_inner (O : Lang) (q : Word) (env : List Word)
    (g2 : Nat) (hg2 : 2 * q.length + 26 ≤ g2) :
    ∃ sQ, sQ ≤ 2 * q.length + 22 ∧
      evalProg O (.letE (.unary .fstW (.var 0))
          (.ite (.oracleQuery (.unary (.consBit false) (.var 0)))
            (.ite (.oracleQuery (.unary (.consBit true) (.var 0)))
              (.const (pairWord [] [false, true])) (.const (pairWord [true] [true])))
            (.ite (.oracleQuery (.unary (.consBit true) (.var 0)))
              (.const (pairWord [false] [true])) (.const (pairWord [] [false, false])))))
        (pairWord q [true] :: env) g2 =
        some (liftedVal O [O (false :: q)] [q], sQ, [false :: q, true :: q]) := by
  have hqTag : ∀ (b : Bool) (h : Nat), 3 ≤ h →
      evalProg O (.oracleQuery (.unary (.consBit b) (.var 0))) (q :: pairWord q [true] :: env) h =
        some ([O (b :: q)], 3, [b :: q]) := by
    intro b h hh; have hp : h = (h - 1) + 1 := by omega
    rw [hp, evalProg, evalProg_unVar_eq O _ (.consBit b) 0 (h - 1) (by simp [unaryOpCost]; omega)]
    simp [evalUnaryOp, unaryOpCost, show 3 ≤ h - 1 + 1 by omega]
  set g3 := g2 - 1 - (2 * q.length + 4)
  have hp : g2 = (g2 - 1) + 1 := by omega
  have hp3 : g3 = (g3 - 1) + 1 := by dsimp [g3]; omega
  have hp4 : g3 - 1 - 3 = (g3 - 5) + 1 := by dsimp [g3]; omega
  cases hof : O (false :: q) <;> cases hot : O (true :: q) <;> (
    rw [hp, evalProg, sel82_evalProg_unFst rfl (by omega)]; dsimp only
    simp only [liftedVal, checkTrace, hof, hot]
    rw [show g2 - 1 - (2 * q.length + 4) = g3 from rfl, hp3, evalProg,
      hqTag false (g3 - 1) (by dsimp [g3]; omega)]
    simp only [hof, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte]
    rw [hp4, evalProg, hqTag true (g3 - 5) (by dsimp [g3]; omega)]
    simp only [hot, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte]
    rw [evalProg_const_eq O _ _ (g3 - 5 - 3) (by dsimp [g3]; simp; omega)]
    simp only [pairWord_length, List.length_nil, List.length_cons, List.append_nil, List.nil_append,
      List.cons_append]
    split_ifs
    · dsimp only; split_ifs
      · dsimp only; split_ifs
        · refine ⟨_, ?_, rfl⟩; omega
        · exfalso; dsimp [g3] at *; omega
      · exfalso; dsimp [g3] at *; omega
    · exfalso; dsimp [g3] at *; omega)

private theorem evalProg_posLift_simProg_none (O : Lang) (cE aE tE bE : OracleProg)
    (env : List Word) (vc va vt vb : Word) (s1' s2' s3' s4' M K f' : Nat)
    (q1' q2' q3' q4' : List Word)
    (hvcL : vc.length ≤ M) (hvaL : va.length ≤ M) (hvtL : vt.length ≤ M) (hvbL : vb.length ≤ M)
    (hKM : 24 * M + 48 ≤ K)
    (hev1' : evalProg O (posLift cE) env (f' - 1) = some (pairWord vc [true], s1', q1'))
    (hev2' : evalProg O (posLift aE) env (f' - 2 - s1' - (2 * vc.length + 4) - 1) =
      some (pairWord va [true], s2', q2'))
    (hev3' : evalProg O (posLift tE) env
      (f' - 2 - s1' - (2 * vc.length + 4) - 2 - s2' - (2 * va.length + 4) - 1) =
      some (pairWord vt [true], s3', q3'))
    (hev4' : evalProg O (posLift bE) env
      (f' - 2 - s1' - (2 * vc.length + 4) - 2 - s2' - (2 * va.length + 4) - 2 - s3' -
        (2 * vt.length + 4) - 1) = some (pairWord vb [true], s4', q4'))
    (hresL : (match evalProg (tableOracle vt) (decodeProg vc) [va] (wordToNat vb) with
      | some (outIn, _, _) => pairWord [true] outIn
      | none => pairWord [false] []).length ≤ M)
    (hF : s1' + s2' + s3' + s4' +
      (wordToNat vb + (vc.length + vt.length + 5) + wordToNat vb * (vt.length + 1)) + K ≤ f') :
    ∃ s', s' ≤ s1' + s2' + s3' + s4' +
        (wordToNat vb + (vc.length + vt.length + 5) + wordToNat vb * (vt.length + 1)) + K ∧
      evalProg O (posLift (.simProg cE aE tE bE)) env f' =
        some (pairWord (match evalProg (tableOracle vt) (decodeProg vc) [va] (wordToNat vb) with
            | some (outIn, _, _) => pairWord [true] outIn
            | none => pairWord [false] []) [true],
          s', q1' ++ (q2' ++ (q3' ++ q4'))) := by
  set costSim := wordToNat vb + (vc.length + vt.length + 5) + wordToNat vb * (vt.length + 1)
  set g2 := f' - 2 - s1' - (2 * vc.length + 4)
  set g3 := g2 - 2 - s2' - (2 * va.length + 4)
  set g4 := g3 - 2 - s3' - (2 * vt.length + 4)
  set g5 := g4 - 2 - s4' - (2 * vb.length + 4)
  let env4 := pairWord vb [true] :: pairWord vt [true] ::
    pairWord va [true] :: pairWord vc [true] :: env
  let resW := match evalProg (tableOracle vt) (decodeProg vc) [va] (wordToNat vb) with
    | some (outIn, _, _) => pairWord [true] outIn
    | none => pairWord [false] []
  have hresW : resW.length ≤ M := hresL
  set sFst := (2 * vc.length + 4) + (2 * va.length + 4) +
    (2 * vt.length + 4) + (2 * vb.length + 4)
  have hMap2 : evalProg O (mapVars (· + 1) (posLift aE)) (pairWord vc [true] :: env) (g2 - 1) =
      some (pairWord va [true], s2', q2') := by
    rw [evalProg_mapVars (f := (· + 1)) (env1 := env) (fun _ => rfl)]; exact hev2'
  have hMap3 : evalProg O (mapVars (· + 2) (posLift tE))
      (pairWord va [true] :: pairWord vc [true] :: env) (g3 - 1) =
      some (pairWord vt [true], s3', q3') := by
    rw [evalProg_mapVars (f := (· + 2)) (env1 := env) (fun _ => rfl)]; exact hev3'
  have hMap4 : evalProg O (mapVars (· + 3) (posLift bE))
      (pairWord vt [true] :: pairWord va [true] :: pairWord vc [true] :: env) (g4 - 1) =
      some (pairWord vb [true], s4', q4') := by
    rw [evalProg_mapVars (f := (· + 3)) (env1 := env) (fun _ => rfl)]; exact hev4'
  have hSimIn : evalProg O
      (.simProg (.unary .fstW (.var 3)) (.unary .fstW (.var 2))
        (.unary .fstW (.var 1)) (.unary .fstW (.var 0)))
      env4 (g5 - 1) = some (resW, sFst + costSim + 1, []) := by
    have hp : g5 - 1 = (g5 - 2) + 1 := by dsimp [g5, g4, g3, g2]; omega
    have hv3 := sel82_evalProg_unFst (O := O) (env := env4) (i := 3) (w := vc) (f := g5 - 2)
      rfl (by dsimp [g5, g4, g3, g2]; omega)
    have hv2 := sel82_evalProg_unFst (O := O) (env := env4) (i := 2) (w := va)
      (f := g5 - 2 - (2 * vc.length + 4)) rfl (by dsimp [g5, g4, g3, g2]; omega)
    have hv1 := sel82_evalProg_unFst (O := O) (env := env4) (i := 1) (w := vt)
      (f := g5 - 2 - (2 * vc.length + 4) - (2 * va.length + 4)) rfl (by dsimp [g5, g4, g3, g2]; omega)
    have hv0 := sel82_evalProg_unFst (O := O) (env := env4) (i := 0) (w := vb)
      (f := g5 - 2 - (2 * vc.length + 4) - (2 * va.length + 4) - (2 * vt.length + 4))
      rfl (by dsimp [g5, g4, g3, g2]; omega)
    rw [hp, evalProg, hv3]; dsimp only; rw [hv2]; dsimp only; rw [hv1]; dsimp only; rw [hv0]; dsimp only
    have hB1 : costSim ≤ g5 - 2 - sFst := by dsimp [sFst, g5, g4, g3, g2]; omega
    have hB2 : sFst + costSim + 1 ≤ g5 - 2 + 1 := by dsimp [sFst, g5, g4, g3, g2]; omega
    simp only [List.nil_append]
    change (if h : costSim ≤ g5 - 2 - sFst then
      if sFst + costSim + 1 ≤ g5 - 2 + 1 then some (resW, sFst + costSim + 1, [])
      else none else none) = some (resW, sFst + costSim + 1, [])
    simp only [hB1, ↓reduceDIte, hB2, ↓reduceIte]
  have hBr := evalProg_pairTrue_eq O env4
    (.simProg (.unary .fstW (.var 3)) (.unary .fstW (.var 2))
      (.unary .fstW (.var 1)) (.unary .fstW (.var 0)))
    resW (sFst + costSim + 1) g5 [] hSimIn (by dsimp [sFst, g5, g4, g3, g2]; omega)
  have hIn4 := evalProg_letCheck_ok O _ (mapVars (· + 3) (posLift bE)) _ vb _ s4' _ g4 q4' []
    hMap4 hBr (by dsimp [sFst, g4, g3, g2]; omega)
  have hIn3 := evalProg_letCheck_ok O _ (mapVars (· + 2) (posLift tE)) _ vt _ s3' _ g3 q3'
    (q4' ++ []) hMap3 hIn4 (by dsimp [sFst, g3, g2]; omega)
  have hIn2 := evalProg_letCheck_ok O _ (mapVars (· + 1) (posLift aE)) _ va _ s2' _ g2 q2'
    (q3' ++ (q4' ++ [])) hMap2 hIn3 (by dsimp [sFst, g2]; omega)
  have hIn1 := evalProg_letCheck_ok O env (posLift cE) _ vc _ s1' _ f' q1'
    (q2' ++ (q3' ++ (q4' ++ []))) hev1' hIn2 (by dsimp [sFst]; omega)
  refine ⟨_, ?_, by simpa only [posLift, List.append_nil] using hIn1⟩
  dsimp [sFst]; omega

private theorem evalProg_posLift_simProg (O : Lang) (cE aE tE bE : OracleProg) (env : List Word)
    (vc va vt vb : Word) (s1 s2 s3 s4 M K f' : Nat) (q1 q2 q3 q4 : List Word)
    (hvcL : vc.length ≤ M) (hvaL : va.length ≤ M) (hvtL : vt.length ≤ M) (hvbL : vb.length ≤ M)
    (hKM : 24 * M + 48 ≤ K)
    (hresL : (match evalProg (tableOracle vt) (decodeProg vc) [va] (wordToNat vb) with
      | some (outIn, _, _) => pairWord [true] outIn
      | none => pairWord [false] []).length ≤ M)
    (hF : K * (s1 + s2 + s3 + s4 +
      (wordToNat vb + (vc.length + vt.length + 5) + wordToNat vb * (vt.length + 1)) + 1) ≤ f')
    (ih1 : ∀ f1, K * s1 ≤ f1 → ∃ s1' q1', s1' ≤ K * s1 ∧
      evalProg O (posLift cE) env f1 = some (liftedVal O vc q1, s1', q1'))
    (ih2 : ∀ f2, K * s2 ≤ f2 → ∃ s2' q2', s2' ≤ K * s2 ∧
      evalProg O (posLift aE) env f2 = some (liftedVal O va q2, s2', q2'))
    (ih3 : ∀ f3, K * s3 ≤ f3 → ∃ s3' q3', s3' ≤ K * s3 ∧
      evalProg O (posLift tE) env f3 = some (liftedVal O vt q3, s3', q3'))
    (ih4 : ∀ f4, K * s4 ≤ f4 → ∃ s4' q4', s4' ≤ K * s4 ∧
      evalProg O (posLift bE) env f4 = some (liftedVal O vb q4, s4', q4')) :
    ∃ s' qs', s' ≤ K * (s1 + s2 + s3 + s4 +
        (wordToNat vb + (vc.length + vt.length + 5) + wordToNat vb * (vt.length + 1)) + 1) ∧
      evalProg O (posLift (.simProg cE aE tE bE)) env f' =
        some (liftedVal O (match evalProg (tableOracle vt) (decodeProg vc) [va] (wordToNat vb) with
            | some (outIn, _, _) => pairWord [true] outIn
            | none => pairWord [false] []) (q1 ++ q2 ++ q3 ++ q4), s', qs') := by
  let costSim := wordToNat vb + (vc.length + vt.length + 5) + wordToNat vb * (vt.length + 1)
  have hKtot : K * s1 + K * s2 + K * s3 + K * s4 + K * costSim + K =
      K * (s1 + s2 + s3 + s4 +
        (wordToNat vb + (vc.length + vt.length + 5) + wordToNat vb * (vt.length + 1)) + 1) := by
    simp only [costSim, Nat.mul_add, Nat.mul_one]
  have hF1 : K * s1 + K * s2 + K * s3 + K * s4 + K * costSim + K ≤ f' := by rw [hKtot]; exact hF
  have hCs : costSim ≤ K * costSim := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨s1', q1', hs1', hev1'⟩ := ih1 (f' - 1) (by omega)
  cases hct1 : checkTrace O q1 with
  | some fl =>
      refine ⟨s1' + 8, q1', by rw [← hKtot]; omega, ?_⟩
      rw [show q1 ++ q2 ++ q3 ++ q4 = q1 ++ (q2 ++ q3 ++ q4) by simp [List.append_assoc],
        liftedVal_append_some hct1]
      exact evalProg_letCheck_traceSome O env (posLift cE) _ vc s1' f' q1 q1' fl hct1 hev1' (by omega)
  | none =>
      let g2 := f' - 2 - s1' - (2 * vc.length + 4)
      obtain ⟨s2', q2', hs2', hev2'⟩ := ih2 (g2 - 1) (by dsimp [g2]; omega)
      have hMap2 : evalProg O (mapVars (· + 1) (posLift aE)) (pairWord vc [true] :: env) (g2 - 1) =
          some (liftedVal O va q2, s2', q2') := by
        rw [evalProg_mapVars (f := (· + 1)) (env1 := env) (fun _ => rfl)]; exact hev2'
      cases hct2 : checkTrace O q2 with
      | some fl =>
          refine ⟨s1' + 2 * vc.length + (s2' + 8) + 6, q1' ++ q2', by rw [← hKtot]; omega, ?_⟩
          rw [show q1 ++ q2 ++ q3 ++ q4 = (q1 ++ q2) ++ (q3 ++ q4) by simp [List.append_assoc],
            liftedVal_append_some (by simp [checkTrace_append, hct1, hct2] : checkTrace O (q1 ++ q2) = some fl)]
          exact evalProg_letCheck_traceNone O env (posLift cE) _ vc _ s1' (s2' + 8) f' q1 q1' q2'
            hct1 hev1'
            (evalProg_letCheck_traceSome O _ _ _ va s2' g2 q2 q2' fl hct2 hMap2 (by dsimp [g2]; omega))
            (by omega)
      | none =>
          let g3 := g2 - 2 - s2' - (2 * va.length + 4)
          obtain ⟨s3', q3', hs3', hev3'⟩ := ih3 (g3 - 1) (by dsimp [g3, g2]; omega)
          have hMap3 : evalProg O (mapVars (· + 2) (posLift tE))
              (pairWord va [true] :: pairWord vc [true] :: env) (g3 - 1) =
              some (liftedVal O vt q3, s3', q3') := by
            rw [evalProg_mapVars (f := (· + 2)) (env1 := env) (fun _ => rfl)]; exact hev3'
          cases hct3 : checkTrace O q3 with
          | some fl =>
              refine ⟨s1' + 2 * vc.length + (s2' + 2 * va.length + (s3' + 8) + 6) + 6, q1' ++ (q2' ++ q3'),
                by rw [← hKtot]; omega, ?_⟩
              rw [liftedVal_append_some (by simp [checkTrace_append, hct1, hct2, hct3] :
                checkTrace O (q1 ++ q2 ++ q3) = some fl)]
              exact evalProg_letCheck_traceNone O env (posLift cE) _ vc _ s1' _ f' q1 q1' (q2' ++ q3')
                hct1 hev1' (evalProg_letCheck_traceNone O (pairWord vc [true] :: env)
                  (mapVars (· + 1) (posLift aE)) _ va _ s2' (s3' + 8) g2 q2 q2' q3' hct2 hMap2
                  (evalProg_letCheck_traceSome O _ _ _ vt s3' g3 q3 q3' fl hct3 hMap3
                    (by dsimp [g3, g2]; omega))
                  (by dsimp [g2]; omega)) (by omega)
          | none =>
              let g4 := g3 - 2 - s3' - (2 * vt.length + 4)
              obtain ⟨s4', q4', hs4', hev4'⟩ := ih4 (g4 - 1) (by dsimp [g4, g3, g2]; omega)
              have hMap4 : evalProg O (mapVars (· + 3) (posLift bE))
                  (pairWord vt [true] :: pairWord va [true] :: pairWord vc [true] :: env) (g4 - 1) =
                  some (liftedVal O vb q4, s4', q4') := by
                rw [evalProg_mapVars (f := (· + 3)) (env1 := env) (fun _ => rfl)]; exact hev4'
              cases hct4 : checkTrace O q4 with
              | some fl =>
                  refine ⟨s1' + 2 * vc.length + (s2' + 2 * va.length +
                      (s3' + 2 * vt.length + (s4' + 8) + 6) + 6) + 6,
                    q1' ++ (q2' ++ (q3' ++ q4')), by rw [← hKtot]; omega, ?_⟩
                  rw [liftedVal_eq_some (by simp [checkTrace_append, hct1, hct2, hct3, hct4] :
                    checkTrace O (q1 ++ q2 ++ q3 ++ q4) = some fl)]
                  exact evalProg_letCheck_traceNone O env (posLift cE) _ vc _ s1' _ f' q1 q1'
                    (q2' ++ (q3' ++ q4')) hct1 hev1'
                    (evalProg_letCheck_traceNone O _ (mapVars (· + 1) (posLift aE)) _ va _ s2' _
                      g2 q2 q2' (q3' ++ q4') hct2 hMap2
                      (evalProg_letCheck_traceNone O _ (mapVars (· + 2) (posLift tE)) _ vt _ s3'
                        (s4' + 8) g3 q3 q3' q4' hct3 hMap3
                        (evalProg_letCheck_traceSome O _ _ _ vb s4' g4 q4 q4' fl hct4 hMap4
                          (by dsimp [g4, g3, g2]; omega))
                        (by dsimp [g3, g2]; omega))
                      (by dsimp [g2]; omega))
                    (by omega)
              | none =>
                  obtain ⟨sTot', hsTot', hEvTot⟩ :=
                    evalProg_posLift_simProg_none O cE aE tE bE env vc va vt vb s1' s2' s3' s4'
                      M K f' q1' q2' q3' q4' hvcL hvaL hvtL hvbL hKM
                      (by simpa [liftedVal, hct1] using hev1')
                      (by simpa [liftedVal, hct2] using hev2')
                      (by simpa [liftedVal, hct3] using hev3')
                      (by simpa [liftedVal, hct4] using hev4')
                      hresL (by omega)
                  refine ⟨sTot', q1' ++ (q2' ++ (q3' ++ q4')), by rw [← hKtot]; omega, ?_⟩
                  simp only [liftedVal, checkTrace_append, hct1, hct2, hct3, hct4]
                  exact hEvTot

/-- Functional specification and `K * s` step bound (for any `K ≥ 24 * M + 48`) for `posLift`,
where `M` bounds `envMaxLen env + s` (and thus every intermediate word length). -/
theorem evalProg_posLift_and_loop (f : Nat) :
    (∀ O p env v s qs M K,
      evalProg (fun q => O (false :: q)) p env f = some (v, s, qs) →
      envMaxLen env + s ≤ M → 24 * M + 48 ≤ K →
      ∀ f', K * s ≤ f' →
        ∃ s' qs', s' ≤ K * s ∧
          evalProg O (posLift p) env f' = some (liftedVal O v qs, s', qs')) ∧
    (∀ O step env rL rI xs acc v s qs M K,
      evalLoop (fun q => O (false :: q)) step env xs acc f = some (v, s, qs) →
      max acc.length (envMaxLen env) + s ≤ M → 24 * M + 48 ≤ K →
      ∀ f', K * s ≤ f' →
        ∃ s' qs', s' ≤ K * s ∧
          evalLoop O (.ite (.unary .sndW (.var 1))
              (.letE (.unary .fstW (.var 1))
                (mapVars (fun | 0 => 1 | 1 => 0 | n + 2 => n + 5) (posLift step)))
              (.var 1))
            (rI :: rL :: env) xs (pairWord acc [true]) f' = some (liftedVal O v qs, s', qs')) := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
      constructor
      · intro O p env v s qs M K hev hM hKM f' hf'
        have hvLen : v.length ≤ M := le_trans (evalProg_output_length_le hev) hM
        cases f with | zero => simp [evalProg] at hev | succ g =>
          cases p with
          | var i =>
              simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hK1 : K * 1 = K := Nat.mul_one K
              refine ⟨1 + 2 * (env.getD i []).length + 4, [], by omega, ?_⟩
              simpa [posLift, liftedVal, checkTrace] using
                evalProg_pairTrue_eq O env (.var i) (env.getD i []) 1 f' []
                  (evalProg_var_eq O env i (f' - 1) (by omega)) (by omega)
          | const w =>
              simp only [evalProg] at hev
              split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hKw : 2 * w.length + 3 ≤ K * (w.length + 1) := by
                have := Nat.mul_le_mul_right (w.length + 1) (show 4 ≤ K by omega); omega
              refine ⟨2 * w.length + 3, [], hKw, ?_⟩
              simpa [posLift, liftedVal, checkTrace, pairWord_length] using
                evalProg_const_eq O env (pairWord w [true]) f' (by simp; omega)
          | unary op e =>
              simp only [evalProg] at hev
              cases h1 : evalProg (fun q => O (false :: q)) e env g with
              | none => simp [h1] at hev | some r1 =>
                rcases r1 with ⟨a, s1, q1⟩; simp only [h1] at hev
                split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have haLen : a.length ≤ M := le_trans (evalProg_output_length_le h1) (by omega)
                have hKu : K * (s1 + unaryOpCost op a + 1) = K * s1 + K * unaryOpCost op a + K := by
                  simp only [Nat.mul_add, Nat.mul_one]
                have hUc : unaryOpCost op a ≤ K * unaryOpCost op a := Nat.le_mul_of_pos_left _ (by omega)
                obtain ⟨s1', q1', hs1', hev1'⟩ :=
                  (ih g (Nat.lt_succ_self g)).1 O e env a s1 q1 M K h1 (by omega) hKM (f' - 1) (by omega)
                cases hct : checkTrace O q1 with
                | some fl =>
                    refine ⟨s1' + 8, q1', by omega, ?_⟩
                    rw [liftedVal_eq_some hct]
                    exact evalProg_letCheck_traceSome O env (posLift e) _ a s1' f' q1 q1' fl hct hev1' (by omega)
                | none =>
                    set g2 := f' - 2 - s1' - (2 * a.length + 4)
                    have hUn : evalProg O (.unary op (.unary .fstW (.var 0)))
                        (pairWord a [true] :: env) (g2 - 1) =
                        some (evalUnaryOp op a, 2 * a.length + 4 + unaryOpCost op a + 1, []) := by
                      have hp : g2 - 1 = (g2 - 2) + 1 := by dsimp [g2]; omega
                      rw [hp, evalProg, sel82_evalProg_unFst rfl (by dsimp [g2]; omega)]
                      simp only [show 2 * a.length + 4 + unaryOpCost op a + 1 ≤ g2 - 2 + 1 by dsimp [g2]; omega,
                        ↓reduceIte]
                    have hBr := evalProg_pairTrue_eq O (pairWord a [true] :: env)
                      (.unary op (.unary .fstW (.var 0))) (evalUnaryOp op a)
                      (2 * a.length + 4 + unaryOpCost op a + 1) g2 [] hUn (by dsimp [g2]; omega)
                    refine ⟨s1' + 2 * a.length +
                        (2 * a.length + 4 + unaryOpCost op a + 1 + 2 * (evalUnaryOp op a).length + 4) + 6,
                      q1', by omega, ?_⟩
                    have hEqV : liftedVal O (evalUnaryOp op a) q1 = pairWord (evalUnaryOp op a) [true] := by
                      simp [liftedVal, hct]
                    rw [hEqV]
                    simpa [posLift, List.append_nil] using evalProg_letCheck_traceNone O env (posLift e)
                      _ a _ s1' _ f' q1 q1' [] hct hev1' hBr (by omega)
          | binary op e1 e2 =>
              simp only [evalProg] at hev
              cases h1 : evalProg (fun q => O (false :: q)) e1 env g with
              | none => simp [h1] at hev | some r1 =>
                rcases r1 with ⟨a, s1, q1⟩; simp only [h1] at hev
                cases h2 : evalProg (fun q => O (false :: q)) e2 env (g - s1) with
                | none => simp [h2] at hev | some r2 =>
                  rcases r2 with ⟨b, s2, q2⟩; simp only [h2] at hev
                  split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  have haLen : a.length ≤ M := le_trans (evalProg_output_length_le h1) (by omega)
                  have hbLen : b.length ≤ M := le_trans (evalProg_output_length_le h2) (by omega)
                  have hKb : K * (s1 + s2 + binOpCost op a b + 1) =
                      K * s1 + K * s2 + K * binOpCost op a b + K := by simp only [Nat.mul_add, Nat.mul_one]
                  have hBc : binOpCost op a b ≤ K * binOpCost op a b := Nat.le_mul_of_pos_left _ (by omega)
                  obtain ⟨s1', q1', hs1', hev1'⟩ :=
                    (ih g (Nat.lt_succ_self g)).1 O e1 env a s1 q1 M K h1 (by omega) hKM (f' - 1) (by omega)
                  cases hct1 : checkTrace O q1 with
                  | some fl =>
                      refine ⟨s1' + 8, q1', by omega, ?_⟩
                      rw [liftedVal_append_some hct1]
                      exact evalProg_letCheck_traceSome O env (posLift e1) _ a s1' f' q1 q1' fl hct1 hev1' (by omega)
                  | none =>
                      set g2 := f' - 2 - s1' - (2 * a.length + 4)
                      obtain ⟨s2', q2', hs2', hev2'⟩ :=
                        (ih (g - s1) (Nat.lt_succ_of_le (Nat.sub_le _ _))).1 O e2 env b s2 q2 M K
                          h2 (by omega) hKM (g2 - 1) (by dsimp [g2]; omega)
                      have hMap2 : evalProg O (mapVars (· + 1) (posLift e2))
                          (pairWord a [true] :: env) (g2 - 1) = some (liftedVal O b q2, s2', q2') := by
                        rw [evalProg_mapVars (f := (· + 1)) (env1 := env) (fun _ => rfl)]; exact hev2'
                      cases hct2 : checkTrace O q2 with
                      | some fl =>
                          have hIn : ∀ t : OracleProg, evalProg O
                              (.letE (mapVars (· + 1) (posLift e2)) (.ite (.unary .sndW (.var 0)) t (.var 0)))
                              (pairWord a [true] :: env) g2 = some (pairWord [] [false, fl], s2' + 8, q2') := fun t =>
                            evalProg_letCheck_traceSome O _ _ t b s2' g2 q2 q2' fl hct2 hMap2 (by dsimp [g2]; omega)
                          refine ⟨s1' + 2 * a.length + (s2' + 8) + 6, q1' ++ q2', by omega, ?_⟩
                          have hEq2 : checkTrace O (q1 ++ q2) = some fl := by simp [checkTrace_append, hct1, hct2]
                          rw [liftedVal_eq_some hEq2]
                          exact evalProg_letCheck_traceNone O env (posLift e1) _ a _ s1' (s2' + 8) f'
                            q1 q1' q2' hct1 hev1' (hIn _) (by omega)
                      | none =>
                          set g3 := g2 - 2 - s2' - (2 * b.length + 4)
                          have hBin : evalProg O (.binary op (.unary .fstW (.var 1)) (.unary .fstW (.var 0)))
                              (pairWord b [true] :: pairWord a [true] :: env) (g3 - 1) =
                              some (evalBinOp op a b,
                                (2 * a.length + 4) + (2 * b.length + 4) + binOpCost op a b + 1, []) := by
                            have hp : g3 - 1 = (g3 - 2) + 1 := by dsimp [g3, g2]; omega
                            rw [hp, evalProg, sel82_evalProg_unFst rfl (by dsimp [g3, g2]; omega)]; dsimp only
                            rw [sel82_evalProg_unFst rfl (by dsimp [g3, g2]; omega)]; dsimp only
                            simp only [List.append_nil,
                              show 2 * a.length + 4 + (2 * b.length + 4) + binOpCost op a b + 1 ≤ g3 - 2 + 1 by
                                dsimp [g3, g2]; omega, ↓reduceIte]
                          have hBr := evalProg_pairTrue_eq O (pairWord b [true] :: pairWord a [true] :: env)
                            (.binary op (.unary .fstW (.var 1)) (.unary .fstW (.var 0))) (evalBinOp op a b)
                            ((2 * a.length + 4) + (2 * b.length + 4) + binOpCost op a b + 1) g3 [] hBin
                            (by dsimp [g3, g2]; omega)
                          have hIn := evalProg_letCheck_traceNone O (pairWord a [true] :: env)
                            (mapVars (· + 1) (posLift e2)) _ b _ s2' _ g2 q2 q2' [] hct2 hMap2 hBr
                            (by dsimp [g2]; omega)
                          refine ⟨s1' + 2 * a.length + (s2' + 2 * b.length +
                              ((2 * a.length + 4) + (2 * b.length + 4) + binOpCost op a b + 1 +
                                2 * (evalBinOp op a b).length + 4) + 6) + 6,
                            q1' ++ q2', by omega, ?_⟩
                          have hEqV : liftedVal O (evalBinOp op a b) (q1 ++ q2) =
                              pairWord (evalBinOp op a b) [true] := by
                            simp [liftedVal, checkTrace_append, hct1, hct2]
                          rw [hEqV]
                          simpa [posLift, List.append_nil] using evalProg_letCheck_traceNone O env
                            (posLift e1) _ a _ s1' _ f' q1 q1' (q2' ++ []) hct1 hev1' hIn (by omega)
          | ite c t fbr =>
              simp only [evalProg] at hev
              cases h1 : evalProg (fun q => O (false :: q)) c env g with
              | none => simp [h1] at hev | some r1 =>
                rcases r1 with ⟨vc, s1, q1⟩; simp only [h1] at hev
                cases h2 : evalProg (fun q => O (false :: q)) (if wordToBool vc then t else fbr)
                    env (g - s1) with
                | none => simp [h2] at hev | some r2 =>
                  rcases r2 with ⟨vb, s2, q2⟩; simp only [h2] at hev
                  split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  have hvcLen : vc.length ≤ M := le_trans (evalProg_output_length_le h1) (by omega)
                  have hKi : K * (s1 + s2 + 1) = K * s1 + K * s2 + K := by simp only [Nat.mul_add, Nat.mul_one]
                  obtain ⟨s1', q1', hs1', hev1'⟩ :=
                    (ih g (Nat.lt_succ_self g)).1 O c env vc s1 q1 M K h1 (by omega) hKM (f' - 1) (by omega)
                  cases hct1 : checkTrace O q1 with
                  | some fl =>
                      refine ⟨s1' + 8, q1', by omega, ?_⟩
                      rw [liftedVal_append_some hct1]
                      exact evalProg_letCheck_traceSome O env (posLift c) _ vc s1' f' q1 q1' fl hct1 hev1' (by omega)
                  | none =>
                      set g2 := f' - 2 - s1' - (2 * vc.length + 4)
                      obtain ⟨s2', q2', hs2', hev2'⟩ :=
                        (ih (g - s1) (Nat.lt_succ_of_le (Nat.sub_le _ _))).1 O _ env vb s2 q2 M K h2
                          (by omega) hKM (g2 - 1 - (2 * vc.length + 4)) (by dsimp [g2]; omega)
                      have hBr : evalProg O
                          (.ite (.unary .fstW (.var 0)) (mapVars (· + 1) (posLift t))
                            (mapVars (· + 1) (posLift fbr)))
                          (pairWord vc [true] :: env) g2 =
                          some (liftedVal O vb q2, 2 * vc.length + 4 + s2' + 1, q2') := by
                        have hp : g2 = (g2 - 1) + 1 := by dsimp [g2]; omega
                        rw [hp, evalProg, sel82_evalProg_unFst rfl (by dsimp [g2]; omega)]; dsimp only
                        have hSub : evalProg O
                            (if wordToBool vc then mapVars (· + 1) (posLift t)
                              else mapVars (· + 1) (posLift fbr))
                            (pairWord vc [true] :: env) (g2 - 1 - (2 * vc.length + 4)) =
                            some (liftedVal O vb q2, s2', q2') := by
                          cases hwc : wordToBool vc with
                          | true =>
                              simp only [↓reduceIte]; simp only [hwc, ↓reduceIte] at hev2'
                              rw [evalProg_mapVars (f := (· + 1)) (env1 := env) (fun _ => rfl)]; exact hev2'
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              simp only [hwc, Bool.false_eq_true, ↓reduceIte] at hev2'
                              rw [evalProg_mapVars (f := (· + 1)) (env1 := env) (fun _ => rfl)]; exact hev2'
                        rw [hSub]; simp only [List.nil_append,
                          show 2 * vc.length + 4 + s2' + 1 ≤ g2 - 1 + 1 by dsimp [g2]; omega, ↓reduceIte]
                      refine ⟨s1' + 2 * vc.length + (2 * vc.length + 4 + s2' + 1) + 6, q1' ++ q2', by omega, ?_⟩
                      have hEqV : liftedVal O vb (q1 ++ q2) = liftedVal O vb q2 := by
                        simp [liftedVal, checkTrace_append, hct1]
                      rw [hEqV]
                      exact evalProg_letCheck_traceNone O env (posLift c) _ vc _ s1' _ f'
                        q1 q1' q2' hct1 hev1' hBr (by omega)
          | letE e body =>
              simp only [evalProg] at hev
              cases h1 : evalProg (fun q => O (false :: q)) e env g with
              | none => simp [h1] at hev | some r1 =>
                rcases r1 with ⟨a, s1, q1⟩; simp only [h1] at hev
                cases h2 : evalProg (fun q => O (false :: q)) body (a :: env) (g - s1) with
                | none => simp [h2] at hev | some r2 =>
                  rcases r2 with ⟨b, s2, q2⟩; simp only [h2] at hev
                  split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  have haLen : a.length ≤ envMaxLen env + s1 := evalProg_output_length_le h1
                  have hM2 : envMaxLen (a :: env) + s2 ≤ M := by simp [envMaxLen_cons]; omega
                  have hKl : K * (s1 + s2 + 1) = K * s1 + K * s2 + K := by simp only [Nat.mul_add, Nat.mul_one]
                  obtain ⟨s1', q1', hs1', hev1'⟩ :=
                    (ih g (Nat.lt_succ_self g)).1 O e env a s1 q1 M K h1 (by omega) hKM (f' - 1) (by omega)
                  cases hct1 : checkTrace O q1 with
                  | some fl =>
                      refine ⟨s1' + 8, q1', by omega, ?_⟩
                      rw [liftedVal_append_some hct1]
                      exact evalProg_letCheck_traceSome O env (posLift e) _ a s1' f' q1 q1' fl hct1 hev1' (by omega)
                  | none =>
                      set g2 := f' - 2 - s1' - (2 * a.length + 4)
                      obtain ⟨s2', q2', hs2', hev2'⟩ :=
                        (ih (g - s1) (Nat.lt_succ_of_le (Nat.sub_le _ _))).1 O body (a :: env) b s2 q2 M K
                          h2 hM2 hKM (g2 - 1 - (2 * a.length + 4)) (by dsimp [g2]; omega)
                      have hBr : evalProg O
                          (.letE (.unary .fstW (.var 0))
                            (mapVars (fun | 0 => 0 | n + 1 => n + 2) (posLift body)))
                          (pairWord a [true] :: env) g2 =
                          some (liftedVal O b q2, 2 * a.length + 4 + s2' + 1, q2') := by
                        have hp : g2 = (g2 - 1) + 1 := by dsimp [g2]; omega
                        rw [hp, evalProg, sel82_evalProg_unFst rfl (by dsimp [g2]; omega)]; dsimp only
                        rw [evalProg_mapVars (env1 := a :: env) (fun i => by cases i <;> rfl), hev2']
                        simp only [List.nil_append,
                          show 2 * a.length + 4 + s2' + 1 ≤ g2 - 1 + 1 by dsimp [g2]; omega, ↓reduceIte]
                      refine ⟨s1' + 2 * a.length + (2 * a.length + 4 + s2' + 1) + 6, q1' ++ q2', by omega, ?_⟩
                      have hEqV : liftedVal O b (q1 ++ q2) = liftedVal O b q2 := by
                        simp [liftedVal, checkTrace_append, hct1]
                      rw [hEqV]
                      exact evalProg_letCheck_traceNone O env (posLift e) _ a _ s1' _ f'
                        q1 q1' q2' hct1 hev1' hBr (by omega)
          | loopBits l init step =>
              simp only [evalProg] at hev
              cases h1 : evalProg (fun q => O (false :: q)) l env g with
              | none => simp [h1] at hev | some r1 =>
                rcases r1 with ⟨vl, sl, ql⟩; simp only [h1] at hev
                cases h2 : evalProg (fun q => O (false :: q)) init env (g - sl) with
                | none => simp [h2] at hev | some r2 =>
                  rcases r2 with ⟨vi, si, qi⟩; simp only [h2] at hev
                  cases h3 : evalLoop (fun q => O (false :: q)) step env vl vi (g - sl - si) with
                  | none => simp [h3] at hev | some r3 =>
                    rcases r3 with ⟨vr, sr, qr⟩; simp only [h3] at hev
                    split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    have hvlLen : vl.length ≤ M := le_trans (evalProg_output_length_le h1) (by omega)
                    have hviLen : vi.length ≤ envMaxLen env + si := evalProg_output_length_le h2
                    have hMr : max vi.length (envMaxLen env) + sr ≤ M := by omega
                    have hKlp : K * (sl + si + sr + 1) = K * sl + K * si + K * sr + K := by
                      simp only [Nat.mul_add, Nat.mul_one]
                    obtain ⟨sl', ql', hsl', hevL'⟩ :=
                      (ih g (Nat.lt_succ_self g)).1 O l env vl sl ql M K h1 (by omega) hKM (f' - 1) (by omega)
                    cases hctl : checkTrace O ql with
                    | some fl =>
                        refine ⟨sl' + 8, ql', by omega, ?_⟩
                        rw [show ql ++ qi ++ qr = ql ++ (qi ++ qr) by simp [List.append_assoc],
                          liftedVal_append_some hctl]
                        exact evalProg_letCheck_traceSome O env (posLift l) _ vl sl' f' ql ql' fl
                          hctl hevL' (by omega)
                    | none =>
                        set g2 := f' - 2 - sl' - (2 * vl.length + 4)
                        obtain ⟨si', qi', hsi', hevI'⟩ := (ih (g - sl) (Nat.lt_succ_of_le (Nat.sub_le _ _))).1
                          O init env vi si qi M K h2 (by omega) hKM (g2 - 1) (by dsimp [g2]; omega)
                        have hMapI : evalProg O (mapVars (· + 1) (posLift init))
                            (pairWord vl [true] :: env) (g2 - 1) = some (liftedVal O vi qi, si', qi') := by
                          rw [evalProg_mapVars (f := (· + 1)) (env1 := env) (fun _ => rfl)]; exact hevI'
                        cases hcti : checkTrace O qi with
                        | some fl =>
                            refine ⟨sl' + 2 * vl.length + (si' + 8) + 6, ql' ++ qi', by omega, ?_⟩
                            rw [liftedVal_append_some (by simp [checkTrace_append, hctl, hcti] :
                              checkTrace O (ql ++ qi) = some fl)]
                            exact evalProg_letCheck_traceNone O env (posLift l) _ vl _ sl' (si' + 8) f'
                              ql ql' qi' hctl hevL'
                              (evalProg_letCheck_traceSome O _ _ _ vi si' g2 qi qi' fl hcti hMapI
                                (by dsimp [g2]; omega))
                              (by omega)
                        | none =>
                            set g3 := g2 - 2 - si' - (2 * vi.length + 4)
                            obtain ⟨sr', qr', hsr', hevR'⟩ :=
                              (ih (g - sl - si) (Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)))).2
                                O step env (pairWord vl [true]) (pairWord vi [true]) vl vi vr sr qr M K
                                h3 hMr hKM (g3 - 1 - (2 * vl.length + 4) - 1) (by dsimp [g3, g2]; omega)
                            have hLp : evalProg O
                                (.loopBits (.unary .fstW (.var 1)) (.var 0)
                                  (.ite (.unary .sndW (.var 1))
                                    (.letE (.unary .fstW (.var 1))
                                      (mapVars (fun | 0 => 1 | 1 => 0 | n + 2 => n + 5) (posLift step)))
                                    (.var 1)))
                                (pairWord vi [true] :: pairWord vl [true] :: env) g3 =
                                some (liftedVal O vr qr, (2 * vl.length + 4) + 1 + sr' + 1, qr') := by
                              have hp : g3 = (g3 - 1) + 1 := by dsimp [g3, g2]; omega
                              rw [hp, evalProg, sel82_evalProg_unFst rfl (by dsimp [g3, g2]; omega)]; dsimp only
                              rw [evalProg_var_eq O _ 0 (g3 - 1 - (2 * vl.length + 4))
                                (by dsimp [g3, g2]; omega)]
                              simp only [List.getD_cons_zero, hevR', List.nil_append,
                                show 2 * vl.length + 4 + 1 + sr' + 1 ≤ g3 - 1 + 1 by dsimp [g3, g2]; omega,
                                ↓reduceIte]
                            have hIn := evalProg_letCheck_traceNone O (pairWord vl [true] :: env)
                              (mapVars (· + 1) (posLift init)) _ vi _ si' _ g2 qi qi' qr'
                              hcti hMapI hLp (by dsimp [g2]; omega)
                            refine ⟨sl' + 2 * vl.length +
                                (si' + 2 * vi.length + ((2 * vl.length + 4) + 1 + sr' + 1) + 6) + 6,
                              ql' ++ (qi' ++ qr'), by omega, ?_⟩
                            have hEqV : liftedVal O vr (ql ++ qi ++ qr) = liftedVal O vr qr := by
                              simp [liftedVal, checkTrace_append, hctl, hcti]
                            rw [hEqV]
                            exact evalProg_letCheck_traceNone O env (posLift l) _ vl _ sl' _ f'
                              ql ql' (qi' ++ qr') hctl hevL' hIn (by omega)
          | oracleQuery e =>
              simp only [evalProg] at hev
              cases h1 : evalProg (fun q => O (false :: q)) e env g with
              | none => simp [h1] at hev | some r1 =>
                rcases r1 with ⟨q, s1, q1⟩; simp only [h1] at hev
                split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have hqLen : q.length ≤ M := le_trans (evalProg_output_length_le h1) (by omega)
                have hKq : K * (s1 + 1) = K * s1 + K := by simp only [Nat.mul_add, Nat.mul_one]
                obtain ⟨s1', q1', hs1', hev1'⟩ :=
                  (ih g (Nat.lt_succ_self g)).1 O e env q s1 q1 M K h1 (by omega) hKM (f' - 1) (by omega)
                cases hct1 : checkTrace O q1 with
                | some fl =>
                    refine ⟨s1' + 8, q1', by omega, ?_⟩
                    rw [liftedVal_append_some hct1]
                    exact evalProg_letCheck_traceSome O env (posLift e) _ q s1' f' q1 q1' fl
                      hct1 hev1' (by omega)
                | none =>
                    set g2 := f' - 2 - s1' - (2 * q.length + 4)
                    obtain ⟨sQ, hsQ, hIn⟩ := evalProg_posLift_oQuery_inner O q env g2 (by dsimp [g2]; omega)
                    refine ⟨s1' + 2 * q.length + sQ + 6, q1' ++ [false :: q, true :: q], by omega, ?_⟩
                    have hEqL : liftedVal O [O (false :: q)] (q1 ++ [q]) =
                        liftedVal O [O (false :: q)] [q] := by
                      simp [liftedVal, checkTrace_append, hct1]
                    rw [hEqL]
                    exact evalProg_letCheck_traceNone O env (posLift e) _ q _ s1' sQ f' q1 q1'
                      [false :: q, true :: q] hct1 hev1' hIn (by omega)
          | simProg cE aE tE bE =>
              simp only [evalProg] at hev
              cases h1 : evalProg (fun q => O (false :: q)) cE env g with
              | none => simp [h1] at hev | some r1 =>
                rcases r1 with ⟨vc, s1, q1⟩; simp only [h1] at hev
                cases h2 : evalProg (fun q => O (false :: q)) aE env (g - s1) with
                | none => simp [h2] at hev | some r2 =>
                  rcases r2 with ⟨va, s2, q2⟩; simp only [h2] at hev
                  cases h3 : evalProg (fun q => O (false :: q)) tE env (g - s1 - s2) with
                  | none => simp [h3] at hev | some r3 =>
                    rcases r3 with ⟨vt, s3, q3⟩; simp only [h3] at hev
                    cases h4 : evalProg (fun q => O (false :: q)) bE env (g - s1 - s2 - s3) with
                    | none => simp [h4] at hev | some r4 =>
                      rcases r4 with ⟨vb, s4, q4⟩; simp only [h4] at hev
                      split_ifs at hev
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl, rfl⟩
                      exact evalProg_posLift_simProg O cE aE tE bE env vc va vt vb s1 s2 s3 s4 M K f'
                        q1 q2 q3 q4
                        (le_trans (evalProg_output_length_le h1) (by omega))
                        (le_trans (evalProg_output_length_le h2) (by omega))
                        (le_trans (evalProg_output_length_le h3) (by omega))
                        (le_trans (evalProg_output_length_le h4) (by omega))
                        hKM hvLen hf'
                        (fun f1 hf1 => (ih g (Nat.lt_succ_self g)).1 O cE env vc s1 q1 M K h1 (by omega) hKM f1 hf1)
                        (fun f2 hf2 =>
                          (ih (g - s1) (Nat.lt_succ_of_le (Nat.sub_le _ _))).1 O aE env va s2 q2 M K
                            h2 (by omega) hKM f2 hf2)
                        (fun f3 hf3 =>
                          (ih (g - s1 - s2) (Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)))).1
                            O tE env vt s3 q3 M K h3 (by omega) hKM f3 hf3)
                        (fun f4 hf4 =>
                          (ih (g - s1 - s2 - s3)
                            (Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _)
                              (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))))).1
                            O bE env vb s4 q4 M K h4 (by omega) hKM f4 hf4)
      · intro O step env rL rI xs acc v s qs M K hev hM hKM f' hf'
        cases f with | zero => cases xs <;> simp [evalLoop] at hev | succ g =>
          cases xs with
          | nil =>
              simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hK1 : K * 1 = K := Nat.mul_one K
              have hfp : f' = (f' - 1) + 1 := by omega
              refine ⟨1, [], by omega, ?_⟩
              rw [hfp, evalLoop]; simp [liftedVal, checkTrace]
          | cons b bs =>
              simp only [evalLoop] at hev
              cases h1 : evalProg (fun q => O (false :: q)) step ([b] :: acc :: env) g with
              | none => simp [h1] at hev | some r1 =>
                rcases r1 with ⟨acc', s1, q1⟩; simp only [h1] at hev
                cases h2 : evalLoop (fun q => O (false :: q)) step env bs acc' (g - s1) with
                | none => simp [h2] at hev | some r2 =>
                  rcases r2 with ⟨res, s2, q2⟩; simp only [h2] at hev
                  split_ifs at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  have haccLen : acc.length ≤ M := by omega
                  have hM1 : envMaxLen ([b] :: acc :: env) + s1 ≤ M := by
                    simp [envMaxLen_cons]
                    have := (evalProg_steps_pos_and_loop_ge (g - s1)).2 _ step env bs acc' res s2 q2 h2
                    omega
                  have hacc'Len : acc'.length ≤ envMaxLen ([b] :: acc :: env) + s1 := evalProg_output_length_le h1
                  have hM2 : max acc'.length (envMaxLen env) + s2 ≤ M := by
                    simp [envMaxLen_cons] at hacc'Len; omega
                  have hs2G := (evalProg_steps_pos_and_loop_ge (g - s1)).2 _ step env bs acc' res s2 q2 h2
                  have h8s2 : 8 * bs.length + 1 ≤ K * s2 := by
                    have h8 : 8 * s2 ≤ K * s2 := Nat.mul_le_mul_right s2 (by omega)
                    omega
                  have hKlp : K * (s1 + s2 + 1) = K * s1 + K * s2 + K := by
                    simp only [Nat.mul_add, Nat.mul_one]
                  set stepProg : OracleProg := .ite (.unary .sndW (.var 1))
                    (.letE (.unary .fstW (.var 1))
                      (mapVars (fun | 0 => 1 | 1 => 0 | n + 2 => n + 5) (posLift step)))
                    (.var 1)
                  obtain ⟨s1', q1', hs1', hev1'⟩ :=
                    (ih g (Nat.lt_succ_self g)).1 O step ([b] :: acc :: env) acc'
                      s1 q1 M K h1 hM1 hKM (f' - 2 - (2 * acc.length + 4) - 1 - (2 * acc.length + 4))
                      (by omega)
                  have hBody : evalProg O stepProg ([b] :: pairWord acc [true] :: rI :: rL :: env)
                      (f' - 1) = some (liftedVal O acc' q1,
                        (2 * acc.length + 4) + ((2 * acc.length + 4) + s1' + 1) + 1, q1') := by
                    have hp2 : f' - 1 = (f' - 2) + 1 := by omega
                    have hp3 : f' - 2 - (2 * acc.length + 4) =
                        (f' - 2 - (2 * acc.length + 4) - 1) + 1 := by omega
                    rw [hp2, evalProg, sel82_evalProg_unSnd1 (by omega)]; dsimp only
                    simp only [wordToBool_singleton, ↓reduceIte]
                    rw [hp3, evalProg, sel82_evalProg_unFst rfl (by omega)]; dsimp only
                    rw [evalProg_mapVars (env1 := [b] :: acc :: env) (fun i => by
                      cases i with | zero => rfl | succ m => cases m <;> rfl), hev1']
                    simp only [List.nil_append,
                      show 2 * acc.length + 4 + s1' + 1 ≤ f' - 2 - (2 * acc.length + 4) - 1 + 1 by omega,
                      show 2 * acc.length + 4 + (2 * acc.length + 4 + s1' + 1) + 1 ≤ f' - 2 + 1 by omega,
                      ↓reduceIte]
                  set sBody := (2 * acc.length + 4) + ((2 * acc.length + 4) + s1' + 1) + 1
                  have hfp : f' = (f' - 1) + 1 := by omega
                  cases hct1 : checkTrace O q1 with
                  | some fl =>
                      obtain ⟨s2', q2', hs2', hTail⟩ := evalLoop_posLift_aborted O
                        (.letE (.unary .fstW (.var 1))
                          (mapVars (fun | 0 => 1 | 1 => 0 | n + 2 => n + 5) (posLift step)))
                        (rI :: rL :: env) bs fl (f' - 1 - sBody) (by dsimp [sBody]; omega)
                      refine ⟨sBody + s2' + 1, q1' ++ q2', by dsimp [sBody]; omega, ?_⟩
                      rw [hfp, evalLoop]; dsimp only [stepProg] at hBody; rw [hBody]; dsimp only
                      rw [liftedVal_eq_some hct1, liftedVal_append_some hct1, hTail]
                      simp [show sBody + s2' + 1 ≤ f' - 1 + 1 by dsimp [sBody]; omega]
                  | none =>
                      obtain ⟨s2', q2', hs2', hTail⟩ :=
                        (ih (g - s1) (Nat.lt_succ_of_le (Nat.sub_le _ _))).2 O step env rL rI
                          bs acc' res s2 q2 M K h2 hM2 hKM (f' - 1 - sBody) (by dsimp [sBody]; omega)
                      refine ⟨sBody + s2' + 1, q1' ++ q2', by dsimp [sBody]; omega, ?_⟩
                      rw [hfp, evalLoop]; dsimp only [stepProg] at hBody; rw [hBody]; dsimp only
                      simp only [liftedVal, checkTrace_append, hct1]; rw [hTail]
                      simp [show sBody + s2' + 1 ≤ f' - 1 + 1 by dsimp [sBody]; omega]; rfl

/-- **Positive Lifting Lemma (`A ≤_T^p B → A ≤_pos^p (B ⊕ Bᶜ)`):** every polynomial-time Turing
reduction to `B` lifts to a polynomial-time positive Turing reduction to the tagged disjoint union
`disjJoin B (compLang B)` via `posLift`. -/
theorem polyTuringRed_imp_posTuringRed_join {A B : Lang} (h : PolyTuringRed A B) :
    PolyPosTuringRed A (disjJoin B (compLang B)) := by
  rcases h with ⟨p, c, hcl, hHalt, hDec⟩
  let pTop : OracleProg :=
    .letE (posLift p)
      (.ite (.unary .sndW (.var 0))
        (.unary .fstW (.var 0))
        (.unary .tailW (.unary .sndW (.var 0))))
  have hclTop : closedAt 1 pTop = true := by
    simp only [pTop, closedAt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨closedAt_posLift p 1 hcl, ⟨⟨by omega, by omega⟩, by omega⟩⟩
  obtain ⟨cM, hcM⟩ := polyBound_add_le 1 c
  obtain ⟨c24M, hc24M⟩ := polyBound_mul_le 24 cM
  obtain ⟨cK, hcK⟩ := polyBound_add_le c24M 48
  obtain ⟨cMain, hcMain⟩ := polyBound_mul_le cK c
  obtain ⟨cTail, hcTail⟩ := polyBound_mul_le 8 cM
  obtain ⟨cTot1, hcTot1⟩ := polyBound_add_le cMain cTail
  obtain ⟨cTot, hcTot⟩ := polyBound_add_le cTot1 32
  have hEval : ∀ (O : Lang) (x : Word),
      ∃ v s qs out' s' qs',
        evalProg (fun q => O (false :: q)) p [x] (polyBound c x.length) = some (v, s, qs) ∧
        evalProg O pTop [x] (polyBound cTot x.length) = some (out', s', qs') ∧
        wordToBool out' =
          match checkTrace O qs with
          | none => wordToBool v
          | some b => b := by
    intro O x
    obtain ⟨v, s, qs, hev⟩ := hHalt (fun q => O (false :: q)) x
    have hs := evalProg_steps_le hev
    set M := x.length + polyBound c x.length
    have hMle : M ≤ polyBound cM x.length := by
      have h1 := le_polyBound_one x.length; have := hcM x.length; dsimp [M]; omega
    have hEnvM : envMaxLen [x] + s ≤ M := by simp [envMaxLen_cons, envMaxLen_nil, M]; omega
    have hvM : v.length ≤ M := le_trans (evalProg_output_length_le hev) hEnvM
    have hBound : (24 * M + 48) * s + 8 * M + 32 ≤ polyBound cTot x.length := by
      have h24 : 24 ≤ polyBound 24 x.length := by have := const_le_polyBound 24 x.length; omega
      have h48 : 48 ≤ polyBound 48 x.length := by have := const_le_polyBound 48 x.length; omega
      have h8 : 8 ≤ polyBound 8 x.length := by have := const_le_polyBound 8 x.length; omega
      have h32 : 32 ≤ polyBound 32 x.length := by have := const_le_polyBound 32 x.length; omega
      have h24M : 24 * M ≤ polyBound c24M x.length :=
        le_trans (Nat.mul_le_mul h24 hMle) (hc24M x.length)
      have hKM : 24 * M + 48 ≤ polyBound cK x.length := by have := hcK x.length; omega
      have hMain : (24 * M + 48) * s ≤ polyBound cMain x.length :=
        le_trans (Nat.mul_le_mul hKM hs) (hcMain x.length)
      have h8M : 8 * M ≤ polyBound cTail x.length :=
        le_trans (Nat.mul_le_mul h8 hMle) (hcTail x.length)
      have := hcTot1 x.length; have := hcTot x.length; omega
    obtain ⟨s', qs', hs', hev'⟩ :=
      (evalProg_posLift_and_loop (polyBound c x.length)).1 O p [x] v s qs M (24 * M + 48)
        hev hEnvM (le_refl _) (polyBound cTot x.length - 1) (by omega)
    have hfp : polyBound cTot x.length = (polyBound cTot x.length - 1) + 1 := by omega
    have hp2 : polyBound cTot x.length - 1 - s' = (polyBound cTot x.length - 2 - s') + 1 := by omega
    cases hct : checkTrace O qs with
    | none =>
        have hcs : unaryOpCost .sndW (pairWord v [true]) + 2 = 2 * v.length + 4 := by
          simp [unaryOpCost, pairWord_length]
        have hcf : unaryOpCost .fstW (pairWord v [true]) + 2 = 2 * v.length + 4 := by
          simp [unaryOpCost, pairWord_length]
        refine ⟨v, s, qs, v, s' + ((2 * v.length + 4) + (2 * v.length + 4) + 1) + 1, qs',
          hev, ?_, by simp [hct]⟩
        rw [hfp, evalProg, hev']; simp only [liftedVal, hct]
        rw [hp2, evalProg,
          evalProg_unVar_eq O _ .sndW 0 (polyBound cTot x.length - 2 - s') (by simp [hcs]; omega)]
        simp only [List.getD_cons_zero, evalUnaryOp, sndWord_pairWord, hcs,
          wordToBool_singleton, ↓reduceIte]
        rw [evalProg_unVar_eq O _ .fstW 0 (polyBound cTot x.length - 2 - s' - (2 * v.length + 4))
          (by simp [hcf]; omega)]
        simp only [List.getD_cons_zero, evalUnaryOp, fstWord_pairWord, hcf, List.append_nil,
          show 2 * v.length + 4 + (2 * v.length + 4) + 1 ≤ polyBound cTot x.length - 2 - s' + 1 by omega,
          show s' + (2 * v.length + 4 + (2 * v.length + 4) + 1) + 1 ≤
            polyBound cTot x.length - 1 + 1 by omega, ↓reduceIte]
    | some b =>
        have hTail : evalProg O (.unary .tailW (.unary .sndW (.var 0)))
            [pairWord [] [false, b], x] (polyBound cTot x.length - 2 - s' - 5) =
            some ([b], 6, []) := by
          have h1 : polyBound cTot x.length - 2 - s' - 5 =
              (polyBound cTot x.length - 8 - s') + 1 := by omega
          rw [h1, evalProg,
            evalProg_unVar_eq O _ .sndW 0 (polyBound cTot x.length - 8 - s')
              (by simp [unaryOpCost, pairWord_length]; omega)]
          simp [evalUnaryOp, unaryOpCost, pairWord_length,
            show 6 ≤ polyBound cTot x.length - 8 - s' + 1 by omega]
        refine ⟨v, s, qs, [b], s' + (5 + 6 + 1) + 1, qs', hev, ?_, by simp [hct]⟩
        rw [hfp, evalProg, hev']; simp only [liftedVal, hct]
        cases b <;> (
          rw [hp2, evalProg,
            evalProg_unVar_eq O _ .sndW 0 (polyBound cTot x.length - 2 - s')
              (by simp [unaryOpCost, pairWord_length]; omega)]
          simp only [List.getD_cons_zero, evalUnaryOp, sndWord_pairWord, unaryOpCost,
            pairWord_length, List.length_nil, List.length_cons, wordToBool,
            Bool.false_eq_true, ↓reduceIte]
          rw [show polyBound cTot x.length - 2 - s' - (2 * 0 + (0 + 1 + 1) + 1 + 2) =
            polyBound cTot x.length - 2 - s' - 5 from by omega, hTail]
          simp [show 5 + 6 + 1 ≤ polyBound cTot x.length - 2 - s' + 1 by omega,
            show s' + (5 + 6 + 1) + 1 ≤ polyBound cTot x.length - 1 + 1 by omega])
  refine ⟨pTop, cTot, hclTop, fun O x => ?_,
    fun O1 O2 x out1 out2 s1 s2 qs1 qs2 hle hEv1 hEv2 ho1 => ?_,
    fun x out s qs hev => ?_⟩
  · obtain ⟨_, _, _, out', s', qs', _, hev', _⟩ := hEval O x
    exact ⟨out', s', qs', hev'⟩
  · obtain ⟨v1, t1, q1, o1', _, _, hm1, hc1, hres1⟩ := hEval O1 x
    obtain ⟨v2, t2, q2, o2', _, _, hm2, hc2, hres2⟩ := hEval O2 x
    rw [hEv1] at hc1; rw [hEv2] at hc2
    have he1 : out1 = o1' := (Prod.mk.inj (Option.some.inj hc1)).1
    have he2 : out2 = o2' := (Prod.mk.inj (Option.some.inj hc2)).1
    rw [he1] at ho1; rw [he2, hres2]; rw [hres1] at ho1
    rcases (evalProg_posMono_and_loop (polyBound c x.length)).1 O1 O2 p [x]
        (polyBound c x.length) v1 t1 q1 v2 t2 q2 hle hm1 hm2 with
      hF | hT | ⟨rfl, hN1, hN2⟩
    · simp [hF] at ho1
    · simp [hT]
    · simp [hN1] at ho1; simp [hN2, ho1]
  · obtain ⟨v, t, q, o', _, _, hm, hc, hres⟩ := hEval (disjJoin B (compLang B)) x
    rw [hev] at hc
    have he : out = o' := (Prod.mk.inj (Option.some.inj hc)).1
    rw [he, hres, checkTrace_disjJoin_comp]
    have hOeq : (fun q => disjJoin B (compLang B) (false :: q)) = B := by funext w; rfl
    rw [hOeq] at hm
    exact hDec x v t q hm

/-- **Selman Corollary (`P^{NP ∩ co-NP} ⊆ NP`):** if `A ≤_T^p B` and `B ∈ NP ∩ co-NP`, then
`A ∈ NP`. -/
theorem sel82_turing_red_np_inter_conp_in_np {A B : Lang}
    (hRed : PolyTuringRed A B) (hNP : InNP B) (hCoNP : InCoNP B) : InNP A :=
  sel82_np_closed_downward_under_pos_turing (polyTuringRed_imp_posTuringRed_join hRed)
    (inNP_disjJoin hNP hCoNP)

/-- Dynamic `simProg` combinator in `PolyFn`: simulates a dynamically supplied program code `codeF x`
on `argF x` with oracle table `tblF x` and budget word `budF x` satisfying
`wordToNat (budF x) ≤ polyBound cb x.length`. -/
theorem polyFn_simProgDyn {codeF argF tblF budF : Word → Word} (cb : Nat)
    (hcode : PolyFn codeF) (harg : PolyFn argF) (htbl : PolyFn tblF) (hbud : PolyFn budF)
    (hbudB : ∀ x, wordToNat (budF x) ≤ polyBound cb x.length) :
    PolyFn (fun x =>
      match evalProg (tableOracle (tblF x)) (decodeProg (codeF x)) [argF x] (wordToNat (budF x)) with
      | some (out, _, _) => pairWord [true] out
      | none => pairWord [false] []) := by
  rcases hcode with ⟨pCode, cCode, hofCode, hclCode, hevCode⟩
  rcases harg with ⟨pArg, cArg, hofArg, hclArg, hevArg⟩
  rcases htbl with ⟨pTbl, cTbl, hofTbl, hclTbl, hevTbl⟩
  rcases hbud with ⟨pBud, cBud, hofBud, hclBud, hevBud⟩
  obtain ⟨cCodeL, hcCodeL⟩ := polyFn_length_bound ⟨pCode, cCode, hofCode, hclCode, hevCode⟩
  obtain ⟨cTblL, hcTblL⟩ := polyFn_length_bound ⟨pTbl, cTbl, hofTbl, hclTbl, hevTbl⟩
  obtain ⟨cS1, hcS1⟩ := polyBound_add_le cCode cArg
  obtain ⟨cS2, hcS2⟩ := polyBound_add_le cTbl cBud; obtain ⟨cPre, hcPre⟩ := polyBound_add_le cS1 cS2
  obtain ⟨cT1, hcT1⟩ := polyBound_add_le cTblL 1; obtain ⟨cMul, hcMul⟩ := polyBound_mul_le cb cT1
  obtain ⟨cCT, hcCT⟩ := polyBound_add_le cCodeL cTblL
  obtain ⟨cOvh, hcOvh⟩ := polyBound_add_le cCT 6
  obtain ⟨cSim1, hcSim1⟩ := polyBound_add_le cb cOvh; obtain ⟨cSim, hcSim⟩ := polyBound_add_le cSim1 cMul
  obtain ⟨cTot1, hcTot1⟩ := polyBound_add_le cPre cSim; obtain ⟨cTot, hcTot⟩ := polyBound_add_le cTot1 2
  refine ⟨.simProg pCode pArg pTbl pBud, cTot,
    by simp [oracleFree, hofCode, hofArg, hofTbl, hofBud],
    by simp [closedAt, hclCode, hclArg, hclTbl, hclBud], fun x => ?_⟩
  obtain ⟨sCode, hsCode⟩ := hevCode x; obtain ⟨sArg, hsArg⟩ := hevArg x
  obtain ⟨sTbl, hsTbl⟩ := hevTbl x; obtain ⟨sBud, hsBud⟩ := hevBud x
  have h0 := evalProg_steps_le hsCode; have h1 := evalProg_steps_le hsArg
  have h2 := evalProg_steps_le hsTbl; have h3 := evalProg_steps_le hsBud
  have hCodeLen := hcCodeL x; have hTblLen := hcTblL x; have hBudNat := hbudB x
  set F := polyBound cTot x.length; set sPre := sCode + sArg + sTbl + sBud
  set bud := wordToNat (budF x); set ovh := (codeF x).length + (tblF x).length + 5
  set costSim := bud + ovh + bud * ((tblF x).length + 1)
  have hCostB : costSim ≤ polyBound cSim x.length := by
    have ht1 : (tblF x).length + 1 ≤ polyBound cT1 x.length := by
      have := hcT1 x.length; have := polyBound_pos 1 x.length; omega
    have hm1 := le_trans (Nat.mul_le_mul hBudNat ht1) (hcMul x.length)
    have ho : ovh ≤ polyBound cOvh x.length := by
      have := hcCT x.length; have := hcOvh x.length; have := const_le_polyBound 6 x.length; omega
    have := hcSim1 x.length; have := hcSim x.length; dsimp [costSim]; omega
  have hPreSum : polyBound cCode x.length + polyBound cArg x.length +
      polyBound cTbl x.length + polyBound cBud x.length ≤ polyBound cPre x.length := by
    have := hcS1 x.length; have := hcS2 x.length; have := hcPre x.length; omega
  have hPreB : sPre ≤ polyBound cPre x.length := by dsimp [sPre]; omega
  have hFge : polyBound cPre x.length + costSim + 1 ≤ F := by
    have := hcTot1 x.length; have := hcTot x.length; have := const_le_polyBound 2 x.length
    dsimp [F]; omega
  have hFpos : F = (F - 1) + 1 := by omega
  have hmCode := evalProg_fuel_mono (f₂ := F - 1) (by omega) hsCode
  have hmArg := evalProg_fuel_mono (f₂ := F - 1 - sCode) (by omega) hsArg
  have hmTbl := evalProg_fuel_mono (f₂ := F - 1 - sCode - sArg) (by omega) hsTbl
  have hmBud := evalProg_fuel_mono (f₂ := F - 1 - sCode - sArg - sTbl) (by omega) hsBud
  have hBudLe : wordToNat (budF x) + ((codeF x).length + (tblF x).length + 5) +
      wordToNat (budF x) * ((tblF x).length + 1) ≤ F - 1 - (sCode + sArg + sTbl + sBud) := by
    have : costSim ≤ F - 1 - sPre := by omega
    simpa [costSim, sPre, bud, ovh] using this
  have hTotLe : sCode + sArg + sTbl + sBud +
      (wordToNat (budF x) + ((codeF x).length + (tblF x).length + 5) +
        wordToNat (budF x) * ((tblF x).length + 1)) + 1 ≤ F - 1 + 1 := by
    have : sPre + costSim + 1 ≤ F - 1 + 1 := by omega
    simpa [costSim, sPre, bud, ovh] using this
  refine ⟨sPre + costSim + 1, ?_⟩
  rw [hFpos, evalProg]
  simp only [hmCode, hmArg, hmTbl, hmBud, List.append_nil, hBudLe, ↓reduceDIte, hTotLe, ↓reduceIte]
  rfl

/-- Unary-to-bijective-base-2 length encoding: folds `succWord` over the bits of `w`, producing
a word whose `wordToNat` value equals `w.length`. -/
def lenToNatWord (w : Word) : Word := w.foldl (fun acc _ => succWord acc) []

/-- `wordToNat (lenToNatWord w) = w.length`. -/
theorem wordToNat_lenToNatWord (w : Word) : wordToNat (lenToNatWord w) = w.length := by
  have hgen : ∀ (u : Word) (acc : Word),
      wordToNat (u.foldl (fun a _ => succWord a) acc) = wordToNat acc + u.length := by
    intro u; induction u with
    | nil => intro acc; simp
    | cons _ us ih => intro acc; simp only [List.foldl_cons, List.length_cons, ih, wordToNat_succWord]; omega
  simpa [lenToNatWord, wordToNat] using hgen w []

/-- `lenToNatWord` is computable in `PolyFn`. -/
theorem polyFn_lenToNatWord : PolyFn lenToNatWord := by
  have hStep : PolyFn (fun w => succWord (sndWord (sndWord w))) :=
    polyFn_of_eq (polyFn_unary .succW (polyFn_snd (polyFn_snd polyFn_id))) (fun _ => rfl)
  have hFold := polyFn_loopFold_idx
    (step := fun _ _ acc => succWord acc)
    (P := fun _ k acc => acc.length ≤ k) (cA := 1)
    polyFn_id (polyFn_const []) hStep
    (fun _ => ⟨by simp, by simp⟩)
    (fun x k _ acc hk hacc => by
      have hsucc := succWord_length_le acc
      have hle : k + 1 ≤ polyBound 1 x.length := by simp [polyBound]; omega
      exact ⟨by omega, by omega⟩)
  exact polyFn_of_eq hFold (fun _ => rfl)

/-- `tableOracle []` is the empty oracle `emptyOracle`. -/
theorem tableOracle_nil : tableOracle [] = emptyOracle := by
  funext q
  have hnil : decodeWordList [] = [] := rfl
  simp [tableOracle, emptyOracle, hnil]

/-- `NP`-completeness under polynomial-time many-one reducibility (`≤_m^p`). -/
def IsNPComplete (K : Lang) : Prop :=
  InNP K ∧ ∀ L : Lang, InNP L → PolyManyOneRed L K

/-- Concrete universal `NP`-complete language: triples `pairWord code (pairWord x pad)` for which
there exists a witness `w` with `|w| ≤ |pad|` accepted by `decodeProg code` on `[pairWord x w]`
under `emptyOracle` within `|pad|` steps. -/
noncomputable def universalNP (u : Word) : Bool :=
  let code := fstWord u
  let rest := sndWord u
  let x := fstWord rest
  let pad := sndWord rest
  letI := Classical.propDecidable
  decide (∃ w : Word, w.length ≤ pad.length ∧
    match evalProg emptyOracle (decodeProg code) [pairWord x w] pad.length with
    | some (out, _, _) => wordToBool out = true
    | none => false)

/-- `universalNP` belongs to `NP`. -/
theorem universalNP_inNP : InNP universalNP := by
  have hCode : PolyFn (fun p => fstWord (fstWord p)) := polyFn_fst (polyFn_fst polyFn_id)
  have hX : PolyFn (fun p => fstWord (sndWord (fstWord p))) :=
    polyFn_fst (polyFn_snd (polyFn_fst polyFn_id))
  have hPad : PolyFn (fun p => sndWord (sndWord (fstWord p))) :=
    polyFn_snd (polyFn_snd (polyFn_fst polyFn_id))
  have hArg : PolyFn (fun p => pairWord (fstWord (sndWord (fstWord p))) (sndWord p)) :=
    polyFn_pair hX (polyFn_snd polyFn_id)
  have hBud : PolyFn (fun p => lenToNatWord (sndWord (sndWord (fstWord p)))) :=
    polyFn_comp polyFn_lenToNatWord hPad
  have hBudB : ∀ p, wordToNat (lenToNatWord (sndWord (sndWord (fstWord p)))) ≤ polyBound 1 p.length := by
    intro p; rw [wordToNat_lenToNatWord]
    have h1 := sndWord_length_le (sndWord (fstWord p))
    have h2 := sndWord_length_le (fstWord p); have h3 := fstWord_length_le p
    simp [polyBound]; omega
  have hSim := polyFn_simProgDyn 1 hCode hArg (polyFn_const []) hBud hBudB
  have hLenOk := polyFn_lenLe (polyFn_snd polyFn_id) hPad
  let V : Word → Word := fun p =>
    [decide ((sndWord p).length ≤ (sndWord (sndWord (fstWord p))).length) &&
      (let r := match evalProg (tableOracle []) (decodeProg (fstWord (fstWord p)))
          [pairWord (fstWord (sndWord (fstWord p))) (sndWord p)]
          (wordToNat (lenToNatWord (sndWord (sndWord (fstWord p))))) with
        | some (out, _, _) => pairWord [true] out
        | none => pairWord [false] []
       wordToBool (fstWord r) && wordToBool (sndWord r))]
  have hV : PolyFn V :=
    polyFn_andBool hLenOk
      (polyFn_andBool (polyFn_toBoolWord (polyFn_fst hSim))
        (polyFn_toBoolWord (polyFn_snd hSim)))
  refine ⟨V, 1, hV, fun u => ?_⟩
  simp only [universalNP, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hwl, hev⟩
    have hwB : w.length ≤ polyBound 1 u.length := by
      have h1 := sndWord_length_le (sndWord u); have h2 := sndWord_length_le u
      simp [polyBound]; omega
    refine ⟨w, hwB, ?_⟩
    simp only [V, fstWord_pairWord, sndWord_pairWord, tableOracle_nil, wordToNat_lenToNatWord,
      wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hwl, ?_⟩
    cases hm : evalProg emptyOracle (decodeProg (fstWord u)) [pairWord (fstWord (sndWord u)) w]
        (sndWord (sndWord u)).length with
    | none => simp [hm] at hev
    | some r => rcases r with ⟨out, s, qs⟩; simp [hm] at hev; simp [hev]
  · rintro ⟨w, _, hAcc⟩
    simp only [V, fstWord_pairWord, sndWord_pairWord, tableOracle_nil, wordToNat_lenToNatWord,
      wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq] at hAcc
    refine ⟨w, hAcc.1, ?_⟩
    cases hm : evalProg emptyOracle (decodeProg (fstWord u)) [pairWord (fstWord (sndWord u)) w]
        (sndWord (sndWord u)).length with
    | none => simp [hm] at hAcc
    | some r => rcases r with ⟨out, s, qs⟩; simp [hm] at hAcc; exact hAcc.2

/-- `universalNP` is `NP`-complete under `≤_m^p`. -/
theorem universalNP_isNPComplete : IsNPComplete universalNP := by
  refine ⟨universalNP_inNP, fun L hL => ?_⟩
  rcases hL with ⟨V, cW, hV, hLiff⟩
  -- Guard `V` with the witness-length predicate `|w| ≤ polyBound cW |x|` so oversized witnesses reject.
  let Vg : Word → Word := fun p =>
    [decide ((sndWord p).length ≤ polyBound cW (fstWord p).length) && wordToBool (V p)]
  have hVg : PolyFn Vg :=
    polyFn_andBool
      (polyFn_of_eq (polyFn_lenLe (polyFn_snd polyFn_id)
        (polyFn_comp (polyFn_polyRep cW) (polyFn_fst polyFn_id))) (fun p => by simp))
      (polyFn_toBoolWord hV)
  rcases hVg with ⟨pVg, cVg, hofVg, hclVg, hevVg⟩
  obtain ⟨cIn1, hcIn1⟩ := polyBound_add_le 2 cW
  obtain ⟨cIn, hcIn⟩ := polyBound_add_le cIn1 2
  obtain ⟨cStep, hcStep⟩ := polyBound_comp_le cVg cIn
  let cPad := max cW cStep
  let f : Word → Word := fun x =>
    pairWord (encodeProg pVg) (pairWord x (List.replicate (polyBound cPad x.length) false))
  have hf : PolyFn f :=
    polyFn_pair (polyFn_const (encodeProg pVg)) (polyFn_pair polyFn_id (polyFn_polyRep cPad))
  refine ⟨f, hf, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hLiff x]
  simp only [universalNP, f, fstWord_pairWord, sndWord_pairWord, decodeProg_encodeProg,
    List.length_replicate, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hwl, hwv⟩
    have hwlPad : w.length ≤ polyBound cPad x.length :=
      le_trans hwl (polyBound_mono_c (Nat.le_max_left cW cStep) x.length)
    have hPairLen : (pairWord x w).length ≤ polyBound cIn x.length := by
      have h2x : 2 * x.length ≤ polyBound 2 x.length := by
        simp only [polyBound, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have := hcIn1 x.length; have := hcIn x.length; have := const_le_polyBound 2 x.length
      simp [pairWord_length]; omega
    have hFuelLe : polyBound cVg (pairWord x w).length ≤ polyBound cPad x.length :=
      le_trans (polyBound_mono_n cVg hPairLen)
        (le_trans (hcStep x.length) (polyBound_mono_c (Nat.le_max_right cW cStep) x.length))
    obtain ⟨s, hs⟩ := hevVg (pairWord x w)
    have hm := evalProg_fuel_mono hFuelLe hs
    refine ⟨w, hwlPad, ?_⟩
    rw [hm]; simp [Vg, hwl, hwv]
  · rintro ⟨w, hwlPad, hSim⟩
    cases hm : evalProg emptyOracle pVg [pairWord x w] (polyBound cPad x.length) with
    | none => simp [hm] at hSim
    | some r =>
        rcases r with ⟨out, s, qs⟩; simp only [hm] at hSim
        obtain ⟨s', hs'⟩ := hevVg (pairWord x w)
        have hEq : out = Vg (pairWord x w) := by
          by_cases hle : polyBound cPad x.length ≤ polyBound cVg (pairWord x w).length
          · have h1 := evalProg_fuel_mono hle hm
            rw [hs'] at h1; exact ((Prod.mk.inj (Option.some.inj h1)).1).symm
          · have h1 := evalProg_fuel_mono (by omega : polyBound cVg (pairWord x w).length ≤
              polyBound cPad x.length) hs'
            rw [hm] at h1; exact (Prod.mk.inj (Option.some.inj h1)).1
        rw [hEq] at hSim
        simp only [Vg, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
          Bool.and_eq_true, decide_eq_true_eq] at hSim
        exact ⟨w, hSim.1, hSim.2⟩

/-- Polynomial-time many-one reducibility implies positive Turing reducibility. -/
theorem polyManyOneRed_imp_posTuring {A B : Lang} (h : PolyManyOneRed A B) :
    PolyPosTuringRed A B :=
  polyPosTTRed_imp_posTuring (polyDisjRed_imp_posTT (polyManyOneRed_imp_disj h))

/-- Polynomial-time many-one reducibility implies Turing reducibility. -/
theorem polyManyOneRed_imp_turing {A B : Lang} (h : PolyManyOneRed A B) :
    PolyTuringRed A B :=
  polyPosTuringRed_imp_turing (polyManyOneRed_imp_posTuring h)

/-- **Selman Characterization Theorem (`NP = co-NP` via positive Turing reducibility):** for any
`NP`-complete language `K`, the following five statements are equivalent:
1. `NP = co-NP` (`∀ L, InNP L ↔ InCoNP L`),
2. `Kᶜ ≤_pos^p K`,
3. every `A ≤_T^p K` already satisfies `A ≤_pos^p K`,
4. every `A ≤_T^p K` already satisfies `A ≤_m^p K`,
5. every `A ≤_T^p K` belongs to `NP` (`P^{NP} ⊆ NP`).

In addition, if `≤_T^p` collapses to `≤_pos^p` on all `NP` targets (`∀ A B, InNP B → A ≤_T^p B →
A ≤_pos^p B`), then `NP = co-NP`. -/
theorem sel82_pos_eq_turing_on_np_iff_np_eq_conp {K : Lang} (hK : IsNPComplete K) :
    ((∀ L : Lang, InNP L ↔ InCoNP L) ↔ PolyPosTuringRed (compLang K) K) ∧
    (PolyPosTuringRed (compLang K) K ↔ (∀ A : Lang, PolyTuringRed A K → PolyPosTuringRed A K)) ∧
    ((∀ A : Lang, PolyTuringRed A K → PolyPosTuringRed A K) ↔
      (∀ A : Lang, PolyTuringRed A K → PolyManyOneRed A K)) ∧
    ((∀ A : Lang, PolyTuringRed A K → PolyManyOneRed A K) ↔
      (∀ A : Lang, PolyTuringRed A K → InNP A)) ∧
    ((∀ A B : Lang, InNP B → PolyTuringRed A B → PolyPosTuringRed A B) →
      (∀ L : Lang, InNP L ↔ InCoNP L)) := by
  rcases hK with ⟨hKnp, hKhard⟩
  have h12 : (∀ L : Lang, InNP L ↔ InCoNP L) → PolyPosTuringRed (compLang K) K := fun hEq =>
    polyManyOneRed_imp_posTuring (hKhard (compLang K) ((hEq K).mp hKnp))
  have h25 : PolyPosTuringRed (compLang K) K → (∀ A : Lang, PolyTuringRed A K → InNP A) := by
    intro hPos A hAT
    have hKco : InCoNP K := sel82_np_closed_downward_under_pos_turing hPos hKnp
    exact sel82_turing_red_np_inter_conp_in_np hAT hKnp hKco
  have h54 : (∀ A : Lang, PolyTuringRed A K → InNP A) →
      (∀ A : Lang, PolyTuringRed A K → PolyManyOneRed A K) :=
    fun h A hAT => hKhard A (h A hAT)
  have h43 : (∀ A : Lang, PolyTuringRed A K → PolyManyOneRed A K) →
      (∀ A : Lang, PolyTuringRed A K → PolyPosTuringRed A K) :=
    fun h A hAT => polyManyOneRed_imp_posTuring (h A hAT)
  have h32 : (∀ A : Lang, PolyTuringRed A K → PolyPosTuringRed A K) →
      PolyPosTuringRed (compLang K) K :=
    fun h => h (compLang K) (compLang_polyTuringRed_self K)
  have h51 : (∀ A : Lang, PolyTuringRed A K → InNP A) → (∀ L : Lang, InNP L ↔ InCoNP L) := by
    intro h L
    constructor
    · intro hL
      have hLcT : PolyTuringRed (compLang L) K :=
        polyTuringRed_trans (compLang_polyTuringRed_self L) (polyManyOneRed_imp_turing (hKhard L hL))
      exact h (compLang L) hLcT
    · intro hLco
      have hLT : PolyTuringRed L K := by
        have h1 : PolyTuringRed (compLang (compLang L)) K :=
          polyTuringRed_trans (compLang_polyTuringRed_self (compLang L))
            (polyManyOneRed_imp_turing (hKhard (compLang L) hLco))
        simpa [compLang_compLang] using h1
      exact h L hLT
  refine ⟨⟨h12, fun h => h51 (h25 h)⟩, ⟨fun h => h43 (h54 (h25 h)), h32⟩,
    ⟨fun h => h54 (h25 (h32 h)), h43⟩, ⟨fun h A hAT => inNP_closed_under_manyOne (h A hAT) hKnp, h54⟩,
    fun hAll => h51 (h25 (hAll (compLang K) K hKnp (compLang_polyTuringRed_self K)))⟩

/-- Concrete specialization of `sel82_pos_eq_turing_on_np_iff_np_eq_conp` to `universalNP`. -/
theorem sel82_pos_eq_turing_on_universalNP_iff_np_eq_conp :
    ((∀ L : Lang, InNP L ↔ InCoNP L) ↔ PolyPosTuringRed (compLang universalNP) universalNP) ∧
    (PolyPosTuringRed (compLang universalNP) universalNP ↔
      (∀ A : Lang, PolyTuringRed A universalNP → PolyPosTuringRed A universalNP)) ∧
    ((∀ A : Lang, PolyTuringRed A universalNP → PolyPosTuringRed A universalNP) ↔
      (∀ A : Lang, PolyTuringRed A universalNP → InNP A)) := by
  have h := sel82_pos_eq_turing_on_np_iff_np_eq_conp universalNP_isNPComplete
  exact ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2.1⟩

end PNP.Sel82
