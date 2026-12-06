/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Selman78TowerDiagCore

/-!
# Selman (1978) `NP = co-NP` Characterization & Unconditional Reducibility Separations

Built on `PNP.Selman78PolyEnumOperatorCore`, this module establishes the two flagship theorem
families of Alan L. Selman, *"Polynomial Time Enumeration Reducibility"*, *SIAM Journal on
Computing* **7**(4):440–457 (Nov 1978), `doi:10.1137/0207035`:

1. **Flagship Theorem 1 (`selman78_np_equals_conp_iff_closed_under_enum`, `Section 1`):**
   - `NP` is unconditionally closed downward under `≤_e^p` and `≤_{pos}^p` and forms the unique
     bottom `≤_e^p`-degree.
   - `NP = co-NP` holds if and only if `co-NP` is closed downward under `≤_e^p`, iff `NP` is
     closed downward under `≤_T^{NP}`, iff `NP` is closed downward under `≤_T^p`, iff
     `≤_T^p ⊆ ≤_e^p` on `NP` oracles, iff `≤_T^{NP} ⊆ ≤_e^p` on `NP` oracles, iff for any
     `NP`-complete `K`, `Kᶜ ≤_e^p K` (equivalently `≤_T^p` or `≤_T^{NP}` collapses to `≤_e^p`
     below `K`).
   - Exact `P = NP` collapse equivalence: `P = NP` iff `P` is closed downward under `≤_e^p`, iff
     `≤_e^p` collapses to `≤_{pos}^p` (or `≤_T^p`) on `P` oracles.
2. **Exponential-Time & Computable Function Combinators + Sparse Towers (`Section 2`):**
   - `ExpFn` and `CompFn` closure under composition with `PolyFn`, exponential budget builder
     `expFn_pow2Pair`, and sparse diagonalization towers `tower` and `enumTower`.
3. **Unconditional `E`-Level Reducibility Separations (`Section 3`):**
   - `diagConjA, diagConjB ∈ InE`: `diagConjA ≤_c^p diagConjB` and `diagConjA ≰_m^p diagConjB`.
   - `diagDisjA, diagDisjB ∈ InE`: `diagDisjA ≤_{pos}^p diagDisjB` and `diagDisjA ≰_c^p diagDisjB`.
   - `diagExistA, diagExistB ∈ InE`: `diagExistA ≤_e^p diagExistB`, `diagExistA ≰_T^p diagExistB`,
     and `diagExistA ≰_{pos}^p diagExistB`.
   - `diagPosSep ∈ InE`: `diagPosSepᶜ ≤_T^p diagPosSep` and `diagPosSepᶜ ≰_{pos}^p diagPosSep`.
4. **Computable `≤_T^p ⊈ ≤_e^p` Diagonalization & Flagship Theorem 2 (`Section 4`):**
   - `diagEnumSep ∈ InComputable`: `diagEnumSepᶜ ≤_T^p diagEnumSep` and
     `diagEnumSepᶜ ≰_e^p diagEnumSep`.
   - Unified separation theorem `selman78_enum_vs_turing_and_pos_separations` establishing
     `≤_m^p ⊊ ≤_c^p ⊊ ≤_{pos}^p ⊊ ≤_e^p`, `≤_{pos}^p ⊊ ≤_T^p`, and `≤_e^p ⋈ ≤_T^p`.
-/

set_option autoImplicit false

namespace PNP.Selman78

/-! ## Section 1: Tagged Sum, `NP = co-NP` Characterization & Flagship Theorem 1 -/

/-- Disjoint tagged union `true :: w ↦ B₁ w`, `false :: w ↦ B₂ w`, `[] ↦ false`. -/
def taggedSum (B₁ B₂ : Lang) : Lang
  | [] => false
  | true :: w => B₁ w
  | false :: w => B₂ w

/-- `NP` is closed under disjoint tagged union `taggedSum`. -/
theorem inNP_taggedSum {B₁ B₂ : Lang} (h₁ : InNP B₁) (h₂ : InNP B₂) :
    InNP (taggedSum B₁ B₂) := by
  rcases h₁ with ⟨V₁, c₁, hV₁, hS₁⟩
  rcases h₂ with ⟨V₂, c₂, hV₂, hS₂⟩
  let c := max c₁ c₂
  let V : Word → Word := fun pr =>
    let x := fstWord pr
    let w := sndWord pr
    if wordToBool [x == []] then [false]
    else if wordToBool x then
      V₁ (pairWord (evalUnary .tail x) (w.take (polyBound c₁ (evalUnary .tail x).length)))
    else
      V₂ (pairWord (evalUnary .tail x) (w.take (polyBound c₂ (evalUnary .tail x).length)))
  have hV : PolyFn V := by
    let gX : Word → Word := fun pr => fstWord pr
    let gW : Word → Word := fun pr => sndWord pr
    let gT : Word → Word := fun pr => evalUnary .tail (gX pr)
    have hX : PolyFn gX := polyFn_fst polyFn_id
    have hW : PolyFn gW := polyFn_snd polyFn_id
    have hT : PolyFn gT := polyFn_tail hX
    have hB1 : PolyFn (fun pr => V₁ (pairWord (gT pr) ((gW pr).take (polyBound c₁ (gT pr).length)))) :=
      polyFn_comp hV₁ (polyFn_pair hT (polyFn_takeBound c₁ hT hW))
    have hB2 : PolyFn (fun pr => V₂ (pairWord (gT pr) ((gW pr).take (polyBound c₂ (gT pr).length)))) :=
      polyFn_comp hV₂ (polyFn_pair hT (polyFn_takeBound c₂ hT hW))
    exact polyFn_of_eq
      (polyFn_ite (polyFn_eqWord hX (polyFn_const [])) (polyFn_const [false])
        (polyFn_ite hX hB1 hB2))
      (fun _ => rfl)
  refine ⟨V, c, hV, fun x => ?_⟩
  cases x with
  | nil =>
      simp only [taggedSum, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _
      simp [V, wordToBool]
  | cons b u =>
      cases b with
      | true =>
          simp only [taggedSum]
          rw [hS₁ u]
          constructor
          · rintro ⟨w, hwlen, hacc⟩
            have hle : w.length ≤ polyBound c (true :: u).length :=
              hwlen.trans ((polyBound_mono_c (Nat.le_max_left c₁ c₂) _).trans
                (polyBound_mono_n c (by simp)))
            refine ⟨w, hle, ?_⟩
            simp only [V, fstWord_pairWord, sndWord_pairWord,
              show ((true :: u) == []) = false from rfl, wordToBool_singleton, Bool.false_eq_true,
              ↓reduceIte, show wordToBool (true :: u) = true from rfl, evalUnary,
              List.take_of_length_le hwlen]
            exact hacc
          · rintro ⟨w, _, hacc⟩
            simp only [V, fstWord_pairWord, sndWord_pairWord,
              show ((true :: u) == []) = false from rfl, wordToBool_singleton, Bool.false_eq_true,
              ↓reduceIte, show wordToBool (true :: u) = true from rfl, evalUnary] at hacc
            exact ⟨w.take (polyBound c₁ u.length), List.length_take_le _ _, hacc⟩
      | false =>
          simp only [taggedSum]
          rw [hS₂ u]
          constructor
          · rintro ⟨w, hwlen, hacc⟩
            have hle : w.length ≤ polyBound c (false :: u).length :=
              hwlen.trans ((polyBound_mono_c (Nat.le_max_right c₁ c₂) _).trans
                (polyBound_mono_n c (by simp)))
            refine ⟨w, hle, ?_⟩
            simp only [V, fstWord_pairWord, sndWord_pairWord,
              show ((false :: u) == []) = false from rfl, wordToBool_singleton, Bool.false_eq_true,
              ↓reduceIte, show wordToBool (false :: u) = false from rfl, evalUnary,
              List.take_of_length_le hwlen]
            exact hacc
          · rintro ⟨w, _, hacc⟩
            simp only [V, fstWord_pairWord, sndWord_pairWord,
              show ((false :: u) == []) = false from rfl, wordToBool_singleton, Bool.false_eq_true,
              ↓reduceIte, show wordToBool (false :: u) = false from rfl, evalUnary] at hacc
            exact ⟨w.take (polyBound c₂ u.length), List.length_take_le _ _, hacc⟩

/-- Tag every element of an encoded word list with leading bit `b`. -/
def mapTagWordList (b : Bool) (enc : Word) : Word :=
  wordListFold (fun _ q acc => true :: pairWord (b :: q) acc) [] (decodeWordList enc) []

private theorem mem_mapTagWordList_aux (b : Bool) :
    ∀ (qs : List Word) (acc r : Word),
      r ∈ decodeWordList (wordListFold (fun _ q a => true :: pairWord (b :: q) a) [] qs acc) ↔
        (∃ q ∈ qs, r = b :: q) ∨ r ∈ decodeWordList acc
  | [], acc, r => by simp [wordListFold]
  | q :: qs, acc, r => by
      simp only [wordListFold, mem_mapTagWordList_aux b qs, decodeWordList_cons_true,
        fstWord_pairWord, sndWord_pairWord, List.mem_cons]
      constructor
      · rintro (⟨q', hq', hr⟩ | rfl | hr)
        · exact Or.inl ⟨q', Or.inr hq', hr⟩
        · exact Or.inl ⟨q, Or.inl rfl, rfl⟩
        · exact Or.inr hr
      · rintro (⟨q', rfl | hq', rfl⟩ | hr)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨q', hq', rfl⟩
        · exact Or.inr (Or.inr hr)

private theorem length_mapTagWordList_aux (b : Bool) :
    ∀ (qs : List Word) (acc : Word),
      (wordListFold (fun _ q a => true :: pairWord (b :: q) a) [] qs acc).length ≤
        3 * (encodeWordList qs).length + acc.length
  | [], acc => by simp [wordListFold, encodeWordList]
  | q :: qs, acc => by
      have ih := length_mapTagWordList_aux b qs (true :: pairWord (b :: q) acc)
      simp only [wordListFold, encodeWordList, List.length_cons, pairWord_length] at ih ⊢
      omega

private theorem polyFn_mapTagWordList (b : Bool) : PolyFn (mapTagWordList b) := by
  have hIndep : ∀ (x : Word) (qs : List Word) (acc : Word),
      wordListFold (fun _ q a => true :: pairWord (b :: q) a) x qs acc =
        wordListFold (fun _ q a => true :: pairWord (b :: q) a) [] qs acc := by
    intro x qs; induction qs with
    | nil => intro _; rfl
    | cons q qs ih => intro acc; simp only [wordListFold]; exact ih _
  have hStep : PolyFn (fun z => true :: pairWord (b :: fstWord (sndWord z)) (sndWord (sndWord z))) := by
    cases b with
    | true =>
        exact polyFn_consTrue (polyFn_pair (polyFn_consTrue (polyFn_fst (polyFn_snd polyFn_id)))
          (polyFn_snd (polyFn_snd polyFn_id)))
    | false =>
        exact polyFn_consTrue (polyFn_pair (polyFn_consFalse (polyFn_fst (polyFn_snd polyFn_id)))
          (polyFn_snd (polyFn_snd polyFn_id)))
  have hPrefLen : ∀ {pref ws : List Word}, pref <+: ws →
      (encodeWordList pref).length ≤ (encodeWordList ws).length := by
    intro pref ws hp
    induction pref generalizing ws with
    | nil => simp [encodeWordList]
    | cons a ps ih =>
        cases ws with
        | nil => cases hp with | intro t ht => cases ht
        | cons c cs =>
            rcases List.cons_prefix_cons.mp hp with ⟨rfl, htl⟩
            have := ih htl; simp only [encodeWordList, List.length_cons, pairWord_length]; omega
  have hFold := polyFn_wordListFold (cAcc := 6) polyFn_id (polyFn_const []) hStep
    fun x pref hpref => by
      rw [hIndep]
      have h1 := length_mapTagWordList_aux b pref []
      have h2 := (hPrefLen hpref).trans (encodeWordList_decode_le_two x)
      have h3 := polyBound_ge_linear 6 x.length
      simp only [List.length_nil, Nat.add_zero] at h1
      omega
  exact polyFn_of_eq hFold fun x => hIndep x _ _

/-- Every `≤_T^{NP}` reduction to `B` compiles to a positive `≤_e^p` reduction to
`taggedSum B (compLang B)`. -/
theorem polyNPTuringRed_imp_polyEnumRed_taggedSum {A B : Lang} (h : PolyNPTuringRed A B) :
    PolyEnumRed A (taggedSum B (compLang B)) := by
  rcases h with ⟨V, Qpos, Qneg, c, hV, hQp, hQn, hSpec⟩
  have hRev : PolyFn (fun p => revAppendWordList (fstWord p) (sndWord p)) := by
    have hIndep : ∀ (p : Word) (qs : List Word) (acc : Word),
        wordListFold (fun _ q a => true :: pairWord q a) p qs acc =
          wordListFold (fun _ q a => true :: pairWord q a) [] qs acc := by
      intro p qs; induction qs with
      | nil => intro _; rfl
      | cons q qs ih => intro acc; simp only [wordListFold]; exact ih _
    have hLen : ∀ (qs : List Word) (acc : Word),
        (wordListFold (fun _ q a => true :: pairWord q a) [] qs acc).length ≤
          (encodeWordList qs).length + acc.length := by
      intro qs; induction qs with
      | nil => intro acc; simp [wordListFold, encodeWordList]
      | cons q qs ih =>
          intro acc
          have := ih (true :: pairWord q acc)
          simp only [wordListFold, encodeWordList, List.length_cons, pairWord_length] at this ⊢
          omega
    have hPrefLen : ∀ {pref ws : List Word}, pref <+: ws →
        (encodeWordList pref).length ≤ (encodeWordList ws).length := by
      intro pref ws hp; induction pref generalizing ws with
      | nil => simp [encodeWordList]
      | cons a ps ih =>
          cases ws with
          | nil => cases hp with | intro t ht => cases ht
          | cons c cs =>
              rcases List.cons_prefix_cons.mp hp with ⟨rfl, htl⟩
              have := ih htl; simp only [encodeWordList, List.length_cons, pairWord_length]; omega
    have hFold := polyFn_wordListFold (cAcc := 4) (polyFn_fst polyFn_id) (polyFn_snd polyFn_id)
      (polyFn_consTrue (polyFn_pair (polyFn_fst (polyFn_snd polyFn_id))
        (polyFn_snd (polyFn_snd polyFn_id))))
      fun p pref hpref => by
        rw [hIndep]
        have h1 := hLen pref (sndWord p)
        have h2 := (hPrefLen hpref).trans (encodeWordList_decode_le_two (fstWord p))
        have hf := fstWord_length_le p; have hs := sndWord_length_le p
        have h4 := polyBound_ge_linear 4 p.length
        omega
    exact polyFn_of_eq hFold fun p => hIndep p _ _
  let Qcomb : Word → Word := fun pr =>
    revAppendWordList (mapTagWordList true (Qpos pr)) (mapTagWordList false (Qneg pr))
  have hQcomb : PolyFn Qcomb :=
    polyFn_of_eq (polyFn_comp hRev
      (polyFn_pair (polyFn_comp (polyFn_mapTagWordList true) hQp)
        (polyFn_comp (polyFn_mapTagWordList false) hQn)))
      (fun _ => by simp [Qcomb])
  let E : PolyEnumOp :=
    { verify := V
      queries := Qcomb
      bound := c
      verify_poly := hV
      queries_poly := hQcomb }
  refine ⟨E, fun x => ?_⟩
  rw [hSpec x]; unfold evalEnumOp; dsimp only [E, Qcomb]
  constructor
  · rintro ⟨w, hwlen, hVw, hpos, hneg⟩
    refine ⟨w, hwlen, hVw, fun r hr => ?_⟩
    rcases (mem_decodeWordList_revAppend _ _ r).mp hr with ht | hf
    · rcases (mem_mapTagWordList_aux true _ [] r).mp ht with ⟨q, hq, rfl⟩ | hnil
      · exact hpos q hq
      · simp at hnil
    · rcases (mem_mapTagWordList_aux false _ [] r).mp hf with ⟨q, hq, rfl⟩ | hnil
      · simp [taggedSum, compLang, hneg q hq]
      · simp at hnil
  · rintro ⟨w, hwlen, hVw, hall⟩
    refine ⟨w, hwlen, hVw, fun q hq => ?_, fun q hq => ?_⟩
    · have hmem : true :: q ∈ decodeWordList (revAppendWordList
          (mapTagWordList true (Qpos (pairWord x w)))
          (mapTagWordList false (Qneg (pairWord x w)))) :=
        (mem_decodeWordList_revAppend _ _ _).mpr
          (Or.inl ((mem_mapTagWordList_aux true _ [] _).mpr (Or.inl ⟨q, hq, rfl⟩)))
      exact hall (true :: q) hmem
    · have hmem : false :: q ∈ decodeWordList (revAppendWordList
          (mapTagWordList true (Qpos (pairWord x w)))
          (mapTagWordList false (Qneg (pairWord x w)))) :=
        (mem_decodeWordList_revAppend _ _ _).mpr
          (Or.inr ((mem_mapTagWordList_aux false _ [] _).mpr (Or.inl ⟨q, hq, rfl⟩)))
      have hcomp := hall (false :: q) hmem
      simp only [taggedSum, compLang, Bool.not_eq_true'] at hcomp
      exact hcomp

/-- If `B ∈ NP ∩ co-NP`, then `NP` is closed downward under `≤_T^{NP}` below `B`. -/
theorem inNP_closed_downward_under_npTuring_of_inCoNP {A B : Lang}
    (hRed : PolyNPTuringRed A B) (hB : InNP B) (hCoB : InCoNP B) : InNP A :=
  inNP_closed_downward_under_enum (polyNPTuringRed_imp_polyEnumRed_taggedSum hRed)
    (inNP_taggedSum hB hCoB)

/-- If `B ∈ NP ∩ co-NP`, then `NP` is closed downward under `≤_T^p` below `B`. -/
theorem inNP_closed_downward_under_turing_of_inCoNP {A B : Lang}
    (hRed : PolyTuringRed A B) (hB : InNP B) (hCoB : InCoNP B) : InNP A :=
  inNP_closed_downward_under_npTuring_of_inCoNP (polyTuringRed_imp_npTuring hRed) hB hCoB

/-- Many-one reducibility is preserved under complementation. -/
theorem polyManyOneRed_compl {A B : Lang} (h : PolyManyOneRed A B) :
    PolyManyOneRed (compLang A) (compLang B) := by
  rcases h with ⟨f, hf, hEq⟩
  exact ⟨f, hf, fun x => by simp [compLang, hEq x]⟩

/-- `co-NP` is closed downward under `≤_e^p` iff `NP = co-NP`. -/
theorem inCoNP_closed_downward_under_enum_iff_np_eq_conp :
    (∀ A B : Lang, PolyEnumRed A B → InCoNP B → InCoNP A) ↔
      (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro hCl L
    constructor
    · intro hL
      exact hCl L emptyOracle (inNP_imp_polyEnumRed_any hL emptyOracle)
        (inP_subset_inCoNP inP_emptyOracle)
    · intro hCoL
      have h1 : InCoNP (compLang L) :=
        hCl (compLang L) emptyOracle (inNP_imp_polyEnumRed_any hCoL emptyOracle)
          (inP_subset_inCoNP inP_emptyOracle)
      simpa only [InCoNP, compLang_compLang] using h1
  · intro hEq A B hRed hCoB
    exact (hEq A).mp (inNP_closed_downward_under_enum hRed ((hEq B).mpr hCoB))

/-- `NP` is closed downward under `≤_T^{NP}` iff `NP = co-NP`. -/
theorem inNP_closed_downward_under_npTuring_iff_np_eq_conp :
    (∀ A B : Lang, PolyNPTuringRed A B → InNP B → InNP A) ↔
      (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro hCl L
    constructor
    · intro hL
      exact hCl (compLang L) L (polyTuringRed_imp_npTuring (compLang_polyTuringRed_self L)) hL
    · intro hCoL
      have h1 : InNP (compLang (compLang L)) :=
        hCl (compLang (compLang L)) (compLang L)
          (polyTuringRed_imp_npTuring (compLang_polyTuringRed_self (compLang L))) hCoL
      simpa only [compLang_compLang] using h1
  · intro hEq A B hRed hB
    exact inNP_closed_downward_under_npTuring_of_inCoNP hRed hB ((hEq B).mp hB)

/-- `NP` is closed downward under `≤_T^p` iff `NP = co-NP`. -/
theorem inNP_closed_downward_under_turing_iff_np_eq_conp :
    (∀ A B : Lang, PolyTuringRed A B → InNP B → InNP A) ↔
      (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro hCl L
    constructor
    · intro hL; exact hCl (compLang L) L (compLang_polyTuringRed_self L) hL
    · intro hCoL
      have h1 : InNP (compLang (compLang L)) :=
        hCl (compLang (compLang L)) (compLang L) (compLang_polyTuringRed_self (compLang L)) hCoL
      simpa only [compLang_compLang] using h1
  · intro hEq A B hRed hB
    exact inNP_closed_downward_under_turing_of_inCoNP hRed hB ((hEq B).mp hB)

/-- `≤_T^p ⊆ ≤_e^p` on `NP` oracles iff `NP = co-NP`. -/
theorem turing_le_enum_on_np_iff_np_eq_conp :
    (∀ A B : Lang, InNP B → PolyTuringRed A B → PolyEnumRed A B) ↔
      (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro hSub
    refine inNP_closed_downward_under_turing_iff_np_eq_conp.mp fun A B hT hB => ?_
    exact inNP_closed_downward_under_enum (hSub A B hB hT) hB
  · intro hEq A B hB hT
    exact inNP_imp_polyEnumRed_any
      (inNP_closed_downward_under_turing_of_inCoNP hT hB ((hEq B).mp hB)) B

/-- `≤_T^{NP} ⊆ ≤_e^p` on `NP` oracles iff `NP = co-NP`. -/
theorem npTuring_le_enum_on_np_iff_np_eq_conp :
    (∀ A B : Lang, InNP B → PolyNPTuringRed A B → PolyEnumRed A B) ↔
      (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro hSub
    refine inNP_closed_downward_under_npTuring_iff_np_eq_conp.mp fun A B hT hB => ?_
    exact inNP_closed_downward_under_enum (hSub A B hB hT) hB
  · intro hEq A B hB hT
    exact inNP_imp_polyEnumRed_any
      (inNP_closed_downward_under_npTuring_of_inCoNP hT hB ((hEq B).mp hB)) B

/-- For any `NP`-complete `K`, `Kᶜ ≤_e^p K` iff `NP = co-NP`. -/
theorem npComplete_compl_enum_iff_np_eq_conp {K : Lang} (hK : IsNPComplete K) :
    PolyEnumRed (compLang K) K ↔ (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro hEnum
    have hCoK : InNP (compLang K) := inNP_closed_downward_under_enum hEnum hK.1
    have hSub : ∀ L : Lang, InNP L → InCoNP L := fun L hL => by
      have hM : PolyManyOneRed (compLang L) (compLang K) := polyManyOneRed_compl (hK.2 L hL)
      exact inNP_closed_downward_under_enum
        (polyPosRed_imp_enum (polyConjRed_imp_pos (polyManyOneRed_imp_conj hM))) hCoK
    intro L
    exact ⟨hSub L, fun hCoL => by simpa only [InCoNP, compLang_compLang] using hSub (compLang L) hCoL⟩
  · intro hEq
    exact inNP_imp_polyEnumRed_any ((hEq K).mp hK.1) K

/-- For any `NP`-complete `K`, `≤_T^p` collapses to `≤_e^p` below `K` iff `NP = co-NP`. -/
theorem npComplete_turing_le_enum_iff_np_eq_conp {K : Lang} (hK : IsNPComplete K) :
    (∀ A : Lang, PolyTuringRed A K → PolyEnumRed A K) ↔ (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro hSub
    exact (npComplete_compl_enum_iff_np_eq_conp hK).mp
      (hSub (compLang K) (compLang_polyTuringRed_self K))
  · intro hEq A hT
    exact (turing_le_enum_on_np_iff_np_eq_conp.mpr hEq) A K hK.1 hT

/-- For any `NP`-complete `K`, `≤_T^{NP}` collapses to `≤_e^p` below `K` iff `NP = co-NP`. -/
theorem npComplete_npTuring_le_enum_iff_np_eq_conp {K : Lang} (hK : IsNPComplete K) :
    (∀ A : Lang, PolyNPTuringRed A K → PolyEnumRed A K) ↔ (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro hSub
    exact (npComplete_compl_enum_iff_np_eq_conp hK).mp
      (hSub (compLang K) (polyTuringRed_imp_npTuring (compLang_polyTuringRed_self K)))
  · intro hEq A hT
    exact (npTuring_le_enum_on_np_iff_np_eq_conp.mpr hEq) A K hK.1 hT

/-- `P = NP` collapse characterizations via `≤_e^p`. -/
theorem inP_closed_downward_under_enum_iff_p_eq_np :
    ((∀ L : Lang, InP L ↔ InNP L) ↔ (∀ A B : Lang, PolyEnumRed A B → InP B → InP A)) ∧
    ((∀ L : Lang, InP L ↔ InNP L) ↔ (∀ A B : Lang, InP B → PolyEnumRed A B → PolyPosRed A B)) ∧
    ((∀ L : Lang, InP L ↔ InNP L) ↔ (∀ A B : Lang, InP B → PolyEnumRed A B → PolyTuringRed A B)) := by
  have h1 : (∀ L : Lang, InP L ↔ InNP L) ↔ (∀ A B : Lang, PolyEnumRed A B → InP B → InP A) := by
    constructor
    · intro hEq A B hE hB
      exact (hEq A).mpr (inNP_closed_downward_under_enum hE (inP_subset_inNP hB))
    · intro hCl L
      exact ⟨inP_subset_inNP, fun hL =>
        hCl L emptyOracle (inNP_imp_polyEnumRed_any hL emptyOracle) inP_emptyOracle⟩
  have h2 : (∀ L : Lang, InP L ↔ InNP L) ↔
      (∀ A B : Lang, InP B → PolyEnumRed A B → PolyPosRed A B) := by
    constructor
    · intro hEq A B hB hE
      have hPA : InP A := (hEq A).mpr (inNP_closed_downward_under_enum hE (inP_subset_inNP hB))
      rcases hPA with ⟨f, ⟨p, c, hof, hcl, hev⟩, hDec⟩
      refine ⟨p, c, hcl,
        fun O x => let ⟨s, hs⟩ := hev x; ⟨f x, s, [], evalProg_oracle_irrel hof hs⟩,
        fun O₁ O₂ x o₁ o₂ s₁ s₂ qs₁ qs₂ _ h1' h2' hAcc => ?_,
        fun x out s qs h => ?_⟩
      · obtain ⟨s, hs⟩ := hev x
        have hd1 := evalProg_det h1' (evalProg_oracle_irrel hof hs)
        have hd2 := evalProg_det h2' (evalProg_oracle_irrel hof hs)
        simp only [Prod.mk.injEq] at hd1 hd2
        rcases hd1 with ⟨rfl, _, _⟩; rcases hd2 with ⟨rfl, _, _⟩; exact hAcc
      · obtain ⟨s', hs'⟩ := hev x
        have hd := evalProg_det h (evalProg_oracle_irrel hof hs')
        simp only [Prod.mk.injEq] at hd; rcases hd with ⟨rfl, _, _⟩; exact hDec x
    · intro hSub
      refine h1.mpr fun A B hE hB => ?_
      exact inP_closed_downward_under_turing (polyPosRed_imp_turing (hSub A B hB hE)) hB
  have h3 : (∀ L : Lang, InP L ↔ InNP L) ↔
      (∀ A B : Lang, InP B → PolyEnumRed A B → PolyTuringRed A B) := by
    constructor
    · intro hEq A B hB hE; exact polyPosRed_imp_turing (h2.mp hEq A B hB hE)
    · intro hSub
      refine h1.mpr fun A B hE hB => inP_closed_downward_under_turing (hSub A B hB hE) hB
  exact ⟨h1, h2, h3⟩

/-- `NP` forms the unique bottom `≤_e^p`-degree: every two languages in `NP` are `≤_e^p`-equivalent. -/
theorem inNP_bottom_enum_degree {A B : Lang} (hA : InNP A) (hB : InNP B) :
    PolyEnumRed A B ∧ PolyEnumRed B A :=
  ⟨inNP_imp_polyEnumRed_any hA B, inNP_imp_polyEnumRed_any hB A⟩

/-- **Flagship Theorem 1 (`Selman 1978`, `NP` / `co-NP` / `P` Closure Equivalences):**
Unites unconditional downward closure of `NP` under `≤_e^p` and `≤_{pos}^p`, the bottom
`≤_e^p`-degree characterization of `NP`, the exact `NP = co-NP` equivalences across `InCoNP`
closure under `≤_e^p`, `InNP` closure under `≤_T^{NP}` and `≤_T^p`, collapse of `≤_T^p` /
`≤_T^{NP}` to `≤_e^p` on `NP` oracles and below every `NP`-complete set `K`, and the exact
`P = NP` collapse via `≤_e^p`. -/
theorem selman78_np_equals_conp_iff_closed_under_enum :
    (∀ A B : Lang, PolyEnumRed A B → InNP B → InNP A) ∧
    (∀ A B : Lang, InNP A → InNP B → PolyEnumRed A B ∧ PolyEnumRed B A) ∧
    ((∀ A B : Lang, PolyEnumRed A B → InCoNP B → InCoNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
    ((∀ A B : Lang, PolyNPTuringRed A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
    ((∀ A B : Lang, PolyTuringRed A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
    ((∀ A B : Lang, InNP B → PolyTuringRed A B → PolyEnumRed A B) ↔
      (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
    ((∀ A B : Lang, InNP B → PolyNPTuringRed A B → PolyEnumRed A B) ↔
      (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
    (∀ K : Lang, IsNPComplete K →
      (PolyEnumRed (compLang K) K ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      ((∀ A : Lang, PolyTuringRed A K → PolyEnumRed A K) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      ((∀ A : Lang, PolyNPTuringRed A K → PolyEnumRed A K) ↔ (∀ L : Lang, InNP L ↔ InCoNP L))) ∧
    (((∀ L : Lang, InP L ↔ InNP L) ↔ (∀ A B : Lang, PolyEnumRed A B → InP B → InP A)) ∧
      ((∀ L : Lang, InP L ↔ InNP L) ↔ (∀ A B : Lang, InP B → PolyEnumRed A B → PolyPosRed A B)) ∧
      ((∀ L : Lang, InP L ↔ InNP L) ↔ (∀ A B : Lang, InP B → PolyEnumRed A B → PolyTuringRed A B))) :=
  ⟨fun _ _ hE hB => inNP_closed_downward_under_enum hE hB,
   fun _ _ hA hB => inNP_bottom_enum_degree hA hB,
   inCoNP_closed_downward_under_enum_iff_np_eq_conp,
   inNP_closed_downward_under_npTuring_iff_np_eq_conp,
   inNP_closed_downward_under_turing_iff_np_eq_conp,
   turing_le_enum_on_np_iff_np_eq_conp,
   npTuring_le_enum_on_np_iff_np_eq_conp,
   fun _ hK => ⟨npComplete_compl_enum_iff_np_eq_conp hK,
     npComplete_turing_le_enum_iff_np_eq_conp hK,
     npComplete_npTuring_le_enum_iff_np_eq_conp hK⟩,
   inP_closed_downward_under_enum_iff_p_eq_np⟩

/-! ## Section 2: Computable `≤_T^p ⊈ ≤_e^p` Diagonalization (`diagEnumSep`) -/

/-- Super-exponential diagonalization tower for `PolyEnumOp` diagonalization:
`enumTower 0 = 4`, `enumTower (k + 1) = 2 ^ ((enumTower k + 2) ^ 3 + 2)`. -/
def enumTower : Nat → Nat
  | 0 => 4
  | k + 1 => 2 ^ ((enumTower k + 2) ^ 3 + 2)

/-- `4 ≤ enumTower k` for all `k`. -/
theorem enumTower_ge_four : ∀ k : Nat, 4 ≤ enumTower k
  | 0 => Nat.le_refl 4
  | k + 1 => by
      simp only [enumTower]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ ((enumTower k + 2) ^ 3 + 2) := Nat.pow_le_pow_right (by omega) (by omega)

/-- `enumTower k < enumTower (k + 1)` for all `k`. -/
theorem enumTower_lt_succ (k : Nat) : enumTower k < enumTower (k + 1) := by
  simp only [enumTower]
  have h1 := lin_le_two_pow (enumTower k)
  have h2 : enumTower k + 1 ≤ (enumTower k + 2) ^ 3 + 2 := by
    have : (enumTower k + 2) ^ 3 = (enumTower k + 2) * (enumTower k + 2) * (enumTower k + 2) := by
      ring
    nlinarith
  have h3 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h2
  omega

/-- `enumTower` is strictly monotone. -/
theorem enumTower_strictMono : StrictMono enumTower :=
  strictMono_nat_of_lt_succ enumTower_lt_succ

/-- `enumTower` is injective. -/
theorem enumTower_injective : Function.Injective enumTower :=
  enumTower_strictMono.injective

/-- `k ≤ enumTower k` for all `k`. -/
theorem le_enumTower : ∀ k : Nat, k ≤ enumTower k
  | 0 => by simp [enumTower]
  | k + 1 => by
      have ih := le_enumTower k
      have hlt := enumTower_lt_succ k
      omega

/-- Exact dominance bounds for `enumTower`: whenever `cW, c ≤ n`, witness bound `polyBound cW n`,
step bound `polyBound c (2 * n + 1 + polyBound cW n)`, and resulting query lengths all fit strictly
below `2 ^ ((n + 2) ^ 3 + 2)`. -/
theorem enumTower_poly_bounds {n cW c : Nat} (hcW : cW ≤ n) (hc : c ≤ n) :
    polyBound cW n ≤ 2 ^ ((n + 2) ^ 3) ∧
    polyBound c (2 * n + 1 + polyBound cW n) ≤ 2 ^ ((n + 2) ^ 3) ∧
    (2 * n + 1 + polyBound cW n) + 2 ^ ((n + 2) ^ 3) < 2 ^ ((n + 2) ^ 3 + 2) := by
  have h1 : polyBound cW n ≤ 2 ^ ((n + 2) ^ 2) := by
    have hm := polyBound_mono_c hcW n
    unfold polyBound at hm
    have hlin := lin_le_two_pow n
    have hpow : (n + 1) ^ (n + 1) ≤ 2 ^ ((n + 1) * (n + 1)) := by
      calc (n + 1) ^ (n + 1) ≤ (2 ^ (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left hlin _
        _ = 2 ^ ((n + 1) * (n + 1)) := (Nat.pow_mul _ _ _).symm
    have hprod : (n + 1) * (n + 1) ^ (n + 1) ≤ 2 ^ ((n + 1) + (n + 1) * (n + 1)) := by
      rw [Nat.pow_add 2 (n + 1) ((n + 1) * (n + 1))]; exact Nat.mul_le_mul hlin hpow
    have hexp : (n + 1) + (n + 1) * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
    exact hm.trans (hprod.trans (Nat.pow_le_pow_right (by omega) hexp))
  have hsq_le_cube : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := by
    have : (n + 2) ^ 3 = (n + 2) ^ 2 * (n + 2) := by ring
    nlinarith
  have hB_le : polyBound cW n ≤ 2 ^ ((n + 2) ^ 3) :=
    h1.trans (Nat.pow_le_pow_right (by omega) hsq_le_cube)
  have h2n : 2 * n + 2 ≤ 2 ^ ((n + 2) ^ 2) := by
    have h2 : 2 * n + 2 ≤ 2 ^ (n + 2) := by
      have hl2 := lin_le_two_pow n
      rw [Nat.pow_succ]; omega
    exact h2.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
  have hL : 2 * n + 1 + polyBound cW n + 1 ≤ 2 ^ ((n + 2) ^ 2 + 1) := by
    rw [Nat.pow_succ]; omega
  have hF : polyBound c (2 * n + 1 + polyBound cW n) ≤ 2 ^ ((n + 2) ^ 3) := by
    have hm := polyBound_mono_c hc (2 * n + 1 + polyBound cW n)
    unfold polyBound at hm
    have hlin := lin_le_two_pow n
    have hpow : (2 * n + 1 + polyBound cW n + 1) ^ (n + 1) ≤
        2 ^ (((n + 2) ^ 2 + 1) * (n + 1)) := by
      calc (2 * n + 1 + polyBound cW n + 1) ^ (n + 1)
          ≤ (2 ^ ((n + 2) ^ 2 + 1)) ^ (n + 1) := Nat.pow_le_pow_left hL _
        _ = 2 ^ (((n + 2) ^ 2 + 1) * (n + 1)) := (Nat.pow_mul _ _ _).symm
    have hprod : (n + 1) * (2 * n + 1 + polyBound cW n + 1) ^ (n + 1) ≤
        2 ^ ((n + 1) + ((n + 2) ^ 2 + 1) * (n + 1)) := by
      rw [Nat.pow_add 2 (n + 1) (((n + 2) ^ 2 + 1) * (n + 1))]
      exact Nat.mul_le_mul hlin hpow
    have hexp : (n + 1) + ((n + 2) ^ 2 + 1) * (n + 1) ≤ (n + 2) ^ 3 := by
      have hdiff : (n + 2) ^ 3 = ((n + 1) + ((n + 2) ^ 2 + 1) * (n + 1)) + (n * n + 2 * n + 2) := by
        ring
      omega
    exact hm.trans (hprod.trans (Nat.pow_le_pow_right (by omega) hexp))
  have hQ : (2 * n + 1 + polyBound cW n) + 2 ^ ((n + 2) ^ 3) < 2 ^ ((n + 2) ^ 3 + 2) := by
    have hL2 : 2 * n + 1 + polyBound cW n + 1 ≤ 2 ^ ((n + 2) ^ 3) := by
      have hexp : (n + 2) ^ 2 + 1 ≤ (n + 2) ^ 3 := by
        have : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by ring
        have : (n + 2) ^ 2 = (n + 2) * (n + 2) := by ring
        nlinarith
      exact hL.trans (Nat.pow_le_pow_right (by omega) hexp)
    have hpow : 2 ^ ((n + 2) ^ 3 + 2) = 4 * 2 ^ ((n + 2) ^ 3) := by
      rw [Nat.pow_add]; norm_num; ring
    have hpos : 1 ≤ 2 ^ ((n + 2) ^ 3) := Nat.one_le_two_pow
    omega
  exact ⟨hB_le, hF, hQ⟩

/-- Capped unary computation of `polyBound cWord.length u.length` bounded by `cap.length`. -/
def polyBoundCap (cap cWord u : Word) : Word :=
  let base := true :: List.replicate u.length true
  let pw := bitFold (fun inp _ acc =>
      let cap0 := fstWord inp; let base0 := sndWord inp
      (List.replicate (acc.length * base0.length) true).take cap0.length)
    (pairWord cap base) (true :: cWord) ([true].take cap.length)
  (List.replicate ((true :: cWord).length * pw.length) true).take cap.length

private theorem polyBoundCap_eq (cap cWord u : Word) :
    polyBoundCap cap cWord u =
      List.replicate (min cap.length (polyBound cWord.length u.length)) true := by
  let base := true :: List.replicate u.length true
  have hblen : base.length = u.length + 1 := by simp [base]
  have hpow : ∀ (rem : Word) (m : Nat), m ≤ cap.length →
      bitFold (fun inp _ acc =>
          (List.replicate (acc.length * (sndWord inp).length) true).take (fstWord inp).length)
        (pairWord cap base) rem (List.replicate m true) =
        List.replicate (min cap.length (m * (u.length + 1) ^ rem.length)) true := by
    intro rem; induction rem with
    | nil => intro m hm; simp [bitFold, Nat.min_eq_right hm]
    | cons _ bs ih =>
        intro m hm; rw [bitFold]
        have hstep : (List.replicate ((List.replicate m true).length *
            (sndWord (pairWord cap base)).length) true).take (fstWord (pairWord cap base)).length =
            List.replicate (min cap.length (m * (u.length + 1))) true := by
          simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate, hblen,
            List.take_replicate]
        rw [hstep, ih (min cap.length (m * (u.length + 1))) (Nat.min_le_left _ _)]
        congr 1; simp only [List.length_cons, Nat.pow_succ]
        have hpos : 1 ≤ (u.length + 1) ^ bs.length := Nat.one_le_pow _ _ (Nat.succ_pos _)
        by_cases hle : m * (u.length + 1) ≤ cap.length
        · rw [Nat.min_eq_right hle]; congr 1; ring
        · have hmin1 : min cap.length (m * (u.length + 1)) = cap.length :=
            Nat.min_eq_left (by omega)
          have h1 : cap.length ≤ cap.length * (u.length + 1) ^ bs.length :=
            Nat.le_mul_of_pos_right _ hpos
          have h2 : cap.length ≤ m * ((u.length + 1) ^ bs.length * (u.length + 1)) := by
            have h3 : m * ((u.length + 1) ^ bs.length * (u.length + 1)) =
                (m * (u.length + 1)) * (u.length + 1) ^ bs.length := by ring
            rw [h3]
            exact (Nat.le_of_lt (Nat.lt_of_not_ge hle)).trans (Nat.le_mul_of_pos_right _ hpos)
          rw [hmin1, Nat.min_eq_left h1, Nat.min_eq_left h2]
  unfold polyBoundCap
  have hinit : ([true] : Word).take cap.length = List.replicate (min cap.length 1) true := by
    cases cap with | nil => rfl | cons _ _ => simp
  have hpw := hpow (true :: cWord) (min cap.length 1) (Nat.min_le_left _ _)
  rw [hinit]; dsimp only
  change (List.replicate ((true :: cWord).length *
    (bitFold (fun inp _ acc =>
      (List.replicate (acc.length * (sndWord inp).length) true).take (fstWord inp).length)
      (pairWord cap base) (true :: cWord) (List.replicate (min cap.length 1) true)).length)
    true).take cap.length = _
  rw [hpw, List.length_replicate, List.take_replicate]
  congr 1
  cases cap with
  | nil => simp
  | cons _ cs =>
      simp only [List.length_cons, Nat.min_eq_right (Nat.succ_le_succ (Nat.zero_le _)), Nat.one_mul,
        polyBound]
      by_cases hle : (u.length + 1) ^ (cWord.length + 1) ≤ cs.length + 1
      · rw [Nat.min_eq_right hle]
      · have h1 : min (cs.length + 1) ((u.length + 1) ^ (cWord.length + 1)) = cs.length + 1 :=
          Nat.min_eq_left (by omega)
        rw [h1]
        have h2 : cs.length + 1 ≤ (cWord.length + 1) * (cs.length + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h3 : cs.length + 1 ≤ (cWord.length + 1) * (u.length + 1) ^ (cWord.length + 1) := by
          have : cs.length + 1 ≤ (u.length + 1) ^ (cWord.length + 1) := by omega
          exact this.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        rw [Nat.min_eq_left h2, Nat.min_eq_left h3]

private theorem polyFn_polyBoundCap {gCap gC gU : Word → Word}
    (hCap : PolyFn gCap) (hC : PolyFn gC) (hU : PolyFn gU) :
    PolyFn (fun x => polyBoundCap (gCap x) (gC x) (gU x)) := by
  obtain ⟨cc, hcc⟩ := polyFn_length_bound hCap
  have hStep : PolyFn (fun z =>
      (List.replicate ((sndWord (sndWord z)).length *
        (true :: List.replicate (gU (fstWord z)).length true).length)
        true).take (gCap (fstWord z)).length) :=
    polyFn_takeLen (polyFn_comp hCap (polyFn_fst polyFn_id))
      (polyFn_mulOnes (polyFn_snd (polyFn_snd polyFn_id))
        (polyFn_consTrue (polyFn_lenUnary (polyFn_comp hU (polyFn_fst polyFn_id)))))
  have hInit : PolyFn (fun x => ([true] : Word).take (gCap x).length) :=
    polyFn_takeLen hCap (polyFn_const [true])
  have hbd : ∀ (x rem acc : Word), acc.length ≤ (gCap x).length →
      bitFoldBound (fun x _ acc =>
          (List.replicate (acc.length * (true :: List.replicate (gU x).length true).length) true).take
            (gCap x).length)
        x (polyBound cc x.length) rem acc := by
    intro x rem; induction rem with
    | nil => intro acc hacc; exact hacc.trans (hcc x)
    | cons _ bs ih =>
        intro acc hacc
        refine ⟨hacc.trans (hcc x), ih _ (by simp)⟩
  have hPowFold := polyFn_bitFold (cAcc := cc) (polyFn_consTrue hC) hInit hStep
    fun x => hbd x (true :: gC x) ([true].take (gCap x).length) (by simp)
  refine polyFn_of_eq
    (polyFn_takeLen hCap (polyFn_mulOnes (polyFn_consTrue hC) hPowFold))
    fun x => by
      unfold polyBoundCap; dsimp only
      have hEq : bitFold (fun x _ acc =>
          (List.replicate (acc.length * (true :: List.replicate (gU x).length true).length) true).take
            (gCap x).length) x (true :: gC x) ([true].take (gCap x).length) =
        bitFold (fun inp _ acc =>
          (List.replicate (acc.length * (sndWord inp).length) true).take (fstWord inp).length)
          (pairWord (gCap x) (true :: List.replicate (gU x).length true))
          (true :: gC x) ([true].take (gCap x).length) := by
        generalize ([true].take (gCap x).length) = acc
        generalize (true :: gC x) = rem
        induction rem generalizing acc with
        | nil => rfl
        | cons _ bs ih => simp only [bitFold, fstWord_pairWord, sndWord_pairWord]; exact ih _
      rw [hEq]

/-- Single-step witness search transition used by `enumSearch`. -/
def enumSearchStep (inp _ st : Word) : Word :=
  let codeV0 := fstWord (fstWord inp)
  let codeQ0 := sndWord (fstWord inp)
  let bW0 := fstWord (fstWord (sndWord inp))
  let u0 := sndWord (fstWord (sndWord inp))
  let U0 := fstWord (sndWord (sndWord inp))
  let tbl0 := sndWord (sndWord (sndWord inp))
  let cur := fstWord st
  let found := wordToBool (sndWord st)
  if found then st
  else if wordToBool [cur.take bW0.length == cur] then
    let arg := pairWord u0 cur
    let simV :=
      match evalProg (tableOracle []) (decodeProg codeV0) [arg] U0.length with
      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
      | none => [false]
    let simQ :=
      match evalProg (tableOracle []) (decodeProg codeQ0) [arg] U0.length with
      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
      | none => [false]
    if wordToBool (fstWord simV) && wordToBool (fstWord (sndWord simV)) &&
        wordToBool (fstWord simQ) && wordToBool (allInTable tbl0 (fstWord (sndWord simQ))) then
      pairWord cur [true]
    else pairWord (succWord cur) [false]
  else pairWord (succWord cur) [false]

/-- Bounded exhaustive search over `W.length` candidate witnesses checking whether a `PolyEnumOp`
candidate `(codeV, codeQ, bWord)` accepts `u` under `tableOracle tbl` within fuel `U.length`. -/
def enumSearch (codeV codeQ bWord u U W tbl : Word) : Word :=
  sndWord (bitFold enumSearchStep
    (pairWord (pairWord codeV codeQ) (pairWord (pairWord bWord u) (pairWord U tbl)))
    W (pairWord [] [false]))

private theorem enumSearch_iff (codeV codeQ bWord u U W tbl : Word)
    (hW : 2 ^ (bWord.length + 1) ≤ W.length) :
    wordToBool (enumSearch codeV codeQ bWord u U W tbl) = true ↔
      ∃ w : Word, w.length ≤ bWord.length ∧
        (∃ outV sV qsV, evalProg emptyOracle (decodeProg codeV) [pairWord u w] U.length =
          some (outV, sV, qsV) ∧ wordToBool outV = true) ∧
        (∃ outQ sQ qsQ, evalProg emptyOracle (decodeProg codeQ) [pairWord u w] U.length =
          some (outQ, sQ, qsQ) ∧ ∀ q ∈ decodeWordList outQ, tableOracle tbl q = true) := by
  let inp := pairWord (pairWord codeV codeQ) (pairWord (pairWord bWord u) (pairWord U tbl))
  let good : Word → Bool := fun w =>
    let arg := pairWord u w
    let simV :=
      match evalProg emptyOracle (decodeProg codeV) [arg] U.length with
      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
      | none => [false]
    let simQ :=
      match evalProg emptyOracle (decodeProg codeQ) [arg] U.length with
      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
      | none => [false]
    (w.take bWord.length == w) &&
      (wordToBool (fstWord simV) && wordToBool (fstWord (sndWord simV)) &&
       wordToBool (fstWord simQ) && wordToBool (allInTable tbl (fstWord (sndWord simQ))))
  have hGoodIff : ∀ w : Word, good w = true ↔
      w.length ≤ bWord.length ∧
      (∃ outV sV qsV, evalProg emptyOracle (decodeProg codeV) [pairWord u w] U.length =
        some (outV, sV, qsV) ∧ wordToBool outV = true) ∧
      (∃ outQ sQ qsQ, evalProg emptyOracle (decodeProg codeQ) [pairWord u w] U.length =
        some (outQ, sQ, qsQ) ∧ ∀ q ∈ decodeWordList outQ, tableOracle tbl q = true) := fun w => by
    have htk : (w.take bWord.length == w) = true ↔ w.length ≤ bWord.length := by
      simp only [beq_iff_eq]
      constructor
      · intro h; have := congrArg List.length h; simp only [List.length_take] at this; omega
      · intro h; exact List.take_of_length_le h
    simp only [good, Bool.and_eq_true, htk]
    constructor
    · rintro ⟨hlen, ⟨⟨⟨hV1, hV2⟩, hQ1⟩, hQ2⟩⟩
      refine ⟨hlen, ?_, ?_⟩
      · cases hv : evalProg emptyOracle (decodeProg codeV) [pairWord u w] U.length with
        | none => rw [hv] at hV1; simp [fstWord, parseUnary, wordToBool] at hV1
        | some r =>
            rcases r with ⟨oV, sV, qV⟩; rw [hv] at hV2
            simp only [fstWord_pairWord, sndWord_pairWord] at hV2
            exact ⟨oV, sV, qV, rfl, hV2⟩
      · cases hq : evalProg emptyOracle (decodeProg codeQ) [pairWord u w] U.length with
        | none => rw [hq] at hQ1; simp [fstWord, parseUnary, wordToBool] at hQ1
        | some r =>
            rcases r with ⟨oQ, sQ, qQ⟩; rw [hq] at hQ2
            simp only [fstWord_pairWord, sndWord_pairWord, allInTable_eq, List.all_eq_true] at hQ2
            exact ⟨oQ, sQ, qQ, rfl, hQ2⟩
    · rintro ⟨hlen, ⟨oV, sV, qV, hv, hoV⟩, ⟨oQ, sQ, qQ, hq, hoQ⟩⟩
      refine ⟨hlen, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · simp [hv]
      · simp [hv, hoV]
      · simp [hq]
      · simp [hq, allInTable_eq, List.all_eq_true]; exact hoQ
  have hSuccNat : ∀ j : Nat, succWord (natToWord j) = natToWord (j + 1) := fun j => by
    rw [← natToWord_wordToNat (succWord (natToWord j)), wordToNat_succWord, wordToNat_natToWord]
  have hKeep : ∀ (rem cur : Word),
      bitFold enumSearchStep inp rem (pairWord cur [true]) = pairWord cur [true] := by
    intro rem; induction rem with
    | nil => intro _; rfl
    | cons _ bs ih => intro cur; rw [bitFold]; simpa [enumSearchStep] using ih cur
  have hRun : ∀ (rem : Word) (j : Nat),
      wordToBool (sndWord (bitFold enumSearchStep inp rem (pairWord (natToWord j) [false]))) = true ↔
        ∃ i < rem.length, good (natToWord (j + i)) = true := by
    intro rem; induction rem with
    | nil => intro j; simp [bitFold]
    | cons bit0 bs ih =>
        intro j; rw [bitFold]
        have hstEq : enumSearchStep inp (bit0 :: bs) (pairWord (natToWord j) [false]) =
            if good (natToWord j) then pairWord (natToWord j) [true]
            else pairWord (natToWord (j + 1)) [false] := by
          unfold enumSearchStep; dsimp only [inp, good]
          simp only [fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.false_eq_true,
            ↓reduceIte, tableOracle_nil, hSuccNat]
          by_cases h1 : ((natToWord j).take bWord.length == natToWord j) = true
          · simp only [h1, ↓reduceIte, Bool.true_and]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        rw [hstEq]
        cases hg : good (natToWord j) with
        | true =>
            simp only [↓reduceIte, hKeep, sndWord_pairWord, wordToBool_singleton, true_iff]
            exact ⟨0, Nat.succ_pos _, by simpa using hg⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ih (j + 1)]
            constructor
            · rintro ⟨i, hi, hgi⟩
              exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hgi⟩
            · rintro ⟨i, hi, hgi⟩
              cases i with
              | zero => simp at hgi; rw [hg] at hgi; cases hgi
              | succ i' =>
                  exact ⟨i', Nat.lt_of_succ_lt_succ hi,
                    by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hgi⟩
  have hnat0 : natToWord 0 = [] := by simp [natToWord]
  have hmain := hRun W 0
  rw [hnat0] at hmain
  unfold enumSearch
  rw [hmain]
  constructor
  · rintro ⟨i, _, hgi⟩
    exact ⟨natToWord i, (hGoodIff _).mp (by simpa using hgi)⟩
  · rintro ⟨w, hspec⟩
    have hlt : wordToNat w < W.length :=
      (wordToNat_lt_pow w).trans_le
        ((Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hspec.1)).trans hW)
    exact ⟨wordToNat w, hlt, by simpa [natToWord_wordToNat] using (hGoodIff w).mpr hspec⟩

private theorem polyFn_enumSearch {gCV gCQ gBW gU gUb gW gT : Word → Word}
    (hCV : PolyFn gCV) (hCQ : PolyFn gCQ) (hBW : PolyFn gBW) (hU : PolyFn gU)
    (hUb : PolyFn gUb) (hW : PolyFn gW) (hT : PolyFn gT) :
    PolyFn (fun x => enumSearch (gCV x) (gCQ x) (gBW x) (gU x) (gUb x) (gW x) (gT x)) := by
  let inpF : Word → Word := fun x =>
    pairWord (pairWord (gCV x) (gCQ x)) (pairWord (pairWord (gBW x) (gU x)) (pairWord (gUb x) (gT x)))
  have hInpF : PolyFn inpF :=
    polyFn_pair (polyFn_pair hCV hCQ) (polyFn_pair (polyFn_pair hBW hU) (polyFn_pair hUb hT))
  have hStepPoly : PolyFn (fun z =>
      enumSearchStep (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    let gI := fun z => fstWord z; let gSt := fun z => sndWord (sndWord z)
    have hI : PolyFn gI := polyFn_fst polyFn_id
    have hSt : PolyFn gSt := polyFn_snd (polyFn_snd polyFn_id)
    have hCV0 := polyFn_fst (polyFn_fst hI)
    have hCQ0 := polyFn_snd (polyFn_fst hI)
    have hBW0 := polyFn_fst (polyFn_fst (polyFn_snd hI))
    have hU0 := polyFn_snd (polyFn_fst (polyFn_snd hI))
    have hUb0 := polyFn_fst (polyFn_snd (polyFn_snd hI))
    have hT0 := polyFn_snd (polyFn_snd (polyFn_snd hI))
    have hCur := polyFn_fst hSt
    have hFnd := polyFn_snd hSt
    have hArg := polyFn_pair hU0 hCur
    have hSimV := polyFn_simProg hCV0 hArg (polyFn_const []) hUb0
    have hSimQ := polyFn_simProg hCQ0 hArg (polyFn_const []) hUb0
    have hCond := polyFn_andBit (polyFn_andBit (polyFn_andBit (polyFn_fst hSimV)
        (polyFn_fst (polyFn_snd hSimV))) (polyFn_fst hSimQ))
      (polyFn_allInTable hT0 (polyFn_fst (polyFn_snd hSimQ)))
    have hAdv := polyFn_pair (polyFn_unary .succWord hCur) (polyFn_const [false])
    have hWin := polyFn_pair hCur (polyFn_const [true])
    exact polyFn_of_eq
      (polyFn_ite hFnd hSt
        (polyFn_ite (polyFn_eqWord (polyFn_takeLen hBW0 hCur) hCur)
          (polyFn_ite hCond hWin hAdv) hAdv))
      (fun z => by dsimp only [enumSearchStep, gI, gSt]; simp only [wordToBool_singleton]; rfl)
  obtain ⟨cW, hcW⟩ := polyFn_length_bound hW
  obtain ⟨c2W, hc2W⟩ := polyBound_add_le cW cW
  obtain ⟨cAcc, hcAcc⟩ := polyBound_add_le c2W 8
  have hWrap : PolyFn (fun z =>
      enumSearchStep (inpF (fstWord z)) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
    polyFn_of_eq (polyFn_comp hStepPoly (polyFn_pair (polyFn_comp hInpF (polyFn_fst polyFn_id))
      (polyFn_snd polyFn_id))) (fun _ => by simp)
  have hBd : ∀ (x rem cur : Word) (fb : Bool), rem.length + cur.length ≤ (gW x).length →
      bitFoldBound (fun x r st => enumSearchStep (inpF x) r st) x
        (polyBound cAcc x.length) rem (pairWord cur [fb]) := by
    intro x rem; induction rem with
    | nil =>
        intro cur fb hle
        simp only [bitFoldBound, pairWord_length, List.length_singleton]
        have := hcW x; have := hc2W x.length; have := hcAcc x.length
        have := const_le_polyBound 8 x.length; omega
    | cons bit0 bs ih =>
        intro cur fb hle
        have hcur : (pairWord cur [fb]).length ≤ polyBound cAcc x.length := by
          simp only [pairWord_length, List.length_singleton]
          have := hcW x; have := hc2W x.length; have := hcAcc x.length
          have := const_le_polyBound 8 x.length; omega
        refine ⟨hcur, ?_⟩
        cases fb with
        | true =>
            simpa [enumSearchStep] using ih cur true (by simp at hle; omega)
        | false =>
            have hsl := succWord_length_le cur
            unfold enumSearchStep; dsimp only
            simp only [fstWord_pairWord, sndWord_pairWord,
              wordToBool_singleton, Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · exact ih cur true (by simp at hle; omega)
            · exact ih (succWord cur) false (by simp at hle; omega)
            · exact ih (succWord cur) false (by simp at hle; omega)
  have hFold := polyFn_bitFold (cAcc := cAcc) hW (polyFn_const (pairWord [] [false])) hWrap
    fun x => hBd x (gW x) [] false (by simp)
  exact polyFn_of_eq (polyFn_snd hFold) fun x => by
    unfold enumSearch
    have hEq : ∀ rem st,
        bitFold (fun x r st => enumSearchStep (inpF x) r st) x rem st =
          bitFold enumSearchStep (inpF x) rem st := by
      intro rem; induction rem with
      | nil => intro _; rfl
      | cons _ bs ih => intro st; rw [bitFold, bitFold]; exact ih _
    rw [hEq]

/-- Exact stage-`k` acceptance predicate for `diagEnumSep` against the `k`-th `PolyEnumOp`
candidate under prefix table `tbl`. -/
def enumStageAcc (k : Nat) (tbl : Word) : Bool :=
  let kw := natToWord k
  let codeV := fstWord (fstWord kw)
  let codeQ := sndWord (fstWord kw)
  let cWord := fstWord (sndWord kw)
  let u := List.replicate (enumTower k) true
  let U := List.replicate (2 ^ ((enumTower k + 2) ^ 3)) true
  let bWord := polyBoundCap U cWord u
  let W := List.replicate (2 ^ (bWord.length + 1)) true
  wordToBool (enumSearch codeV codeQ bWord u U W tbl)

/-- Prefix table of accepted tally words strictly below `enumTower`-stage `k`. -/
def enumTable : Nat → Word
  | 0 => []
  | k + 1 =>
      if enumStageAcc k (enumTable k) then
        true :: pairWord (List.replicate (enumTower k) true) (enumTable k)
      else enumTable k

/-- Exact `enumTower`-stage index `k` if `n = enumTower k`, else `none`. -/
def enumStageOfLen (n : Nat) : Option Nat :=
  (List.range (n + 1)).find? (fun k => enumTower k == n)

private theorem enumStageOfLen_tower (k : Nat) : enumStageOfLen (enumTower k) = some k := by
  unfold enumStageOfLen
  cases h : (List.range (enumTower k + 1)).find? (fun j => enumTower j == enumTower k) with
  | none =>
      have hmem : k ∈ List.range (enumTower k + 1) :=
        List.mem_range.mpr (by have := le_enumTower k; omega)
      have := List.find?_eq_none.mp h k hmem; simp at this
  | some j =>
      have hj := List.find?_some h; simp only [beq_iff_eq] at hj
      rw [enumTower_injective hj]

private theorem enumTower_eq_of_stageOfLen {n k : Nat} (h : enumStageOfLen n = some k) :
    enumTower k = n := by
  have hj := List.find?_some h; simpa only [beq_iff_eq] using hj

private theorem enumStageOfLen_eq_none {n : Nat} (h : ∀ k, enumTower k ≠ n) :
    enumStageOfLen n = none := by
  unfold enumStageOfLen; apply List.find?_eq_none.mpr; intro k _; simp [h k]

/-- Computable tally language diagonalizing against every `PolyEnumOp` reduction from its own
complement: `diagEnumSep ∈ InComputable`, `diagEnumSepᶜ ≤_T^p diagEnumSep`, yet
`diagEnumSepᶜ ≰_e^p diagEnumSep`. -/
def diagEnumSep (x : Word) : Bool :=
  if isAllTrue x then
    match enumStageOfLen x.length with
    | some k => enumStageAcc k (enumTable k)
    | none => false
  else false

private theorem tableOracle_enumTable_iff :
    ∀ (k : Nat) (x : Word),
      tableOracle (enumTable k) x = true ↔
        ∃ j < k, x = List.replicate (enumTower j) true ∧ enumStageAcc j (enumTable j) = true
  | 0, x => by simp [enumTable, tableOracle_nil, emptyOracle]
  | k + 1, x => by
      simp only [enumTable]
      cases hacc : enumStageAcc k (enumTable k) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, tableOracle_enumTable_iff k x]
          constructor
          · rintro ⟨j, hj, hx, ha⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hx, ha⟩
          · rintro ⟨j, hj, hx, ha⟩
            by_cases hjk : j = k
            · subst hjk; rw [hacc] at ha; cases ha
            · exact ⟨j, by omega, hx, ha⟩
      | true =>
          simp only [↓reduceIte, tableOracle_iff_mem_decode, decodeWordList_cons_true,
            fstWord_pairWord, sndWord_pairWord, List.mem_cons]
          rw [← tableOracle_iff_mem_decode, tableOracle_enumTable_iff k x]
          constructor
          · rintro (rfl | ⟨j, hj, hx, ha⟩)
            · exact ⟨k, Nat.lt_succ_self k, rfl, hacc⟩
            · exact ⟨j, Nat.lt_succ_of_lt hj, hx, ha⟩
          · rintro ⟨j, hj, hx, ha⟩
            by_cases hjk : j = k
            · subst hjk; exact Or.inl hx
            · exact Or.inr ⟨j, by omega, hx, ha⟩

private theorem enumTable_oracleLe_diagEnumSep (k : Nat) :
    OracleLe (tableOracle (enumTable k)) diagEnumSep := by
  intro x hx
  rcases (tableOracle_enumTable_iff k x).mp hx with ⟨j, _, rfl, ha⟩
  simp [diagEnumSep, enumStageOfLen_tower, ha]

private theorem diagEnumSep_eq_enumTable_of_lt {k : Nat} {x : Word} (hx : x.length < enumTower k) :
    diagEnumSep x = tableOracle (enumTable k) x := by
  apply Bool.eq_iff_iff.mpr
  rw [tableOracle_enumTable_iff k x]
  unfold diagEnumSep
  cases hall : isAllTrue x with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_exists, not_and]
      intro j _ hrep; rw [hrep, isAllTrue_replicate] at hall; cases hall
  | true =>
      have hrep := isAllTrue_iff_eq_replicate.mp hall
      simp only [↓reduceIte]
      cases hs : enumStageOfLen x.length with
      | none =>
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro j _ heq
          have hlen : x.length = enumTower j := by rw [heq]; simp
          have := enumStageOfLen_tower j; rw [← hlen, hs] at this; cases this
      | some j =>
          have hlen := enumTower_eq_of_stageOfLen hs
          have hjk : j < k := by
            by_contra hge
            have := enumTower_strictMono.monotone (show k ≤ j by omega); omega
          constructor
          · intro ha; exact ⟨j, hjk, by rw [hrep, hlen], ha⟩
          · rintro ⟨j', _, heq, ha⟩
            have hlen' : x.length = enumTower j' := by rw [heq]; simp
            have : j' = j := enumTower_injective (by omega)
            subst this; exact ha

/-- `diagEnumSep ∈ InComputable`. -/
theorem diagEnumSep_inComputable : InComputable diagEnumSep := by
  -- Step 1 (`CompFn`): `x ↦ pairWord (pairWord x U) W`, where `U = 1^(2^((|x|+2)^3 + 2))`
  -- and `W = 1^(2^(|U| + 1))`.
  have hCubePlus2 : PolyFn (fun x => List.replicate ((x.length + 2) ^ 3 + 2) true) := by
    have h2 : PolyFn (fun x => true :: true :: List.replicate x.length true) :=
      polyFn_consTrue (polyFn_consTrue (polyFn_lenUnary polyFn_id))
    have hsq := polyFn_mulOnes h2 h2
    have hcb := polyFn_mulOnes hsq h2
    exact polyFn_of_eq (polyFn_consTrue (polyFn_consTrue hcb)) fun x => by
      simp only [List.length_replicate, ← List.replicate_succ]
      congr 1; ring
  have hUComp : CompFn (fun x => List.replicate (2 ^ ((x.length + 2) ^ 3 + 2)) true) :=
    compFn_of_eq (compFn_comp (expFn_imp_compFn expFn_pow2) (polyFn_imp_compFn hCubePlus2))
      fun x => by simp
  have hXU : CompFn (fun x => pairWord x (List.replicate (2 ^ ((x.length + 2) ^ 3 + 2)) true)) :=
    compFn_pair_id hUComp
  have hWOfXU : CompFn (fun xu => List.replicate (2 ^ ((sndWord xu).length + 1)) true) :=
    compFn_of_eq (compFn_comp (expFn_imp_compFn expFn_pow2)
      (polyFn_imp_compFn (polyFn_consTrue (polyFn_snd polyFn_id))))
      fun xu => by simp
  have hPrep : CompFn (fun x =>
      let U := List.replicate (2 ^ ((x.length + 2) ^ 3 + 2)) true
      let W := List.replicate (2 ^ (U.length + 1)) true
      pairWord (pairWord x U) W) :=
    compFn_of_eq (compFn_comp (compFn_pair_id hWOfXU) hXU) fun x => by simp
  -- Step 2 (`PolyFn`): advance `enumTower` stages on `inp = ((x, U), W)`.
  let cubeWord : Word → Word := fun t => List.replicate ((t.length + 2) ^ 3) true
  have hCubePoly : ∀ {gt : Word → Word}, PolyFn gt → PolyFn (fun z => cubeWord (gt z)) := by
    intro gt hgt
    have h2 : PolyFn (fun z => true :: true :: List.replicate (gt z).length true) :=
      polyFn_consTrue (polyFn_consTrue (polyFn_lenUnary hgt))
    exact polyFn_of_eq (polyFn_mulOnes (polyFn_mulOnes h2 h2) h2) fun z => by
      simp only [cubeWord, List.length_cons, List.length_replicate]; congr 1; ring
  let nextETCap : Word → Word → Word := fun cap t =>
    pow2Cap cap (true :: true :: cubeWord t)
  have hNextETEq : ∀ (cap t : Word),
      nextETCap cap t = List.replicate (min cap.length (2 ^ ((t.length + 2) ^ 3 + 2))) true := by
    intro cap t; unfold nextETCap; rw [pow2Cap_eq]
    simp only [cubeWord, List.length_cons, List.length_replicate]
  let capOf : Word → Word := fun inp => true :: List.replicate (fstWord (fstWord inp)).length true
  let stepET : Word → Word → Word → Word := fun inp _ st =>
    let cap := capOf inp
    let U := sndWord (fstWord inp)
    let W := sndWord inp
    let kw := fstWord st
    let tw := fstWord (sndWord st)
    let tbl := sndWord (sndWord st)
    let nt := nextETCap cap tw
    if wordToBool [nt == cap] then st
    else
      let Uj := pow2Cap U (cubeWord tw)
      let bW := polyBoundCap Uj (fstWord (sndWord kw)) tw
      let acc := enumSearch (fstWord (fstWord kw)) (sndWord (fstWord kw)) bW tw Uj W tbl
      let tbl' := if wordToBool acc then true :: pairWord tw tbl else tbl
      pairWord (succWord kw) (pairWord nt tbl')
  have hStepPoly : PolyFn (fun z =>
      stepET (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    let gI := fun z => fstWord z; let gSt := fun z => sndWord (sndWord z)
    have hI : PolyFn gI := polyFn_fst polyFn_id
    have hSt : PolyFn gSt := polyFn_snd (polyFn_snd polyFn_id)
    have hCap : PolyFn (fun z => capOf (gI z)) :=
      polyFn_consTrue (polyFn_lenUnary (polyFn_fst (polyFn_fst hI)))
    have hU := polyFn_snd (polyFn_fst hI)
    have hW := polyFn_snd hI
    have hKw := polyFn_fst hSt
    have hTw := polyFn_fst (polyFn_snd hSt)
    have hTbl := polyFn_snd (polyFn_snd hSt)
    have hNt : PolyFn (fun z => nextETCap (capOf (gI z)) (fstWord (sndWord (gSt z)))) :=
      polyFn_pow2Cap hCap (polyFn_consTrue (polyFn_consTrue (hCubePoly hTw)))
    have hUj := polyFn_pow2Cap hU (hCubePoly hTw)
    have hBW := polyFn_polyBoundCap hUj (polyFn_fst (polyFn_snd hKw)) hTw
    have hAcc := polyFn_enumSearch (polyFn_fst (polyFn_fst hKw)) (polyFn_snd (polyFn_fst hKw))
      hBW hTw hUj hW hTbl
    have hTbl' := polyFn_ite hAcc (polyFn_consTrue (polyFn_pair hTw hTbl)) hTbl
    exact polyFn_of_eq
      (polyFn_ite (polyFn_eqWord hNt hCap) hSt
        (polyFn_pair (polyFn_unary .succWord hKw) (polyFn_pair hNt hTbl')))
      (fun z => by dsimp only [stepET, gI, gSt]; rfl)
  have hTblLen : ∀ j, (enumTable j).length ≤ j * (2 * enumTower j + 2) := by
    intro j; induction j with
    | zero => simp [enumTable]
    | succ j ih =>
        simp only [enumTable]
        have hlt := enumTower_lt_succ j
        have hmul : (j + 1) * (2 * enumTower (j + 1) + 2) =
            j * (2 * enumTower (j + 1) + 2) + (2 * enumTower (j + 1) + 2) := by ring
        have hmono : j * (2 * enumTower j + 2) ≤ j * (2 * enumTower (j + 1) + 2) :=
          Nat.mul_le_mul_left j (by omega)
        split_ifs
        · simp only [List.length_cons, pairWord_length, List.length_replicate]; omega
        · omega
  have hSuccNat : ∀ j : Nat, succWord (natToWord j) = natToWord (j + 1) := fun j => by
    rw [← natToWord_wordToNat (succWord (natToWord j)), wordToNat_succWord, wordToNat_natToWord]
  have hStLen : ∀ (n j : Nat), enumTower j ≤ n →
      (pairWord (natToWord j) (pairWord (List.replicate (enumTower j) true)
        (enumTable j))).length ≤ 10 * (n + 1) * (n + 1) := by
    intro n j htj
    have h1 := natToWord_length_le j; have h2 := le_enumTower j; have h3 := hTblLen j
    have h3' : (enumTable j).length ≤ n * (2 * n + 2) :=
      h3.trans (Nat.mul_le_mul (by omega) (by omega))
    simp only [pairWord_length, List.length_replicate]; nlinarith
  let enumU : Nat → Word := fun n => List.replicate (2 ^ ((n + 2) ^ 3 + 2)) true
  let enumW : Nat → Word := fun n => List.replicate (2 ^ ((enumU n).length + 1)) true
  let enumInp : Word → Word := fun x => pairWord (pairWord x (enumU x.length)) (enumW x.length)
  have hInv : ∀ (x rem : Word) (j : Nat),
      enumTower j ≤ x.length →
      bitFoldBound stepET (enumInp x) (polyBound 12 (enumInp x).length) rem
        (pairWord (natToWord j) (pairWord (List.replicate (enumTower j) true) (enumTable j))) ∧
      ∃ k, j ≤ k ∧ enumTower k ≤ x.length ∧
        (enumTower (k + 1) ≤ x.length → k = j + rem.length) ∧
        bitFold stepET (enumInp x) rem
          (pairWord (natToWord j) (pairWord (List.replicate (enumTower j) true) (enumTable j))) =
          pairWord (natToWord k) (pairWord (List.replicate (enumTower k) true) (enumTable k)) := by
    intro x rem; induction rem with
    | nil =>
        intro j htj
        have hle : (pairWord (natToWord j) (pairWord (List.replicate (enumTower j) true)
            (enumTable j))).length ≤ polyBound 12 (enumInp x).length := by
          have hs := hStLen x.length j htj
          have hx : x.length ≤ (enumInp x).length := by simp [enumInp, pairWord_length]; omega
          have hsq : (x.length + 1) * (x.length + 1) ≤ ((enumInp x).length + 1) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
          have hpow : ((enumInp x).length + 1) ^ 2 ≤ ((enumInp x).length + 1) ^ 13 :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
          have hmul : 10 * (x.length + 1) * (x.length + 1) ≤ 10 * ((enumInp x).length + 1) ^ 13 := by
            calc 10 * (x.length + 1) * (x.length + 1) = 10 * ((x.length + 1) * (x.length + 1)) :=
                  Nat.mul_assoc ..
              _ ≤ 10 * ((enumInp x).length + 1) ^ 13 := Nat.mul_le_mul_left 10 (hsq.trans hpow)
          exact (hs.trans hmul).trans (Nat.mul_le_mul_right _ (by omega))
        exact ⟨hle, j, Nat.le_refl j, htj, fun _ => by simp, by simp [bitFold]⟩
    | cons bit0 bs ih =>
        intro j htj
        have hcurLe : (pairWord (natToWord j) (pairWord (List.replicate (enumTower j) true)
            (enumTable j))).length ≤ polyBound 12 (enumInp x).length := by
          have hs := hStLen x.length j htj
          have hx : x.length ≤ (enumInp x).length := by simp [enumInp, pairWord_length]; omega
          have hsq : (x.length + 1) * (x.length + 1) ≤ ((enumInp x).length + 1) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
          have hpow : ((enumInp x).length + 1) ^ 2 ≤ ((enumInp x).length + 1) ^ 13 :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
          have hmul : 10 * (x.length + 1) * (x.length + 1) ≤ 10 * ((enumInp x).length + 1) ^ 13 := by
            calc 10 * (x.length + 1) * (x.length + 1) = 10 * ((x.length + 1) * (x.length + 1)) :=
                  Nat.mul_assoc ..
              _ ≤ 10 * ((enumInp x).length + 1) ^ 13 := Nat.mul_le_mul_left 10 (hsq.trans hpow)
          exact (hs.trans hmul).trans (Nat.mul_le_mul_right _ (by omega))
        have hcapLen : (capOf (enumInp x)).length = x.length + 1 := by simp [capOf, enumInp]
        have hcapRep : capOf (enumInp x) = List.replicate (x.length + 1) true := by
          simp [capOf, enumInp, List.replicate_succ]
        have hnt : nextETCap (capOf (enumInp x)) (List.replicate (enumTower j) true) =
            List.replicate (min (x.length + 1) (enumTower (j + 1))) true := by
          rw [hNextETEq, hcapLen, List.length_replicate]; rfl
        by_cases hnext : enumTower (j + 1) ≤ x.length
        · have hnt' : nextETCap (capOf (enumInp x)) (List.replicate (enumTower j) true) =
              List.replicate (enumTower (j + 1)) true := by
            rw [hnt, Nat.min_eq_right (by omega)]
          have hne : (List.replicate (enumTower (j + 1)) true == capOf (enumInp x)) = false := by
            rw [hcapRep]; simp only [beq_eq_false_iff_ne]
            intro h; have := congrArg List.length h; simp at this; omega
          have hUj : pow2Cap (enumU x.length) (cubeWord (List.replicate (enumTower j) true)) =
              List.replicate (2 ^ ((enumTower j + 2) ^ 3)) true := by
            rw [pow2Cap_eq]
            simp only [enumU, cubeWord, List.length_replicate]
            have hle : 2 ^ ((enumTower j + 2) ^ 3) ≤ 2 ^ ((x.length + 2) ^ 3 + 2) :=
              Nat.pow_le_pow_right (by omega)
                (by have : (enumTower j + 2) ^ 3 ≤ (x.length + 2) ^ 3 :=
                      Nat.pow_le_pow_left (by omega) 3
                    omega)
            rw [Nat.min_eq_right hle]
          have hWbig : 2 ^ ((polyBoundCap (List.replicate (2 ^ ((enumTower j + 2) ^ 3)) true)
              (fstWord (sndWord (natToWord j))) (List.replicate (enumTower j) true)).length + 1) ≤
              (enumW x.length).length := by
            simp only [enumW, enumU, List.length_replicate]
            have h1 : (polyBoundCap (List.replicate (2 ^ ((enumTower j + 2) ^ 3)) true)
                (fstWord (sndWord (natToWord j))) (List.replicate (enumTower j) true)).length ≤
                2 ^ ((enumTower j + 2) ^ 3) := by
              simp only [polyBoundCap_eq, List.length_replicate]; exact Nat.min_le_left _ _
            have h2 : 2 ^ ((enumTower j + 2) ^ 3) ≤ 2 ^ ((x.length + 2) ^ 3 + 2) :=
              Nat.pow_le_pow_right (by omega)
                (by have := Nat.pow_le_pow_left (show enumTower j + 2 ≤ x.length + 2 by omega) 3
                    omega)
            exact Nat.pow_le_pow_right (by omega) (by omega)
          have hAccEq : wordToBool (enumSearch (fstWord (fstWord (natToWord j)))
              (sndWord (fstWord (natToWord j)))
              (polyBoundCap (List.replicate (2 ^ ((enumTower j + 2) ^ 3)) true)
                (fstWord (sndWord (natToWord j))) (List.replicate (enumTower j) true))
              (List.replicate (enumTower j) true)
              (List.replicate (2 ^ ((enumTower j + 2) ^ 3)) true) (enumW x.length) (enumTable j)) =
              enumStageAcc j (enumTable j) := by
            apply Bool.eq_iff_iff.mpr
            rw [enumSearch_iff _ _ _ _ _ _ _ hWbig]
            unfold enumStageAcc; dsimp only
            rw [enumSearch_iff _ _ _ _ _ _ _ (by simp)]
          have hstepEq : stepET (enumInp x) (bit0 :: bs)
              (pairWord (natToWord j) (pairWord (List.replicate (enumTower j) true) (enumTable j))) =
              pairWord (natToWord (j + 1)) (pairWord (List.replicate (enumTower (j + 1)) true)
                (enumTable (j + 1))) := by
            simp only [stepET, enumInp, fstWord_pairWord, sndWord_pairWord, hnt', hne,
              wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, hUj, hAccEq, hSuccNat]
            rfl
          obtain ⟨hbd, k, hjk, htk, hsat, hfold⟩ := ih (j + 1) hnext
          refine ⟨⟨hcurLe, by simpa only [hstepEq] using hbd⟩, k, by omega, htk,
            fun htk1 => by have := hsat htk1; simp only [List.length_cons]; omega, ?_⟩
          rw [bitFold, hstepEq]; exact hfold
        · have hnt' : nextETCap (capOf (enumInp x)) (List.replicate (enumTower j) true) =
              capOf (enumInp x) := by
            rw [hnt, hcapRep, Nat.min_eq_left (by omega)]
          have hstepEq : stepET (enumInp x) (bit0 :: bs)
              (pairWord (natToWord j) (pairWord (List.replicate (enumTower j) true) (enumTable j))) =
              pairWord (natToWord j) (pairWord (List.replicate (enumTower j) true) (enumTable j)) := by
            simp only [stepET, enumInp, fstWord_pairWord, sndWord_pairWord, hnt', beq_self_eq_true,
              wordToBool_singleton, ↓reduceIte]
          obtain ⟨hbd, k, hjk, htk, hsat, hfold⟩ := ih j htj
          have hkj : k = j := by
            by_contra hne
            have := enumTower_strictMono.monotone (show j + 1 ≤ k by omega); omega
          rcases hkj with rfl
          refine ⟨⟨hcurLe, by simpa only [hstepEq] using hbd⟩, k, Nat.le_refl k, htk,
            fun htk1 => absurd htk1 hnext, ?_⟩
          rw [bitFold, hstepEq]; exact hfold
  let initW : Word := pairWord [] (pairWord [true, true, true, true] [])
  have hInitEq : pairWord (natToWord 0) (pairWord (List.replicate (enumTower 0) true) (enumTable 0)) =
      initW := by simp [initW, natToWord, enumTower, enumTable]
  -- Cap `stepET` output length so `bitFoldBound` holds unconditionally on all inputs.
  let stepSafe : Word → Word → Word → Word := fun inp r st =>
    let res := stepET inp r st
    res.take (polyBound 12 inp.length)
  have hStepSafePoly : PolyFn (fun z =>
      stepSafe (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
    polyFn_takeBound 12 (polyFn_fst polyFn_id) hStepPoly
  let runET : Word → Word := fun inp =>
    let x := fstWord (fstWord inp)
    let U := sndWord (fstWord inp)
    let W := sndWord inp
    let xOnes := List.replicate x.length true
    let finSt := bitFold stepSafe inp x initW
    let kw := fstWord finSt
    let tw := fstWord (sndWord finSt)
    let tbl := sndWord (sndWord finSt)
    if isAllTrue x && wordToBool [tw == xOnes] then
      let Uk := pow2Cap U (cubeWord xOnes)
      let bW := polyBoundCap Uk (fstWord (sndWord kw)) xOnes
      enumSearch (fstWord (fstWord kw)) (sndWord (fstWord kw)) bW xOnes Uk W tbl
    else [false]
  have hRunPoly : PolyFn runET := by
    let gX := fun inp => fstWord (fstWord inp)
    let gU := fun inp => sndWord (fstWord inp)
    let gW := fun inp => sndWord inp
    let gXOnes := fun inp => List.replicate (gX inp).length true
    have hX : PolyFn gX := polyFn_fst (polyFn_fst polyFn_id)
    have hU : PolyFn gU := polyFn_snd (polyFn_fst polyFn_id)
    have hW : PolyFn gW := polyFn_snd polyFn_id
    have hXOnes : PolyFn gXOnes := polyFn_lenUnary hX
    have hSafeBd : ∀ (inp rem st : Word), st.length ≤ polyBound 12 inp.length →
        bitFoldBound stepSafe inp (polyBound 12 inp.length) rem st := by
      intro inp rem; induction rem with
      | nil => intro st hst; exact hst
      | cons _ bs ih =>
          intro st hst; refine ⟨hst, ih _ (by simp [stepSafe])⟩
    have hFold : PolyFn (fun inp => bitFold stepSafe inp (gX inp) initW) :=
      polyFn_bitFold (cAcc := 12) hX (polyFn_const initW) hStepSafePoly fun inp =>
        hSafeBd inp (gX inp) initW (by
          have h12 := const_le_polyBound 12 inp.length
          have hilen : initW.length = 10 := by decide
          omega)
    have hKw := polyFn_fst hFold
    have hTw := polyFn_fst (polyFn_snd hFold)
    have hTbl := polyFn_snd (polyFn_snd hFold)
    have hUk := polyFn_pow2Cap hU (hCubePoly hXOnes)
    have hBW := polyFn_polyBoundCap hUk (polyFn_fst (polyFn_snd hKw)) hXOnes
    have hCall := polyFn_enumSearch (polyFn_fst (polyFn_fst hKw)) (polyFn_snd (polyFn_fst hKw))
      hBW hXOnes hUk hW hTbl
    exact polyFn_of_eq
      (polyFn_ite (polyFn_andBit (polyFn_isAllTrue hX) (polyFn_eqWord hTw hXOnes))
        hCall (polyFn_const [false]))
      (fun inp => by dsimp only [runET, gX, gU, gW, gXOnes]; simp only [wordToBool_singleton]; rfl)
  have hSafeEq : ∀ (inp rem st : Word),
      bitFoldBound stepET inp (polyBound 12 inp.length) rem st →
      bitFold stepSafe inp rem st = bitFold stepET inp rem st := by
    intro inp rem; induction rem with
    | nil => intro _ _; rfl
    | cons bit0 bs ih =>
        intro st hbd
        rcases hbd with ⟨_, htl⟩
        have hstLen : (stepET inp (bit0 :: bs) st).length ≤ polyBound 12 inp.length := by
          cases bs with
          | nil => exact htl
          | cons _ _ => exact htl.1
        rw [bitFold, bitFold]
        have htk : stepSafe inp (bit0 :: bs) st = stepET inp (bit0 :: bs) st :=
          List.take_of_length_le hstLen
        rw [htk]; exact ih _ htl
  refine compFn_inComputable (compFn_comp (polyFn_imp_compFn hRunPoly) hPrep) fun x => ?_
  change wordToBool (runET (enumInp x)) = diagEnumSep x
  cases hall : isAllTrue x with
  | false =>
      simp [runET, enumInp, hall, diagEnumSep]
  | true =>
      by_cases h4 : 4 ≤ x.length
      · obtain ⟨hbd, k, _, htk, hsat, hfold⟩ := hInv x x 0 h4
        rw [hInitEq] at hbd hfold
        have hfoldSafe : bitFold stepSafe (enumInp x) x initW =
            pairWord (natToWord k) (pairWord (List.replicate (enumTower k) true) (enumTable k)) := by
          rw [hSafeEq (enumInp x) x initW hbd]; exact hfold
        have htk1_gt : x.length < enumTower (k + 1) := by
          by_contra hle
          have hkx := hsat (Nat.not_lt.mp hle)
          have h4k : ∀ m, m + 4 ≤ enumTower m := by
            intro m; induction m with
            | zero => simp [enumTower]
            | succ m ihm => have := enumTower_lt_succ m; omega
          have := h4k (k + 1); omega
        simp only [runET, enumInp, fstWord_pairWord, sndWord_pairWord, hfoldSafe, hall,
          Bool.true_and, wordToBool_singleton]
        by_cases hEq : enumTower k = x.length
        · have hUk : pow2Cap (enumU x.length) (cubeWord (List.replicate x.length true)) =
              List.replicate (2 ^ ((enumTower k + 2) ^ 3)) true := by
            rw [pow2Cap_eq]
            simp only [enumU, cubeWord, List.length_replicate, hEq]
            rw [Nat.min_eq_right (Nat.pow_le_pow_right (by omega) (by omega))]
          have hWbig : 2 ^ ((polyBoundCap (List.replicate (2 ^ ((enumTower k + 2) ^ 3)) true)
              (fstWord (sndWord (natToWord k))) (List.replicate (enumTower k) true)).length + 1) ≤
              (enumW x.length).length := by
            simp only [enumW, enumU, List.length_replicate]
            have h1 : (polyBoundCap (List.replicate (2 ^ ((enumTower k + 2) ^ 3)) true)
                (fstWord (sndWord (natToWord k))) (List.replicate (enumTower k) true)).length ≤
                2 ^ ((enumTower k + 2) ^ 3) := by
              simp only [polyBoundCap_eq, List.length_replicate]; exact Nat.min_le_left _ _
            have h2 : 2 ^ ((enumTower k + 2) ^ 3) ≤ 2 ^ ((x.length + 2) ^ 3 + 2) :=
              Nat.pow_le_pow_right (by omega) (by rw [hEq]; omega)
            exact Nat.pow_le_pow_right (by omega) (by omega)
          simp only [hUk]
          simp only [diagEnumSep, hall, ↓reduceIte, ← hEq, enumStageOfLen_tower,
            beq_self_eq_true]
          apply Bool.eq_iff_iff.mpr
          rw [enumSearch_iff _ _ _ _ _ _ _ (by simpa only [← hEq] using hWbig)]
          unfold enumStageAcc; dsimp only
          rw [enumSearch_iff _ _ _ _ _ _ _ (by simp)]
        · have hneAll : ∀ j, enumTower j ≠ x.length := fun j hj => by
            by_cases hjk : j < k
            · have := enumTower_strictMono hjk; omega
            · by_cases hjk' : j = k
              · subst hjk'; exact hEq hj
              · have := enumTower_strictMono.monotone (show k + 1 ≤ j by omega); omega
          have hbeq : (List.replicate (enumTower k) true == List.replicate x.length true) = false := by
            simp only [beq_eq_false_iff_ne]
            intro h; have := congrArg List.length h; simp at this; exact hEq this
          simp [diagEnumSep, hall, enumStageOfLen_eq_none hneAll, hbeq]
      · have hneAll : ∀ j, enumTower j ≠ x.length := fun j hj => by
          have := enumTower_ge_four j; omega
        have hfix : ∀ rem, bitFold stepSafe (enumInp x) rem initW = initW := by
          intro rem; induction rem with
          | nil => rfl
          | cons b0 bs ih =>
              rw [bitFold]
              have hcap : (capOf (enumInp x)).length = x.length + 1 := by simp [capOf, enumInp]
              have hnt : nextETCap (capOf (enumInp x)) [true, true, true, true] =
                  capOf (enumInp x) := by
                rw [hNextETEq, hcap]
                have hgt : x.length + 1 ≤ 2 ^ ((4 + 2) ^ 3 + 2) := by
                  have h4le : 4 ≤ 2 ^ ((4 + 2) ^ 3 + 2) :=
                    (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
                  omega
                simp only [List.length_cons, List.length_nil]
                rw [Nat.min_eq_left hgt]; simp [capOf, enumInp, List.replicate_succ]
              have htk : initW.take (polyBound 12 (enumInp x).length) = initW :=
                List.take_of_length_le (by
                  have := const_le_polyBound 12 (enumInp x).length
                  have hilen : initW.length = 10 := by decide
                  omega)
              have hsf : stepSafe (enumInp x) (b0 :: bs) initW = initW := by
                dsimp only [stepSafe]; simp [stepET, initW, hnt, htk]
              rw [hsf]; exact ih
        have hne : [true, true, true, true] ≠ List.replicate x.length true := fun h => by
          have := congrArg List.length h; simp at this; omega
        simp [runET, enumInp, hall, hfix, initW, hne, diagEnumSep, enumStageOfLen_eq_none hneAll]

/-- `diagEnumSepᶜ ≤_T^p diagEnumSep`. -/
theorem diagEnumSep_compl_turingRed : PolyTuringRed (compLang diagEnumSep) diagEnumSep :=
  compLang_polyTuringRed_self diagEnumSep

/-- `diagEnumSepᶜ ≰_e^p diagEnumSep`: explicit computable separation of `≤_T^p` from `≤_e^p`. -/
theorem diagEnumSep_compl_not_enumRed : ¬ PolyEnumRed (compLang diagEnumSep) diagEnumSep := by
  rintro ⟨E, hSpec⟩
  rcases E.verify_poly with ⟨pV, cV, hofV, hclV, hevV⟩
  rcases E.queries_poly with ⟨pQ, cQ, hofQ, hclQ, hevQ⟩
  let M := max cV cQ
  let kw := pairWord (pairWord (encodeProg pV) (encodeProg pQ))
    (pairWord (List.replicate E.bound true) (List.replicate M true))
  let k := wordToNat kw
  have hkw : natToWord k = kw := natToWord_wordToNat kw
  have hcW_le : E.bound ≤ enumTower k := by
    have h1 : E.bound ≤ kw.length := by simp [kw, pairWord_length]; omega
    have h2 := natToWord_length_le k; rw [hkw] at h2
    exact h1.trans (h2.trans (le_enumTower k))
  have hcV_le : cV ≤ enumTower k := by
    have h1 : M ≤ kw.length := by simp [kw, pairWord_length]; omega
    have h2 := natToWord_length_le k; rw [hkw] at h2
    have h3 : cV ≤ M := Nat.le_max_left cV cQ
    exact (h3.trans h1).trans (h2.trans (le_enumTower k))
  have hcQ_le : cQ ≤ enumTower k := by
    have h1 : M ≤ kw.length := by simp [kw, pairWord_length]; omega
    have h2 := natToWord_length_le k; rw [hkw] at h2
    have h3 : cQ ≤ M := Nat.le_max_right cV cQ
    exact (h3.trans h1).trans (h2.trans (le_enumTower k))
  obtain ⟨hB_le, hFV_le, hQ_lt⟩ := enumTower_poly_bounds hcW_le hcV_le
  obtain ⟨_, hFQ_le, _⟩ := enumTower_poly_bounds hcW_le hcQ_le
  let u := List.replicate (enumTower k) true
  have hAccIff : enumStageAcc k (enumTable k) = true ↔
      evalEnumOp E (tableOracle (enumTable k)) u := by
    unfold enumStageAcc; dsimp only
    rw [enumSearch_iff _ _ _ _ _ _ _ (by simp)]
    have hcodeV : fstWord (fstWord (natToWord k)) = encodeProg pV := by simp [hkw, kw]
    have hcodeQ : sndWord (fstWord (natToWord k)) = encodeProg pQ := by simp [hkw, kw]
    have hcWord : fstWord (sndWord (natToWord k)) = List.replicate E.bound true := by simp [hkw, kw]
    have hbLen : (polyBoundCap (List.replicate (2 ^ ((enumTower k + 2) ^ 3)) true)
        (fstWord (sndWord (natToWord k))) (List.replicate (enumTower k) true)).length =
        polyBound E.bound (enumTower k) := by
      simp only [polyBoundCap_eq, hcWord, List.length_replicate, Nat.min_eq_right hB_le]
    rw [hcodeV, hcodeQ, decodeProg_encodeProg, decodeProg_encodeProg, hbLen]
    simp only [List.length_replicate, evalEnumOp, u]
    constructor
    · rintro ⟨w, hwlen, ⟨oV, sV, qV, hv, hoV⟩, ⟨oQ, sQ, qQ, hq, hoQ⟩⟩
      obtain ⟨sV', hv'⟩ := hevV (pairWord (List.replicate (enumTower k) true) w)
      obtain ⟨sQ', hq'⟩ := hevQ (pairWord (List.replicate (enumTower k) true) w)
      have hdetV := evalProg_det hv hv'; simp only [Prod.mk.injEq] at hdetV
      rcases hdetV with ⟨rfl, _, _⟩
      have hdetQ := evalProg_det hq hq'; simp only [Prod.mk.injEq] at hdetQ
      rcases hdetQ with ⟨rfl, _, _⟩
      exact ⟨w, hwlen, hoV, hoQ⟩
    · rintro ⟨w, hwlen, hoV, hoQ⟩
      have hargLen : (pairWord (List.replicate (enumTower k) true) w).length ≤
          2 * enumTower k + 1 + polyBound E.bound (enumTower k) := by
        simp only [pairWord_length, List.length_replicate]; omega
      obtain ⟨sV, hv⟩ := hevV (pairWord (List.replicate (enumTower k) true) w)
      obtain ⟨sQ, hq⟩ := hevQ (pairWord (List.replicate (enumTower k) true) w)
      have hfuelV : polyBound cV (pairWord (List.replicate (enumTower k) true) w).length ≤
          2 ^ ((enumTower k + 2) ^ 3) :=
        (polyBound_mono_n cV hargLen).trans hFV_le
      have hfuelQ : polyBound cQ (pairWord (List.replicate (enumTower k) true) w).length ≤
          2 ^ ((enumTower k + 2) ^ 3) :=
        (polyBound_mono_n cQ hargLen).trans hFQ_le
      exact ⟨w, hwlen,
        ⟨E.verify _, sV, [], evalProg_fuel_mono hfuelV hv, hoV⟩,
        ⟨E.queries _, sQ, [], evalProg_fuel_mono hfuelQ hq, hoQ⟩⟩
  have hAtU : diagEnumSep u = enumStageAcc k (enumTable k) := by
    simp [diagEnumSep, u, enumStageOfLen_tower]
  have hSpecU := hSpec u
  cases hacc : enumStageAcc k (enumTable k) with
  | true =>
      have hEvPrev : evalEnumOp E (tableOracle (enumTable k)) u := hAccIff.mp hacc
      have hEvFull : evalEnumOp E diagEnumSep u :=
        evalEnumOp_mono E (enumTable_oracleLe_diagEnumSep k) hEvPrev
      have hComp : compLang diagEnumSep u = true := hSpecU.mpr hEvFull
      simp [compLang, hAtU, hacc] at hComp
  | false =>
      have hComp : compLang diagEnumSep u = true := by simp [compLang, hAtU, hacc]
      obtain ⟨w, hwlen, hVw, hQs⟩ := hSpecU.mp hComp
      have hwlen' : w.length ≤ polyBound E.bound (enumTower k) := by simpa [u] using hwlen
      have hargLen : (pairWord u w).length ≤
          2 * enumTower k + 1 + polyBound E.bound (enumTower k) := by
        simp only [pairWord_length, u, List.length_replicate]; omega
      obtain ⟨sQ, hq⟩ := hevQ (pairWord u w)
      have hfuelQ : polyBound cQ (pairWord u w).length ≤ 2 ^ ((enumTower k + 2) ^ 3) :=
        (polyBound_mono_n cQ hargLen).trans hFQ_le
      have hqLen : (E.queries (pairWord u w)).length < enumTower (k + 1) := by
        have h1 := evalProg_length_le hq; have h2 := evalProg_steps_le hq
        simp only [envMaxLen, Nat.max_zero] at h1
        simp only [enumTower]; omega
      have hQsPrev : ∀ q ∈ decodeWordList (E.queries (pairWord u w)),
          tableOracle (enumTable k) q = true := fun q hqMem => by
        have hq_lt : q.length < enumTower (k + 1) :=
          (mem_decodeWordList_length_le _ q hqMem).trans_lt hqLen
        have hDq := hQs q hqMem
        by_cases hlt : q.length < enumTower k
        · rwa [← diagEnumSep_eq_enumTable_of_lt hlt]
        · by_cases heqL : q.length = enumTower k
          · unfold diagEnumSep at hDq
            cases hqAll : isAllTrue q with
            | false => simp [hqAll] at hDq
            | true =>
                simp only [hqAll, ↓reduceIte, heqL, enumStageOfLen_tower] at hDq
                rw [hacc] at hDq; cases hDq
          · have hneAll : ∀ j, enumTower j ≠ q.length := fun j hj => by
              by_cases hjk : j < k
              · have := enumTower_strictMono hjk; omega
              · by_cases hjk' : j = k
                · subst hjk'; exact heqL hj.symm
                · have := enumTower_strictMono.monotone (show k + 1 ≤ j by omega); omega
            unfold diagEnumSep at hDq
            simp [enumStageOfLen_eq_none hneAll] at hDq
      have hTrue := hAccIff.mpr ⟨w, hwlen, hVw, hQsPrev⟩
      rw [hacc] at hTrue; cases hTrue

/-! ## Section 3: Flagship Theorem 2 (Unconditional Reducibility Separations) -/

/-- **Flagship Theorem 2 (`Selman 1978`, Strict Reducibility Hierarchy & `≤_e^p ⋈ ≤_T^p`):**
Establishes all unconditional strict separations inside computable / `E` sets:
1. `≤_m^p ⊊ ≤_c^p` (`diagConjA, diagConjB ∈ InE`),
2. `≤_c^p ⊊ ≤_d^p ⊆ ≤_{pos}^p` (`diagDisjA, diagDisjB ∈ InE`),
3. `≤_{pos}^p ⊊ ≤_e^p` and `≤_e^p ⊈ ≤_T^p` (`diagExistA, diagExistB ∈ InE`),
4. `≤_{pos}^p ⊊ ≤_T^p` (`diagPosSep ∈ InE`, `diagPosSepᶜ ≤_T^p diagPosSep ∧ diagPosSepᶜ ≰_{pos}^p diagPosSep`),
5. `≤_T^p ⊈ ≤_e^p` (`diagEnumSep ∈ InComputable`, `diagEnumSepᶜ ≤_T^p diagEnumSep ∧ diagEnumSepᶜ ≰_e^p diagEnumSep`),
establishing full incomparability `≤_e^p ⋈ ≤_T^p`. -/
theorem selman78_enum_vs_turing_and_pos_separations :
    (InE diagConjA ∧ InE diagConjB ∧
      PolyConjRed diagConjA diagConjB ∧ ¬ PolyManyOneRed diagConjA diagConjB) ∧
    (InE diagDisjA ∧ InE diagDisjB ∧
      PolyDisjRed diagDisjA diagDisjB ∧ PolyPosRed diagDisjA diagDisjB ∧
      ¬ PolyConjRed diagDisjA diagDisjB) ∧
    (InE diagExistA ∧ InE diagExistB ∧
      PolyEnumRed diagExistA diagExistB ∧ ¬ PolyPosRed diagExistA diagExistB ∧
      ¬ PolyTuringRed diagExistA diagExistB) ∧
    (InE diagPosSep ∧
      PolyTuringRed (compLang diagPosSep) diagPosSep ∧
      ¬ PolyPosRed (compLang diagPosSep) diagPosSep) ∧
    (InComputable diagEnumSep ∧
      PolyTuringRed (compLang diagEnumSep) diagEnumSep ∧
      ¬ PolyEnumRed (compLang diagEnumSep) diagEnumSep) :=
  ⟨⟨diagConjA_inE, diagConjB_inE, diagConjA_conjRed_diagConjB,
      diagConjA_not_manyOneRed_diagConjB⟩,
   ⟨diagDisjA_inE, diagDisjB_inE, diagDisjA_disjRed_diagDisjB, diagDisjA_posRed_diagDisjB,
      diagDisjA_not_conjRed_diagDisjB⟩,
   ⟨diagExistA_inE, diagExistB_inE, diagExistA_enumRed_diagExistB,
      diagExistA_not_posRed_diagExistB, diagExistA_not_turingRed_diagExistB⟩,
   ⟨diagPosSep_inE, diagPosSep_compl_turingRed, diagPosSep_compl_not_posRed⟩,
   ⟨diagEnumSep_inComputable, diagEnumSep_compl_turingRed, diagEnumSep_compl_not_enumRed⟩⟩

end PNP.Selman78
