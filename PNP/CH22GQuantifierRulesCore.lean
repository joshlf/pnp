/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH22QRATAndResPathIndependenceCore

/-!
# Linear-Line `G` QBF Quantifier Instantiation and Prefix Lemmas 12–15 (`CH '22`)

This module extends `PNP.CH22QRATAndResPathIndependenceCore` with two foundational tools in the
unbounded quantified sequent calculus `FullGProof` (`GDAGProofBound none`):

1. **Linear-Line Substitution Congruence & Non-Quantifier-Free `∀L` / `∃R` (`Section 1`):**
   - Primitive `GDAGRule.allL` and `GDAGRule.exR` in `PNP.QuantifiedFregeGCore` restrict the
     instantiation witness `B` to `IsQFree B = true`, whereas Chew–Heule's Extended Universal
     Reduction lemma (`Lemma 17`) instantiates `∀u` with a quantified QBF witness `Δ`.
   - Using an append-only `GDagBuf` builder with prefix monotonicity (`<+:`), we derive the four
     polarity-tracked substitution congruences `(T+, T-, F+, F-)` sharing subformula proofs in
     `O(|A| · |A| · |B|)` total DAG weight and instantiate `⊤` and `⊥` via primitive `allL`/`exR`
     plus a single cut on `B` (`fullGAllLQBF_axiom`, `fullGExRQBF_axiom`, `fullGAllLQBF`,
     `fullGExRQBF`).
2. **Chew–Heule Quantifier Prefix Lemmas (`Lemmas 12–15`, `Section 2`):**
   - `fullG_lemma12_prefix_mono`: derives `Π A ⊢ Π B` from `A ⊢ B` in `O(|Π|)` extra lines.
   - `fullG_ex_witness`, `fullG_all_witness_qf`, `fullG_all_witness_qbf`: instantiate one prefix
     quantifier using a quantifier-free or QBF witness `W` that may itself mention the bound var.
   - `fullG_corollary13_conj_prefix`: `Π (A ∧ B) ⊢ Π A`.
   - `fullG_lemma14_exist_swap` & `fullG_lemma14_univ_swap`: `Π ∃x ∃y φ ⊢ Π ∃y ∃x φ` and `∀` dual.
   - `fullG_lemma15_vacant_quant`: equivalence of all nine pairs in `{∃x φ, φ, ∀x φ}` when `x`
     does not occur free in `φ`.
-/

set_option autoImplicit false

namespace PNP.CH22QRAT

open PNP.QBFProofComplexityCore
open PNP.QuantifiedRATProofSystemCore
open PNP.QuantifiedFregeG

/-! ## Section 1: `[CH22-E7]` `GDagBuf`, QBF Substitution Congruence, and `fullGAllLQBF` / `fullGExRQBF` -/

/-- Distinct `openQ` indices commute when both inserted formulas are locally closed. -/
theorem openQ_comm {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) {B₁ B₂ : QForm}
    (h1 : lcQ 0 B₁ = true) (h2 : lcQ 0 B₂ = true) :
    ∀ φ : QForm, openQ k₁ B₁ (openQ k₂ B₂ φ) = openQ k₂ B₂ (openQ k₁ B₁ φ)
  | .bot | .top | .fvar _ => rfl
  | .bvar m => by
      dsimp only [openQ]
      by_cases hm2 : m = k₂
      · rw [hm2]
        simp only [openQ, ↓reduceIte, hne.symm]
        exact openQ_id_of_lcQ (Nat.zero_le k₁) B₁ B₂ h2
      · by_cases hm1 : m = k₁
        · rw [hm1]
          simp only [openQ, hne, ↓reduceIte]
          exact (openQ_id_of_lcQ (Nat.zero_le k₂) B₂ B₁ h1).symm
        · simp [openQ, hm1, hm2]
  | .neg φ => congrArg QForm.neg (openQ_comm hne h1 h2 φ)
  | .and φ ψ => congrArg₂ QForm.and (openQ_comm hne h1 h2 φ) (openQ_comm hne h1 h2 ψ)
  | .or φ ψ => congrArg₂ QForm.or (openQ_comm hne h1 h2 φ) (openQ_comm hne h1 h2 ψ)
  | .imp φ ψ => congrArg₂ QForm.imp (openQ_comm hne h1 h2 φ) (openQ_comm hne h1 h2 ψ)
  | .ex body => congrArg QForm.ex (openQ_comm (by omega) h1 h2 body)
  | .all body => congrArg QForm.all (openQ_comm (by omega) h1 h2 body)

/-- `openQ` introduces no free occurrences of `q` when neither `B` nor `φ` uses `q`. -/
theorem usesVarQ_openQ_false {q : Nat} {B : QForm} (hqB : usesVarQ q B = false) :
    ∀ (k : Nat) (φ : QForm), usesVarQ q φ = false → usesVarQ q (openQ k B φ) = false
  | _, .bot, _ | _, .top, _ => rfl
  | _, .fvar _, h => h
  | k, .bvar _, _ => by dsimp only [openQ]; split <;> [exact hqB; rfl]
  | k, .neg φ, h => usesVarQ_openQ_false hqB k φ h
  | k, .and φ ψ, h | k, .or φ ψ, h | k, .imp φ ψ, h => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at h
      simp only [openQ, usesVarQ, Bool.or_eq_false_iff]
      exact ⟨usesVarQ_openQ_false hqB k φ h.1, usesVarQ_openQ_false hqB k ψ h.2⟩
  | k, .ex body, h | k, .all body, h => usesVarQ_openQ_false hqB (k + 1) body h

/-- Replacing index `k + d` by any locally closed `B` preserves `lcQ d` whenever replacing it by
`QForm.top` yields `lcQ d`. -/
theorem lcQ_openQ_of_top {B : QForm} (hB : lcQ 0 B = true) :
    ∀ (d k : Nat) (φ : QForm),
      lcQ d (openQ (k + d) .top φ) = true → lcQ d (openQ (k + d) B φ) = true
  | _, _, .bot, _ | _, _, .top, _ | _, _, .fvar _, _ => rfl
  | d, k, .bvar m, h => by
      dsimp only [openQ] at h ⊢
      by_cases hm : m = k + d
      · simp only [hm, ↓reduceIte]
        exact lcQ_mono (Nat.zero_le d) B hB
      · simp only [hm, ↓reduceIte] at h ⊢
        exact h
  | d, k, .neg φ, h => lcQ_openQ_of_top hB d k φ h
  | d, k, .and φ ψ, h | d, k, .or φ ψ, h | d, k, .imp φ ψ, h => by
      simp only [openQ, lcQ, Bool.and_eq_true] at h ⊢
      exact ⟨lcQ_openQ_of_top hB d k φ h.1, lcQ_openQ_of_top hB d k ψ h.2⟩
  | d, k, .ex body, h | d, k, .all body, h =>
      lcQ_openQ_of_top hB (d + 1) k body (by simpa only [openQ, lcQ, Nat.add_assoc] using h)

/-- Opening at `k` with `QForm.top` preserves `qSize` identically. -/
theorem qSize_openQ_top (k : Nat) : ∀ φ : QForm, qSize (openQ k .top φ) = qSize φ
  | .bot | .top | .fvar _ => rfl
  | .bvar _ => by dsimp only [openQ]; split <;> rfl
  | .neg φ | .ex φ | .all φ => congrArg (· + 1) (qSize_openQ_top _ φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [openQ, qSize, qSize_openQ_top k φ, qSize_openQ_top k ψ]

/-- Opening at `k` with `QForm.bot` preserves `qSize` identically. -/
theorem qSize_openQ_bot (k : Nat) : ∀ φ : QForm, qSize (openQ k .bot φ) = qSize φ
  | .bot | .top | .fvar _ => rfl
  | .bvar _ => by dsimp only [openQ]; split <;> rfl
  | .neg φ | .ex φ | .all φ => congrArg (· + 1) (qSize_openQ_bot _ φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [openQ, qSize, qSize_openQ_bot k φ, qSize_openQ_bot k ψ]

/-- Append-only valid `FullGProof` line buffer for DAG-shared derivations. -/
structure GDagBuf where
  -- Accumulated valid `GDAGLine` prefix.
  lines : List GDAGLine
  -- Proof that all accumulated lines are valid under `bound := none`.
  valid : gDagLinesValid none [] lines = true

/-- Empty line buffer. -/
def GDagBuf.empty : GDagBuf where
  lines := []
  valid := rfl

/-- Assertion that line `idx` in `buf` exists and proves sequent `Γ ⊢ Δ`. -/
def GDagBuf.Has (buf : GDagBuf) (idx : Nat) (Γ Δ : List QForm) : Prop :=
  idx < buf.lines.length ∧ (fLinePairs buf.lines).getD idx ([], []) = (Γ, Δ)

/-- `fLinePairs` distributes over list concatenation. -/
theorem fLinePairs_append (l₁ l₂ : List GDAGLine) :
    fLinePairs (l₁ ++ l₂) = fLinePairs l₁ ++ fLinePairs l₂ :=
  List.map_append

/-- Prefix monotonicity for `GDagBuf.Has`: valid line handles persist under buffer extension. -/
theorem GDagBuf.Has.mono {b₁ b₂ : GDagBuf} (hp : b₁.lines <+: b₂.lines)
    {idx : Nat} {Γ Δ : List QForm} (h : b₁.Has idx Γ Δ) : b₂.Has idx Γ Δ := by
  rcases hp with ⟨suf, hEq⟩
  refine ⟨by have hlt := h.1; rw [← hEq, List.length_append]; omega, ?_⟩
  rw [← hEq, fLinePairs_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [fLinePairs, List.length_map]; exact h.1),
    ← List.getD_eq_getElem?_getD]
  exact h.2

/-- Result of appending a single derived line to `b₀`. -/
structure PushOut (b₀ : GDagBuf) (Γ Δ : List QForm) where
  -- Extended valid line buffer.
  buf : GDagBuf
  -- Index of the newly appended line.
  idx : Nat
  -- Prefix inclusion proof from `b₀` to `buf`.
  pref : b₀.lines <+: buf.lines
  -- Witness that line `idx` derives `Γ ⊢ Δ`.
  has : buf.Has idx Γ Δ
  -- Exact DAG size growth of `buf` over `b₀`.
  size_eq : gDagLinesSize buf.lines = gDagLinesSize b₀.lines + seqSize Γ Δ

/-- Append one valid `GDAGLine` to `b₀`. -/
def GDagBuf.push (b₀ : GDagBuf) (ln : GDAGLine)
    (hln : ln.isValid none (fLinePairs b₀.lines) = true) : PushOut b₀ ln.lhs ln.rhs where
  buf :=
    { lines := b₀.lines ++ [ln]
      valid := by
        rw [gDagLinesValid_append, b₀.valid, Bool.true_and]
        simp only [List.nil_append, gDagLinesValid, Bool.and_true]
        exact hln }
  idx := b₀.lines.length
  pref := ⟨[ln], rfl⟩
  has := by
    refine ⟨by simp, ?_⟩
    rw [fLinePairs_append, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp only [fLinePairs, List.length_map]; exact Nat.le_refl _)]
    simp [fLinePairs]
  size_eq := by simp only [gDagLinesSize_append, gDagLinesSize, Nat.add_zero]

/-- Extract a `FullGProof Γ Δ` from a line handle `h : buf.Has idx Γ Δ`. -/
def GDagBuf.extract {buf : GDagBuf} {idx : Nat} {Γ Δ : List QForm} (h : buf.Has idx Γ Δ) :
    FullGProof Γ Δ where
  lines := buf.lines.take (idx + 1)
  valid := by
    have hsplit : buf.lines.take (idx + 1) ++ buf.lines.drop (idx + 1) = buf.lines :=
      List.take_append_drop (idx + 1) buf.lines
    have hv := buf.valid
    rw [← hsplit, gDagLinesValid_append, Bool.and_eq_true] at hv
    exact hv.1
  nonempty := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [List.length_take_of_le (Nat.succ_le_of_lt h.1), List.length_nil] at hlen
    omega
  last_eq := by
    have hlen : (buf.lines.take (idx + 1)).length = idx + 1 :=
      List.length_take_of_le (Nat.succ_le_of_lt h.1)
    have hpair := h.2
    simp only [fLinePairs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h.1, Option.map_some, Option.getD_some] at hpair
    have hl : (buf.lines.take (idx + 1)).getD ((buf.lines.take (idx + 1)).length - 1)
        ⟨[], [], .botL⟩ = buf.lines[idx]'h.1 := by
      rw [hlen, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlen]; exact Nat.lt_succ_self idx),
        List.getElem_take, Option.getD_some]
    rw [hl]
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

/-- Extracting a prefix proof never exceeds `gDagLinesSize buf.lines`. -/
theorem GDagBuf.extract_size_le {buf : GDagBuf} {idx : Nat} {Γ Δ : List QForm}
    (h : buf.Has idx Γ Δ) :
    gDagSize (buf.extract h) ≤ gDagLinesSize buf.lines := by
  have hsplit : buf.lines.take (idx + 1) ++ buf.lines.drop (idx + 1) = buf.lines :=
    List.take_append_drop (idx + 1) buf.lines
  calc gDagSize (buf.extract h)
      = gDagLinesSize (buf.lines.take (idx + 1)) := rfl
    _ ≤ gDagLinesSize (buf.lines.take (idx + 1)) + gDagLinesSize (buf.lines.drop (idx + 1)) :=
        Nat.le_add_right _ _
    _ = gDagLinesSize buf.lines := by rw [← gDagLinesSize_append, hsplit]

private structure SeqOut (b₀ : GDagBuf) (Γ Δ : List QForm) (extra : Nat) where
  buf : GDagBuf
  idx : Nat
  pref : b₀.lines <+: buf.lines
  has : buf.Has idx Γ Δ
  size_le : gDagLinesSize buf.lines ≤ gDagLinesSize b₀.lines + extra

private def pushAxMem (b : GDagBuf) (A : QForm) {Γ Δ : List QForm} (hL : A ∈ Γ) (hR : A ∈ Δ)
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b Γ Δ :=
  b.push ⟨Γ, Δ, .ax A⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hΓ, hΔ⟩]
    simp [hL, hR])

private def pushBotL (b : GDagBuf) {Γ Δ : List QForm} (hbot : QForm.bot ∈ Γ)
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b Γ Δ :=
  b.push ⟨Γ, Δ, .botL⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hΓ, hΔ⟩]
    simp [hbot])

private def pushTopR (b : GDagBuf) {Γ Δ : List QForm} (htop : QForm.top ∈ Δ)
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b Γ Δ :=
  b.push ⟨Γ, Δ, .topR⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hΓ, hΔ⟩]
    simp [htop])

private def pushWeakenL (b : GDagBuf) {Γ Δ : List QForm} {i : Nat} (h : b.Has i Γ Δ)
    (A : QForm) (hA : lcQ 0 A = true)
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b (A :: Γ) Δ :=
  b.push ⟨A :: Γ, Δ, .weakenL i A⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr
      ⟨fun γ hm => (List.mem_cons.mp hm).elim (· ▸ hA) (hΓ γ), hΔ⟩, h.2]
    simp [fLinePairs, h.1])

private def pushWeakenR (b : GDagBuf) {Γ Δ : List QForm} {i : Nat} (h : b.Has i Γ Δ)
    (A : QForm) (hA : lcQ 0 A = true)
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true) (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b Γ (A :: Δ) :=
  b.push ⟨Γ, A :: Δ, .weakenR i A⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr
      ⟨hΓ, fun δ hm => (List.mem_cons.mp hm).elim (· ▸ hA) (hΔ δ)⟩, h.2]
    simp [fLinePairs, h.1])

private def pushExchangeL (b : GDagBuf) {Γ₁ Γ₂ Δ : List QForm} {i : Nat} (A B : QForm)
    (h : b.Has i (Γ₁ ++ A :: B :: Γ₂) Δ)
    (hL : ∀ γ ∈ Γ₁ ++ B :: A :: Γ₂, lcQ 0 γ = true)
    (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b (Γ₁ ++ B :: A :: Γ₂) Δ :=
  b.push ⟨Γ₁ ++ B :: A :: Γ₂, Δ, .exchangeL i Γ₁ Γ₂ A B⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hΔ⟩, h.2]
    simp [fLinePairs, h.1])

private def pushExchangeR (b : GDagBuf) {Γ Δ₁ Δ₂ : List QForm} {i : Nat} (A B : QForm)
    (h : b.Has i Γ (Δ₁ ++ A :: B :: Δ₂))
    (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ Δ₁ ++ B :: A :: Δ₂, lcQ 0 δ = true) : PushOut b Γ (Δ₁ ++ B :: A :: Δ₂) :=
  b.push ⟨Γ, Δ₁ ++ B :: A :: Δ₂, .exchangeR i Δ₁ Δ₂ A B⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hΓ, hR⟩, h.2]
    simp [fLinePairs, h.1])

private def pushNegL (b : GDagBuf) {Γ Δ : List QForm} {i : Nat} (A : QForm)
    (h : b.Has i Γ (A :: Δ))
    (hL : ∀ γ ∈ .neg A :: Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b (.neg A :: Γ) Δ :=
  b.push ⟨.neg A :: Γ, Δ, .negL i A⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h.2]
    simp [fLinePairs, h.1])

private def pushNegR (b : GDagBuf) {Γ Δ : List QForm} {i : Nat} (A : QForm)
    (h : b.Has i (A :: Γ) Δ)
    (hL : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ .neg A :: Δ, lcQ 0 δ = true) : PushOut b Γ (.neg A :: Δ) :=
  b.push ⟨Γ, .neg A :: Δ, .negR i A⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h.2]
    simp [fLinePairs, h.1])

private def pushAndL (b : GDagBuf) {Γ Δ : List QForm} {i : Nat} (A B : QForm)
    (h : b.Has i (A :: B :: Γ) Δ)
    (hL : ∀ γ ∈ .and A B :: Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b (.and A B :: Γ) Δ :=
  b.push ⟨.and A B :: Γ, Δ, .andL i A B⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h.2]
    simp [fLinePairs, h.1])

private def pushAndR (b : GDagBuf) {Γ Δ : List QForm} {i₁ i₂ : Nat} (A B : QForm)
    (h₁ : b.Has i₁ Γ (A :: Δ)) (h₂ : b.Has i₂ Γ (B :: Δ))
    (hL : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ .and A B :: Δ, lcQ 0 δ = true) : PushOut b Γ (.and A B :: Δ) :=
  b.push ⟨Γ, .and A B :: Δ, .andR i₁ i₂ A B⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h₁.2, h₂.2]
    simp [fLinePairs, h₁.1, h₂.1])

private def pushOrL (b : GDagBuf) {Γ Δ : List QForm} {i₁ i₂ : Nat} (A B : QForm)
    (h₁ : b.Has i₁ (A :: Γ) Δ) (h₂ : b.Has i₂ (B :: Γ) Δ)
    (hL : ∀ γ ∈ .or A B :: Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b (.or A B :: Γ) Δ :=
  b.push ⟨.or A B :: Γ, Δ, .orL i₁ i₂ A B⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h₁.2, h₂.2]
    simp [fLinePairs, h₁.1, h₂.1])

private def pushOrR (b : GDagBuf) {Γ Δ : List QForm} {i : Nat} (A B : QForm)
    (h : b.Has i Γ (A :: B :: Δ))
    (hL : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ .or A B :: Δ, lcQ 0 δ = true) : PushOut b Γ (.or A B :: Δ) :=
  b.push ⟨Γ, .or A B :: Δ, .orR i A B⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h.2]
    simp [fLinePairs, h.1])

private def pushImpL (b : GDagBuf) {Γ Δ : List QForm} {i₁ i₂ : Nat} (A B : QForm)
    (h₁ : b.Has i₁ Γ (A :: Δ)) (h₂ : b.Has i₂ (B :: Γ) Δ)
    (hL : ∀ γ ∈ .imp A B :: Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b (.imp A B :: Γ) Δ :=
  b.push ⟨.imp A B :: Γ, Δ, .impL i₁ i₂ A B⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h₁.2, h₂.2]
    simp [fLinePairs, h₁.1, h₂.1])

private def pushImpR (b : GDagBuf) {Γ Δ : List QForm} {i : Nat} (A B : QForm)
    (h : b.Has i (A :: Γ) (B :: Δ))
    (hL : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ .imp A B :: Δ, lcQ 0 δ = true) : PushOut b Γ (.imp A B :: Δ) :=
  b.push ⟨Γ, .imp A B :: Δ, .impR i A B⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h.2]
    simp [fLinePairs, h.1])

private def pushAllL (b : GDagBuf) {Γ Δ : List QForm} {i : Nat} (A W : QForm)
    (hW : IsQFree W = true) (h : b.Has i (openQ 0 W A :: Γ) Δ)
    (hL : ∀ γ ∈ .all A :: Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b (.all A :: Γ) Δ :=
  b.push ⟨.all A :: Γ, Δ, .allL i A W⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h.2]
    simp [fLinePairs, h.1, hW])

private def pushAllR (b : GDagBuf) {Γ Δ : List QForm} {i : Nat} (A : QForm) (q : Nat)
    (hFresh : freshForSeq q Γ Δ A = true) (h : b.Has i Γ (openQ 0 (.fvar q) A :: Δ))
    (hL : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ .all A :: Δ, lcQ 0 δ = true) : PushOut b Γ (.all A :: Δ) :=
  b.push ⟨Γ, .all A :: Δ, .allR i A q⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h.2]
    simp [fLinePairs, h.1, hFresh])

private def pushExL (b : GDagBuf) {Γ Δ : List QForm} {i : Nat} (A : QForm) (q : Nat)
    (hFresh : freshForSeq q Γ Δ A = true) (h : b.Has i (openQ 0 (.fvar q) A :: Γ) Δ)
    (hL : ∀ γ ∈ .ex A :: Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b (.ex A :: Γ) Δ :=
  b.push ⟨.ex A :: Γ, Δ, .exL i A q⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h.2]
    simp [fLinePairs, h.1, hFresh])

private def pushExR (b : GDagBuf) {Γ Δ : List QForm} {i : Nat} (A W : QForm)
    (hW : IsQFree W = true) (h : b.Has i Γ (openQ 0 W A :: Δ))
    (hL : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hR : ∀ δ ∈ .ex A :: Δ, lcQ 0 δ = true) : PushOut b Γ (.ex A :: Δ) :=
  b.push ⟨Γ, .ex A :: Δ, .exR i A W⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h.2]
    simp [fLinePairs, h.1, hW])

private def pushCut (b : GDagBuf) {Γ Δ : List QForm} {i₁ i₂ : Nat} (A : QForm)
    (hA : lcQ 0 A = true) (h₁ : b.Has i₁ Γ (A :: Δ)) (h₂ : b.Has i₂ (A :: Γ) Δ)
    (hL : ∀ γ ∈ Γ, lcQ 0 γ = true) (hR : ∀ δ ∈ Δ, lcQ 0 δ = true) : PushOut b Γ Δ :=
  b.push ⟨Γ, Δ, .cut i₁ i₂ A⟩ (by
    dsimp only [GDAGLine.isValid]
    rw [lineFormulasAllowed_none_iff.mpr ⟨hL, hR⟩, h₁.2, h₂.2]
    simp [fLinePairs, cutFormulaAllowed, hA, h₁.1, h₂.1])

private def stepBound (φ B : QForm) : Nat :=
  4 * (qSize φ * qSize B + qSize B) + 4

private theorem stepBound_mono {φ₁ φ₂ B : QForm} (h : qSize φ₁ ≤ qSize φ₂) :
    stepBound φ₁ B ≤ stepBound φ₂ B := by
  simp only [stepBound]
  have hm := Nat.mul_le_mul_right (qSize B) h
  omega

private structure SubstCongrOut (b₀ : GDagBuf) (B φ : QForm) (k : Nat) where
  buf : GDagBuf
  iTP : Nat
  iTN : Nat
  iFP : Nat
  iFN : Nat
  pref : b₀.lines <+: buf.lines
  tp : buf.Has iTP [B, openQ k .top φ] [openQ k B φ]
  tn : buf.Has iTN [B, openQ k B φ] [openQ k .top φ]
  fp : buf.Has iFP [openQ k .bot φ] [B, openQ k B φ]
  fn : buf.Has iFN [openQ k B φ] [B, openQ k .bot φ]
  size_le : gDagLinesSize buf.lines ≤ gDagLinesSize b₀.lines + 40 * qSize φ * stepBound φ B

private theorem all_lcQ_0 : ∀ γ ∈ ([] : List QForm), lcQ 0 γ = true :=
  fun _ h => False.elim (List.not_mem_nil h)

private theorem all_lcQ_1 {A : QForm} (hA : lcQ 0 A = true) : ∀ γ ∈ [A], lcQ 0 γ = true := by
  intro γ h; simp only [List.mem_singleton] at h; subst h; exact hA

private theorem all_lcQ_2 {A C : QForm} (hA : lcQ 0 A = true) (hC : lcQ 0 C = true) :
    ∀ γ ∈ [A, C], lcQ 0 γ = true := by
  intro γ h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> assumption

private theorem all_lcQ_3 {A C D : QForm} (hA : lcQ 0 A = true) (hC : lcQ 0 C = true)
    (hD : lcQ 0 D = true) : ∀ γ ∈ [A, C, D], lcQ 0 γ = true := by
  intro γ h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> assumption

private theorem stepBound_unary {B ψ R φ : QForm} (hφ : qSize φ = qSize ψ + 1)
    (hR : qSize R ≤ qSize ψ * qSize B) :
    qSize B + qSize ψ + qSize R + 3 ≤ stepBound φ B := by
  have hB1 := qSize_pos B
  have hψ1 := qSize_pos ψ
  have hm : qSize ψ ≤ qSize ψ * qSize B := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (qSize ψ) hB1
  simp only [stepBound, hφ, Nat.add_mul, Nat.one_mul]
  omega

private theorem stepBound_bin {B φ₁ φ₂ R₁ R₂ φ : QForm}
    (hφ : qSize φ = qSize φ₁ + qSize φ₂ + 1)
    (hr1 : qSize R₁ ≤ qSize φ₁ * qSize B) (hr2 : qSize R₂ ≤ qSize φ₂ * qSize B) :
    qSize B + qSize φ₁ + qSize φ₂ + qSize R₁ + qSize R₂ + 3 ≤ stepBound φ B := by
  have hB1 := qSize_pos B
  have h1 : qSize φ₁ ≤ qSize φ₁ * qSize B := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (qSize φ₁) hB1
  have h2 : qSize φ₂ ≤ qSize φ₂ * qSize B := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (qSize φ₂) hB1
  simp only [stepBound, hφ, Nat.add_mul, Nat.one_mul]
  omega

private theorem has_rw {b : GDagBuf} {i : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List QForm}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (h : b.Has i Γ₁ Δ₁) : b.Has i Γ₂ Δ₂ :=
  hΓ ▸ hΔ ▸ h

private def buildSubstLeaf (B φ : QForm) (hB : lcQ 0 B = true) (b₀ : GDagBuf) (k : Nat)
    (hT : openQ k .top φ = φ) (hBot : openQ k .bot φ = φ) (hOb : openQ k B φ = φ)
    (hφ : lcQ 0 φ = true) : SubstCongrOut b₀ B φ k :=
  let s1 := pushAxMem b₀ φ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (all_lcQ_2 hB hφ) (all_lcQ_1 hφ)
  let s2 := pushAxMem s1.buf φ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (all_lcQ_2 hB hφ) (all_lcQ_1 hφ)
  let s3 := pushAxMem s2.buf φ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (all_lcQ_1 hφ) (all_lcQ_2 hB hφ)
  let s4 := pushAxMem s3.buf φ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (all_lcQ_1 hφ) (all_lcQ_2 hB hφ)
  { buf := s4.buf
    iTP := s1.idx, iTN := s2.idx, iFP := s3.idx, iFN := s4.idx
    pref := s1.pref.trans (s2.pref.trans (s3.pref.trans s4.pref))
    tp := has_rw (congrArg (fun x => [B, x]) hT.symm) (congrArg (fun x => [x]) hOb.symm)
      (s1.has.mono (s2.pref.trans (s3.pref.trans s4.pref)))
    tn := has_rw (congrArg (fun x => [B, x]) hOb.symm) (congrArg (fun x => [x]) hT.symm)
      (s2.has.mono (s3.pref.trans s4.pref))
    fp := has_rw (congrArg (fun x => [x]) hBot.symm) (congrArg (fun x => [B, x]) hOb.symm)
      (s3.has.mono s4.pref)
    fn := has_rw (congrArg (fun x => [x]) hOb.symm) (congrArg (fun x => [B, x]) hBot.symm)
      s4.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq
      have e3 := s3.size_eq; have e4 := s4.size_eq
      simp only [seqSize, qListSize] at e1 e2 e3 e4
      have hφ1 := qSize_pos φ; have hB1 := qSize_pos B
      have hmul : qSize φ ≤ qSize φ * qSize B := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (qSize φ) hB1
      have hs : 4 * (qSize B + qSize φ + qSize φ + 1) ≤ 4 * stepBound φ B := by
        simp only [stepBound]; omega
      have h40 : 4 * stepBound φ B ≤ 40 * qSize φ * stepBound φ B :=
        Nat.mul_le_mul_right (stepBound φ B) (by omega)
      omega }

private def buildSubstBVarHit (B : QForm) (hB : lcQ 0 B = true) (b₀ : GDagBuf) (k : Nat) :
    SubstCongrOut b₀ B (.bvar k) k :=
  let s1 := pushAxMem b₀ B List.mem_cons_self List.mem_cons_self (all_lcQ_2 hB rfl) (all_lcQ_1 hB)
  let s2 := pushTopR s1.buf List.mem_cons_self (all_lcQ_2 hB hB) (all_lcQ_1 rfl)
  let s3 := pushBotL s2.buf List.mem_cons_self (all_lcQ_1 rfl) (all_lcQ_2 hB hB)
  let s4 := pushAxMem s3.buf B List.mem_cons_self List.mem_cons_self (all_lcQ_1 hB) (all_lcQ_2 hB rfl)
  have ht : openQ k .top (.bvar k) = .top := by simp [openQ]
  have hf : openQ k .bot (.bvar k) = .bot := by simp [openQ]
  have hb : openQ k B (.bvar k) = B := by simp [openQ]
  { buf := s4.buf
    iTP := s1.idx, iTN := s2.idx, iFP := s3.idx, iFN := s4.idx
    pref := s1.pref.trans (s2.pref.trans (s3.pref.trans s4.pref))
    tp := has_rw (congrArg (fun x => [B, x]) ht.symm) (congrArg (fun x => [x]) hb.symm)
      (s1.has.mono (s2.pref.trans (s3.pref.trans s4.pref)))
    tn := has_rw (congrArg (fun x => [B, x]) hb.symm) (congrArg (fun x => [x]) ht.symm)
      (s2.has.mono (s3.pref.trans s4.pref))
    fp := has_rw (congrArg (fun x => [x]) hf.symm) (congrArg (fun x => [B, x]) hb.symm)
      (s3.has.mono s4.pref)
    fn := has_rw (congrArg (fun x => [x]) hb.symm) (congrArg (fun x => [B, x]) hf.symm)
      s4.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq
      have e3 := s3.size_eq; have e4 := s4.size_eq
      simp only [seqSize, qListSize, qSize] at e1 e2 e3 e4
      have hB1 := qSize_pos B
      simp only [stepBound, qSize, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
      omega }

private def pushNegT (b : GDagBuf) {i : Nat} (B L R : QForm)
    (hB : lcQ 0 B = true) (hL : lcQ 0 L = true) (hR : lcQ 0 R = true)
    (h : b.Has i [B, R] [L]) :
    SeqOut b [B, .neg L] [.neg R] (5 * (qSize B + qSize L + qSize R + 3)) :=
  let s1 := pushExchangeL b (Γ₁ := []) (Γ₂ := []) B R h (all_lcQ_2 hR hB) (all_lcQ_1 hL)
  let s2 := pushNegR s1.buf R s1.has (all_lcQ_1 hB) (all_lcQ_2 hR hL)
  let s3 := pushExchangeR s2.buf (Δ₁ := []) (Δ₂ := []) (.neg R) L s2.has
    (all_lcQ_1 hB) (all_lcQ_2 hL hR)
  let s4 := pushNegL s3.buf L s3.has (all_lcQ_2 hL hB) (all_lcQ_1 hR)
  let s5 := pushExchangeL s4.buf (Γ₁ := []) (Γ₂ := []) (.neg L) B s4.has
    (all_lcQ_2 hB hL) (all_lcQ_1 hR)
  { buf := s5.buf
    idx := s5.idx
    pref := s1.pref.trans (s2.pref.trans (s3.pref.trans (s4.pref.trans s5.pref)))
    has := s5.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq; have e3 := s3.size_eq
      have e4 := s4.size_eq; have e5 := s5.size_eq
      simp only [seqSize, qListSize, qSize, List.nil_append] at e1 e2 e3 e4 e5
      omega }

private def pushNegF (b : GDagBuf) {i : Nat} (B L R : QForm)
    (hB : lcQ 0 B = true) (hL : lcQ 0 L = true) (hR : lcQ 0 R = true)
    (h : b.Has i [R] [B, L]) :
    SeqOut b [.neg L] [B, .neg R] (5 * (qSize B + qSize L + qSize R + 3)) :=
  let s1 := pushNegR b R h all_lcQ_0 (all_lcQ_3 hR hB hL)
  let s2 := pushExchangeR s1.buf (Δ₁ := []) (Δ₂ := [L]) (.neg R) B s1.has
    all_lcQ_0 (all_lcQ_3 hB hR hL)
  let s3 := pushExchangeR s2.buf (Δ₁ := [B]) (Δ₂ := []) (.neg R) L s2.has
    all_lcQ_0 (all_lcQ_3 hB hL hR)
  let s4 := pushExchangeR s3.buf (Δ₁ := []) (Δ₂ := [.neg R]) B L s3.has
    all_lcQ_0 (all_lcQ_3 hL hB hR)
  let s5 := pushNegL s4.buf L s4.has (all_lcQ_1 hL) (all_lcQ_2 hB hR)
  { buf := s5.buf
    idx := s5.idx
    pref := s1.pref.trans (s2.pref.trans (s3.pref.trans (s4.pref.trans s5.pref)))
    has := s5.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq; have e3 := s3.size_eq
      have e4 := s4.size_eq; have e5 := s5.size_eq
      simp only [seqSize, qListSize, qSize, List.nil_append, List.cons_append] at e1 e2 e3 e4 e5
      omega }

private def buildSubstNeg (B ψ : QForm) (hB : lcQ 0 B = true) {b₀ : GDagBuf} (k : Nat)
    (out : SubstCongrOut b₀ B ψ k) (hT : lcQ 0 (openQ k .top ψ) = true)
    (hF : lcQ 0 (openQ k .bot ψ) = true) (hOb : lcQ 0 (openQ k B ψ) = true) :
    SubstCongrOut b₀ B (.neg ψ) k :=
  let pTP := pushNegT out.buf B (openQ k .top ψ) (openQ k B ψ) hB hT hOb out.tn
  let pTN := pushNegT pTP.buf B (openQ k B ψ) (openQ k .top ψ) hB hOb hT
    (out.tp.mono pTP.pref)
  let pFP := pushNegF pTN.buf B (openQ k .bot ψ) (openQ k B ψ) hB hF hOb
    (out.fn.mono (pTP.pref.trans pTN.pref))
  let pFN := pushNegF pFP.buf B (openQ k B ψ) (openQ k .bot ψ) hB hOb hF
    (out.fp.mono (pTP.pref.trans (pTN.pref.trans pFP.pref)))
  { buf := pFN.buf
    iTP := pTP.idx, iTN := pTN.idx, iFP := pFP.idx, iFN := pFN.idx
    pref := out.pref.trans (pTP.pref.trans (pTN.pref.trans (pFP.pref.trans pFN.pref)))
    tp := pTP.has.mono (pTN.pref.trans (pFP.pref.trans pFN.pref))
    tn := pTN.has.mono (pFP.pref.trans pFN.pref)
    fp := pFP.has.mono pFN.pref
    fn := pFN.has
    size_le := by
      have h0 := out.size_le
      have e1 := pTP.size_le; have e2 := pTN.size_le
      have e3 := pFP.size_le; have e4 := pFN.size_le
      have ht : qSize (openQ k .top ψ) = qSize ψ := qSize_openQ_top k ψ
      have hf : qSize (openQ k .bot ψ) = qSize ψ := qSize_openQ_bot k ψ
      have hst : stepBound ψ B ≤ stepBound (.neg ψ) B := stepBound_mono (by simp [qSize])
      have hm := Nat.mul_le_mul_left (40 * qSize ψ) hst
      have hbnd := stepBound_unary (φ := .neg ψ) rfl (qSize_openQ_le k B ψ)
      have hm1 := Nat.mul_le_mul_left 5
        (show qSize B + qSize (openQ k .top ψ) + qSize (openQ k B ψ) + 3 ≤ stepBound (.neg ψ) B by
          rw [ht]; exact hbnd)
      have hm2 := Nat.mul_le_mul_left 5
        (show qSize B + qSize (openQ k B ψ) + qSize (openQ k .top ψ) + 3 ≤ stepBound (.neg ψ) B by
          rw [ht]; omega)
      have hm3 := Nat.mul_le_mul_left 5
        (show qSize B + qSize (openQ k .bot ψ) + qSize (openQ k B ψ) + 3 ≤ stepBound (.neg ψ) B by
          rw [hf]; exact hbnd)
      have hm4 := Nat.mul_le_mul_left 5
        (show qSize B + qSize (openQ k B ψ) + qSize (openQ k .bot ψ) + 3 ≤ stepBound (.neg ψ) B by
          rw [hf]; omega)
      have htot : 40 * qSize (.neg ψ) * stepBound (.neg ψ) B =
          40 * qSize ψ * stepBound (.neg ψ) B + 40 * stepBound (.neg ψ) B := by
        simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega }

private def pushAndT (b : GDagBuf) {i₁ i₂ : Nat} (B L₁ L₂ R₁ R₂ : QForm)
    (hB : lcQ 0 B = true) (hL₁ : lcQ 0 L₁ = true) (hL₂ : lcQ 0 L₂ = true)
    (hR₁ : lcQ 0 R₁ = true) (hR₂ : lcQ 0 R₂ = true)
    (h₁ : b.Has i₁ [B, L₁] [R₁]) (h₂ : b.Has i₂ [B, L₂] [R₂]) :
    SeqOut b [B, .and L₁ L₂] [.and R₁ R₂]
      (10 * (qSize B + qSize L₁ + qSize L₂ + qSize R₁ + qSize R₂ + 3)) :=
  let s1 := pushExchangeL b (Γ₁ := []) (Γ₂ := []) B L₁ h₁ (all_lcQ_2 hL₁ hB) (all_lcQ_1 hR₁)
  let s2 := pushWeakenL s1.buf s1.has L₂ hL₂ (all_lcQ_2 hL₁ hB) (all_lcQ_1 hR₁)
  let s3 := pushExchangeL s2.buf (Γ₁ := []) (Γ₂ := [B]) L₂ L₁ s2.has
    (all_lcQ_3 hL₁ hL₂ hB) (all_lcQ_1 hR₁)
  let s4 := pushAndL s3.buf L₁ L₂ s3.has (all_lcQ_2 (by simp [lcQ, hL₁, hL₂]) hB) (all_lcQ_1 hR₁)
  let s5 := pushExchangeL s4.buf (Γ₁ := []) (Γ₂ := []) (.and L₁ L₂) B s4.has
    (all_lcQ_2 hB (by simp [lcQ, hL₁, hL₂])) (all_lcQ_1 hR₁)
  let p15 := s1.pref.trans (s2.pref.trans (s3.pref.trans (s4.pref.trans s5.pref)))
  let s6 := pushExchangeL s5.buf (Γ₁ := []) (Γ₂ := []) B L₂ (h₂.mono p15)
    (all_lcQ_2 hL₂ hB) (all_lcQ_1 hR₂)
  let s7 := pushWeakenL s6.buf s6.has L₁ hL₁ (all_lcQ_2 hL₂ hB) (all_lcQ_1 hR₂)
  let s8 := pushAndL s7.buf L₁ L₂ s7.has (all_lcQ_2 (by simp [lcQ, hL₁, hL₂]) hB) (all_lcQ_1 hR₂)
  let s9 := pushExchangeL s8.buf (Γ₁ := []) (Γ₂ := []) (.and L₁ L₂) B s8.has
    (all_lcQ_2 hB (by simp [lcQ, hL₁, hL₂])) (all_lcQ_1 hR₂)
  let p69 := s6.pref.trans (s7.pref.trans (s8.pref.trans s9.pref))
  let s10 := pushAndR s9.buf R₁ R₂ (s5.has.mono p69) s9.has
    (all_lcQ_2 hB (by simp [lcQ, hL₁, hL₂])) (all_lcQ_1 (by simp [lcQ, hR₁, hR₂]))
  { buf := s10.buf
    idx := s10.idx
    pref := p15.trans (p69.trans s10.pref)
    has := s10.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq; have e3 := s3.size_eq
      have e4 := s4.size_eq; have e5 := s5.size_eq; have e6 := s6.size_eq
      have e7 := s7.size_eq; have e8 := s8.size_eq; have e9 := s9.size_eq
      have e10 := s10.size_eq
      simp only [seqSize, qListSize, qSize, List.nil_append]
        at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
      omega }

private def pushAndF (b : GDagBuf) {i₁ i₂ : Nat} (B L₁ L₂ R₁ R₂ : QForm)
    (hB : lcQ 0 B = true) (hL₁ : lcQ 0 L₁ = true) (hL₂ : lcQ 0 L₂ = true)
    (hR₁ : lcQ 0 R₁ = true) (hR₂ : lcQ 0 R₂ = true)
    (h₁ : b.Has i₁ [L₁] [B, R₁]) (h₂ : b.Has i₂ [L₂] [B, R₂]) :
    SeqOut b [.and L₁ L₂] [B, .and R₁ R₂]
      (9 * (qSize B + qSize L₁ + qSize L₂ + qSize R₁ + qSize R₂ + 3)) :=
  let s1 := pushWeakenL b h₁ L₂ hL₂ (all_lcQ_1 hL₁) (all_lcQ_2 hB hR₁)
  let s2 := pushExchangeL s1.buf (Γ₁ := []) (Γ₂ := []) L₂ L₁ s1.has
    (all_lcQ_2 hL₁ hL₂) (all_lcQ_2 hB hR₁)
  let s3 := pushAndL s2.buf L₁ L₂ s2.has (all_lcQ_1 (by simp [lcQ, hL₁, hL₂])) (all_lcQ_2 hB hR₁)
  let s4 := pushExchangeR s3.buf (Δ₁ := []) (Δ₂ := []) B R₁ s3.has
    (all_lcQ_1 (by simp [lcQ, hL₁, hL₂])) (all_lcQ_2 hR₁ hB)
  let p14 := s1.pref.trans (s2.pref.trans (s3.pref.trans s4.pref))
  let s5 := pushWeakenL s4.buf (h₂.mono p14) L₁ hL₁ (all_lcQ_1 hL₂) (all_lcQ_2 hB hR₂)
  let s6 := pushAndL s5.buf L₁ L₂ s5.has (all_lcQ_1 (by simp [lcQ, hL₁, hL₂])) (all_lcQ_2 hB hR₂)
  let s7 := pushExchangeR s6.buf (Δ₁ := []) (Δ₂ := []) B R₂ s6.has
    (all_lcQ_1 (by simp [lcQ, hL₁, hL₂])) (all_lcQ_2 hR₂ hB)
  let p57 := s5.pref.trans (s6.pref.trans s7.pref)
  let s8 := pushAndR s7.buf R₁ R₂ (s4.has.mono p57) s7.has
    (all_lcQ_1 (by simp [lcQ, hL₁, hL₂])) (all_lcQ_2 (by simp [lcQ, hR₁, hR₂]) hB)
  let s9 := pushExchangeR s8.buf (Δ₁ := []) (Δ₂ := []) (.and R₁ R₂) B s8.has
    (all_lcQ_1 (by simp [lcQ, hL₁, hL₂])) (all_lcQ_2 hB (by simp [lcQ, hR₁, hR₂]))
  { buf := s9.buf
    idx := s9.idx
    pref := p14.trans (p57.trans (s8.pref.trans s9.pref))
    has := s9.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq; have e3 := s3.size_eq
      have e4 := s4.size_eq; have e5 := s5.size_eq; have e6 := s6.size_eq
      have e7 := s7.size_eq; have e8 := s8.size_eq; have e9 := s9.size_eq
      simp only [seqSize, qListSize, qSize, List.nil_append]
        at e1 e2 e3 e4 e5 e6 e7 e8 e9
      omega }

private def buildSubstAnd (B φ₁ φ₂ : QForm) (hB : lcQ 0 B = true) {b₀ : GDagBuf} (k : Nat)
    (out1 : SubstCongrOut b₀ B φ₁ k) (out2 : SubstCongrOut out1.buf B φ₂ k)
    (hT1 : lcQ 0 (openQ k .top φ₁) = true) (hT2 : lcQ 0 (openQ k .top φ₂) = true)
    (hF1 : lcQ 0 (openQ k .bot φ₁) = true) (hF2 : lcQ 0 (openQ k .bot φ₂) = true)
    (hB1 : lcQ 0 (openQ k B φ₁) = true) (hB2 : lcQ 0 (openQ k B φ₂) = true) :
    SubstCongrOut b₀ B (.and φ₁ φ₂) k :=
  let T1 := openQ k .top φ₁; let T2 := openQ k .top φ₂
  let F1 := openQ k .bot φ₁; let F2 := openQ k .bot φ₂
  let B1 := openQ k B φ₁; let B2 := openQ k B φ₂
  let pTP := pushAndT out2.buf B T1 T2 B1 B2 hB hT1 hT2 hB1 hB2
    (out1.tp.mono out2.pref) out2.tp
  let pTN := pushAndT pTP.buf B B1 B2 T1 T2 hB hB1 hB2 hT1 hT2
    (out1.tn.mono (out2.pref.trans pTP.pref)) (out2.tn.mono pTP.pref)
  let pFP := pushAndF pTN.buf B F1 F2 B1 B2 hB hF1 hF2 hB1 hB2
    (out1.fp.mono (out2.pref.trans (pTP.pref.trans pTN.pref)))
    (out2.fp.mono (pTP.pref.trans pTN.pref))
  let pFN := pushAndF pFP.buf B B1 B2 F1 F2 hB hB1 hB2 hF1 hF2
    (out1.fn.mono (out2.pref.trans (pTP.pref.trans (pTN.pref.trans pFP.pref))))
    (out2.fn.mono (pTP.pref.trans (pTN.pref.trans pFP.pref)))
  let pAll := pTP.pref.trans (pTN.pref.trans (pFP.pref.trans pFN.pref))
  { buf := pFN.buf
    iTP := pTP.idx, iTN := pTN.idx, iFP := pFP.idx, iFN := pFN.idx
    pref := out1.pref.trans (out2.pref.trans pAll)
    tp := pTP.has.mono (pTN.pref.trans (pFP.pref.trans pFN.pref))
    tn := pTN.has.mono (pFP.pref.trans pFN.pref)
    fp := pFP.has.mono pFN.pref
    fn := pFN.has
    size_le := by
      have s1 := out1.size_le; have s2 := out2.size_le
      have e1 := pTP.size_le; have e2 := pTN.size_le
      have e3 := pFP.size_le; have e4 := pFN.size_le
      have ht1 := qSize_openQ_top k φ₁; have ht2 := qSize_openQ_top k φ₂
      have hf1 := qSize_openQ_bot k φ₁; have hf2 := qSize_openQ_bot k φ₂
      have hb1 := qSize_openQ_le k B φ₁; have hb2 := qSize_openQ_le k B φ₂
      have hst1 := stepBound_mono (show qSize φ₁ ≤ qSize (.and φ₁ φ₂) by simp [qSize]; omega) (B := B)
      have hst2 := stepBound_mono (show qSize φ₂ ≤ qSize (.and φ₁ φ₂) by simp [qSize]; omega) (B := B)
      have hm1 := Nat.mul_le_mul_left (40 * qSize φ₁) hst1
      have hm2 := Nat.mul_le_mul_left (40 * qSize φ₂) hst2
      have hsb := stepBound_bin (φ := .and φ₁ φ₂) rfl hb1 hb2
      have he1 := Nat.mul_le_mul_left 10 (show qSize B + qSize T1 + qSize T2 + qSize B1 + qSize B2 + 3 ≤
        stepBound (.and φ₁ φ₂) B by dsimp only [T1, T2, B1, B2]; rw [ht1, ht2]; exact hsb)
      have he2 := Nat.mul_le_mul_left 10 (show qSize B + qSize B1 + qSize B2 + qSize T1 + qSize T2 + 3 ≤
        stepBound (.and φ₁ φ₂) B by dsimp only [T1, T2, B1, B2]; rw [ht1, ht2]; omega)
      have he3 := Nat.mul_le_mul_left 9 (show qSize B + qSize F1 + qSize F2 + qSize B1 + qSize B2 + 3 ≤
        stepBound (.and φ₁ φ₂) B by dsimp only [F1, F2, B1, B2]; rw [hf1, hf2]; exact hsb)
      have he4 := Nat.mul_le_mul_left 9 (show qSize B + qSize B1 + qSize B2 + qSize F1 + qSize F2 + 3 ≤
        stepBound (.and φ₁ φ₂) B by dsimp only [F1, F2, B1, B2]; rw [hf1, hf2]; omega)
      have htot : 40 * qSize (.and φ₁ φ₂) * stepBound (.and φ₁ φ₂) B =
          40 * qSize φ₁ * stepBound (.and φ₁ φ₂) B + 40 * qSize φ₂ * stepBound (.and φ₁ φ₂) B +
          40 * stepBound (.and φ₁ φ₂) B := by
        simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega }

private def pushOrT (b : GDagBuf) {i₁ i₂ : Nat} (B L₁ L₂ R₁ R₂ : QForm)
    (hB : lcQ 0 B = true) (hL₁ : lcQ 0 L₁ = true) (hL₂ : lcQ 0 L₂ = true)
    (hR₁ : lcQ 0 R₁ = true) (hR₂ : lcQ 0 R₂ = true)
    (h₁ : b.Has i₁ [B, L₁] [R₁]) (h₂ : b.Has i₂ [B, L₂] [R₂]) :
    SeqOut b [B, .or L₁ L₂] [.or R₁ R₂]
      (9 * (qSize B + qSize L₁ + qSize L₂ + qSize R₁ + qSize R₂ + 3)) :=
  let s1 := pushWeakenR b h₁ R₂ hR₂ (all_lcQ_2 hB hL₁) (all_lcQ_1 hR₁)
  let s2 := pushExchangeR s1.buf (Δ₁ := []) (Δ₂ := []) R₂ R₁ s1.has
    (all_lcQ_2 hB hL₁) (all_lcQ_2 hR₁ hR₂)
  let s3 := pushOrR s2.buf R₁ R₂ s2.has (all_lcQ_2 hB hL₁) (all_lcQ_1 (by simp [lcQ, hR₁, hR₂]))
  let s4 := pushExchangeL s3.buf (Γ₁ := []) (Γ₂ := []) B L₁ s3.has
    (all_lcQ_2 hL₁ hB) (all_lcQ_1 (by simp [lcQ, hR₁, hR₂]))
  let p14 := s1.pref.trans (s2.pref.trans (s3.pref.trans s4.pref))
  let s5 := pushWeakenR s4.buf (h₂.mono p14) R₁ hR₁ (all_lcQ_2 hB hL₂) (all_lcQ_1 hR₂)
  let s6 := pushOrR s5.buf R₁ R₂ s5.has (all_lcQ_2 hB hL₂) (all_lcQ_1 (by simp [lcQ, hR₁, hR₂]))
  let s7 := pushExchangeL s6.buf (Γ₁ := []) (Γ₂ := []) B L₂ s6.has
    (all_lcQ_2 hL₂ hB) (all_lcQ_1 (by simp [lcQ, hR₁, hR₂]))
  let p57 := s5.pref.trans (s6.pref.trans s7.pref)
  let s8 := pushOrL s7.buf L₁ L₂ (s4.has.mono p57) s7.has
    (all_lcQ_2 (by simp [lcQ, hL₁, hL₂]) hB) (all_lcQ_1 (by simp [lcQ, hR₁, hR₂]))
  let s9 := pushExchangeL s8.buf (Γ₁ := []) (Γ₂ := []) (.or L₁ L₂) B s8.has
    (all_lcQ_2 hB (by simp [lcQ, hL₁, hL₂])) (all_lcQ_1 (by simp [lcQ, hR₁, hR₂]))
  { buf := s9.buf
    idx := s9.idx
    pref := p14.trans (p57.trans (s8.pref.trans s9.pref))
    has := s9.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq; have e3 := s3.size_eq
      have e4 := s4.size_eq; have e5 := s5.size_eq; have e6 := s6.size_eq
      have e7 := s7.size_eq; have e8 := s8.size_eq; have e9 := s9.size_eq
      simp only [seqSize, qListSize, qSize, List.nil_append]
        at e1 e2 e3 e4 e5 e6 e7 e8 e9
      omega }

private def pushOrF (b : GDagBuf) {i₁ i₂ : Nat} (B L₁ L₂ R₁ R₂ : QForm)
    (hB : lcQ 0 B = true) (hL₁ : lcQ 0 L₁ = true) (hL₂ : lcQ 0 L₂ = true)
    (hR₁ : lcQ 0 R₁ = true) (hR₂ : lcQ 0 R₂ = true)
    (h₁ : b.Has i₁ [L₁] [B, R₁]) (h₂ : b.Has i₂ [L₂] [B, R₂]) :
    SeqOut b [.or L₁ L₂] [B, .or R₁ R₂]
      (10 * (qSize B + qSize L₁ + qSize L₂ + qSize R₁ + qSize R₂ + 3)) :=
  let s1 := pushExchangeR b (Δ₁ := []) (Δ₂ := []) B R₁ h₁ (all_lcQ_1 hL₁) (all_lcQ_2 hR₁ hB)
  let s2 := pushWeakenR s1.buf s1.has R₂ hR₂ (all_lcQ_1 hL₁) (all_lcQ_2 hR₁ hB)
  let s3 := pushExchangeR s2.buf (Δ₁ := []) (Δ₂ := [B]) R₂ R₁ s2.has
    (all_lcQ_1 hL₁) (all_lcQ_3 hR₁ hR₂ hB)
  let s4 := pushOrR s3.buf R₁ R₂ s3.has (all_lcQ_1 hL₁) (all_lcQ_2 (by simp [lcQ, hR₁, hR₂]) hB)
  let p14 := s1.pref.trans (s2.pref.trans (s3.pref.trans s4.pref))
  let s5 := pushExchangeR s4.buf (Δ₁ := []) (Δ₂ := []) B R₂ (h₂.mono p14)
    (all_lcQ_1 hL₂) (all_lcQ_2 hR₂ hB)
  let s6 := pushWeakenR s5.buf s5.has R₁ hR₁ (all_lcQ_1 hL₂) (all_lcQ_2 hR₂ hB)
  let s7 := pushOrR s6.buf R₁ R₂ s6.has (all_lcQ_1 hL₂) (all_lcQ_2 (by simp [lcQ, hR₁, hR₂]) hB)
  let p57 := s5.pref.trans (s6.pref.trans s7.pref)
  let s8 := pushOrL s7.buf L₁ L₂ (s4.has.mono p57) s7.has
    (all_lcQ_1 (by simp [lcQ, hL₁, hL₂])) (all_lcQ_2 (by simp [lcQ, hR₁, hR₂]) hB)
  let s9 := pushExchangeR s8.buf (Δ₁ := []) (Δ₂ := []) (.or R₁ R₂) B s8.has
    (all_lcQ_1 (by simp [lcQ, hL₁, hL₂])) (all_lcQ_2 hB (by simp [lcQ, hR₁, hR₂]))
  { buf := s9.buf
    idx := s9.idx
    pref := p14.trans (p57.trans (s8.pref.trans s9.pref))
    has := s9.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq; have e3 := s3.size_eq
      have e4 := s4.size_eq; have e5 := s5.size_eq; have e6 := s6.size_eq
      have e7 := s7.size_eq; have e8 := s8.size_eq; have e9 := s9.size_eq
      simp only [seqSize, qListSize, qSize, List.nil_append]
        at e1 e2 e3 e4 e5 e6 e7 e8 e9
      omega }

private def buildSubstOr (B φ₁ φ₂ : QForm) (hB : lcQ 0 B = true) {b₀ : GDagBuf} (k : Nat)
    (out1 : SubstCongrOut b₀ B φ₁ k) (out2 : SubstCongrOut out1.buf B φ₂ k)
    (hT1 : lcQ 0 (openQ k .top φ₁) = true) (hT2 : lcQ 0 (openQ k .top φ₂) = true)
    (hF1 : lcQ 0 (openQ k .bot φ₁) = true) (hF2 : lcQ 0 (openQ k .bot φ₂) = true)
    (hB1 : lcQ 0 (openQ k B φ₁) = true) (hB2 : lcQ 0 (openQ k B φ₂) = true) :
    SubstCongrOut b₀ B (.or φ₁ φ₂) k :=
  let T1 := openQ k .top φ₁; let T2 := openQ k .top φ₂
  let F1 := openQ k .bot φ₁; let F2 := openQ k .bot φ₂
  let B1 := openQ k B φ₁; let B2 := openQ k B φ₂
  let pTP := pushOrT out2.buf B T1 T2 B1 B2 hB hT1 hT2 hB1 hB2
    (out1.tp.mono out2.pref) out2.tp
  let pTN := pushOrT pTP.buf B B1 B2 T1 T2 hB hB1 hB2 hT1 hT2
    (out1.tn.mono (out2.pref.trans pTP.pref)) (out2.tn.mono pTP.pref)
  let pFP := pushOrF pTN.buf B F1 F2 B1 B2 hB hF1 hF2 hB1 hB2
    (out1.fp.mono (out2.pref.trans (pTP.pref.trans pTN.pref)))
    (out2.fp.mono (pTP.pref.trans pTN.pref))
  let pFN := pushOrF pFP.buf B B1 B2 F1 F2 hB hB1 hB2 hF1 hF2
    (out1.fn.mono (out2.pref.trans (pTP.pref.trans (pTN.pref.trans pFP.pref))))
    (out2.fn.mono (pTP.pref.trans (pTN.pref.trans pFP.pref)))
  let pAll := pTP.pref.trans (pTN.pref.trans (pFP.pref.trans pFN.pref))
  { buf := pFN.buf
    iTP := pTP.idx, iTN := pTN.idx, iFP := pFP.idx, iFN := pFN.idx
    pref := out1.pref.trans (out2.pref.trans pAll)
    tp := pTP.has.mono (pTN.pref.trans (pFP.pref.trans pFN.pref))
    tn := pTN.has.mono (pFP.pref.trans pFN.pref)
    fp := pFP.has.mono pFN.pref
    fn := pFN.has
    size_le := by
      have s1 := out1.size_le; have s2 := out2.size_le
      have e1 := pTP.size_le; have e2 := pTN.size_le
      have e3 := pFP.size_le; have e4 := pFN.size_le
      have ht1 := qSize_openQ_top k φ₁; have ht2 := qSize_openQ_top k φ₂
      have hf1 := qSize_openQ_bot k φ₁; have hf2 := qSize_openQ_bot k φ₂
      have hb1 := qSize_openQ_le k B φ₁; have hb2 := qSize_openQ_le k B φ₂
      have hst1 := stepBound_mono (show qSize φ₁ ≤ qSize (.or φ₁ φ₂) by simp [qSize]; omega) (B := B)
      have hst2 := stepBound_mono (show qSize φ₂ ≤ qSize (.or φ₁ φ₂) by simp [qSize]; omega) (B := B)
      have hm1 := Nat.mul_le_mul_left (40 * qSize φ₁) hst1
      have hm2 := Nat.mul_le_mul_left (40 * qSize φ₂) hst2
      have hsb := stepBound_bin (φ := .or φ₁ φ₂) rfl hb1 hb2
      have he1 := Nat.mul_le_mul_left 9 (show qSize B + qSize T1 + qSize T2 + qSize B1 + qSize B2 + 3 ≤
        stepBound (.or φ₁ φ₂) B by dsimp only [T1, T2, B1, B2]; rw [ht1, ht2]; exact hsb)
      have he2 := Nat.mul_le_mul_left 9 (show qSize B + qSize B1 + qSize B2 + qSize T1 + qSize T2 + 3 ≤
        stepBound (.or φ₁ φ₂) B by dsimp only [T1, T2, B1, B2]; rw [ht1, ht2]; omega)
      have he3 := Nat.mul_le_mul_left 10 (show qSize B + qSize F1 + qSize F2 + qSize B1 + qSize B2 + 3 ≤
        stepBound (.or φ₁ φ₂) B by dsimp only [F1, F2, B1, B2]; rw [hf1, hf2]; exact hsb)
      have he4 := Nat.mul_le_mul_left 10 (show qSize B + qSize B1 + qSize B2 + qSize F1 + qSize F2 + 3 ≤
        stepBound (.or φ₁ φ₂) B by dsimp only [F1, F2, B1, B2]; rw [hf1, hf2]; omega)
      have htot : 40 * qSize (.or φ₁ φ₂) * stepBound (.or φ₁ φ₂) B =
          40 * qSize φ₁ * stepBound (.or φ₁ φ₂) B + 40 * qSize φ₂ * stepBound (.or φ₁ φ₂) B +
          40 * stepBound (.or φ₁ φ₂) B := by
        simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega }

private def pushImpT (b : GDagBuf) {i₁ i₂ : Nat} (B L₁ L₂ R₁ R₂ : QForm)
    (hB : lcQ 0 B = true) (hL₁ : lcQ 0 L₁ = true) (hL₂ : lcQ 0 L₂ = true)
    (hR₁ : lcQ 0 R₁ = true) (hR₂ : lcQ 0 R₂ = true)
    (h₁ : b.Has i₁ [B, R₁] [L₁]) (h₂ : b.Has i₂ [B, L₂] [R₂]) :
    SeqOut b [B, .imp L₁ L₂] [.imp R₁ R₂]
      (10 * (qSize B + qSize L₁ + qSize L₂ + qSize R₁ + qSize R₂ + 3)) :=
  let s1 := pushExchangeL b (Γ₁ := []) (Γ₂ := []) B R₁ h₁ (all_lcQ_2 hR₁ hB) (all_lcQ_1 hL₁)
  let s2 := pushWeakenR s1.buf s1.has R₂ hR₂ (all_lcQ_2 hR₁ hB) (all_lcQ_1 hL₁)
  let s3 := pushExchangeR s2.buf (Δ₁ := []) (Δ₂ := []) R₂ L₁ s2.has
    (all_lcQ_2 hR₁ hB) (all_lcQ_2 hL₁ hR₂)
  let p13 := s1.pref.trans (s2.pref.trans s3.pref)
  let s4 := pushExchangeL s3.buf (Γ₁ := []) (Γ₂ := []) B L₂ (h₂.mono p13)
    (all_lcQ_2 hL₂ hB) (all_lcQ_1 hR₂)
  let s5 := pushWeakenL s4.buf s4.has R₁ hR₁ (all_lcQ_2 hL₂ hB) (all_lcQ_1 hR₂)
  let s6 := pushExchangeL s5.buf (Γ₁ := []) (Γ₂ := [B]) R₁ L₂ s5.has
    (all_lcQ_3 hL₂ hR₁ hB) (all_lcQ_1 hR₂)
  let p46 := s4.pref.trans (s5.pref.trans s6.pref)
  let s7 := pushImpL s6.buf L₁ L₂ (s3.has.mono p46) s6.has
    (all_lcQ_3 (by simp [lcQ, hL₁, hL₂]) hR₁ hB) (all_lcQ_1 hR₂)
  let s8 := pushExchangeL s7.buf (Γ₁ := []) (Γ₂ := [B]) (.imp L₁ L₂) R₁ s7.has
    (all_lcQ_3 hR₁ (by simp [lcQ, hL₁, hL₂]) hB) (all_lcQ_1 hR₂)
  let s9 := pushImpR s8.buf R₁ R₂ s8.has
    (all_lcQ_2 (by simp [lcQ, hL₁, hL₂]) hB) (all_lcQ_1 (by simp [lcQ, hR₁, hR₂]))
  let s10 := pushExchangeL s9.buf (Γ₁ := []) (Γ₂ := []) (.imp L₁ L₂) B s9.has
    (all_lcQ_2 hB (by simp [lcQ, hL₁, hL₂])) (all_lcQ_1 (by simp [lcQ, hR₁, hR₂]))
  { buf := s10.buf
    idx := s10.idx
    pref := p13.trans (p46.trans (s7.pref.trans (s8.pref.trans (s9.pref.trans s10.pref))))
    has := s10.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq; have e3 := s3.size_eq
      have e4 := s4.size_eq; have e5 := s5.size_eq; have e6 := s6.size_eq
      have e7 := s7.size_eq; have e8 := s8.size_eq; have e9 := s9.size_eq
      have e10 := s10.size_eq
      simp only [seqSize, qListSize, qSize, List.nil_append]
        at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
      omega }

private def pushImpF (b : GDagBuf) {i₁ i₂ : Nat} (B L₁ L₂ R₁ R₂ : QForm)
    (hB : lcQ 0 B = true) (hL₁ : lcQ 0 L₁ = true) (hL₂ : lcQ 0 L₂ = true)
    (hR₁ : lcQ 0 R₁ = true) (hR₂ : lcQ 0 R₂ = true)
    (h₁ : b.Has i₁ [R₁] [B, L₁]) (h₂ : b.Has i₂ [L₂] [B, R₂]) :
    SeqOut b [.imp L₁ L₂] [B, .imp R₁ R₂]
      (10 * (qSize B + qSize L₁ + qSize L₂ + qSize R₁ + qSize R₂ + 3)) :=
  let s1 := pushExchangeR b (Δ₁ := []) (Δ₂ := []) B L₁ h₁ (all_lcQ_1 hR₁) (all_lcQ_2 hL₁ hB)
  let s2 := pushWeakenR s1.buf s1.has R₂ hR₂ (all_lcQ_1 hR₁) (all_lcQ_2 hL₁ hB)
  let s3 := pushExchangeR s2.buf (Δ₁ := []) (Δ₂ := [B]) R₂ L₁ s2.has
    (all_lcQ_1 hR₁) (all_lcQ_3 hL₁ hR₂ hB)
  let p13 := s1.pref.trans (s2.pref.trans s3.pref)
  let s4 := pushExchangeR s3.buf (Δ₁ := []) (Δ₂ := []) B R₂ (h₂.mono p13)
    (all_lcQ_1 hL₂) (all_lcQ_2 hR₂ hB)
  let s5 := pushWeakenL s4.buf s4.has R₁ hR₁ (all_lcQ_1 hL₂) (all_lcQ_2 hR₂ hB)
  let s6 := pushExchangeL s5.buf (Γ₁ := []) (Γ₂ := []) R₁ L₂ s5.has
    (all_lcQ_2 hL₂ hR₁) (all_lcQ_2 hR₂ hB)
  let p46 := s4.pref.trans (s5.pref.trans s6.pref)
  let s7 := pushImpL s6.buf L₁ L₂ (s3.has.mono p46) s6.has
    (all_lcQ_2 (by simp [lcQ, hL₁, hL₂]) hR₁) (all_lcQ_2 hR₂ hB)
  let s8 := pushExchangeL s7.buf (Γ₁ := []) (Γ₂ := []) (.imp L₁ L₂) R₁ s7.has
    (all_lcQ_2 hR₁ (by simp [lcQ, hL₁, hL₂])) (all_lcQ_2 hR₂ hB)
  let s9 := pushImpR s8.buf R₁ R₂ s8.has
    (all_lcQ_1 (by simp [lcQ, hL₁, hL₂])) (all_lcQ_2 (by simp [lcQ, hR₁, hR₂]) hB)
  let s10 := pushExchangeR s9.buf (Δ₁ := []) (Δ₂ := []) (.imp R₁ R₂) B s9.has
    (all_lcQ_1 (by simp [lcQ, hL₁, hL₂])) (all_lcQ_2 hB (by simp [lcQ, hR₁, hR₂]))
  { buf := s10.buf
    idx := s10.idx
    pref := p13.trans (p46.trans (s7.pref.trans (s8.pref.trans (s9.pref.trans s10.pref))))
    has := s10.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq; have e3 := s3.size_eq
      have e4 := s4.size_eq; have e5 := s5.size_eq; have e6 := s6.size_eq
      have e7 := s7.size_eq; have e8 := s8.size_eq; have e9 := s9.size_eq
      have e10 := s10.size_eq
      simp only [seqSize, qListSize, qSize, List.nil_append]
        at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
      omega }

private def buildSubstImp (B φ₁ φ₂ : QForm) (hB : lcQ 0 B = true) {b₀ : GDagBuf} (k : Nat)
    (out1 : SubstCongrOut b₀ B φ₁ k) (out2 : SubstCongrOut out1.buf B φ₂ k)
    (hT1 : lcQ 0 (openQ k .top φ₁) = true) (hT2 : lcQ 0 (openQ k .top φ₂) = true)
    (hF1 : lcQ 0 (openQ k .bot φ₁) = true) (hF2 : lcQ 0 (openQ k .bot φ₂) = true)
    (hB1 : lcQ 0 (openQ k B φ₁) = true) (hB2 : lcQ 0 (openQ k B φ₂) = true) :
    SubstCongrOut b₀ B (.imp φ₁ φ₂) k :=
  let T1 := openQ k .top φ₁; let T2 := openQ k .top φ₂
  let F1 := openQ k .bot φ₁; let F2 := openQ k .bot φ₂
  let B1 := openQ k B φ₁; let B2 := openQ k B φ₂
  let pTP := pushImpT out2.buf B T1 T2 B1 B2 hB hT1 hT2 hB1 hB2
    (out1.tn.mono out2.pref) out2.tp
  let pTN := pushImpT pTP.buf B B1 B2 T1 T2 hB hB1 hB2 hT1 hT2
    (out1.tp.mono (out2.pref.trans pTP.pref)) (out2.tn.mono pTP.pref)
  let pFP := pushImpF pTN.buf B F1 F2 B1 B2 hB hF1 hF2 hB1 hB2
    (out1.fn.mono (out2.pref.trans (pTP.pref.trans pTN.pref)))
    (out2.fp.mono (pTP.pref.trans pTN.pref))
  let pFN := pushImpF pFP.buf B B1 B2 F1 F2 hB hB1 hB2 hF1 hF2
    (out1.fp.mono (out2.pref.trans (pTP.pref.trans (pTN.pref.trans pFP.pref))))
    (out2.fn.mono (pTP.pref.trans (pTN.pref.trans pFP.pref)))
  let pAll := pTP.pref.trans (pTN.pref.trans (pFP.pref.trans pFN.pref))
  { buf := pFN.buf
    iTP := pTP.idx, iTN := pTN.idx, iFP := pFP.idx, iFN := pFN.idx
    pref := out1.pref.trans (out2.pref.trans pAll)
    tp := pTP.has.mono (pTN.pref.trans (pFP.pref.trans pFN.pref))
    tn := pTN.has.mono (pFP.pref.trans pFN.pref)
    fp := pFP.has.mono pFN.pref
    fn := pFN.has
    size_le := by
      have s1 := out1.size_le; have s2 := out2.size_le
      have e1 := pTP.size_le; have e2 := pTN.size_le
      have e3 := pFP.size_le; have e4 := pFN.size_le
      have ht1 := qSize_openQ_top k φ₁; have ht2 := qSize_openQ_top k φ₂
      have hf1 := qSize_openQ_bot k φ₁; have hf2 := qSize_openQ_bot k φ₂
      have hb1 := qSize_openQ_le k B φ₁; have hb2 := qSize_openQ_le k B φ₂
      have hst1 := stepBound_mono (show qSize φ₁ ≤ qSize (.imp φ₁ φ₂) by simp [qSize]; omega) (B := B)
      have hst2 := stepBound_mono (show qSize φ₂ ≤ qSize (.imp φ₁ φ₂) by simp [qSize]; omega) (B := B)
      have hm1 := Nat.mul_le_mul_left (40 * qSize φ₁) hst1
      have hm2 := Nat.mul_le_mul_left (40 * qSize φ₂) hst2
      have hsb := stepBound_bin (φ := .imp φ₁ φ₂) rfl hb1 hb2
      have he1 := Nat.mul_le_mul_left 10 (show qSize B + qSize T1 + qSize T2 + qSize B1 + qSize B2 + 3 ≤
        stepBound (.imp φ₁ φ₂) B by dsimp only [T1, T2, B1, B2]; rw [ht1, ht2]; exact hsb)
      have he2 := Nat.mul_le_mul_left 10 (show qSize B + qSize B1 + qSize B2 + qSize T1 + qSize T2 + 3 ≤
        stepBound (.imp φ₁ φ₂) B by dsimp only [T1, T2, B1, B2]; rw [ht1, ht2]; omega)
      have he3 := Nat.mul_le_mul_left 10 (show qSize B + qSize F1 + qSize F2 + qSize B1 + qSize B2 + 3 ≤
        stepBound (.imp φ₁ φ₂) B by dsimp only [F1, F2, B1, B2]; rw [hf1, hf2]; exact hsb)
      have he4 := Nat.mul_le_mul_left 10 (show qSize B + qSize B1 + qSize B2 + qSize F1 + qSize F2 + 3 ≤
        stepBound (.imp φ₁ φ₂) B by dsimp only [F1, F2, B1, B2]; rw [hf1, hf2]; omega)
      have htot : 40 * qSize (.imp φ₁ φ₂) * stepBound (.imp φ₁ φ₂) B =
          40 * qSize φ₁ * stepBound (.imp φ₁ φ₂) B + 40 * qSize φ₂ * stepBound (.imp φ₁ φ₂) B +
          40 * stepBound (.imp φ₁ φ₂) B := by
        simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega }

private theorem fresh_q_2_1 {q : Nat} {A B C : QForm}
    (hA : usesVarQ q A = false) (hB : usesVarQ q B = false) (hC : usesVarQ q C = false) :
    freshForSeq q [A, B] [] C = true := by
  simp [freshForSeq, hA, hB, hC]

private theorem fresh_q_1_1_1 {q : Nat} {A B C : QForm}
    (hA : usesVarQ q A = false) (hB : usesVarQ q B = false) (hC : usesVarQ q C = false) :
    freshForSeq q [A] [B] C = true := by
  simp [freshForSeq, hA, hB, hC]

private theorem fresh_q_0_2 {q : Nat} {A B C : QForm}
    (hA : usesVarQ q A = false) (hB : usesVarQ q B = false) (hC : usesVarQ q C = false) :
    freshForSeq q [] [A, B] C = true := by
  simp [freshForSeq, hA, hB, hC]

private def pushAllT (b : GDagBuf) {i : Nat} (B L R : QForm) (q : Nat)
    (hB : lcQ 0 B = true) (hL : lcQ 1 L = true) (hR : lcQ 1 R = true)
    (hqB : usesVarQ q B = false) (hqL : usesVarQ q L = false) (hqR : usesVarQ q R = false)
    (h : b.Has i [B, openQ 0 (.fvar q) L] [openQ 0 (.fvar q) R]) :
    SeqOut b [B, .all L] [.all R] (4 * (qSize B + qSize L + qSize R + 3)) :=
  let hL0 : lcQ 0 (openQ 0 (.fvar q) L) = true := lcQ_openQ rfl 0 L hL
  let hR0 : lcQ 0 (openQ 0 (.fvar q) R) = true := lcQ_openQ rfl 0 R hR
  let hAllL : lcQ 0 (.all L) = true := hL
  let hqAllL : usesVarQ q (.all L) = false := hqL
  let s1 := pushExchangeL b (Γ₁ := []) (Γ₂ := []) B (openQ 0 (.fvar q) L) h
    (all_lcQ_2 hL0 hB) (all_lcQ_1 hR0)
  let s2 := pushAllL s1.buf L (.fvar q) rfl s1.has (all_lcQ_2 hAllL hB) (all_lcQ_1 hR0)
  let s3 := pushExchangeL s2.buf (Γ₁ := []) (Γ₂ := []) (.all L) B s2.has
    (all_lcQ_2 hB hAllL) (all_lcQ_1 hR0)
  let s4 := pushAllR s3.buf R q (fresh_q_2_1 hqB hqAllL hqR) s3.has
    (all_lcQ_2 hB hAllL) (all_lcQ_1 hR)
  { buf := s4.buf
    idx := s4.idx
    pref := s1.pref.trans (s2.pref.trans (s3.pref.trans s4.pref))
    has := s4.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq
      have e3 := s3.size_eq; have e4 := s4.size_eq
      simp only [seqSize, qListSize, qSize, qSize_openQ_fvar, List.nil_append] at e1 e2 e3 e4
      omega }

private def pushAllF (b : GDagBuf) {i : Nat} (B L R : QForm) (q : Nat)
    (hB : lcQ 0 B = true) (hL : lcQ 1 L = true) (hR : lcQ 1 R = true)
    (hqB : usesVarQ q B = false) (hqL : usesVarQ q L = false) (hqR : usesVarQ q R = false)
    (h : b.Has i [openQ 0 (.fvar q) L] [B, openQ 0 (.fvar q) R]) :
    SeqOut b [.all L] [B, .all R] (4 * (qSize B + qSize L + qSize R + 3)) :=
  let hL0 : lcQ 0 (openQ 0 (.fvar q) L) = true := lcQ_openQ rfl 0 L hL
  let hR0 : lcQ 0 (openQ 0 (.fvar q) R) = true := lcQ_openQ rfl 0 R hR
  let hAllL : lcQ 0 (.all L) = true := hL
  let hAllR : lcQ 0 (.all R) = true := hR
  let hqAllL : usesVarQ q (.all L) = false := hqL
  let s1 := pushAllL b L (.fvar q) rfl h (all_lcQ_1 hAllL) (all_lcQ_2 hB hR0)
  let s2 := pushExchangeR s1.buf (Δ₁ := []) (Δ₂ := []) B (openQ 0 (.fvar q) R) s1.has
    (all_lcQ_1 hAllL) (all_lcQ_2 hR0 hB)
  let s3 := pushAllR s2.buf R q (fresh_q_1_1_1 hqAllL hqB hqR) s2.has
    (all_lcQ_1 hAllL) (all_lcQ_2 hAllR hB)
  let s4 := pushExchangeR s3.buf (Δ₁ := []) (Δ₂ := []) (.all R) B s3.has
    (all_lcQ_1 hAllL) (all_lcQ_2 hB hAllR)
  { buf := s4.buf
    idx := s4.idx
    pref := s1.pref.trans (s2.pref.trans (s3.pref.trans s4.pref))
    has := s4.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq
      have e3 := s3.size_eq; have e4 := s4.size_eq
      simp only [seqSize, qListSize, qSize, qSize_openQ_fvar, List.nil_append] at e1 e2 e3 e4
      omega }

private def pushExT (b : GDagBuf) {i : Nat} (B L R : QForm) (q : Nat)
    (hB : lcQ 0 B = true) (hL : lcQ 1 L = true) (hR : lcQ 1 R = true)
    (hqB : usesVarQ q B = false) (hqL : usesVarQ q L = false) (hqR : usesVarQ q R = false)
    (h : b.Has i [B, openQ 0 (.fvar q) L] [openQ 0 (.fvar q) R]) :
    SeqOut b [B, .ex L] [.ex R] (4 * (qSize B + qSize L + qSize R + 3)) :=
  let hL0 : lcQ 0 (openQ 0 (.fvar q) L) = true := lcQ_openQ rfl 0 L hL
  let hR0 : lcQ 0 (openQ 0 (.fvar q) R) = true := lcQ_openQ rfl 0 R hR
  let hExL : lcQ 0 (.ex L) = true := hL
  let hExR : lcQ 0 (.ex R) = true := hR
  let hqExR : usesVarQ q (.ex R) = false := hqR
  let s1 := pushExR b R (.fvar q) rfl h (all_lcQ_2 hB hL0) (all_lcQ_1 hExR)
  let s2 := pushExchangeL s1.buf (Γ₁ := []) (Γ₂ := []) B (openQ 0 (.fvar q) L) s1.has
    (all_lcQ_2 hL0 hB) (all_lcQ_1 hExR)
  let s3 := pushExL s2.buf L q (fresh_q_1_1_1 hqB hqExR hqL) s2.has
    (all_lcQ_2 hExL hB) (all_lcQ_1 hExR)
  let s4 := pushExchangeL s3.buf (Γ₁ := []) (Γ₂ := []) (.ex L) B s3.has
    (all_lcQ_2 hB hExL) (all_lcQ_1 hExR)
  { buf := s4.buf
    idx := s4.idx
    pref := s1.pref.trans (s2.pref.trans (s3.pref.trans s4.pref))
    has := s4.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq
      have e3 := s3.size_eq; have e4 := s4.size_eq
      simp only [seqSize, qListSize, qSize, qSize_openQ_fvar, List.nil_append] at e1 e2 e3 e4
      omega }

private def pushExF (b : GDagBuf) {i : Nat} (B L R : QForm) (q : Nat)
    (hB : lcQ 0 B = true) (hL : lcQ 1 L = true) (hR : lcQ 1 R = true)
    (hqB : usesVarQ q B = false) (hqL : usesVarQ q L = false) (hqR : usesVarQ q R = false)
    (h : b.Has i [openQ 0 (.fvar q) L] [B, openQ 0 (.fvar q) R]) :
    SeqOut b [.ex L] [B, .ex R] (4 * (qSize B + qSize L + qSize R + 3)) :=
  let hL0 : lcQ 0 (openQ 0 (.fvar q) L) = true := lcQ_openQ rfl 0 L hL
  let hR0 : lcQ 0 (openQ 0 (.fvar q) R) = true := lcQ_openQ rfl 0 R hR
  let hExL : lcQ 0 (.ex L) = true := hL
  let hExR : lcQ 0 (.ex R) = true := hR
  let hqExR : usesVarQ q (.ex R) = false := hqR
  let s1 := pushExchangeR b (Δ₁ := []) (Δ₂ := []) B (openQ 0 (.fvar q) R) h
    (all_lcQ_1 hL0) (all_lcQ_2 hR0 hB)
  let s2 := pushExR s1.buf R (.fvar q) rfl s1.has (all_lcQ_1 hL0) (all_lcQ_2 hExR hB)
  let s3 := pushExL s2.buf L q (fresh_q_0_2 hqExR hqB hqL) s2.has
    (all_lcQ_1 hExL) (all_lcQ_2 hExR hB)
  let s4 := pushExchangeR s3.buf (Δ₁ := []) (Δ₂ := []) (.ex R) B s3.has
    (all_lcQ_1 hExL) (all_lcQ_2 hB hExR)
  { buf := s4.buf
    idx := s4.idx
    pref := s1.pref.trans (s2.pref.trans (s3.pref.trans s4.pref))
    has := s4.has
    size_le := by
      have e1 := s1.size_eq; have e2 := s2.size_eq
      have e3 := s3.size_eq; have e4 := s4.size_eq
      simp only [seqSize, qListSize, qSize, qSize_openQ_fvar, List.nil_append] at e1 e2 e3 e4
      omega }

private def buildSubstAll (B body : QForm) (hB : lcQ 0 B = true) {b₀ : GDagBuf} (k q : Nat)
    (out : SubstCongrOut b₀ B (openQ 0 (.fvar q) body) (k + 1))
    (hqB : usesVarQ q B = false) (hqBody : usesVarQ q body = false)
    (hT : lcQ 1 (openQ (k + 1) .top body) = true) : SubstCongrOut b₀ B (.all body) k :=
  let Tb := openQ (k + 1) .top body
  let Fb := openQ (k + 1) .bot body
  let Bb := openQ (k + 1) B body
  have hF1 : lcQ 1 Fb = true := by
    simpa only [Nat.add_comm 1 k] using lcQ_openQ_of_top rfl 1 k body hT
  have hB1 : lcQ 1 Bb = true := by
    simpa only [Nat.add_comm 1 k] using lcQ_openQ_of_top hB 1 k body hT
  have hqT : usesVarQ q Tb = false := usesVarQ_openQ_false rfl (k + 1) body hqBody
  have hqF : usesVarQ q Fb = false := usesVarQ_openQ_false rfl (k + 1) body hqBody
  have hqBb : usesVarQ q Bb = false := usesVarQ_openQ_false hqB (k + 1) body hqBody
  have hCT : openQ (k + 1) .top (openQ 0 (.fvar q) body) = openQ 0 (.fvar q) Tb :=
    openQ_comm (Nat.succ_ne_zero k) rfl rfl body
  have hCF : openQ (k + 1) .bot (openQ 0 (.fvar q) body) = openQ 0 (.fvar q) Fb :=
    openQ_comm (Nat.succ_ne_zero k) rfl rfl body
  have hCB : openQ (k + 1) B (openQ 0 (.fvar q) body) = openQ 0 (.fvar q) Bb :=
    openQ_comm (Nat.succ_ne_zero k) hB rfl body
  let pTP := pushAllT out.buf B Tb Bb q hB hT hB1 hqB hqT hqBb
    (has_rw (congrArg (fun x => [B, x]) hCT) (congrArg (fun x => [x]) hCB) out.tp)
  let pTN := pushAllT pTP.buf B Bb Tb q hB hB1 hT hqB hqBb hqT
    (has_rw (congrArg (fun x => [B, x]) hCB) (congrArg (fun x => [x]) hCT) (out.tn.mono pTP.pref))
  let pFP := pushAllF pTN.buf B Fb Bb q hB hF1 hB1 hqB hqF hqBb
    (has_rw (congrArg (fun x => [x]) hCF) (congrArg (fun x => [B, x]) hCB)
      (out.fp.mono (pTP.pref.trans pTN.pref)))
  let pFN := pushAllF pFP.buf B Bb Fb q hB hB1 hF1 hqB hqBb hqF
    (has_rw (congrArg (fun x => [x]) hCB) (congrArg (fun x => [B, x]) hCF)
      (out.fn.mono (pTP.pref.trans (pTN.pref.trans pFP.pref))))
  let pAll := pTP.pref.trans (pTN.pref.trans (pFP.pref.trans pFN.pref))
  { buf := pFN.buf
    iTP := pTP.idx, iTN := pTN.idx, iFP := pFP.idx, iFN := pFN.idx
    pref := out.pref.trans pAll
    tp := pTP.has.mono (pTN.pref.trans (pFP.pref.trans pFN.pref))
    tn := pTN.has.mono (pFP.pref.trans pFN.pref)
    fp := pFP.has.mono pFN.pref
    fn := pFN.has
    size_le := by
      have s0 := out.size_le
      have e1 := pTP.size_le; have e2 := pTN.size_le
      have e3 := pFP.size_le; have e4 := pFN.size_le
      have hqf := qSize_openQ_fvar 0 q body
      have ht := qSize_openQ_top (k + 1) body
      have hf := qSize_openQ_bot (k + 1) body
      have hb := qSize_openQ_le (k + 1) B body
      have hst : stepBound (openQ 0 (.fvar q) body) B ≤ stepBound (.all body) B :=
        stepBound_mono (by simp only [hqf, qSize]; omega)
      have hm := Nat.mul_le_mul_left (40 * qSize (openQ 0 (.fvar q) body)) hst
      have hsu := stepBound_unary (φ := .all body) rfl hb
      have he1 := Nat.mul_le_mul_left 4 (show qSize B + qSize Tb + qSize Bb + 3 ≤
        stepBound (.all body) B by dsimp only [Tb, Bb]; rw [ht]; exact hsu)
      have he2 := Nat.mul_le_mul_left 4 (show qSize B + qSize Bb + qSize Tb + 3 ≤
        stepBound (.all body) B by dsimp only [Tb, Bb]; rw [ht]; omega)
      have he3 := Nat.mul_le_mul_left 4 (show qSize B + qSize Fb + qSize Bb + 3 ≤
        stepBound (.all body) B by dsimp only [Fb, Bb]; rw [hf]; exact hsu)
      have he4 := Nat.mul_le_mul_left 4 (show qSize B + qSize Bb + qSize Fb + 3 ≤
        stepBound (.all body) B by dsimp only [Fb, Bb]; rw [hf]; omega)
      have htot : 40 * qSize (.all body) * stepBound (.all body) B =
          40 * qSize body * stepBound (.all body) B + 40 * stepBound (.all body) B := by
        simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      rw [hqf] at s0 hm
      omega }

private def buildSubstEx (B body : QForm) (hB : lcQ 0 B = true) {b₀ : GDagBuf} (k q : Nat)
    (out : SubstCongrOut b₀ B (openQ 0 (.fvar q) body) (k + 1))
    (hqB : usesVarQ q B = false) (hqBody : usesVarQ q body = false)
    (hT : lcQ 1 (openQ (k + 1) .top body) = true) : SubstCongrOut b₀ B (.ex body) k :=
  let Tb := openQ (k + 1) .top body
  let Fb := openQ (k + 1) .bot body
  let Bb := openQ (k + 1) B body
  have hF1 : lcQ 1 Fb = true := by
    simpa only [Nat.add_comm 1 k] using lcQ_openQ_of_top rfl 1 k body hT
  have hB1 : lcQ 1 Bb = true := by
    simpa only [Nat.add_comm 1 k] using lcQ_openQ_of_top hB 1 k body hT
  have hqT : usesVarQ q Tb = false := usesVarQ_openQ_false rfl (k + 1) body hqBody
  have hqF : usesVarQ q Fb = false := usesVarQ_openQ_false rfl (k + 1) body hqBody
  have hqBb : usesVarQ q Bb = false := usesVarQ_openQ_false hqB (k + 1) body hqBody
  have hCT : openQ (k + 1) .top (openQ 0 (.fvar q) body) = openQ 0 (.fvar q) Tb :=
    openQ_comm (Nat.succ_ne_zero k) rfl rfl body
  have hCF : openQ (k + 1) .bot (openQ 0 (.fvar q) body) = openQ 0 (.fvar q) Fb :=
    openQ_comm (Nat.succ_ne_zero k) rfl rfl body
  have hCB : openQ (k + 1) B (openQ 0 (.fvar q) body) = openQ 0 (.fvar q) Bb :=
    openQ_comm (Nat.succ_ne_zero k) hB rfl body
  let pTP := pushExT out.buf B Tb Bb q hB hT hB1 hqB hqT hqBb
    (has_rw (congrArg (fun x => [B, x]) hCT) (congrArg (fun x => [x]) hCB) out.tp)
  let pTN := pushExT pTP.buf B Bb Tb q hB hB1 hT hqB hqBb hqT
    (has_rw (congrArg (fun x => [B, x]) hCB) (congrArg (fun x => [x]) hCT) (out.tn.mono pTP.pref))
  let pFP := pushExF pTN.buf B Fb Bb q hB hF1 hB1 hqB hqF hqBb
    (has_rw (congrArg (fun x => [x]) hCF) (congrArg (fun x => [B, x]) hCB)
      (out.fp.mono (pTP.pref.trans pTN.pref)))
  let pFN := pushExF pFP.buf B Bb Fb q hB hB1 hF1 hqB hqBb hqF
    (has_rw (congrArg (fun x => [x]) hCB) (congrArg (fun x => [B, x]) hCF)
      (out.fn.mono (pTP.pref.trans (pTN.pref.trans pFP.pref))))
  let pAll := pTP.pref.trans (pTN.pref.trans (pFP.pref.trans pFN.pref))
  { buf := pFN.buf
    iTP := pTP.idx, iTN := pTN.idx, iFP := pFP.idx, iFN := pFN.idx
    pref := out.pref.trans pAll
    tp := pTP.has.mono (pTN.pref.trans (pFP.pref.trans pFN.pref))
    tn := pTN.has.mono (pFP.pref.trans pFN.pref)
    fp := pFP.has.mono pFN.pref
    fn := pFN.has
    size_le := by
      have s0 := out.size_le
      have e1 := pTP.size_le; have e2 := pTN.size_le
      have e3 := pFP.size_le; have e4 := pFN.size_le
      have hqf := qSize_openQ_fvar 0 q body
      have ht := qSize_openQ_top (k + 1) body
      have hf := qSize_openQ_bot (k + 1) body
      have hb := qSize_openQ_le (k + 1) B body
      have hst : stepBound (openQ 0 (.fvar q) body) B ≤ stepBound (.ex body) B :=
        stepBound_mono (by simp only [hqf, qSize]; omega)
      have hm := Nat.mul_le_mul_left (40 * qSize (openQ 0 (.fvar q) body)) hst
      have hsu := stepBound_unary (φ := .ex body) rfl hb
      have he1 := Nat.mul_le_mul_left 4 (show qSize B + qSize Tb + qSize Bb + 3 ≤
        stepBound (.ex body) B by dsimp only [Tb, Bb]; rw [ht]; exact hsu)
      have he2 := Nat.mul_le_mul_left 4 (show qSize B + qSize Bb + qSize Tb + 3 ≤
        stepBound (.ex body) B by dsimp only [Tb, Bb]; rw [ht]; omega)
      have he3 := Nat.mul_le_mul_left 4 (show qSize B + qSize Fb + qSize Bb + 3 ≤
        stepBound (.ex body) B by dsimp only [Fb, Bb]; rw [hf]; exact hsu)
      have he4 := Nat.mul_le_mul_left 4 (show qSize B + qSize Bb + qSize Fb + 3 ≤
        stepBound (.ex body) B by dsimp only [Fb, Bb]; rw [hf]; omega)
      have htot : 40 * qSize (.ex body) * stepBound (.ex body) B =
          40 * qSize body * stepBound (.ex body) B + 40 * stepBound (.ex body) B := by
        simp only [qSize, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      rw [hqf] at s0 hm
      omega }

private def substCongrGo (B : QForm) (hB : lcQ 0 B = true) (b₀ : GDagBuf) :
    (k : Nat) → (φ : QForm) → lcQ 0 (openQ k .top φ) = true → SubstCongrOut b₀ B φ k
  | _, .bot, _ => buildSubstLeaf B .bot hB b₀ _ rfl rfl rfl rfl
  | _, .top, _ => buildSubstLeaf B .top hB b₀ _ rfl rfl rfl rfl
  | _, .fvar v, _ => buildSubstLeaf B (.fvar v) hB b₀ _ rfl rfl rfl rfl
  | k, .bvar m, h =>
      if hm : m = k then
        hm ▸ buildSubstBVarHit B hB b₀ k
      else
        have hlc : lcQ 0 (.bvar m) = true := by
          simpa only [openQ, hm, ↓reduceIte] using h
        buildSubstLeaf B (.bvar m) hB b₀ k
          (by simp [openQ, hm]) (by simp [openQ, hm]) (by simp [openQ, hm]) hlc
  | k, .neg ψ, h =>
      have out := substCongrGo B hB b₀ k ψ h
      have hF := by simpa only [Nat.add_zero] using lcQ_openQ_of_top rfl 0 k ψ h
      have hOb := by simpa only [Nat.add_zero] using lcQ_openQ_of_top hB 0 k ψ h
      buildSubstNeg B ψ hB k out h hF hOb
  | k, .and φ₁ φ₂, h =>
      have h' : lcQ 0 (openQ k .top φ₁) = true ∧ lcQ 0 (openQ k .top φ₂) = true := by
        simpa only [openQ, lcQ, Bool.and_eq_true] using h
      let out1 := substCongrGo B hB b₀ k φ₁ h'.1
      let out2 := substCongrGo B hB out1.buf k φ₂ h'.2
      have hF1 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top rfl 0 k φ₁ h'.1
      have hF2 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top rfl 0 k φ₂ h'.2
      have hB1 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top hB 0 k φ₁ h'.1
      have hB2 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top hB 0 k φ₂ h'.2
      buildSubstAnd B φ₁ φ₂ hB k out1 out2 h'.1 h'.2 hF1 hF2 hB1 hB2
  | k, .or φ₁ φ₂, h =>
      have h' : lcQ 0 (openQ k .top φ₁) = true ∧ lcQ 0 (openQ k .top φ₂) = true := by
        simpa only [openQ, lcQ, Bool.and_eq_true] using h
      let out1 := substCongrGo B hB b₀ k φ₁ h'.1
      let out2 := substCongrGo B hB out1.buf k φ₂ h'.2
      have hF1 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top rfl 0 k φ₁ h'.1
      have hF2 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top rfl 0 k φ₂ h'.2
      have hB1 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top hB 0 k φ₁ h'.1
      have hB2 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top hB 0 k φ₂ h'.2
      buildSubstOr B φ₁ φ₂ hB k out1 out2 h'.1 h'.2 hF1 hF2 hB1 hB2
  | k, .imp φ₁ φ₂, h =>
      have h' : lcQ 0 (openQ k .top φ₁) = true ∧ lcQ 0 (openQ k .top φ₂) = true := by
        simpa only [openQ, lcQ, Bool.and_eq_true] using h
      let out1 := substCongrGo B hB b₀ k φ₁ h'.1
      let out2 := substCongrGo B hB out1.buf k φ₂ h'.2
      have hF1 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top rfl 0 k φ₁ h'.1
      have hF2 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top rfl 0 k φ₂ h'.2
      have hB1 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top hB 0 k φ₁ h'.1
      have hB2 := by simpa only [Nat.add_zero] using lcQ_openQ_of_top hB 0 k φ₂ h'.2
      buildSubstImp B φ₁ φ₂ hB k out1 out2 h'.1 h'.2 hF1 hF2 hB1 hB2
  | k, .all body, h =>
      let q := max (maxFreeQ B) (maxFreeQ body)
      have hT : lcQ 1 (openQ (k + 1) .top body) = true := h
      have hComm : openQ (k + 1) .top (openQ 0 (.fvar q) body) =
          openQ 0 (.fvar q) (openQ (k + 1) .top body) :=
        openQ_comm (Nat.succ_ne_zero k) rfl rfl body
      have hSub : lcQ 0 (openQ (k + 1) .top (openQ 0 (.fvar q) body)) = true := by
        rw [hComm]; exact lcQ_openQ rfl 0 (openQ (k + 1) .top body) hT
      have hqB : usesVarQ q B = false := usesVarQ_false_of_maxFreeQ_le B (Nat.le_max_left _ _)
      have hqBody : usesVarQ q body = false :=
        usesVarQ_false_of_maxFreeQ_le body (Nat.le_max_right _ _)
      have out := substCongrGo B hB b₀ (k + 1) (openQ 0 (.fvar q) body) hSub
      buildSubstAll B body hB k q out hqB hqBody hT
  | k, .ex body, h =>
      let q := max (maxFreeQ B) (maxFreeQ body)
      have hT : lcQ 1 (openQ (k + 1) .top body) = true := h
      have hComm : openQ (k + 1) .top (openQ 0 (.fvar q) body) =
          openQ 0 (.fvar q) (openQ (k + 1) .top body) :=
        openQ_comm (Nat.succ_ne_zero k) rfl rfl body
      have hSub : lcQ 0 (openQ (k + 1) .top (openQ 0 (.fvar q) body)) = true := by
        rw [hComm]; exact lcQ_openQ rfl 0 (openQ (k + 1) .top body) hT
      have hqB : usesVarQ q B = false := usesVarQ_false_of_maxFreeQ_le B (Nat.le_max_left _ _)
      have hqBody : usesVarQ q body = false :=
        usesVarQ_false_of_maxFreeQ_le body (Nat.le_max_right _ _)
      have out := substCongrGo B hB b₀ (k + 1) (openQ 0 (.fvar q) body) hSub
      buildSubstEx B body hB k q out hqB hqBody hT
termination_by _ φ _ => qSize φ
decreasing_by
  all_goals (simp only [qSize, qSize_openQ_fvar]; omega)

private def buildAllLQBFBuf (A B : QForm) (hB : lcQ 0 B = true) (hA : lcQ 1 A = true) :
    SeqOut GDagBuf.empty [.all A] [openQ 0 B A] (520 * qSize A * qSize A * qSize B) :=
  let hTop : lcQ 0 (openQ 0 .top A) = true := lcQ_openQ rfl 0 A hA
  let hBot : lcQ 0 (openQ 0 .bot A) = true := lcQ_openQ rfl 0 A hA
  let hOb : lcQ 0 (openQ 0 B A) = true := lcQ_openQ hB 0 A hA
  let out := substCongrGo B hB GDagBuf.empty 0 A hTop
  let s1 := pushExchangeL out.buf (Γ₁ := []) (Γ₂ := []) B (openQ 0 .top A) out.tp
    (all_lcQ_2 hTop hB) (all_lcQ_1 hOb)
  let s2 := pushAllL s1.buf A .top rfl s1.has (all_lcQ_2 hA hB) (all_lcQ_1 hOb)
  let s3 := pushExchangeL s2.buf (Γ₁ := []) (Γ₂ := []) (.all A) B s2.has
    (all_lcQ_2 hB hA) (all_lcQ_1 hOb)
  let p13 := s1.pref.trans (s2.pref.trans s3.pref)
  let s4 := pushAllL s3.buf A .bot rfl (out.fp.mono p13) (all_lcQ_1 hA) (all_lcQ_2 hB hOb)
  let s5 := pushCut s4.buf B hB s4.has (s3.has.mono s4.pref) (all_lcQ_1 hA) (all_lcQ_1 hOb)
  { buf := s5.buf
    idx := s5.idx
    pref := out.pref.trans (p13.trans (s4.pref.trans s5.pref))
    has := s5.has
    size_le := by
      have s0 := out.size_le
      have e1 := s1.size_eq; have e2 := s2.size_eq; have e3 := s3.size_eq
      have e4 := s4.size_eq; have e5 := s5.size_eq
      have ht := qSize_openQ_top 0 A; have hf := qSize_openQ_bot 0 A
      have hb := qSize_openQ_le 0 B A
      have hA1 := qSize_pos A; have hB1 := qSize_pos B
      simp only [seqSize, qListSize, qSize, List.nil_append] at e1 e2 e3 e4 e5
      rw [ht] at e1
      have hmAB : qSize A ≤ qSize A * qSize B := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (qSize A) hB1
      have hmB : qSize B ≤ qSize A * qSize B := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (qSize B) hA1
      have hst : stepBound A B ≤ 12 * (qSize A * qSize B) := by
        simp only [stepBound]; omega
      have h40 := Nat.mul_le_mul_left (40 * qSize A) hst
      set P := qSize A * qSize A * qSize B
      have h412 : 40 * 12 = 480 := rfl
      have h480 : 40 * qSize A * (12 * (qSize A * qSize B)) = 480 * P := by
        dsimp only [P]
        rw [Nat.mul_assoc 40, Nat.mul_left_comm (qSize A) 12, ← Nat.mul_assoc 40 12, h412]
        simp only [Nat.mul_assoc]
      have hsq : qSize A * qSize B ≤ P := by
        dsimp only [P]
        rw [Nat.mul_assoc]
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (qSize A * qSize B) hA1
      have hq1 : 1 ≤ P := by dsimp only [P]; exact Nat.mul_pos (Nat.mul_pos hA1 hA1) hB1
      have hA2 : qSize A ≤ P := Nat.le_trans hmAB hsq
      have hB2 : qSize B ≤ P := Nat.le_trans hmB hsq
      have h5 : 5 * (qSize A + qSize (openQ 0 B A) + qSize B + 3) ≤ 30 * P := by omega
      have h520 : 480 * P + 30 * P ≤ 520 * qSize A * qSize A * qSize B := by
        dsimp only [P]; simp only [Nat.mul_assoc]; omega
      omega }

private def buildExRQBFBuf (A B : QForm) (hB : lcQ 0 B = true) (hA : lcQ 1 A = true) :
    SeqOut GDagBuf.empty [openQ 0 B A] [.ex A] (520 * qSize A * qSize A * qSize B) :=
  let hTop : lcQ 0 (openQ 0 .top A) = true := lcQ_openQ rfl 0 A hA
  let hBot : lcQ 0 (openQ 0 .bot A) = true := lcQ_openQ rfl 0 A hA
  let hOb : lcQ 0 (openQ 0 B A) = true := lcQ_openQ hB 0 A hA
  let out := substCongrGo B hB GDagBuf.empty 0 A hTop
  let s1 := pushExR out.buf A .top rfl out.tn (all_lcQ_2 hB hOb) (all_lcQ_1 hA)
  let s2 := pushExchangeR s1.buf (Δ₁ := []) (Δ₂ := []) B (openQ 0 .bot A) (out.fn.mono s1.pref)
    (all_lcQ_1 hOb) (all_lcQ_2 hBot hB)
  let s3 := pushExR s2.buf A .bot rfl s2.has (all_lcQ_1 hOb) (all_lcQ_2 hA hB)
  let s4 := pushExchangeR s3.buf (Δ₁ := []) (Δ₂ := []) (.ex A) B s3.has
    (all_lcQ_1 hOb) (all_lcQ_2 hB hA)
  let p24 := s2.pref.trans (s3.pref.trans s4.pref)
  let s5 := pushCut s4.buf B hB s4.has (s1.has.mono p24) (all_lcQ_1 hOb) (all_lcQ_1 hA)
  { buf := s5.buf
    idx := s5.idx
    pref := out.pref.trans (s1.pref.trans (p24.trans s5.pref))
    has := s5.has
    size_le := by
      have s0 := out.size_le
      have e1 := s1.size_eq; have e2 := s2.size_eq; have e3 := s3.size_eq
      have e4 := s4.size_eq; have e5 := s5.size_eq
      have hf := qSize_openQ_bot 0 A
      have hb := qSize_openQ_le 0 B A
      have hA1 := qSize_pos A; have hB1 := qSize_pos B
      simp only [seqSize, qListSize, qSize, List.nil_append] at e1 e2 e3 e4 e5
      rw [hf] at e2
      have hmAB : qSize A ≤ qSize A * qSize B := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (qSize A) hB1
      have hmB : qSize B ≤ qSize A * qSize B := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (qSize B) hA1
      have hst : stepBound A B ≤ 12 * (qSize A * qSize B) := by
        simp only [stepBound]; omega
      have h40 := Nat.mul_le_mul_left (40 * qSize A) hst
      set P := qSize A * qSize A * qSize B
      have h412 : 40 * 12 = 480 := rfl
      have h480 : 40 * qSize A * (12 * (qSize A * qSize B)) = 480 * P := by
        dsimp only [P]
        rw [Nat.mul_assoc 40, Nat.mul_left_comm (qSize A) 12, ← Nat.mul_assoc 40 12, h412]
        simp only [Nat.mul_assoc]
      have hsq : qSize A * qSize B ≤ P := by
        dsimp only [P]
        rw [Nat.mul_assoc]
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (qSize A * qSize B) hA1
      have hq1 : 1 ≤ P := by dsimp only [P]; exact Nat.mul_pos (Nat.mul_pos hA1 hA1) hB1
      have hA2 : qSize A ≤ P := Nat.le_trans hmAB hsq
      have hB2 : qSize B ≤ P := Nat.le_trans hmB hsq
      have h5 : 5 * (qSize A + qSize (openQ 0 B A) + qSize B + 3) ≤ 30 * P := by omega
      have h520 : 480 * P + 30 * P ≤ 520 * qSize A * qSize A * qSize B := by
        dsimp only [P]; simp only [Nat.mul_assoc]; omega
      omega }

/-- `[CH22-E7]` Derived QBF universal-left axiom `[.all A] ⊢ [openQ 0 B A]` in `FullGProof`
for arbitrary locally closed witness `B` (without requiring `IsQFree B = true`). -/
def fullGAllLQBF_axiom (A B : QForm) (hB : lcQ 0 B = true) (hA : lcQ 1 A = true) :
    FullGProof [.all A] [openQ 0 B A] :=
  (buildAllLQBFBuf A B hB hA).buf.extract (buildAllLQBFBuf A B hB hA).has

/-- Explicit `O(|A|^2 · |B|)` DAG size bound for `fullGAllLQBF_axiom`. -/
theorem fullGAllLQBF_axiom_size (A B : QForm) (hB : lcQ 0 B = true) (hA : lcQ 1 A = true) :
    gDagSize (fullGAllLQBF_axiom A B hB hA) ≤ 520 * qSize A * qSize A * qSize B := by
  have h1 := GDagBuf.extract_size_le (buildAllLQBFBuf A B hB hA).has
  have h2 := (buildAllLQBFBuf A B hB hA).size_le
  simp only [GDagBuf.empty, gDagLinesSize, Nat.zero_add] at h2
  exact Nat.le_trans h1 h2

/-- `[CH22-E7]` Derived QBF existential-right axiom `[openQ 0 B A] ⊢ [.ex A]` in `FullGProof`
for arbitrary locally closed witness `B` (without requiring `IsQFree B = true`). -/
def fullGExRQBF_axiom (A B : QForm) (hB : lcQ 0 B = true) (hA : lcQ 1 A = true) :
    FullGProof [openQ 0 B A] [.ex A] :=
  (buildExRQBFBuf A B hB hA).buf.extract (buildExRQBFBuf A B hB hA).has

/-- Explicit `O(|A|^2 · |B|)` DAG size bound for `fullGExRQBF_axiom`. -/
theorem fullGExRQBF_axiom_size (A B : QForm) (hB : lcQ 0 B = true) (hA : lcQ 1 A = true) :
    gDagSize (fullGExRQBF_axiom A B hB hA) ≤ 520 * qSize A * qSize A * qSize B := by
  have h1 := GDagBuf.extract_size_le (buildExRQBFBuf A B hB hA).has
  have h2 := (buildExRQBFBuf A B hB hA).size_le
  simp only [GDagBuf.empty, gDagLinesSize, Nat.zero_add] at h2
  exact Nat.le_trans h1 h2

private theorem lcQ_all_of_one {A : QForm} (h : lcQ 1 A = true) : lcQ 0 (.all A) = true := h
private theorem lcQ_ex_of_one {A : QForm} (h : lcQ 1 A = true) : lcQ 0 (.ex A) = true := h

/-- Size identity for `fullGAx`. -/
@[simp] theorem fullGAx_size (A : QForm) (hA : lcQ 0 A = true) :
    gDagSize (fullGAx A hA) = seqSize [A] [A] := by
  simp [fullGAx]

/-- Sequent-rule form of QBF `∀L`: derive `(.all A :: Γ) ⊢ Δ` from `(openQ 0 B A :: Γ) ⊢ Δ`. -/
def fullGAllLQBF {Γ Δ : List QForm} (A B : QForm) (hB : lcQ 0 B = true) (hA : lcQ 1 A = true)
    (d : FullGProof (openQ 0 B A :: Γ) Δ) : FullGProof (.all A :: Γ) Δ :=
  have hOb : lcQ 0 (openQ 0 B A) = true := lcQ_openQ hB 0 A hA
  have hd := fullGProof_all_lcQ d
  have hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true := fun γ h => hd.1 γ (List.mem_cons_of_mem _ h)
  have hL' : ∀ γ ∈ (.all A :: Γ), lcQ 0 γ = true :=
    fun γ h => (List.mem_cons.mp h).elim (· ▸ lcQ_all_of_one hA) (hΓ γ)
  have hR' : ∀ δ ∈ (openQ 0 B A :: Δ), lcQ 0 δ = true :=
    fun δ h => (List.mem_cons.mp h).elim (· ▸ hOb) (hd.2 δ)
  let d1 := fullGStruct
    (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact List.mem_cons_self)
    (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact List.mem_cons_self)
    hL' hR' (fullGAllLQBF_axiom A B hB hA)
  let d2 := fullGExchangeL (Γ₁ := []) (Γ₂ := Γ) (.all A) (openQ 0 B A)
    (fullGWeakenL (.all A) (lcQ_all_of_one hA) d)
  fullGCut (openQ 0 B A) hOb d1 d2

/-- Explicit polynomial `gDagSize` bound for `fullGAllLQBF`. -/
theorem fullGAllLQBF_size {Γ Δ : List QForm} (A B : QForm) (hB : lcQ 0 B = true)
    (hA : lcQ 1 A = true) (d : FullGProof (openQ 0 B A :: Γ) Δ) :
    gDagSize (fullGAllLQBF A B hB hA d) ≤
      gDagSize d + 520 * qSize A * qSize A * qSize B +
        8 * (Γ.length + Δ.length + 5) *
          (qSize A * qSize B + qSize A + seqSize Γ Δ + Γ.length + Δ.length + 6) +
        3 * (qSize A * qSize B + qSize A + seqSize Γ Δ + 2) := by
  dsimp only [fullGAllLQBF]
  rw [fullGCut_size, fullGExchangeL_size, fullGWeakenL_size]
  have hst := fullGStruct_size
    (Γ := [.all A]) (Γ' := .all A :: Γ) (Δ := [openQ 0 B A]) (Δ' := openQ 0 B A :: Δ)
    (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact List.mem_cons_self)
    (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact List.mem_cons_self)
    (fun γ h => (List.mem_cons.mp h).elim (· ▸ lcQ_all_of_one hA)
      (fun hm => (fullGProof_all_lcQ d).1 γ (List.mem_cons_of_mem _ hm)))
    (fun δ h => (List.mem_cons.mp h).elim (· ▸ lcQ_openQ hB 0 A hA)
      ((fullGProof_all_lcQ d).2 δ))
    (fullGAllLQBF_axiom A B hB hA)
  have hax := fullGAllLQBF_axiom_size A B hB hA
  have hOb := qSize_openQ_le 0 B A
  have hm4K : [QForm.all A].length + (QForm.all A :: Γ).length + [openQ 0 B A].length +
      (openQ 0 B A :: Δ).length + 1 ≤ Γ.length + Δ.length + 5 := by
    simp only [List.length_cons, List.length_nil]; omega
  have hmS : qListSize [QForm.all A] + qListSize (QForm.all A :: Γ) + qListSize [openQ 0 B A] +
      qListSize (openQ 0 B A :: Δ) + [QForm.all A].length + [openQ 0 B A].length + 4 ≤
      2 * (qSize A * qSize B + qSize A + seqSize Γ Δ + Γ.length + Δ.length + 6) := by
    simp only [seqSize, qListSize, qSize, List.length_cons, List.length_nil]; omega
  have hmStruct := Nat.le_trans hst
    (Nat.add_le_add hax (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm4K) hmS))
  have hmul8 : 4 * (Γ.length + Δ.length + 5) *
      (2 * (qSize A * qSize B + qSize A + seqSize Γ Δ + Γ.length + Δ.length + 6)) =
      8 * (Γ.length + Δ.length + 5) *
        (qSize A * qSize B + qSize A + seqSize Γ Δ + Γ.length + Δ.length + 6) := by
    rw [Nat.mul_left_comm (4 * (Γ.length + Δ.length + 5)) 2, Nat.mul_assoc 4, ← Nat.mul_assoc 2 4]
    have h24 : 2 * 4 = 8 := rfl
    rw [h24, ← Nat.mul_assoc 8]
  rw [hmul8] at hmStruct
  simp only [seqSize, qListSize, qSize, List.nil_append] at hmStruct ⊢
  omega

/-- Sequent-rule form of QBF `∃R`: derive `Γ ⊢ (.ex A :: Δ)` from `Γ ⊢ (openQ 0 B A :: Δ)`. -/
def fullGExRQBF {Γ Δ : List QForm} (A B : QForm) (hB : lcQ 0 B = true) (hA : lcQ 1 A = true)
    (d : FullGProof Γ (openQ 0 B A :: Δ)) : FullGProof Γ (.ex A :: Δ) :=
  have hOb : lcQ 0 (openQ 0 B A) = true := lcQ_openQ hB 0 A hA
  have hd := fullGProof_all_lcQ d
  have hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true := fun δ h => hd.2 δ (List.mem_cons_of_mem _ h)
  have hL' : ∀ γ ∈ (openQ 0 B A :: Γ), lcQ 0 γ = true :=
    fun γ h => (List.mem_cons.mp h).elim (· ▸ hOb) (hd.1 γ)
  have hR' : ∀ δ ∈ (.ex A :: Δ), lcQ 0 δ = true :=
    fun δ h => (List.mem_cons.mp h).elim (· ▸ lcQ_ex_of_one hA) (hΔ δ)
  let d1 := fullGExchangeR (Δ₁ := []) (Δ₂ := Δ) (.ex A) (openQ 0 B A)
    (fullGWeakenR (.ex A) (lcQ_ex_of_one hA) d)
  let d2 := fullGStruct
    (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact List.mem_cons_self)
    (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact List.mem_cons_self)
    hL' hR' (fullGExRQBF_axiom A B hB hA)
  fullGCut (openQ 0 B A) hOb d1 d2

/-- Explicit polynomial `gDagSize` bound for `fullGExRQBF`. -/
theorem fullGExRQBF_size {Γ Δ : List QForm} (A B : QForm) (hB : lcQ 0 B = true)
    (hA : lcQ 1 A = true) (d : FullGProof Γ (openQ 0 B A :: Δ)) :
    gDagSize (fullGExRQBF A B hB hA d) ≤
      gDagSize d + 520 * qSize A * qSize A * qSize B +
        8 * (Γ.length + Δ.length + 5) *
          (qSize A * qSize B + qSize A + seqSize Γ Δ + Γ.length + Δ.length + 6) +
        3 * (qSize A * qSize B + qSize A + seqSize Γ Δ + 2) := by
  dsimp only [fullGExRQBF]
  rw [fullGCut_size, fullGExchangeR_size, fullGWeakenR_size]
  have hst := fullGStruct_size
    (Γ := [openQ 0 B A]) (Γ' := openQ 0 B A :: Γ) (Δ := [.ex A]) (Δ' := .ex A :: Δ)
    (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact List.mem_cons_self)
    (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; exact List.mem_cons_self)
    (fun γ h => (List.mem_cons.mp h).elim (· ▸ lcQ_openQ hB 0 A hA)
      ((fullGProof_all_lcQ d).1 γ))
    (fun δ h => (List.mem_cons.mp h).elim (· ▸ lcQ_ex_of_one hA)
      (fun hm => (fullGProof_all_lcQ d).2 δ (List.mem_cons_of_mem _ hm)))
    (fullGExRQBF_axiom A B hB hA)
  have hax := fullGExRQBF_axiom_size A B hB hA
  have hOb := qSize_openQ_le 0 B A
  have hm4K : [openQ 0 B A].length + (openQ 0 B A :: Γ).length + [QForm.ex A].length +
      (QForm.ex A :: Δ).length + 1 ≤ Γ.length + Δ.length + 5 := by
    simp only [List.length_cons, List.length_nil]; omega
  have hmS : qListSize [openQ 0 B A] + qListSize (openQ 0 B A :: Γ) + qListSize [QForm.ex A] +
      qListSize (QForm.ex A :: Δ) + [openQ 0 B A].length + [QForm.ex A].length + 4 ≤
      2 * (qSize A * qSize B + qSize A + seqSize Γ Δ + Γ.length + Δ.length + 6) := by
    simp only [seqSize, qListSize, qSize, List.length_cons, List.length_nil]; omega
  have hmStruct := Nat.le_trans hst
    (Nat.add_le_add hax (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm4K) hmS))
  have hmul8 : 4 * (Γ.length + Δ.length + 5) *
      (2 * (qSize A * qSize B + qSize A + seqSize Γ Δ + Γ.length + Δ.length + 6)) =
      8 * (Γ.length + Δ.length + 5) *
        (qSize A * qSize B + qSize A + seqSize Γ Δ + Γ.length + Δ.length + 6) := by
    rw [Nat.mul_left_comm (4 * (Γ.length + Δ.length + 5)) 2, Nat.mul_assoc 4, ← Nat.mul_assoc 2 4]
    have h24 : 2 * 4 = 8 := rfl
    rw [h24, ← Nat.mul_assoc 8]
  rw [hmul8] at hmStruct
  simp only [seqSize, qListSize, qSize, List.nil_append] at hmStruct ⊢
  omega

/-! ## Section 2: Chew–Heule Prefix Lemmas (`Lemmas 12–15`) & Instantiation Helpers -/

/-- Freshness of `v` for `[]`, `[.ex (closeOne 0 v B)]`, `closeOne 0 v A`. -/
private theorem fresh_ex_close (v : Nat) (A B : QForm) :
    freshForSeq v [] [.ex (closeOne 0 v B)] (closeOne 0 v A) = true := by
  have hA : usesVarQ v (closeOne 0 v A) = false := by
    simp only [usesVarQ_closeOne, ↓reduceIte]
  have hB : usesVarQ v (closeOne 0 v B) = false := by
    simp only [usesVarQ_closeOne, ↓reduceIte]
  simp [freshForSeq, usesVarQ, hA, hB]

/-- Freshness of `v` for `[.all (closeOne 0 v A)]`, `[]`, `closeOne 0 v B`. -/
private theorem fresh_all_close_raw (v : Nat) (A B : QForm) :
    freshForSeq v [.all (closeOne 0 v A)] [] (closeOne 0 v B) = true := by
  have hA : usesVarQ v (closeOne 0 v A) = false := by
    simp only [usesVarQ_closeOne, ↓reduceIte]
  have hB : usesVarQ v (closeOne 0 v B) = false := by
    simp only [usesVarQ_closeOne, ↓reduceIte]
  simp [freshForSeq, usesVarQ, hA, hB]

private theorem isQFree_fvar (v : Nat) : IsQFree (.fvar v) = true := rfl
private theorem eq_bind_exist (v : Nat) (φ : QForm) :
    [.ex (closeOne 0 v φ)] = [bindQuant .exist v φ] := rfl
private theorem eq_bind_univ (v : Nat) (φ : QForm) :
    [.all (closeOne 0 v φ)] = [bindQuant .univ v φ] := rfl
private theorem eq_wrap_cons (q : Quant) (v : Nat) (rest : Prefix) (φ : QForm) :
    [bindQuant q v (wrapPrefix rest φ)] = [wrapPrefix ((q, v) :: rest) φ] := rfl

/-- Single-quantifier existential witness instantiation:
given `d : FullGProof [A] [substOneFVar v W B]` with `IsQFree W = true`, derive
`FullGProof [bindQuant .exist v A] [bindQuant .exist v B]`. Notice `W` may mention `v`. -/
def fullG_ex_witness (v : Nat) {A B : QForm} (W : QForm) (hW : IsQFree W = true)
    (d : FullGProof [A] [substOneFVar v W B])
    (hB : lcQ 0 B = true) :
    FullGProof [bindQuant .exist v A] [bindQuant .exist v B] :=
  have hd := fullGProof_all_lcQ d
  have hA : lcQ 0 A = true := hd.1 A List.mem_cons_self
  have hA1 : lcQ 1 (closeOne 0 v A) = true := lcQ_closeOne v 0 A hA
  have hB1 : lcQ 1 (closeOne 0 v B) = true := lcQ_closeOne v 0 B hB
  have hopA : openQ 0 (.fvar v) (closeOne 0 v A) = A := openQ_closeOne v 0 A hA
  have hopB : substOneFVar v W B = openQ 0 W (closeOne 0 v B) :=
    (openQ_closeOne_eq_substOneFVar v W 0 B hB).symm
  fullGCastL (eq_bind_exist v A)
    (fullGCastR (eq_bind_exist v B)
      (fullGExL (closeOne 0 v A) v (fresh_ex_close v A B) hA1
        (fullGCastL (congrArg (fun x => [x]) hopA.symm)
          (fullGExR (closeOne 0 v B) W hW hB1 (fullGCastR (congrArg (fun x => [x]) hopB) d)))))

/-- Size bound for `fullG_ex_witness`. -/
theorem fullG_ex_witness_size (v : Nat) {A B : QForm} (W : QForm) (hW : IsQFree W = true)
    (d : FullGProof [A] [substOneFVar v W B]) (hB : lcQ 0 B = true) :
    gDagSize (fullG_ex_witness v W hW d hB) =
      gDagSize d + seqSize [A] [.ex (closeOne 0 v B)] +
        seqSize [.ex (closeOne 0 v A)] [.ex (closeOne 0 v B)] := by
  dsimp only [fullG_ex_witness]
  rw [fullGCastL_size, fullGCastR_size, fullGExL_size, fullGCastL_size, fullGExR_size,
    fullGCastR_size]

/-- Single-quantifier universal witness instantiation (quantifier-free `W`):
given `d : FullGProof [substOneFVar v W A] [B]` with `IsQFree W = true`, derive
`FullGProof [bindQuant .univ v A] [bindQuant .univ v B]`. -/
def fullG_all_witness_qf (v : Nat) {A B : QForm} (W : QForm) (hW : IsQFree W = true)
    (d : FullGProof [substOneFVar v W A] [B])
    (hA : lcQ 0 A = true) :
    FullGProof [bindQuant .univ v A] [bindQuant .univ v B] :=
  have hd := fullGProof_all_lcQ d
  have hB : lcQ 0 B = true := hd.2 B List.mem_cons_self
  have hA1 : lcQ 1 (closeOne 0 v A) = true := lcQ_closeOne v 0 A hA
  have hB1 : lcQ 1 (closeOne 0 v B) = true := lcQ_closeOne v 0 B hB
  have hopA : substOneFVar v W A = openQ 0 W (closeOne 0 v A) :=
    (openQ_closeOne_eq_substOneFVar v W 0 A hA).symm
  have hopB : openQ 0 (.fvar v) (closeOne 0 v B) = B := openQ_closeOne v 0 B hB
  fullGCastL (eq_bind_univ v A)
    (fullGCastR (eq_bind_univ v B)
      (fullGAllR (closeOne 0 v B) v (fresh_all_close_raw v A B) hB1
        (fullGCastR (congrArg (fun x => [x]) hopB.symm)
          (fullGAllL (closeOne 0 v A) W hW hA1 (fullGCastL (congrArg (fun x => [x]) hopA) d)))))

/-- Size bound for `fullG_all_witness_qf`. -/
theorem fullG_all_witness_qf_size (v : Nat) {A B : QForm} (W : QForm) (hW : IsQFree W = true)
    (d : FullGProof [substOneFVar v W A] [B]) (hA : lcQ 0 A = true) :
    gDagSize (fullG_all_witness_qf v W hW d hA) =
      gDagSize d + seqSize [.all (closeOne 0 v A)] [B] +
        seqSize [.all (closeOne 0 v A)] [.all (closeOne 0 v B)] := by
  dsimp only [fullG_all_witness_qf]
  rw [fullGCastL_size, fullGCastR_size, fullGAllR_size, fullGCastR_size, fullGAllL_size,
    fullGCastL_size]

/-- Single-quantifier universal witness instantiation for **arbitrary quantified QBF witness `W`**
(using `[CH22-E7]` `fullGAllLQBF`): derive `FullGProof [bindQuant .univ v A] [bindQuant .univ v B]`
from `FullGProof [substOneFVar v W A] [B]` with `lcQ 0 W = true`. -/
def fullG_all_witness_qbf (v : Nat) {A B : QForm} (W : QForm) (hW : lcQ 0 W = true)
    (d : FullGProof [substOneFVar v W A] [B])
    (hA : lcQ 0 A = true) :
    FullGProof [bindQuant .univ v A] [bindQuant .univ v B] :=
  have hd := fullGProof_all_lcQ d
  have hB : lcQ 0 B = true := hd.2 B List.mem_cons_self
  have hA1 : lcQ 1 (closeOne 0 v A) = true := lcQ_closeOne v 0 A hA
  have hB1 : lcQ 1 (closeOne 0 v B) = true := lcQ_closeOne v 0 B hB
  have hopA : substOneFVar v W A = openQ 0 W (closeOne 0 v A) :=
    (openQ_closeOne_eq_substOneFVar v W 0 A hA).symm
  have hopB : openQ 0 (.fvar v) (closeOne 0 v B) = B := openQ_closeOne v 0 B hB
  fullGCastL (eq_bind_univ v A)
    (fullGCastR (eq_bind_univ v B)
      (fullGAllR (closeOne 0 v B) v (fresh_all_close_raw v A B) hB1
        (fullGCastR (congrArg (fun x => [x]) hopB.symm)
          (fullGAllLQBF (closeOne 0 v A) W hW hA1 (fullGCastL (congrArg (fun x => [x]) hopA) d)))))

/-- Explicit `O(|A|^2 · |W|)` DAG size bound for `fullG_all_witness_qbf`. -/
theorem fullG_all_witness_qbf_size (v : Nat) {A B : QForm} (W : QForm) (hW : lcQ 0 W = true)
    (d : FullGProof [substOneFVar v W A] [B]) (hA : lcQ 0 A = true) :
    gDagSize (fullG_all_witness_qbf v W hW d hA) ≤
      gDagSize d + 520 * qSize A * qSize A * qSize W +
        80 * (qSize A * qSize W + qSize A + qSize B + 12) := by
  dsimp only [fullG_all_witness_qbf]
  rw [fullGCastL_size, fullGCastR_size, fullGAllR_size, fullGCastR_size]
  have hq := fullGAllLQBF_size (closeOne 0 v A) W hW (lcQ_closeOne v 0 A hA)
    (fullGCastL (congrArg (fun x => [x]) (openQ_closeOne_eq_substOneFVar v W 0 A hA).symm) d)
  rw [fullGCastL_size] at hq
  have hcl : qSize (closeOne 0 v A) = qSize A := qSize_closeOne 0 v A
  have hclB : qSize (closeOne 0 v B) = qSize B := qSize_closeOne 0 v B
  simp only [seqSize, qListSize, qSize, hcl, hclB, List.length_cons, List.length_nil,
    Nat.add_zero] at hq ⊢
  omega

private theorem substOneFVar_fvar_self (v : Nat) : ∀ φ : QForm, substOneFVar v (.fvar v) φ = φ
  | .bot | .top | .bvar _ => rfl
  | .fvar u => by by_cases h : u = v <;> simp [substOneFVar, substFVar, h]
  | .neg φ => congrArg QForm.neg (substOneFVar_fvar_self v φ)
  | .and φ ψ => congrArg₂ QForm.and (substOneFVar_fvar_self v φ) (substOneFVar_fvar_self v ψ)
  | .or φ ψ => congrArg₂ QForm.or (substOneFVar_fvar_self v φ) (substOneFVar_fvar_self v ψ)
  | .imp φ ψ => congrArg₂ QForm.imp (substOneFVar_fvar_self v φ) (substOneFVar_fvar_self v ψ)
  | .ex body => congrArg QForm.ex (substOneFVar_fvar_self v body)
  | .all body => congrArg QForm.all (substOneFVar_fvar_self v body)

/-- **Chew–Heule `Lemma 12`:** Prefix monotonicity in `FullGProof`:
from `d : FullGProof [A] [B]`, wrap any quantifier prefix `P` around both sides in `2 · |P|` lines. -/
def fullG_lemma12_prefix_mono : (P : Prefix) → {A B : QForm} → FullGProof [A] [B] →
    FullGProof [wrapPrefix P A] [wrapPrefix P B]
  | [], _, _, d => d
  | (.exist, v) :: rest, A, B, d =>
      have ih := fullG_lemma12_prefix_mono rest d
      have hB : lcQ 0 (wrapPrefix rest B) = true :=
        (fullGProof_all_lcQ ih).2 _ List.mem_cons_self
      fullGCastL (eq_wrap_cons .exist v rest A)
        (fullGCastR (eq_wrap_cons .exist v rest B)
          (fullG_ex_witness v (.fvar v) (isQFree_fvar v)
            (fullGCastR (congrArg (fun x => [x]) (substOneFVar_fvar_self v (wrapPrefix rest B)).symm)
              ih)
            hB))
  | (.univ, v) :: rest, A, B, d =>
      have ih := fullG_lemma12_prefix_mono rest d
      have hA : lcQ 0 (wrapPrefix rest A) = true :=
        (fullGProof_all_lcQ ih).1 _ List.mem_cons_self
      fullGCastL (eq_wrap_cons .univ v rest A)
        (fullGCastR (eq_wrap_cons .univ v rest B)
          (fullG_all_witness_qf v (.fvar v) (isQFree_fvar v)
            (fullGCastL (congrArg (fun x => [x]) (substOneFVar_fvar_self v (wrapPrefix rest A)).symm)
              ih)
            hA))

/-- Explicit `O(m + |P| · (|A| + |B| + |P|))` DAG size bound for `fullG_lemma12_prefix_mono`. -/
theorem fullG_lemma12_prefix_mono_size : (P : Prefix) → {A B : QForm} → (d : FullGProof [A] [B]) →
    gDagSize (fullG_lemma12_prefix_mono P d) ≤
      gDagSize d + 2 * P.length * (qSize A + qSize B + 2 * P.length + 1)
  | [], _, _, d => by
      simp only [fullG_lemma12_prefix_mono, List.length_nil, Nat.mul_zero, Nat.zero_mul,
        Nat.add_zero]
      exact Nat.le_refl _
  | (.exist, v) :: rest, A, B, d => by
      have ih := fullG_lemma12_prefix_mono_size rest d
      dsimp only [fullG_lemma12_prefix_mono]
      rw [fullGCastL_size, fullGCastR_size, fullG_ex_witness_size, fullGCastR_size]
      simp only [seqSize, qListSize, qSize, qSize_closeOne, qSize_wrapPrefix, List.length_cons]
      set S₁ := qSize A + qSize B + 2 * rest.length + 1
      set S₂ := qSize A + qSize B + 2 * (rest.length + 1) + 1
      have h2 : 2 * rest.length * S₁ ≤ 2 * rest.length * S₂ :=
        Nat.mul_le_mul_left _ (by dsimp only [S₁, S₂]; omega)
      refine Nat.le_trans
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans ih (Nat.add_le_add_left h2 _)) _) _) ?_
      have hrhs : 2 * (rest.length + 1) * S₂ = 2 * rest.length * S₂ + 2 * S₂ := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      rw [hrhs]
      dsimp only [S₂]
      omega
  | (.univ, v) :: rest, A, B, d => by
      have ih := fullG_lemma12_prefix_mono_size rest d
      dsimp only [fullG_lemma12_prefix_mono]
      rw [fullGCastL_size, fullGCastR_size, fullG_all_witness_qf_size, fullGCastL_size]
      simp only [seqSize, qListSize, qSize, qSize_closeOne, qSize_wrapPrefix, List.length_cons]
      set S₁ := qSize A + qSize B + 2 * rest.length + 1
      set S₂ := qSize A + qSize B + 2 * (rest.length + 1) + 1
      have h2 : 2 * rest.length * S₁ ≤ 2 * rest.length * S₂ :=
        Nat.mul_le_mul_left _ (by dsimp only [S₁, S₂]; omega)
      refine Nat.le_trans
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans ih (Nat.add_le_add_left h2 _)) _) _) ?_
      have hrhs : 2 * (rest.length + 1) * S₂ = 2 * rest.length * S₂ + 2 * S₂ := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      rw [hrhs]
      dsimp only [S₂]
      omega

private def conjProjBase (A B : QForm) (hA : lcQ 0 A = true) (hB : lcQ 0 B = true) :
    FullGProof [.and A B] [A] :=
  fullGAndL A B (fullGExchangeL (Γ₁ := []) (Γ₂ := []) B A (fullGWeakenL B hB (fullGAx A hA)))

private theorem conjProjBase_size (A B : QForm) (hA : lcQ 0 A = true) (hB : lcQ 0 B = true) :
    gDagSize (conjProjBase A B hA hB) ≤ 4 * (2 * qSize A + qSize B + 3) := by
  dsimp only [conjProjBase]
  rw [fullGAndL_size, fullGExchangeL_size, fullGWeakenL_size, fullGAx_size]
  simp only [seqSize, qListSize, qSize, List.nil_append]
  omega

/-- **Chew–Heule `Corollary 13`:** Prefix conjunction projection `Π (A ∧ B) ⊢ Π A`. -/
def fullG_corollary13_conj_prefix (P : Prefix) (A B : QForm) (hA : lcQ 0 A = true)
    (hB : lcQ 0 B = true) :
    FullGProof [wrapPrefix P (.and A B)] [wrapPrefix P A] :=
  fullG_lemma12_prefix_mono P (conjProjBase A B hA hB)

/-- Linear size bound for `fullG_corollary13_conj_prefix`. -/
theorem fullG_corollary13_conj_prefix_size (P : Prefix) (A B : QForm) (hA : lcQ 0 A = true)
    (hB : lcQ 0 B = true) :
    gDagSize (fullG_corollary13_conj_prefix P A B hA hB) ≤
      (4 + 2 * P.length) * (2 * qSize A + qSize B + 2 * P.length + 3) := by
  dsimp only [fullG_corollary13_conj_prefix]
  refine Nat.le_trans (fullG_lemma12_prefix_mono_size P (conjProjBase A B hA hB)) ?_
  have hb := conjProjBase_size A B hA hB
  simp only [qSize]
  set S := 2 * qSize A + qSize B + 2 * P.length + 3
  have hs1 : 4 * (2 * qSize A + qSize B + 3) ≤ 4 * S := by omega
  have hs2 : 2 * P.length * (qSize A + qSize B + 1 + qSize A + 2 * P.length + 1) ≤
      2 * P.length * S := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul]
  omega

private theorem eq_swap_ex_L (x y : Nat) (φ : QForm) :
    [.ex (closeOne 0 x (.ex (closeOne 0 y φ)))] =
      [bindQuant .exist x (bindQuant .exist y φ)] := rfl

private theorem eq_swap_ex_R (x y : Nat) (φ : QForm) :
    [.ex (closeOne 0 y (.ex (closeOne 0 x φ)))] =
      [bindQuant .exist y (bindQuant .exist x φ)] := rfl

private def lemma14ExistBase (x y : Nat) (φ : QForm) (hφ : lcQ 0 φ = true) :
    FullGProof [bindQuant .exist x (bindQuant .exist y φ)]
      [bindQuant .exist y (bindQuant .exist x φ)] :=
  have hx1 : lcQ 1 (closeOne 0 x φ) = true := lcQ_closeOne x 0 φ hφ
  have hyx1 : lcQ 1 (closeOne 0 y (.ex (closeOne 0 x φ))) = true :=
    lcQ_closeOne y 0 _ (lcQ_ex_of_one hx1)
  have hy1 : lcQ 1 (closeOne 0 y φ) = true := lcQ_closeOne y 0 φ hφ
  have hxy1 : lcQ 1 (closeOne 0 x (.ex (closeOne 0 y φ))) = true :=
    lcQ_closeOne x 0 _ (lcQ_ex_of_one hy1)
  have hopx : φ = openQ 0 (.fvar x) (closeOne 0 x φ) := (openQ_closeOne x 0 φ hφ).symm
  have hopyx : .ex (closeOne 0 x φ) = openQ 0 (.fvar y) (closeOne 0 y (.ex (closeOne 0 x φ))) :=
    (openQ_closeOne y 0 _ (lcQ_ex_of_one hx1)).symm
  have hopy : φ = openQ 0 (.fvar y) (closeOne 0 y φ) := (openQ_closeOne y 0 φ hφ).symm
  have hopxy : .ex (closeOne 0 y φ) = openQ 0 (.fvar x) (closeOne 0 x (.ex (closeOne 0 y φ))) :=
    (openQ_closeOne x 0 _ (lcQ_ex_of_one hy1)).symm
  have hFy : freshForSeq y [] [.ex (closeOne 0 y (.ex (closeOne 0 x φ)))]
      (closeOne 0 y φ) = true := by
    have ha : usesVarQ y (closeOne 0 y φ) = false := by simp [usesVarQ_closeOne]
    have hb : usesVarQ y (closeOne 0 y (.ex (closeOne 0 x φ))) = false := by
      simp [usesVarQ_closeOne]
    simp [freshForSeq, usesVarQ, ha, hb]
  have hFx : freshForSeq x [] [.ex (closeOne 0 y (.ex (closeOne 0 x φ)))]
      (closeOne 0 x (.ex (closeOne 0 y φ))) = true := by
    have ha : usesVarQ x (closeOne 0 x (.ex (closeOne 0 y φ))) = false := by
      simp [usesVarQ_closeOne]
    have hb : usesVarQ x (closeOne 0 y (.ex (closeOne 0 x φ))) = false := by
      simp [usesVarQ_closeOne, usesVarQ]
    simp [freshForSeq, usesVarQ, ha, hb]
  let d1 := fullGExR (closeOne 0 x φ) (.fvar x) (isQFree_fvar x) hx1
    (fullGCastR (congrArg (fun z => [z]) hopx) (fullGAx φ hφ))
  let d2 := fullGExR (closeOne 0 y (.ex (closeOne 0 x φ))) (.fvar y) (isQFree_fvar y) hyx1
    (fullGCastR (congrArg (fun z => [z]) hopyx) d1)
  let d3 := fullGExL (closeOne 0 y φ) y hFy hy1
    (fullGCastL (congrArg (fun z => [z]) hopy) d2)
  fullGCastL (eq_swap_ex_L x y φ)
    (fullGCastR (eq_swap_ex_R x y φ)
      (fullGExL (closeOne 0 x (.ex (closeOne 0 y φ))) x hFx hxy1
        (fullGCastL (congrArg (fun z => [z]) hopxy) d3)))

private theorem lemma14ExistBase_size (x y : Nat) (φ : QForm) (hφ : lcQ 0 φ = true) :
    gDagSize (lemma14ExistBase x y φ hφ) ≤ 5 * (2 * qSize φ + 5) := by
  dsimp only [lemma14ExistBase]
  rw [fullGCastL_size, fullGCastR_size, fullGExL_size, fullGCastL_size, fullGExL_size,
    fullGCastL_size, fullGExR_size, fullGCastR_size, fullGExR_size, fullGCastR_size, fullGAx_size]
  simp only [seqSize, qListSize, qSize, qSize_closeOne]
  omega

/-- **Chew–Heule `Lemma 14` (existential swap):** `Π ∃x ∃y φ ⊢ Π ∃y ∃x φ`. -/
def fullG_lemma14_exist_swap (P : Prefix) (x y : Nat) (φ : QForm) (hφ : lcQ 0 φ = true) :
    FullGProof
      [wrapPrefix P (bindQuant .exist x (bindQuant .exist y φ))]
      [wrapPrefix P (bindQuant .exist y (bindQuant .exist x φ))] :=
  fullG_lemma12_prefix_mono P (lemma14ExistBase x y φ hφ)

/-- Size bound for `fullG_lemma14_exist_swap`. -/
theorem fullG_lemma14_exist_swap_size (P : Prefix) (x y : Nat) (φ : QForm) (hφ : lcQ 0 φ = true) :
    gDagSize (fullG_lemma14_exist_swap P x y φ hφ) ≤
      (5 + 2 * P.length) * (2 * qSize φ + 2 * P.length + 5) := by
  dsimp only [fullG_lemma14_exist_swap]
  refine Nat.le_trans (fullG_lemma12_prefix_mono_size P (lemma14ExistBase x y φ hφ)) ?_
  have hb := lemma14ExistBase_size x y φ hφ
  simp only [bindQuant, qSize, qSize_closeOne]
  set S := 2 * qSize φ + 2 * P.length + 5
  have hs1 : 5 * (2 * qSize φ + 5) ≤ 5 * S := by dsimp only [S]; omega
  have hs2 : 2 * P.length * ((qSize φ + 1 + 1) + (qSize φ + 1 + 1) + 2 * P.length + 1) ≤
      2 * P.length * S := Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans hb hs1) hs2

private theorem eq_swap_all_L (x y : Nat) (φ : QForm) :
    [.all (closeOne 0 x (.all (closeOne 0 y φ)))] =
      [bindQuant .univ x (bindQuant .univ y φ)] := rfl

private theorem eq_swap_all_R (x y : Nat) (φ : QForm) :
    [.all (closeOne 0 y (.all (closeOne 0 x φ)))] =
      [bindQuant .univ y (bindQuant .univ x φ)] := rfl

private def lemma14UnivBase (x y : Nat) (φ : QForm) (hφ : lcQ 0 φ = true) :
    FullGProof [bindQuant .univ x (bindQuant .univ y φ)]
      [bindQuant .univ y (bindQuant .univ x φ)] :=
  have hy1 : lcQ 1 (closeOne 0 y φ) = true := lcQ_closeOne y 0 φ hφ
  have hxy1 : lcQ 1 (closeOne 0 x (.all (closeOne 0 y φ))) = true :=
    lcQ_closeOne x 0 _ (lcQ_all_of_one hy1)
  have hx1 : lcQ 1 (closeOne 0 x φ) = true := lcQ_closeOne x 0 φ hφ
  have hyx1 : lcQ 1 (closeOne 0 y (.all (closeOne 0 x φ))) = true :=
    lcQ_closeOne y 0 _ (lcQ_all_of_one hx1)
  have hopy : φ = openQ 0 (.fvar y) (closeOne 0 y φ) := (openQ_closeOne y 0 φ hφ).symm
  have hopxy : .all (closeOne 0 y φ) = openQ 0 (.fvar x) (closeOne 0 x (.all (closeOne 0 y φ))) :=
    (openQ_closeOne x 0 _ (lcQ_all_of_one hy1)).symm
  have hopx : φ = openQ 0 (.fvar x) (closeOne 0 x φ) := (openQ_closeOne x 0 φ hφ).symm
  have hopyx : .all (closeOne 0 x φ) = openQ 0 (.fvar y) (closeOne 0 y (.all (closeOne 0 x φ))) :=
    (openQ_closeOne y 0 _ (lcQ_all_of_one hx1)).symm
  have hFx : freshForSeq x [.all (closeOne 0 x (.all (closeOne 0 y φ)))] []
      (closeOne 0 x φ) = true := by
    have ha : usesVarQ x (closeOne 0 x φ) = false := by simp [usesVarQ_closeOne]
    have hb : usesVarQ x (closeOne 0 x (.all (closeOne 0 y φ))) = false := by
      simp [usesVarQ_closeOne]
    simp [freshForSeq, usesVarQ, ha, hb]
  have hFy : freshForSeq y [.all (closeOne 0 x (.all (closeOne 0 y φ)))] []
      (closeOne 0 y (.all (closeOne 0 x φ))) = true := by
    have ha : usesVarQ y (closeOne 0 y (.all (closeOne 0 x φ))) = false := by
      simp [usesVarQ_closeOne]
    have hb : usesVarQ y (closeOne 0 x (.all (closeOne 0 y φ))) = false := by
      simp [usesVarQ_closeOne, usesVarQ]
    simp [freshForSeq, usesVarQ, ha, hb]
  let d1 := fullGAllL (closeOne 0 y φ) (.fvar y) (isQFree_fvar y) hy1
    (fullGCastL (congrArg (fun z => [z]) hopy) (fullGAx φ hφ))
  let d2 := fullGAllL (closeOne 0 x (.all (closeOne 0 y φ))) (.fvar x) (isQFree_fvar x) hxy1
    (fullGCastL (congrArg (fun z => [z]) hopxy) d1)
  let d3 := fullGAllR (closeOne 0 x φ) x hFx hx1
    (fullGCastR (congrArg (fun z => [z]) hopx) d2)
  fullGCastL (eq_swap_all_L x y φ)
    (fullGCastR (eq_swap_all_R x y φ)
      (fullGAllR (closeOne 0 y (.all (closeOne 0 x φ))) y hFy hyx1
        (fullGCastR (congrArg (fun z => [z]) hopyx) d3)))

private theorem lemma14UnivBase_size (x y : Nat) (φ : QForm) (hφ : lcQ 0 φ = true) :
    gDagSize (lemma14UnivBase x y φ hφ) ≤ 5 * (2 * qSize φ + 5) := by
  dsimp only [lemma14UnivBase]
  rw [fullGCastL_size, fullGCastR_size, fullGAllR_size, fullGCastR_size, fullGAllR_size,
    fullGCastR_size, fullGAllL_size, fullGCastL_size, fullGAllL_size, fullGCastL_size, fullGAx_size]
  simp only [seqSize, qListSize, qSize, qSize_closeOne]
  omega

/-- Dual `Lemma 14` (universal swap): `Π ∀x ∀y φ ⊢ Π ∀y ∀x φ`. -/
def fullG_lemma14_univ_swap (P : Prefix) (x y : Nat) (φ : QForm) (hφ : lcQ 0 φ = true) :
    FullGProof
      [wrapPrefix P (bindQuant .univ x (bindQuant .univ y φ))]
      [wrapPrefix P (bindQuant .univ y (bindQuant .univ x φ))] :=
  fullG_lemma12_prefix_mono P (lemma14UnivBase x y φ hφ)

/-- Size bound for `fullG_lemma14_univ_swap`. -/
theorem fullG_lemma14_univ_swap_size (P : Prefix) (x y : Nat) (φ : QForm) (hφ : lcQ 0 φ = true) :
    gDagSize (fullG_lemma14_univ_swap P x y φ hφ) ≤
      (5 + 2 * P.length) * (2 * qSize φ + 2 * P.length + 5) := by
  dsimp only [fullG_lemma14_univ_swap]
  refine Nat.le_trans (fullG_lemma12_prefix_mono_size P (lemma14UnivBase x y φ hφ)) ?_
  have hb := lemma14UnivBase_size x y φ hφ
  simp only [bindQuant, qSize, qSize_closeOne]
  set S := 2 * qSize φ + 2 * P.length + 5
  have hs1 : 5 * (2 * qSize φ + 5) ≤ 5 * S := by dsimp only [S]; omega
  have hs2 : 2 * P.length * ((qSize φ + 1 + 1) + (qSize φ + 1 + 1) + 2 * P.length + 1) ≤
      2 * P.length * S := Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans hb hs1) hs2

/-- Quantification wrapper variants `{∃x φ, φ, ∀x φ}` for Chew–Heule `Lemma 15`. -/
inductive VacantWrap
  | ex
  | plain
  | all
  deriving DecidableEq, Repr

/-- Apply a `VacantWrap` around variable `x` and body `φ`. -/
abbrev VacantWrap.apply (x : Nat) (φ : QForm) : VacantWrap → QForm
  | .ex => bindQuant .exist x φ
  | .plain => φ
  | .all => bindQuant .univ x φ

/-- Size of `k.apply x φ` is at most `qSize φ + 1`. -/
theorem VacantWrap.qSize_le (k : VacantWrap) (x : Nat) (φ : QForm) :
    qSize (k.apply x φ) ≤ qSize φ + 1 := by
  cases k <;> simp only [VacantWrap.apply, qSize_bindQuant] <;> omega

private def vacantToPlain (x : Nat) (φ : QForm) (hφ : lcQ 0 φ = true)
    (hx : usesVarQ x φ = false) : (k₁ : VacantWrap) → FullGProof [k₁.apply x φ] [φ]
  | .plain => fullGAx φ hφ
  | .all =>
      fullGCastL (eq_bind_univ x φ)
        (fullGAllL (closeOne 0 x φ) (.fvar x) (isQFree_fvar x) (lcQ_closeOne x 0 φ hφ)
          (fullGCastL (congrArg (fun z => [z]) (openQ_closeOne x 0 φ hφ).symm) (fullGAx φ hφ)))
  | .ex =>
      fullGCastL (eq_bind_exist x φ)
        (fullGExL (closeOne 0 x φ) x
          (by simp [freshForSeq, hx, usesVarQ_closeOne]) (lcQ_closeOne x 0 φ hφ)
          (fullGCastL (congrArg (fun z => [z]) (openQ_closeOne x 0 φ hφ).symm) (fullGAx φ hφ)))

private theorem vacantToPlain_size (x : Nat) (φ : QForm) (hφ : lcQ 0 φ = true)
    (hx : usesVarQ x φ = false) : (k₁ : VacantWrap) →
    gDagSize (vacantToPlain x φ hφ hx k₁) ≤ 2 * (2 * qSize φ + 3)
  | .plain => by
      dsimp only [vacantToPlain]
      rw [fullGAx_size]
      simp only [seqSize, qListSize]
      omega
  | .all => by
      dsimp only [vacantToPlain]
      rw [fullGCastL_size, fullGAllL_size, fullGCastL_size, fullGAx_size]
      simp only [seqSize, qListSize, qSize, qSize_closeOne]
      omega
  | .ex => by
      dsimp only [vacantToPlain]
      rw [fullGCastL_size, fullGExL_size, fullGCastL_size, fullGAx_size]
      simp only [seqSize, qListSize, qSize, qSize_closeOne]
      omega

private def vacantFromPlain (x : Nat) (φ : QForm) (hφ : lcQ 0 φ = true)
    (hx : usesVarQ x φ = false) (k₁ : VacantWrap) :
    (k₂ : VacantWrap) → FullGProof [k₁.apply x φ] [k₂.apply x φ]
  | .plain => vacantToPlain x φ hφ hx k₁
  | .ex =>
      fullGCastR (eq_bind_exist x φ)
        (fullGExR (closeOne 0 x φ) (.fvar x) (isQFree_fvar x) (lcQ_closeOne x 0 φ hφ)
          (fullGCastR (congrArg (fun z => [z]) (openQ_closeOne x 0 φ hφ).symm)
            (vacantToPlain x φ hφ hx k₁)))
  | .all =>
      have hk1 : usesVarQ x (k₁.apply x φ) = false := by
        cases k₁ <;> simp [VacantWrap.apply, bindQuant, usesVarQ, hx, usesVarQ_closeOne]
      have hF : freshForSeq x [k₁.apply x φ] [] (closeOne 0 x φ) = true := by
        simp [freshForSeq, hk1, usesVarQ_closeOne]
      fullGCastR (eq_bind_univ x φ)
        (fullGAllR (closeOne 0 x φ) x hF (lcQ_closeOne x 0 φ hφ)
          (fullGCastR (congrArg (fun z => [z]) (openQ_closeOne x 0 φ hφ).symm)
            (vacantToPlain x φ hφ hx k₁)))

private theorem vacantFromPlain_size (x : Nat) (φ : QForm) (hφ : lcQ 0 φ = true)
    (hx : usesVarQ x φ = false) (k₁ : VacantWrap) : (k₂ : VacantWrap) →
    gDagSize (vacantFromPlain x φ hφ hx k₁ k₂) ≤ 3 * (2 * qSize φ + 3)
  | .plain => Nat.le_trans (vacantToPlain_size x φ hφ hx k₁) (by omega)
  | .ex => by
      dsimp only [vacantFromPlain]
      have hp := vacantToPlain_size x φ hφ hx k₁
      have hk1 := k₁.qSize_le x φ
      rw [fullGCastR_size, fullGExR_size, fullGCastR_size]
      simp only [seqSize, qListSize, qSize, qSize_closeOne]
      omega
  | .all => by
      dsimp only [vacantFromPlain]
      have hp := vacantToPlain_size x φ hφ hx k₁
      have hk1 := k₁.qSize_le x φ
      rw [fullGCastR_size, fullGAllR_size, fullGCastR_size]
      simp only [seqSize, qListSize, qSize, qSize_closeOne]
      omega

/-- **Chew–Heule `Lemma 15`:** Whenever `x` does not occur free in `φ` (`usesVarQ x φ = false`),
all nine sequents `Π A ⊢ Π B` with `A, B ∈ {∃x φ, φ, ∀x φ}` admit short `FullGProof`s. -/
def fullG_lemma15_vacant_quant (P : Prefix) (x : Nat) (φ : QForm) (hφ : lcQ 0 φ = true)
    (hx : usesVarQ x φ = false) (k₁ k₂ : VacantWrap) :
    FullGProof [wrapPrefix P (k₁.apply x φ)] [wrapPrefix P (k₂.apply x φ)] :=
  fullG_lemma12_prefix_mono P (vacantFromPlain x φ hφ hx k₁ k₂)

/-- Linear size bound for `fullG_lemma15_vacant_quant`. -/
theorem fullG_lemma15_vacant_quant_size (P : Prefix) (x : Nat) (φ : QForm) (hφ : lcQ 0 φ = true)
    (hx : usesVarQ x φ = false) (k₁ k₂ : VacantWrap) :
    gDagSize (fullG_lemma15_vacant_quant P x φ hφ hx k₁ k₂) ≤
      (3 + 2 * P.length) * (2 * qSize φ + 2 * P.length + 3) := by
  dsimp only [fullG_lemma15_vacant_quant]
  refine Nat.le_trans (fullG_lemma12_prefix_mono_size P (vacantFromPlain x φ hφ hx k₁ k₂)) ?_
  have hBase := vacantFromPlain_size x φ hφ hx k₁ k₂
  have hk1 := k₁.qSize_le x φ; have hk2 := k₂.qSize_le x φ
  set S := 2 * qSize φ + 2 * P.length + 3
  have hs1 : 3 * (2 * qSize φ + 3) ≤ 3 * S := by dsimp only [S]; omega
  have hs2 : 2 * P.length * (qSize (k₁.apply x φ) + qSize (k₂.apply x φ) + 2 * P.length + 1) ≤
      2 * P.length * S := Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans hBase hs1) hs2

end PNP.CH22QRAT
