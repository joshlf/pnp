/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBS86SparseOracleAndLowHighCore

/-!
# Balcázar–Book–Schöning Polynomial-Hierarchy Collapse and Sparse Lowness Theorems

This module develops the two central collapse and lowness pillars of Balcázar, Book, and
Schöning, *"Sparse Sets, Lowness and Highness"*, *SIAM Journal on Computing* **15**(3):739–747
(1986), `doi:10.1137/0215053`, together with the sparse-oracle `PH` collapse criterion of
Balcázar–Book–Schöning (*J. ACM* **33**(3):596–605, 1986):

1. **Bounded-Quantifier Collapse Transfer (Section 1):**
   Proves adjacent-quantifier merging (`inSigmaP_exists_merge`, `inPiP_forall_merge`), upward
   collapse propagation (`ph_collapse_from_step_eq`), and the transfer lemma
   `bounded_quantifier_collapse_transfer`: for every `k ≥ 1` and oracle `A` (in particular any
   sparse oracle `S`), `Σ_k^P(A) = Π_k^P(A)` implies `PH(A) = Σ_k^P(A)`.
2. **Cumulative Advice Packing (Section 2):**
   Packs any exact-length polynomial advice sequence `a : Nat → Word` into a single cumulative
   advice string `cumAdvice a N` covering all inputs of length `≤ N` (`inSigmaPAdvice_cumulative`,
   `inPiPAdvice_cumulative`).
3. **Flagship Theorem 1 — Generalized Karp–Lipton & BBS86 Sparse-Oracle Collapse (Section 3):**
   Constructs canonical downward prefix self-reductions (`prefixEval`, `PrefixLang`) for arbitrary
   `Σ_{k+1}^P` languages, proves the Bellman advice-soundness theorem (`bellman_advice_sound`),
   and establishes:
   - `generalized_karp_lipton_advice_collapse`: for every `k ≥ 0`,
     `(Σ_{k+1}^P ⊆ Σ_k^P/poly ∧ Π_{k+1}^P ⊆ Σ_k^P/poly) → Σ_{k+2}^P = Π_{k+2}^P ∧ PH = Σ_{k+2}^P`;
   - `karp_lipton_np_in_ppoly_implies_ph_sigma2`: classic `k = 0` Karp–Lipton collapse
     `NP ⊆ P/poly → Σ_2^P = Π_2^P ∧ PH = Σ_2^P`;
   - `bbs86_sparse_oracle_ph_collapse_iff`: `PH` collapses iff there exists a sparse oracle `S`
     and level `k` such that `PH ⊆ Σ_k^P(S)` (quantitatively collapsing `PH` to `Σ_{k+2}^P`).
4. **Flagship Theorem 2 — Lowness & Extended Lowness of Sparse and Tally Sets (Section 4):**
   - `bbs86_sparse_np_in_L2`: every sparse set `S ∈ NP` belongs to `L_2` (`Σ_2^P(S) ⊆ Σ_2^P`),
     via exact constructive verification of all `≤ p(n)` strings of `S` and their `NP` witnesses;
   - `bbs86_tally_in_EL2`: every tally set `T` belongs to `EL_2` (`Σ_2^P(T) ⊆ Σ_1^P(T ⊕ SAT)`);
   - `bbs86_sparse_in_EL3`: every sparse set `S` belongs to `EL_3` (`Σ_3^P(S) ⊆ Σ_2^P(S ⊕ SAT)`);
   - `bbs86_sparse_sigma2_advice_and_join`: advice-elimination (`Σ_2^P(S) ⊆ Σ_2^P/poly`) and
     join inclusion (`Σ_2^P(S) ⊆ Σ_2^P(S ⊕ K)`).
-/

set_option autoImplicit false

namespace PNP.BBS86

open PNP.OracleCircuit (Word)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  pairWord_injective unpairWord_sound)
open PNP.ConstructiveKarpLipton (emptyOracle wordsUpTo mem_wordsUpTo_iff)

/-! ## Section 1: Adjacent-Quantifier Merging and Bounded-Quantifier Collapse Transfer -/

private theorem poly_mono_M2 (M : Nat) {a c d₁ d₂ n : Nat}
    (h : a ≤ c * (n + 1) ^ d₁) (hd : d₁ ≤ d₂) (hM : M = (n + 1) ^ d₂) :
    a ≤ c * M :=
  hM ▸ Nat.le_trans h (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos n) hd))

/-- Merging two adjacent polynomial-bounded existential quantifiers at level `k ≥ 1`:
if `L' ∈ Σ_k^P(A)` and `L x ↔ ∃ w (|w| ≤ p(|x|)), L'(pairWord x w)`, then `L ∈ Σ_k^P(A)`. -/
theorem inSigmaP_exists_merge {k c d : Nat} {A L L' : Word → Bool}
    (hk : 1 ≤ k) (hL' : InSigmaP k A L')
    (hL : ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ c * (x.length + 1) ^ d ∧
      L' (pairWord x w) = true) :
    InSigmaP k A L := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨L'', c₂, d₂, hP'', hiff₂⟩ := (inSigmaP_succ_iff k' A L').mp hL'
  let dPair := max 1 d
  let cPair := 3 + c
  let c2Lift := c₂ * (cPair + 1) ^ d₂
  let d2Lift := dPair * d₂
  let C := 2 * c + c2Lift + 1
  let D := max d d2Lift
  let fUnpack : OracleWordOp :=
    .pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id))
  let g1 : Word → Bool := fun z =>
    evalB A (.leLen (.fst (.snd .id)) (.polyPad c d (.fst .id))) z
  let g2 : Word → Bool := fun z =>
    evalB A (.leLen (.snd (.snd .id)) (.polyPad c₂ d₂ (.pair (.fst .id) (.fst (.snd .id))))) z
  have hg1 : InPiP k' A g1 :=
    inPiP_mono (Nat.zero_le k') ((inSigmaP_zero_iff_inPiP_zero A g1).mp
      ⟨⟨0, true, 0, 0, .leLen (.fst (.snd .id)) (.polyPad c d (.fst .id))⟩, rfl, rfl,
        fun _ => by simp [g1, OracleAltMachine.accepts, evalAlt]⟩)
  have hg2 : InPiP k' A g2 :=
    inPiP_mono (Nat.zero_le k') ((inSigmaP_zero_iff_inPiP_zero A g2).mp
      ⟨⟨0, true, 0, 0,
        .leLen (.snd (.snd .id)) (.polyPad c₂ d₂ (.pair (.fst .id) (.fst (.snd .id))))⟩,
        rfl, rfl, fun _ => by simp [g2, OracleAltMachine.accepts, evalAlt]⟩)
  have hQ : InPiP k' A (fun z => (g1 z && g2 z) && L'' (evalW A fUnpack z)) :=
    inPiP_and (inPiP_and hg1 hg2) (inPiP_comp fUnpack hP'')
  rw [inSigmaP_succ_iff]
  refine ⟨_, C, D, hQ, fun x => ?_⟩
  rw [hL x]
  constructor
  · rintro ⟨w₁, hw₁, h1⟩
    obtain ⟨w₂, hw₂, h2⟩ := (hiff₂ (pairWord x w₁)).mp h1
    have hpw : (pairWord x w₁).length ≤ cPair * (x.length + 1) ^ dPair := by
      rw [pairWord_length]
      have h0 : x.length + 1 ≤ (x.length + 1) ^ dPair :=
        Nat.le_self_pow (by omega : dPair ≠ 0) (x.length + 1)
      have h1' : w₁.length ≤ c * (x.length + 1) ^ dPair :=
        Nat.le_trans hw₁ (Nat.mul_le_mul_left c
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 d)))
      have hdist : cPair * (x.length + 1) ^ dPair =
          3 * (x.length + 1) ^ dPair + c * (x.length + 1) ^ dPair := by ring
      omega
    have hw2' : w₂.length ≤ c2Lift * (x.length + 1) ^ d2Lift :=
      Nat.le_trans hw₂ (poly_comp_le hpw)
    have hplen : (pairWord w₁ w₂).length ≤ C * (x.length + 1) ^ D := by
      rw [pairWord_length]
      set M := (x.length + 1) ^ D
      have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h1m := poly_mono_M2 M hw₁ (le_max_left d d2Lift) rfl
      have h2m := poly_mono_M2 M hw2' (le_max_right d d2Lift) rfl
      have hdist : C * M = 2 * (c * M) + c2Lift * M + M := by ring
      omega
    refine ⟨pairWord w₁ w₂, hplen, ?_⟩
    simp only [g1, g2, fUnpack, evalB, evalW, unpairWord_pairWord, Option.map_some,
      Option.getD_some, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hw₁, hw₂⟩, h2⟩
  · rintro ⟨w, _, hacc⟩
    simp only [g1, g2, fUnpack, evalB, evalW, unpairWord_pairWord, Option.map_some,
      Option.getD_some, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact ⟨_, hacc.1.1, (hiff₂ _).mpr ⟨_, hacc.1.2, hacc.2⟩⟩

/-- Merging two adjacent polynomial-bounded universal quantifiers at level `k ≥ 1`. -/
theorem inPiP_forall_merge {k c d : Nat} {A L L' : Word → Bool}
    (hk : 1 ≤ k) (hL' : InPiP k A L')
    (hL : ∀ x : Word, L x = true ↔ ∀ w : Word, w.length ≤ c * (x.length + 1) ^ d →
      L' (pairWord x w) = true) :
    InPiP k A L := by
  rw [inPiP_iff_complement_inSigmaP]
  refine inSigmaP_exists_merge (c := c) (d := d) hk
    ((inPiP_iff_complement_inSigmaP k A L').mp hL') fun x => ?_
  have hx := hL x
  simp only [Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    exact hne (hx.mpr fun w hw => hno w hw)
  · rintro ⟨w, hw, hf⟩ hLx
    exact hf (hx.mp hLx w hw)

/-- Adding a bounded universal quantifier in front of any `Π_k^P(A)` predicate lands in
`Π_{k+1}^P(A)` for all `k : Nat` (including `k = 0`). -/
theorem inPiP_forall_any_level {k c d : Nat} {A L L' : Word → Bool}
    (hL' : InPiP k A L')
    (hL : ∀ x : Word, L x = true ↔ ∀ w : Word, w.length ≤ c * (x.length + 1) ^ d →
      L' (pairWord x w) = true) :
    InPiP (k + 1) A L := by
  cases k with
  | zero =>
    exact (inPiP_succ_iff 0 A L).mpr ⟨L', c, d, (inSigmaP_zero_iff_inPiP_zero A L').mpr hL', hL⟩
  | succ k' =>
    exact inPiP_mono (Nat.le_succ _) (inPiP_forall_merge (Nat.succ_pos k') hL' hL)

/-- Upward collapse propagation: if `Σ_{k+1}^P(A) ⊆ Σ_k^P(A)`, then every level `Σ_j^P(A)` and
`Π_j^P(A)` collapses into `Σ_k^P(A)`. -/
theorem ph_collapse_from_step_eq {k : Nat} {A : Word → Bool}
    (hstep : ∀ L : Word → Bool, InSigmaP (k + 1) A L → InSigmaP k A L) :
    (∀ j : Nat, ∀ L : Word → Bool, InSigmaP j A L → InSigmaP k A L) ∧
    (∀ j : Nat, ∀ L : Word → Bool, InPiP j A L → InSigmaP k A L) := by
  have hS : ∀ j : Nat, ∀ L : Word → Bool, InSigmaP j A L → InSigmaP k A L := by
    intro j
    induction j with
    | zero => intro L hL; exact inSigmaP_mono (Nat.zero_le k) hL
    | succ j ih =>
      intro L hL
      by_cases hle : j + 1 ≤ k
      · exact inSigmaP_mono hle hL
      · obtain ⟨L', c, d, hP', hiff⟩ := (inSigmaP_succ_iff j A L).mp hL
        have hSc : InSigmaP k A (fun z => !L' z) :=
          ih _ ((inPiP_iff_complement_inSigmaP j A L').mp hP')
        have hPk : InPiP k A L' := (inPiP_iff_complement_inSigmaP k A L').mpr hSc
        exact hstep L ((inSigmaP_succ_iff k A L).mpr ⟨L', c, d, hPk, hiff⟩)
  refine ⟨hS, fun j L hP => hS (j + 1) L (inPiP_subset_inSigmaP_succ hP)⟩

/-- At any level `k ≥ 1`, `Π_k^P(A) ⊆ Σ_k^P(A)` forces `Σ_{k+1}^P(A) ⊆ Σ_k^P(A)`. -/
theorem sigma_eq_pi_implies_sigma_succ_eq {k : Nat} {A : Word → Bool}
    (hk : 1 ≤ k) (hPi : ∀ L : Word → Bool, InPiP k A L → InSigmaP k A L) :
    ∀ L : Word → Bool, InSigmaP (k + 1) A L → InSigmaP k A L := by
  intro L hL
  obtain ⟨L', c, d, hP', hiff⟩ := (inSigmaP_succ_iff k A L).mp hL
  exact inSigmaP_exists_merge hk (hPi L' hP') hiff

/-- **Bounded-Quantifier Collapse Transfer Lemma:**
For every `k ≥ 1` and oracle `A` (in particular any sparse oracle `S`), if
`Σ_k^P(A) = Π_k^P(A)`, then `PH(A) = Σ_k^P(A)`. -/
theorem bounded_quantifier_collapse_transfer {k : Nat} {A : Word → Bool}
    (hk : 1 ≤ k) (heq : ∀ L : Word → Bool, InSigmaP k A L ↔ InPiP k A L) :
    (∀ L : Word → Bool, InPH A L → InSigmaP k A L) ∧
    (∀ j : Nat, ∀ L : Word → Bool, InPiP j A L → InSigmaP k A L) := by
  have hcol := ph_collapse_from_step_eq
    (sigma_eq_pi_implies_sigma_succ_eq hk fun L hP => (heq L).mpr hP)
  exact ⟨fun L ⟨j, hL⟩ => hcol.1 j L hL, hcol.2⟩

/-- The unrelativized Polynomial Hierarchy collapses to level `k`: `PH = Σ_k^P`. -/
def PHCollapsesTo (k : Nat) : Prop :=
  ∀ L : Word → Bool, InPH emptyOracle L → InSigmaP k emptyOracle L

/-- The unrelativized Polynomial Hierarchy collapses to some finite level `k`. -/
def PHCollapses : Prop :=
  ∃ k : Nat, PHCollapsesTo k

/-- `PH ⊆ Σ_k^P(A)`: every language in the unrelativized `PH` lies in `Σ_k^P(A)`. -/
def PHInSigmaP (k : Nat) (A : Word → Bool) : Prop :=
  ∀ L : Word → Bool, InPH emptyOracle L → InSigmaP k A L

/-- `PH ⊆ Σ_k^P/poly`: every language in the unrelativized `PH` lies in `Σ_k^P/poly`. -/
def PHInSigmaPAdvice (k : Nat) : Prop :=
  ∀ L : Word → Bool, InPH emptyOracle L → InSigmaPAdvice k L

/-! ## Section 2: Cumulative Advice Packing -/

/-- Packs per-length advice strings `a 0, a 1, ..., a N` into a single self-delimiting word. -/
def cumAdvice (a : Nat → Word) (N : Nat) : Word :=
  encodeWordList ((List.range (N + 1)).map a)

/-- Polynomial length bound on `cumAdvice a N` whenever `(a n).length ≤ ca * (n + 1) ^ da`. -/
theorem cumAdvice_length_le {a : Nat → Word} {ca da : Nat}
    (ha : ∀ n : Nat, (a n).length ≤ ca * (n + 1) ^ da) (N : Nat) :
    (cumAdvice a N).length ≤ (2 * ca + 1) * (N + 1) ^ (da + 1) := by
  have hmem : ∀ w ∈ (List.range (N + 1)).map a, w.length ≤ ca * (N + 1) ^ da := by
    intro w hw
    simp only [List.mem_map, List.mem_range] at hw
    rcases hw with ⟨n, hn, rfl⟩
    exact Nat.le_trans (ha n)
      (Nat.mul_le_mul_left ca (Nat.pow_le_pow_left (by omega : n + 1 ≤ N + 1) da))
  have h1 := encodeWordList_length_le (ca * (N + 1) ^ da) ((List.range (N + 1)).map a) hmem
  rw [List.length_map, List.length_range] at h1
  have h1p : 1 ≤ (N + 1) ^ da := Nat.one_le_pow da (N + 1) (Nat.succ_pos N)
  have hinner : 2 * (ca * (N + 1) ^ da) + 1 ≤ (2 * ca + 1) * (N + 1) ^ da := by
    have : (2 * ca + 1) * (N + 1) ^ da = 2 * (ca * (N + 1) ^ da) + (N + 1) ^ da := by ring
    omega
  calc (cumAdvice a N).length
      ≤ (N + 1) * (2 * (ca * (N + 1) ^ da) + 1) := h1
    _ ≤ (N + 1) * ((2 * ca + 1) * (N + 1) ^ da) := Nat.mul_le_mul_left (N + 1) hinner
    _ = (2 * ca + 1) * (N + 1) ^ (da + 1) := by rw [pow_succ]; ring

/-- Cumulative advice packing for `Σ_k^P/poly`: a single advice string `A_cum N` works
simultaneously for all inputs `z` of length `≤ N`. -/
theorem inSigmaPAdvice_cumulative {k : Nat} {L : Word → Bool} (hL : InSigmaPAdvice k L) :
    ∃ (L_cum : Word → Bool) (A_cum : Nat → Word) (ca da : Nat),
      InSigmaP k emptyOracle L_cum ∧
      (∀ N : Nat, (A_cum N).length ≤ ca * (N + 1) ^ da) ∧
      ∀ (N : Nat) (z : Word), z.length ≤ N →
        (L z = true ↔ L_cum (pairWord z (A_cum N)) = true) := by
  classical
  obtain ⟨a, ca, da, M, ha, hlev, hpol, hacc⟩ := hL
  let L_M : Word → Bool := fun u => decide (M.accepts emptyOracle u)
  have hLM : InSigmaP k emptyOracle L_M :=
    ⟨M, hlev, hpol, fun u => by simp [L_M]⟩
  let wExtract : OracleWordOp := .pair (.fst .id) (.nthEntry (.snd .id) (.fst .id))
  refine ⟨fun u => L_M (evalW emptyOracle wExtract u), cumAdvice a, 2 * ca + 1, da + 1,
    inSigmaP_comp wExtract hLM, cumAdvice_length_le ha, fun N z hz => ?_⟩
  have hlt : z.length < N + 1 := by omega
  have hget : listAt? ((List.range (N + 1)).map a) z.length = some (a z.length) := by
    simp [listAt?, List.getElem?_map, List.getElem?_range hlt]
  have hex : evalW emptyOracle wExtract (pairWord z (cumAdvice a N)) = pairWord z (a z.length) := by
    simp only [wExtract, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some,
      cumAdvice, decodeWordList_encodeWordList, hget]
  dsimp only
  rw [hex]
  simp only [L_M, decide_eq_true_eq]
  exact hacc z

/-- Cumulative advice packing for `Π_k^P/poly`. -/
theorem inPiPAdvice_cumulative {k : Nat} {L : Word → Bool} (hL : InPiPAdvice k L) :
    ∃ (L_cum : Word → Bool) (A_cum : Nat → Word) (ca da : Nat),
      InPiP k emptyOracle L_cum ∧
      (∀ N : Nat, (A_cum N).length ≤ ca * (N + 1) ^ da) ∧
      ∀ (N : Nat) (z : Word), z.length ≤ N →
        (L z = true ↔ L_cum (pairWord z (A_cum N)) = true) := by
  obtain ⟨L_cum, A_cum, ca, da, hS, hlen, hiff⟩ :=
    inSigmaPAdvice_cumulative ((inPiPAdvice_iff_complement_inSigmaPAdvice k L).mp hL)
  refine ⟨fun u => !L_cum u, A_cum, ca, da,
    (inPiP_iff_complement_inSigmaP k emptyOracle (fun u => !L_cum u)).mpr (by
      have h : (fun u => !(!L_cum u)) = L_cum := by funext u; simp
      rwa [h]),
    hlen, fun N z hz => ?_⟩
  have hz' := hiff N z hz
  simp only [Bool.not_eq_true', Bool.eq_false_iff] at hz' ⊢
  constructor
  · intro h1 h2; exact (hz'.mpr h2) h1
  · intro h1; by_contra h2; exact h1 (hz'.mp h2)

/-! ## Section 3: Flagship Theorem 1 — Prefix Self-Reduction & BBS86 Sparse Collapse -/

/-- Left-nested `pairWord` fold over a list of completed witness blocks. -/
def nestBlocks : Word → List Word → Word
  | acc, [] => acc
  | acc, w :: ws => nestBlocks (pairWord acc w) ws

/-- Appending one block to `nestBlocks` applies one outer `pairWord`. -/
theorem nestBlocks_append_singleton (acc : Word) (ws : List Word) (w : Word) :
    nestBlocks acc (ws ++ [w]) = pairWord (nestBlocks acc ws) w := by
  induction ws generalizing acc with
  | nil => rfl
  | cons u us ih => exact ih (pairWord acc u)

/-- Fixed-arity `OracleWordOp` computing `nestBlocks (eBase z) [ws[0], ..., ws[j-1]]` from an
encoded word list `eList`. -/
def wNestBlocks (eBase eList : OracleWordOp) : Nat → OracleWordOp
  | 0 => eBase
  | j + 1 => .pair (wNestBlocks eBase eList j) (.nthEntry eList (.const (List.replicate j true)))

/-- Exact evaluation of `wNestBlocks` on an encoded list of length `j`. -/
theorem evalW_wNestBlocks (A : Word → Bool) (eBase eList : OracleWordOp) (z : Word) :
    ∀ (j : Nat) (ws : List Word),
      decodeWordList (evalW A eList z) = ws →
      j ≤ ws.length →
      evalW A (wNestBlocks eBase eList j) z = nestBlocks (evalW A eBase z) (ws.take j)
  | 0, _, _, _ => rfl
  | j + 1, ws, hdec, hle => by
    have hj : j < ws.length := by omega
    have htake : ws.take (j + 1) = ws.take j ++ [ws[j]] := List.take_succ_eq_append_getElem hj
    rw [htake, nestBlocks_append_singleton, wNestBlocks, evalW,
      evalW_wNestBlocks A eBase eList z j ws hdec (by omega)]
    simp [evalW, hdec, listAt?, List.getElem?_eq_getElem hj]

/-- Fixed-arity `OracleWordOp` re-encoding entries `i .. i + n - 1` of `decodeWordList (e z)`. -/
def wCanonListFrom (e : OracleWordOp) : Nat → Nat → OracleWordOp
  | _, 0 => .const []
  | i, n + 1 => .pair (.nthEntry e (.const (List.replicate i true))) (wCanonListFrom e (i + 1) n)

private theorem evalW_wCanonListFrom (A : Word → Bool) (e : OracleWordOp) (z : Word) :
    ∀ (n i : Nat),
      evalW A (wCanonListFrom e i n) z =
        encodeWordList ((List.range n).map fun r =>
          (listAt? (decodeWordList (evalW A e z)) (i + r)).getD [])
  | 0, _ => rfl
  | n + 1, i => by
    rw [wCanonListFrom, evalW, evalW_wCanonListFrom A e z n (i + 1)]
    have hrange : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := List.range_succ_eq_map
    rw [hrange, List.map_cons, encodeWordList, List.map_map]
    congr 1
    · simp [evalW]
    · congr 1
      refine List.map_congr_left fun r _ => ?_
      simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 r]

/-- Canonicality check: `evalW A (wCanonListFrom .id 0 j) w = w` iff `w = encodeWordList ws`
for a list `ws` of exact length `j`. -/
theorem evalW_wCanonListFrom_eq_self_iff (A : Word → Bool) (j : Nat) (w : Word) :
    evalW A (wCanonListFrom .id 0 j) w = w ↔
      ∃ ws : List Word, ws.length = j ∧ w = encodeWordList ws := by
  rw [evalW_wCanonListFrom A .id w j 0]
  simp only [evalW, Nat.zero_add]
  constructor
  · intro h
    refine ⟨(List.range j).map fun r => (listAt? (decodeWordList w) r).getD [],
      by simp, h.symm⟩
  · rintro ⟨ws, hlen, rfl⟩
    rw [decodeWordList_encodeWordList]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp [listAt?, List.getElem?_eq_getElem hi2]

/-- Downward prefix evaluation of a `K`-level alternating predicate (`Σ_K` starting existential)
with base verifier `V` and witness length bound `m`: given completed blocks `done` and partial
prefix `pref` of the next block, evaluates the remaining quantified blocks. -/
def prefixEval (V : OracleBoolOp) (m K : Nat) (x : Word) (done : List Word) (pref : Word) : Prop :=
  if done.length = K then
    evalB emptyOracle V (nestBlocks x done) = true
  else if done.length < K then
    if decide (done.length % 2 = 0) then
      ∃ w : Word, w.length ≤ m ∧ pref <+: w ∧
        evalAlt emptyOracle V m (K - done.length - 1) false (pairWord (nestBlocks x done) w)
    else
      ∀ w : Word, w.length ≤ m → pref <+: w →
        evalAlt emptyOracle V m (K - done.length - 1) true (pairWord (nestBlocks x done) w)
  else False

/-- Root equivalence: `prefixEval V m (k + 1) x [] []` coincides identically with
`evalAlt emptyOracle V m (k + 1) true x`. -/
theorem prefixEval_root (V : OracleBoolOp) (m k : Nat) (x : Word) :
    prefixEval V m (k + 1) x [] [] ↔ evalAlt emptyOracle V m (k + 1) true x := by
  simp [prefixEval, nestBlocks, evalAlt]

/-- Base-case equation (`done.length = K`): `prefixEval` reduces directly to `evalB`. -/
theorem prefixEval_base (V : OracleBoolOp) (m K : Nat) (x : Word)
    {done : List Word} (hd : done.length = K) (pref : Word) :
    prefixEval V m K x done pref ↔ evalB emptyOracle V (nestBlocks x done) = true := by
  simp [prefixEval, hd]

private theorem prefixEval_push_empty (V : OracleBoolOp) (m K : Nat) (x : Word)
    {done : List Word} (hlt : done.length < K) (w : Word) :
    prefixEval V m K x (done ++ [w]) [] ↔
      evalAlt emptyOracle V m (K - done.length - 1) (!decide (done.length % 2 = 0))
        (pairWord (nestBlocks x done) w) := by
  unfold prefixEval
  rw [List.length_append, List.length_singleton, nestBlocks_append_singleton]
  by_cases heq : done.length + 1 = K
  · have hsub : K - done.length - 1 = 0 := by omega
    simp [heq, hsub, evalAlt]
  · have hlt' : done.length + 1 < K := by omega
    have hne : done.length + 1 ≠ K := heq
    have hsub : K - done.length - 1 = (K - (done.length + 1) - 1) + 1 := by omega
    simp only [hne, ↓reduceIte, hlt', hsub]
    rcases Nat.mod_two_eq_zero_or_one done.length with hpar | hpar
    · have hpar' : (done.length + 1) % 2 = 1 := by omega
      simp [hpar, hpar', evalAlt]
    · have hpar' : (done.length + 1) % 2 = 0 := by omega
      simp [hpar, hpar', evalAlt]

/-- Boundary Bellman equation (`pref.length = m`): `pref` cannot be extended further, so
`prefixEval` moves `pref` into `done` and resets the next prefix to `[]`. -/
theorem prefixEval_boundary (V : OracleBoolOp) (m K : Nat) (x : Word)
    {done : List Word} (hlt : done.length < K) {pref : Word} (hp : pref.length = m) :
    prefixEval V m K x done pref ↔ prefixEval V m K x (done ++ [pref]) [] := by
  rw [prefixEval_push_empty V m K x hlt pref]
  unfold prefixEval
  have hne : done.length ≠ K := by omega
  simp only [hne, ↓reduceIte, hlt]
  have huniq : ∀ w : Word, w.length ≤ m ∧ pref <+: w ↔ w = pref := by
    intro w
    constructor
    · rintro ⟨hw, ⟨t, rfl⟩⟩
      rw [List.length_append, hp] at hw
      have ht : t.length = 0 := by omega
      rw [List.length_eq_zero_iff.mp ht, List.append_nil]
    · rintro rfl; exact ⟨by omega, List.prefix_refl _⟩
  cases hpar : decide (done.length % 2 = 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    constructor
    · intro h; exact h pref (by omega) (List.prefix_refl pref)
    · intro h w hw hpref
      have heq := (huniq w).mp ⟨hw, hpref⟩
      rwa [heq]
  · simp only [↓reduceIte, Bool.not_true]
    constructor
    · rintro ⟨w, hw, hpref, hrest⟩
      have heq := (huniq w).mp ⟨hw, hpref⟩
      rwa [← heq]
    · intro h; exact ⟨pref, by omega, List.prefix_refl pref, h⟩

private theorem prefix_split_three {pref w : Word} (hp : pref <+: w) :
    w = pref ∨ (pref ++ [false]) <+: w ∨ (pref ++ [true]) <+: w := by
  rcases hp with ⟨t, rfl⟩
  cases t with
  | nil => exact Or.inl (List.append_nil pref)
  | cons b tl =>
    cases b with
    | false => exact Or.inr (Or.inl ⟨tl, by simp [List.append_assoc]⟩)
    | true => exact Or.inr (Or.inr ⟨tl, by simp [List.append_assoc]⟩)

/-- Existential 3-way Bellman equation (`done.length < K`, `done.length % 2 = 0`, `pref.length < m`). -/
theorem prefixEval_step_exist (V : OracleBoolOp) (m K : Nat) (x : Word)
    {done : List Word} (hlt : done.length < K) (heven : done.length % 2 = 0)
    {pref : Word} (hp : pref.length < m) :
    prefixEval V m K x done pref ↔
      prefixEval V m K x (done ++ [pref]) [] ∨
      prefixEval V m K x done (pref ++ [false]) ∨
      prefixEval V m K x done (pref ++ [true]) := by
  rw [prefixEval_push_empty V m K x hlt pref]
  have hne : done.length ≠ K := by omega
  simp only [prefixEval, hne, ↓reduceIte, hlt, heven, decide_true, Bool.not_true]
  constructor
  · rintro ⟨w, hw, hpref, hrest⟩
    rcases prefix_split_three hpref with rfl | h0 | h1
    · exact Or.inl hrest
    · exact Or.inr (Or.inl ⟨w, hw, h0, hrest⟩)
    · exact Or.inr (Or.inr ⟨w, hw, h1, hrest⟩)
  · rintro (h | ⟨w, hw, h0, hrest⟩ | ⟨w, hw, h1, hrest⟩)
    · exact ⟨pref, by omega, List.prefix_refl pref, h⟩
    · exact ⟨w, hw, List.IsPrefix.trans (List.prefix_append pref [false]) h0, hrest⟩
    · exact ⟨w, hw, List.IsPrefix.trans (List.prefix_append pref [true]) h1, hrest⟩

/-- Universal 3-way Bellman equation (`done.length < K`, `done.length % 2 = 1`, `pref.length < m`). -/
theorem prefixEval_step_univ (V : OracleBoolOp) (m K : Nat) (x : Word)
    {done : List Word} (hlt : done.length < K) (hodd : done.length % 2 = 1)
    {pref : Word} (hp : pref.length < m) :
    prefixEval V m K x done pref ↔
      prefixEval V m K x (done ++ [pref]) [] ∧
      prefixEval V m K x done (pref ++ [false]) ∧
      prefixEval V m K x done (pref ++ [true]) := by
  rw [prefixEval_push_empty V m K x hlt pref]
  have hne : done.length ≠ K := by omega
  have hnot0 : ¬ (done.length % 2 = 0) := by omega
  simp only [prefixEval, hne, ↓reduceIte, hlt, hnot0, decide_false, Bool.false_eq_true,
    Bool.not_false]
  constructor
  · intro hall
    refine ⟨hall pref (by omega) (List.prefix_refl pref),
      fun w hw h0 => hall w hw (List.IsPrefix.trans (List.prefix_append pref [false]) h0),
      fun w hw h1 => hall w hw (List.IsPrefix.trans (List.prefix_append pref [true]) h1)⟩
  · rintro ⟨hd, h0, h1⟩ w hw hpref
    rcases prefix_split_three hpref with rfl | hp0 | hp1
    · exact hd
    · exact h0 w hw hp0
    · exact h1 w hw hp1

/-- Canonical encoding of a downward-self-reduction state `(x, done, pref)`. -/
def stateWord (x : Word) (done : List Word) (pref : Word) : Word :=
  pairWord x (pairWord (encodeWordList done) pref)

/-- Validity of a prefix state `(done, pref)` relative to depth `K` and block bound `m`. -/
def ValidPrefixState (m K : Nat) (done : List Word) (pref : Word) : Prop :=
  done.length ≤ K ∧ (∀ w ∈ done, w.length ≤ m) ∧ pref.length ≤ m

/-- Exact length bound on `stateWord x done pref` for all valid prefix states. -/
theorem stateWord_length_le {m K : Nat} {x : Word} {done : List Word} {pref : Word}
    (hv : ValidPrefixState m K done pref) :
    (stateWord x done pref).length ≤ 2 * x.length + 2 * K * (2 * m + 1) + m + 2 := by
  have h1 := encodeWordList_length_le m done hv.2.1
  have h2 : done.length * (2 * m + 1) ≤ K * (2 * m + 1) :=
    Nat.mul_le_mul_right (2 * m + 1) hv.1
  have h3 : (encodeWordList done).length ≤ K * (2 * m + 1) := Nat.le_trans h1 h2
  have h4 := hv.2.2
  have hmul : 2 * K * (2 * m + 1) = 2 * (K * (2 * m + 1)) := by ring
  simp only [stateWord, pairWord_length]
  omega

/-- **Bellman Advice Soundness Theorem:**
If two candidate Boolean predicates `S_a` and `P_a` on state words agree and satisfy the local
Bellman self-consistency conditions across all valid states `(done, pref)` for `x`, then both
agree identically with `prefixEval V m K x done pref` everywhere on valid states (and in
particular at the root `(x, [], [])`). -/
theorem bellman_advice_sound (V : OracleBoolOp) (m K : Nat) (x : Word)
    (Sa Pa : Word → Bool)
    (hAgree : ∀ done pref, ValidPrefixState m K done pref →
      Sa (stateWord x done pref) = Pa (stateWord x done pref))
    (hBase : ∀ done pref, ValidPrefixState m K done pref → done.length = K →
      Sa (stateWord x done pref) = evalB emptyOracle V (nestBlocks x done))
    (hBound : ∀ done pref, ValidPrefixState m K done pref → done.length < K → pref.length = m →
      (Pa (stateWord x done pref) = true → Sa (stateWord x (done ++ [pref]) []) = true) ∧
      (Pa (stateWord x (done ++ [pref]) []) = true → Sa (stateWord x done pref) = true))
    (hEx : ∀ done pref, ValidPrefixState m K done pref → done.length < K →
      done.length % 2 = 0 → pref.length < m →
      (Pa (stateWord x done pref) = true →
        Sa (stateWord x (done ++ [pref]) []) = true ∨
        Sa (stateWord x done (pref ++ [false])) = true ∨
        Sa (stateWord x done (pref ++ [true])) = true) ∧
      ((Pa (stateWord x (done ++ [pref]) []) = true ∨
        Pa (stateWord x done (pref ++ [false])) = true ∨
        Pa (stateWord x done (pref ++ [true])) = true) →
        Sa (stateWord x done pref) = true))
    (hAll : ∀ done pref, ValidPrefixState m K done pref → done.length < K →
      done.length % 2 = 1 → pref.length < m →
      (Pa (stateWord x done pref) = true →
        Sa (stateWord x (done ++ [pref]) []) = true ∧
        Sa (stateWord x done (pref ++ [false])) = true ∧
        Sa (stateWord x done (pref ++ [true])) = true) ∧
      ((Pa (stateWord x (done ++ [pref]) []) = true ∧
        Pa (stateWord x done (pref ++ [false])) = true ∧
        Pa (stateWord x done (pref ++ [true])) = true) →
        Sa (stateWord x done pref) = true)) :
    ∀ done pref, ValidPrefixState m K done pref →
      (Sa (stateWord x done pref) = true ↔ prefixEval V m K x done pref) := by
  have hMain : ∀ (rank : Nat) (done : List Word) (pref : Word),
      ValidPrefixState m K done pref →
      (K - done.length) * (m + 1) + (m - pref.length) ≤ rank →
      (Sa (stateWord x done pref) = true ↔ prefixEval V m K x done pref) := by
    intro rank
    induction rank with
    | zero =>
      intro done pref hv hrank
      have hd : done.length = K := by
        have := hv.1
        by_contra hne
        have hpos : 1 ≤ K - done.length := by omega
        have hmul : 1 * (m + 1) ≤ (K - done.length) * (m + 1) := Nat.mul_le_mul_right _ hpos
        omega
      rw [hBase done pref hv hd, prefixEval_base V m K x hd pref]
    | succ rank ih =>
      intro done pref hv hrank
      by_cases hd : done.length = K
      · rw [hBase done pref hv hd, prefixEval_base V m K x hd pref]
      · have hlt : done.length < K := by have := hv.1; omega
        have hvPush : ValidPrefixState m K (done ++ [pref]) [] := by
          refine ⟨by simp; omega, fun w hw => ?_, Nat.zero_le m⟩
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with h | rfl
          · exact hv.2.1 w h
          · exact hv.2.2
        have hrankPush :
            (K - (done ++ [pref]).length) * (m + 1) + (m - ([] : Word).length) ≤ rank := by
          rw [List.length_append, List.length_singleton, List.length_nil]
          have hsub : K - done.length = (K - (done.length + 1)) + 1 := by omega
          have hmul : (K - done.length) * (m + 1) =
              (K - (done.length + 1)) * (m + 1) + (m + 1) := by rw [hsub]; ring
          omega
        have ihPush := ih (done ++ [pref]) [] hvPush hrankPush
        by_cases hp : pref.length = m
        · rw [prefixEval_boundary V m K x hlt hp, ← ihPush]
          have hb := hBound done pref hv hlt hp
          have hag1 := hAgree done pref hv
          have hag2 := hAgree (done ++ [pref]) [] hvPush
          exact ⟨fun h => hb.1 (hag1 ▸ h), fun h => hb.2 (hag2 ▸ h)⟩
        · have hplt : pref.length < m := by have := hv.2.2; omega
          have hv0 : ValidPrefixState m K done (pref ++ [false]) :=
            ⟨hv.1, hv.2.1, by simp; omega⟩
          have hv1 : ValidPrefixState m K done (pref ++ [true]) :=
            ⟨hv.1, hv.2.1, by simp; omega⟩
          have hr0 : (K - done.length) * (m + 1) + (m - (pref ++ [false]).length) ≤ rank := by
            simp only [List.length_append, List.length_singleton]; omega
          have hr1 : (K - done.length) * (m + 1) + (m - (pref ++ [true]).length) ≤ rank := by
            simp only [List.length_append, List.length_singleton]; omega
          have ih0 := ih done (pref ++ [false]) hv0 hr0
          have ih1 := ih done (pref ++ [true]) hv1 hr1
          have hag := hAgree done pref hv
          have hagP := hAgree (done ++ [pref]) [] hvPush
          have hag0 := hAgree done (pref ++ [false]) hv0
          have hag1 := hAgree done (pref ++ [true]) hv1
          rcases Nat.mod_two_eq_zero_or_one done.length with hpar | hpar
          · rw [prefixEval_step_exist V m K x hlt hpar hplt, ← ihPush, ← ih0, ← ih1]
            have hex := hEx done pref hv hlt hpar hplt
            constructor
            · intro h; exact hex.1 (hag ▸ h)
            · intro h
              apply hex.2
              rcases h with h | h | h
              · exact Or.inl (hagP ▸ h)
              · exact Or.inr (Or.inl (hag0 ▸ h))
              · exact Or.inr (Or.inr (hag1 ▸ h))
          · rw [prefixEval_step_univ V m K x hlt hpar hplt, ← ihPush, ← ih0, ← ih1]
            have hall := hAll done pref hv hlt hpar hplt
            constructor
            · intro h; exact hall.1 (hag ▸ h)
            · rintro ⟨hp', h0', h1'⟩
              exact hall.2 ⟨hagP ▸ hp', hag0 ▸ h0', hag1 ▸ h1'⟩
  intro done pref hv
  exact hMain ((K - done.length) * (m + 1) + (m - pref.length)) done pref hv (Nat.le_refl _)

/-- Canonical Boolean decision language for prefix self-reduction states of a `Σ_{k+1}^P` machine
`M` (with verifier `V` and witness bound `c * (|x| + 1) ^ d`). -/
noncomputable def prefixLang (V : OracleBoolOp) (c d k : Nat) (z : Word) : Bool := by
  classical
  exact decide (∃ (x : Word) (done : List Word) (pref : Word),
    z = stateWord x done pref ∧
    ValidPrefixState (c * (x.length + 1) ^ d) (k + 1) done pref ∧
    prefixEval V (c * (x.length + 1) ^ d) (k + 1) x done pref)

/-- Exact specification of `prefixLang` on valid canonical state words. -/
theorem prefixLang_stateWord_iff (V : OracleBoolOp) (c d k : Nat)
    {x : Word} {done : List Word} {pref : Word}
    (hv : ValidPrefixState (c * (x.length + 1) ^ d) (k + 1) done pref) :
    prefixLang V c d k (stateWord x done pref) = true ↔
      prefixEval V (c * (x.length + 1) ^ d) (k + 1) x done pref := by
  classical
  unfold prefixLang
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨x', done', pref', heq, _, hpe⟩
    have h1 := pairWord_injective heq
    have h2 := pairWord_injective h1.2
    have h3 : done = done' := by
      have := congrArg decodeWordList h2.1
      simpa [decodeWordList_encodeWordList] using this
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨_, rfl⟩; subst h3
    exact hpe
  · intro hpe
    exact ⟨x, done, pref, rfl, hv, hpe⟩

private theorem prefix_take_iff {m : Nat} {pref : Word} (hp : pref.length ≤ m) :
    ∀ (P : Word → Prop),
      (∃ w : Word, w.length ≤ m ∧ pref <+: w ∧ P w) ↔
        ∃ suf : Word, suf.length ≤ m ∧ P ((pref ++ suf).take m) := by
  intro P
  constructor
  · rintro ⟨w, hw, ⟨suf, rfl⟩, hP⟩
    have hsuf : suf.length ≤ m := by simp [List.length_append] at hw; omega
    exact ⟨suf, hsuf, by rw [List.take_of_length_le hw]; exact hP⟩
  · rintro ⟨suf, _, hP⟩
    refine ⟨(pref ++ suf).take m, by rw [List.length_take]; exact Nat.min_le_left _ _, ?_, hP⟩
    rw [List.take_append, List.take_of_length_le hp]
    exact List.prefix_append pref _

private theorem prefix_take_forall_iff {m : Nat} {pref : Word} (hp : pref.length ≤ m) :
    ∀ (P : Word → Prop),
      (∀ w : Word, w.length ≤ m → pref <+: w → P w) ↔
        ∀ suf : Word, suf.length ≤ m → P ((pref ++ suf).take m) := by
  intro P
  constructor
  · intro hall suf _
    refine hall ((pref ++ suf).take m) (by rw [List.length_take]; exact Nat.min_le_left _ _) ?_
    rw [List.take_append, List.take_of_length_le hp]
    exact List.prefix_append pref _
  · rintro hall w hw ⟨suf, rfl⟩
    have hsuf : suf.length ≤ m := by simp [List.length_append] at hw; omega
    have h := hall suf hsuf
    rwa [List.take_of_length_le hw] at h

/-- **Prefix Self-Reduction Membership:** For any verifier `V` and bounds `(c, d, k)`, the
prefix self-reduction language `prefixLang V c d k` belongs to `Σ_{k+1}^P`. -/
theorem prefixLang_in_sigmaP (V : OracleBoolOp) (c d k : Nat) :
    InSigmaP (k + 1) emptyOracle (prefixLang V c d k) := by
  classical
  -- Decompose `prefixLang` as a finite disjunction over `j ∈ {0, ..., k + 1}`.
  let isCanonAt (j : Nat) : OracleBoolOp :=
    .and (.eq (.pair (.fst .id) (.pair (.fst (.snd .id)) (.snd (.snd .id)))) .id)
      (.and (.eq (wCanonListFrom (.fst (.snd .id)) 0 j) (.fst (.snd .id)))
        (.and (.allEntries (.fst (.snd .id))
            (.leLen (.snd .id) (.polyPad c d (.fst (.fst .id)))))
          (.leLen (.snd (.snd .id)) (.polyPad c d (.fst .id)))))
  have hCanonIff : ∀ (j : Nat), j ≤ k + 1 → ∀ (z : Word),
      evalB emptyOracle (isCanonAt j) z = true ↔
        ∃ (x : Word) (done : List Word) (pref : Word),
          z = stateWord x done pref ∧ done.length = j ∧
          ValidPrefixState (c * (x.length + 1) ^ d) (k + 1) done pref := by
    intro j hj z
    constructor
    · intro h
      simp only [isCanonAt, evalB, evalW, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq, List.length_replicate] at h
      obtain ⟨hpair, hcan, hall, hpref⟩ := h
      set x := ((unpairWord z).map Prod.fst).getD []
      set rest := ((unpairWord z).map Prod.snd).getD []
      set doneW := ((unpairWord rest).map Prod.fst).getD []
      set pref := ((unpairWord rest).map Prod.snd).getD []
      have hcan' : evalW emptyOracle (wCanonListFrom .id 0 j) doneW = doneW := by
        rw [evalW_wCanonListFrom] at hcan ⊢
        simpa [evalW] using hcan
      obtain ⟨done, hlen, hdone⟩ := (evalW_wCanonListFrom_eq_self_iff emptyOracle j doneW).mp hcan'
      refine ⟨x, done, pref, ?_, hlen, by omega, ?_, hpref⟩
      · rw [← hpair, hdone]; rfl
      · intro w hw
        have hwm : w ∈ decodeWordList doneW := by
          rw [hdone, decodeWordList_encodeWordList]; exact hw
        have h := hall w hwm
        simpa [unpairWord_pairWord, x] using h
    · rintro ⟨x, done, pref, rfl, hlen, hv⟩
      simp only [isCanonAt, stateWord, evalB, evalW, unpairWord_pairWord, Option.map_some,
        Option.getD_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
        List.length_replicate, decodeWordList_encodeWordList]
      refine ⟨trivial, ?_, fun w hw => hv.2.1 w hw, hv.2.2⟩
      have h := (evalW_wCanonListFrom_eq_self_iff emptyOracle j (encodeWordList done)).mpr
        ⟨done, hlen, rfl⟩
      rw [evalW_wCanonListFrom] at h ⊢
      simpa [evalW, unpairWord_pairWord] using h
  let sliceLang (j : Nat) (z : Word) : Bool :=
    decide (∃ (x : Word) (done : List Word) (pref : Word),
      z = stateWord x done pref ∧ done.length = j ∧
      ValidPrefixState (c * (x.length + 1) ^ d) (k + 1) done pref ∧
      prefixEval V (c * (x.length + 1) ^ d) (k + 1) x done pref)
  have hSliceIn : ∀ j : Nat, j ≤ k + 1 → InSigmaP (k + 1) emptyOracle (sliceLang j) := by
    intro j hj
    by_cases htop : j = k + 1
    · subst htop
      let Vtop : OracleBoolOp :=
        .and (isCanonAt (k + 1)) (.comp V (wNestBlocks (.fst .id) (.fst (.snd .id)) (k + 1)))
      refine inSigmaP_mono (Nat.zero_le (k + 1)) ⟨⟨0, true, 0, 0, Vtop⟩, rfl, rfl, fun z => ?_⟩
      simp only [sliceLang, decide_eq_true_eq, OracleAltMachine.accepts, evalAlt, Vtop, evalB,
        Bool.and_eq_true]
      constructor
      · rintro ⟨x, done, pref, rfl, hlen, hv, hpe⟩
        refine ⟨(hCanonIff (k + 1) (Nat.le_refl _) _).mpr ⟨x, done, pref, rfl, hlen, hv⟩, ?_⟩
        rw [prefixEval_base V _ (k + 1) x hlen pref] at hpe
        have hnest : evalW emptyOracle (wNestBlocks (.fst .id) (.fst (.snd .id)) (k + 1))
            (stateWord x done pref) = nestBlocks x done := by
          have h0 := evalW_wNestBlocks emptyOracle (.fst .id) (.fst (.snd .id))
            (stateWord x done pref) (k + 1) done
            (by simp [stateWord, evalW, unpairWord_pairWord, decodeWordList_encodeWordList])
            (by omega)
          rw [h0, List.take_of_length_le (by omega)]
          simp [stateWord, evalW, unpairWord_pairWord]
        rwa [hnest]
      · rintro ⟨hcan, hvB⟩
        obtain ⟨x, done, pref, rfl, hlen, hv⟩ := (hCanonIff (k + 1) (Nat.le_refl _) z).mp hcan
        refine ⟨x, done, pref, rfl, hlen, hv, ?_⟩
        rw [prefixEval_base V _ (k + 1) x hlen pref]
        have hnest : evalW emptyOracle (wNestBlocks (.fst .id) (.fst (.snd .id)) (k + 1))
            (stateWord x done pref) = nestBlocks x done := by
          have h0 := evalW_wNestBlocks emptyOracle (.fst .id) (.fst (.snd .id))
            (stateWord x done pref) (k + 1) done
            (by simp [stateWord, evalW, unpairWord_pairWord, decodeWordList_encodeWordList])
            (by omega)
          rw [h0, List.take_of_length_le (by omega)]
          simp [stateWord, evalW, unpairWord_pairWord]
        rwa [hnest] at hvB
    · have hlt : j < k + 1 := by omega
      let rem := k - j
      have hrem : k + 1 - j - 1 = rem := by omega
      -- Base inner verifier taking `pairWord z suf` -> `pairWord (nestBlocks x done) ((pref ++ suf).take m)`:
      let wExtend : OracleWordOp :=
        .pair (wNestBlocks (.fst (.fst .id)) (.fst (.snd (.fst .id))) j)
          (.takeLen (.polyPad c d (.fst (.fst .id)))
            (.append (.snd (.snd (.fst .id))) (.snd .id)))
      let innerV (ex : Bool) : Word → Bool := fun z =>
        decide (evalAlt emptyOracle (.comp V (wMapBase wExtend rem))
          (c * ((evalW emptyOracle (.fst .id) z).length + 1) ^ d) (rem + 1) ex z)
      have hInnerM : ∀ (ex : Bool),
          ∃ M : OracleAltMachine, M.levels = rem + 1 ∧ M.startExist = ex ∧
            ∀ z : Word, innerV ex z = true ↔ M.accepts emptyOracle z := by
        intro ex
        refine ⟨⟨rem + 1, ex, c, d,
          .comp (.comp V (wMapBase wExtend rem))
            (wClipAll (.polyPad c d (.fst .id)) (rem + 1))⟩, rfl, rfl, fun z => ?_⟩
        simp only [innerV, decide_eq_true_eq, OracleAltMachine.accepts]
        have hfst : (evalW emptyOracle (.fst .id) z).length ≤ z.length := by
          cases h : unpairWord z with
          | none =>
            simp only [evalW, h, Option.map_none, Option.getD_none, List.length_nil]
            exact Nat.zero_le _
          | some p =>
            have hs := congrArg List.length (unpairWord_sound h)
            rw [pairWord_length] at hs
            simp only [evalW, h, Option.map_some, Option.getD_some]; omega
        have hle : c * ((evalW emptyOracle (.fst .id) z).length + 1) ^ d ≤
            c * (z.length + 1) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hfst) d)
        exact (evalAlt_wClipAll emptyOracle (rem + 1) (.polyPad c d (.fst .id))
          (.comp V (wMapBase wExtend rem)) _ _ ex z hle (by simp [evalW])).symm
      have hExtEq : ∀ (x : Word) (done : List Word) (pref suf : Word), done.length = j →
          evalW emptyOracle wExtend (pairWord (pairWord x (pairWord (encodeWordList done) pref)) suf) =
            pairWord (nestBlocks x done) ((pref ++ suf).take (c * (x.length + 1) ^ d)) := by
        intro x done pref suf hlen
        have hnest : evalW emptyOracle (wNestBlocks (.fst (.fst .id)) (.fst (.snd (.fst .id))) j)
            (pairWord (pairWord x (pairWord (encodeWordList done) pref)) suf) =
            nestBlocks x done := by
          have h0 := evalW_wNestBlocks emptyOracle (.fst (.fst .id)) (.fst (.snd (.fst .id)))
            (pairWord (pairWord x (pairWord (encodeWordList done) pref)) suf) j done
            (by simp [evalW, unpairWord_pairWord, decodeWordList_encodeWordList])
            (by omega)
          rw [h0, List.take_of_length_le (by omega)]
          simp [evalW, unpairWord_pairWord]
        simp only [wExtend, evalW, hnest, unpairWord_pairWord, Option.map_some, Option.getD_some,
          List.length_replicate]
      have hCanP : InSigmaP (k + 1) emptyOracle (fun z => evalB emptyOracle (isCanonAt j) z) :=
        inSigmaP_mono (Nat.zero_le _) ⟨⟨0, true, 0, 0, isCanonAt j⟩, rfl, rfl, fun _ => by
          simp [OracleAltMachine.accepts, evalAlt]⟩
      rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
      · have hInnerS : InSigmaP (k + 1) emptyOracle (innerV true) :=
          inSigmaP_mono (by omega : rem + 1 ≤ k + 1) (hInnerM true)
        have hAnd := inSigmaP_and hCanP hInnerS
        have heqL : (fun z => evalB emptyOracle (isCanonAt j) z && innerV true z) = sliceLang j := by
          funext z
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, sliceLang, decide_eq_true_eq]
          constructor
          · rintro ⟨hcan, hin⟩
            obtain ⟨x, done, pref, rfl, hlen, hv⟩ := (hCanonIff j hj z).mp hcan
            refine ⟨x, done, pref, rfl, hlen, hv, ?_⟩
            unfold prefixEval
            rw [hlen]
            simp only [htop, ↓reduceIte, hlt, hpar, decide_true, hrem]
            rw [prefix_take_iff hv.2.2]
            simp only [innerV, decide_eq_true_eq, evalAlt, stateWord, evalW, unpairWord_pairWord,
              Option.map_some, Option.getD_some] at hin
            obtain ⟨suf, hsuf, hrest⟩ := hin
            rw [evalAlt_comp_wMapBase emptyOracle rem wExtend V _ false _] at hrest
            rw [hExtEq x done pref suf hlen] at hrest
            exact ⟨suf, hsuf, hrest⟩
          · rintro ⟨x, done, pref, rfl, hlen, hv, hpe⟩
            refine ⟨(hCanonIff j hj _).mpr ⟨x, done, pref, rfl, hlen, hv⟩, ?_⟩
            unfold prefixEval at hpe
            rw [hlen] at hpe
            simp only [htop, ↓reduceIte, hlt, hpar, decide_true, hrem] at hpe
            rw [prefix_take_iff hv.2.2] at hpe
            obtain ⟨suf, hsuf, hrest⟩ := hpe
            simp only [innerV, decide_eq_true_eq, evalAlt, stateWord, evalW, unpairWord_pairWord,
              Option.map_some, Option.getD_some]
            refine ⟨suf, hsuf, ?_⟩
            rw [evalAlt_comp_wMapBase emptyOracle rem wExtend V _ false _]
            rwa [hExtEq x done pref suf hlen]
        rwa [heqL] at hAnd
      · have hjpos : 1 ≤ j := by omega
        have hInnerS : InSigmaP (k + 1) emptyOracle (innerV false) :=
          inPiP_subset_inSigmaP_succ (inPiP_mono (by omega : rem + 1 ≤ k) (hInnerM false))
        have hAnd := inSigmaP_and hCanP hInnerS
        have heqL : (fun z => evalB emptyOracle (isCanonAt j) z && innerV false z) = sliceLang j := by
          funext z
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, sliceLang, decide_eq_true_eq]
          constructor
          · rintro ⟨hcan, hin⟩
            obtain ⟨x, done, pref, rfl, hlen, hv⟩ := (hCanonIff j hj z).mp hcan
            refine ⟨x, done, pref, rfl, hlen, hv, ?_⟩
            unfold prefixEval
            rw [hlen]
            have hnot0 : ¬ (j % 2 = 0) := by omega
            simp only [htop, ↓reduceIte, hlt, hnot0, decide_false, Bool.false_eq_true, hrem]
            rw [prefix_take_forall_iff hv.2.2]
            intro suf hsuf
            simp only [innerV, decide_eq_true_eq, evalAlt, stateWord, evalW, unpairWord_pairWord,
              Option.map_some, Option.getD_some] at hin
            have hrest := hin suf hsuf
            rw [evalAlt_comp_wMapBase emptyOracle rem wExtend V _ true _] at hrest
            rwa [hExtEq x done pref suf hlen] at hrest
          · rintro ⟨x, done, pref, rfl, hlen, hv, hpe⟩
            refine ⟨(hCanonIff j hj _).mpr ⟨x, done, pref, rfl, hlen, hv⟩, ?_⟩
            unfold prefixEval at hpe
            rw [hlen] at hpe
            have hnot0 : ¬ (j % 2 = 0) := by omega
            simp only [htop, ↓reduceIte, hlt, hnot0, decide_false, Bool.false_eq_true, hrem] at hpe
            rw [prefix_take_forall_iff hv.2.2] at hpe
            simp only [innerV, decide_eq_true_eq, evalAlt, stateWord, evalW, unpairWord_pairWord,
              Option.map_some, Option.getD_some]
            intro suf hsuf
            rw [evalAlt_comp_wMapBase emptyOracle rem wExtend V _ true _]
            rw [hExtEq x done pref suf hlen]
            exact hpe suf hsuf
        rwa [heqL] at hAnd
  -- Combine all `j ≤ k + 1` via finite disjunction.
  have hUnion : ∀ (N : Nat), N ≤ k + 1 →
      InSigmaP (k + 1) emptyOracle (fun z => (List.range (N + 1)).any fun j => sliceLang j z) := by
    intro N
    induction N with
    | zero =>
      intro _
      have heq : (fun z => (List.range 1).any fun j => sliceLang j z) = sliceLang 0 := by
        funext z; simp [List.range_succ]
      rw [heq]; exact hSliceIn 0 (Nat.zero_le _)
    | succ N ih =>
      intro hle
      have heq : (fun z => (List.range (N + 2)).any fun j => sliceLang j z) =
          (fun z => ((List.range (N + 1)).any fun j => sliceLang j z) || sliceLang (N + 1) z) := by
        funext z; simp [List.range_succ, Bool.or_assoc]
      rw [heq]
      exact inSigmaP_or (ih (by omega)) (hSliceIn (N + 1) hle)
  have hFinal : (fun z => (List.range (k + 2)).any fun j => sliceLang j z) = prefixLang V c d k := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, sliceLang, prefixLang, decide_eq_true_eq]
    constructor
    · rintro ⟨j, _, x, done, pref, hz, _, hv, hpe⟩
      exact ⟨x, done, pref, hz, hv, hpe⟩
    · rintro ⟨x, done, pref, hz, hv, hpe⟩
      exact ⟨done.length, by have := hv.1; omega, x, done, pref, hz, rfl, hv, hpe⟩
  rw [← hFinal]
  exact hUnion (k + 1) (Nat.le_refl _)

/-- **Flagship Theorem 1A (Generalized Karp–Lipton Advice Collapse for Arbitrary Level `k`):**
For every `k : Nat`, if both `Σ_{k+1}^P ⊆ Σ_k^P/poly` and `Π_{k+1}^P ⊆ Σ_k^P/poly`, then
`Π_{k+2}^P ⊆ Σ_{k+2}^P`, hence `Σ_{k+2}^P = Π_{k+2}^P` and `PH` collapses to `Σ_{k+2}^P`. -/
theorem generalized_karp_lipton_advice_collapse (k : Nat)
    (hSig : ∀ L : Word → Bool, InSigmaP (k + 1) emptyOracle L → InSigmaPAdvice k L)
    (hPi : ∀ L : Word → Bool, InPiP (k + 1) emptyOracle L → InSigmaPAdvice k L) :
    (∀ L : Word → Bool, InSigmaP (k + 2) emptyOracle L ↔ InPiP (k + 2) emptyOracle L) ∧
    PHCollapsesTo (k + 2) := by
  classical
  have hCollapsePi : ∀ L : Word → Bool, InPiP (k + 2) emptyOracle L →
      InSigmaP (k + 2) emptyOracle L := by
    intro L hL
    obtain ⟨L₁, c₀, d₀, hL₁, hLiff⟩ := (inPiP_succ_iff (k + 1) emptyOracle L).mp hL
    obtain ⟨M₁, hlev₁, hpol₁, hacc₁⟩ := hL₁
    let V := M₁.verifier
    let c := M₁.wConst
    let d := M₁.wDeg
    let P_lang := prefixLang V c d k
    have hPinS : InSigmaP (k + 1) emptyOracle P_lang := prefixLang_in_sigmaP V c d k
    have hPadvS : InSigmaPAdvice k P_lang := hSig P_lang hPinS
    have hPadvP : InPiPAdvice k P_lang :=
      (inPiPAdvice_iff_complement_inSigmaPAdvice k P_lang).mpr
        (hPi _ ((inSigmaP_iff_complement_inPiP (k + 1) emptyOracle P_lang).mp hPinS))
    obtain ⟨L_S, A_S, cS, dS, hLS_in, hAS_len, hLS_iff⟩ := inSigmaPAdvice_cumulative hPadvS
    obtain ⟨L_P, A_P, cP, dP, hLP_in, hAP_len, hLP_iff⟩ := inPiPAdvice_cumulative hPadvP
    -- Compute polynomial upper bound `N(x)` on `|stateWord (pairWord x y₁) done pref|` for all
    -- `|y₁| ≤ c₀ * (|x| + 1)^d₀` and valid states `(done, pref)`.
    let dY := max 1 d₀
    let cY := 3 + c₀
    let cM := c * (cY + 1) ^ d
    let dM := dY * d
    let cState := 2 * cY + (4 * (k + 1) + 1) * cM + 2 * (k + 1) + 2
    let dState := max dY dM
    let N_bound (n : Nat) : Nat := cState * (n + 1) ^ dState
    have hStateLe : ∀ (x y₁ : Word) (done : List Word) (pref : Word),
        y₁.length ≤ c₀ * (x.length + 1) ^ d₀ →
        ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) done pref →
        (stateWord (pairWord x y₁) done pref).length ≤ N_bound x.length := by
      intro x y₁ done pref hy₁ hv
      have hpw : (pairWord x y₁).length ≤ cY * (x.length + 1) ^ dY := by
        rw [pairWord_length]
        have h0 : x.length + 1 ≤ (x.length + 1) ^ dY :=
          Nat.le_self_pow (by omega : dY ≠ 0) (x.length + 1)
        have h1 : y₁.length ≤ c₀ * (x.length + 1) ^ dY :=
          Nat.le_trans hy₁ (Nat.mul_le_mul_left c₀
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 d₀)))
        have hd : cY * (x.length + 1) ^ dY =
            3 * (x.length + 1) ^ dY + c₀ * (x.length + 1) ^ dY := by ring
        omega
      have hmLe : c * ((pairWord x y₁).length + 1) ^ d ≤ cM * (x.length + 1) ^ dM :=
        poly_comp_le hpw
      have hsl := stateWord_length_le (x := pairWord x y₁) hv
      set M := (x.length + 1) ^ dState
      have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpwM := poly_mono_M2 M hpw (le_max_left dY dM) rfl
      have hmM := poly_mono_M2 M hmLe (le_max_right dY dM) rfl
      have hdist : cState * M =
          2 * (cY * M) + (4 * (k + 1) + 1) * (cM * M) + (2 * (k + 1) + 2) * M := by ring
      have h4k : 2 * (k + 1) * (2 * (c * ((pairWord x y₁).length + 1) ^ d) + 1) +
          c * ((pairWord x y₁).length + 1) ^ d + 2 ≤
          (4 * (k + 1) + 1) * (cM * M) + (2 * (k + 1) + 2) * M := by
        have hmul : 2 * (k + 1) * (2 * (c * ((pairWord x y₁).length + 1) ^ d) + 1) +
            c * ((pairWord x y₁).length + 1) ^ d + 2 =
            (4 * (k + 1) + 1) * (c * ((pairWord x y₁).length + 1) ^ d) + (2 * (k + 1) + 2) := by
          ring
        have hstep1 := Nat.mul_le_mul_left (4 * (k + 1) + 1) hmM
        have hstep2 : 2 * (k + 1) + 2 ≤ (2 * (k + 1) + 2) * M := Nat.le_mul_of_pos_right _ h1M
        omega
      change (stateWord (pairWord x y₁) done pref).length ≤ cState * M
      omega
    -- Bound on paired advice `pairWord (A_S (N_bound |x|)) (A_P (N_bound |x|))`:
    let cAS := cS * (cState + 1) ^ dS
    let dAS := dState * dS
    let cAP := cP * (cState + 1) ^ dP
    let dAP := dState * dP
    let cAdv := 2 * cAS + cAP + 1
    let dAdv := max dAS dAP
    have hAdvLen : ∀ x : Word,
        (pairWord (A_S (N_bound x.length)) (A_P (N_bound x.length))).length ≤
          cAdv * (x.length + 1) ^ dAdv := by
      intro x
      have h1 : (A_S (N_bound x.length)).length ≤ cAS * (x.length + 1) ^ dAS :=
        Nat.le_trans (hAS_len (N_bound x.length)) (poly_comp_le (Nat.le_refl (N_bound x.length)))
      have h2 : (A_P (N_bound x.length)).length ≤ cAP * (x.length + 1) ^ dAP :=
        Nat.le_trans (hAP_len (N_bound x.length)) (poly_comp_le (Nat.le_refl (N_bound x.length)))
      rw [pairWord_length]
      set M := (x.length + 1) ^ dAdv
      have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h1' := poly_mono_M2 M h1 (le_max_left dAS dAP) rfl
      have h2' := poly_mono_M2 M h2 (le_max_right dAS dAP) rfl
      have hdist : cAdv * M = 2 * (cAS * M) + cAP * M + M := by ring
      omega
    -- Helper combinators on `u = pairWord (pairWord x adv) st` where `adv = pairWord aS aP`
    -- and `st = pairWord y₁ (pairWord doneW pref)`:
    let eX : OracleWordOp := .fst (.fst .id)
    let eAS : OracleWordOp := .fst (.snd (.fst .id))
    let eAP : OracleWordOp := .snd (.snd (.fst .id))
    let eY1 : OracleWordOp := .fst (.snd .id)
    let eDone : OracleWordOp := .fst (.snd (.snd .id))
    let ePref : OracleWordOp := .snd (.snd (.snd .id))
    let eXY1 : OracleWordOp := .pair eX eY1
    let eCurSt : OracleWordOp := .pair eXY1 (.pair eDone ePref)
    let ePushSt : OracleWordOp :=
      .pair eXY1 (.pair (.append eDone (.pair ePref (.const []))) (.const []))
    let eExt0St : OracleWordOp := .pair eXY1 (.pair eDone (.append ePref (.const [false])))
    let eExt1St : OracleWordOp := .pair eXY1 (.pair eDone (.append ePref (.const [true])))
    -- Checkers for `S_a` (`InSigmaP k`) and `P_a` (`InPiP k`) on an expression `eS`:
    let mkS (eS : OracleWordOp) : Word → Bool :=
      fun u => L_S (evalW emptyOracle (.pair eS eAS) u)
    let mkP (eS : OracleWordOp) : Word → Bool :=
      fun u => L_P (evalW emptyOracle (.pair eS eAP) u)
    have hmkS : ∀ eS, InSigmaP k emptyOracle (mkS eS) := fun eS => inSigmaP_comp _ hLS_in
    have hmkP : ∀ eS, InPiP k emptyOracle (mkP eS) := fun eS => inPiP_comp _ hLP_in
    -- Polynomial-time helper putting any `OracleBoolOp` into `Σ_k^P` and `Π_k^P`:
    have hOpS : ∀ p : OracleBoolOp, InSigmaP k emptyOracle (fun u => evalB emptyOracle p u) :=
      fun p => inSigmaP_mono (Nat.zero_le k) ⟨⟨0, true, 0, 0, p⟩, rfl, rfl, fun _ => by
        simp [OracleAltMachine.accepts, evalAlt]⟩
    have hOpP : ∀ p : OracleBoolOp, InPiP k emptyOracle (fun u => evalB emptyOracle p u) :=
      fun p => inPiP_mono (Nat.zero_le k) ((inSigmaP_zero_iff_inPiP_zero emptyOracle _).mp
        ⟨⟨0, true, 0, 0, p⟩, rfl, rfl, fun _ => by simp [OracleAltMachine.accepts, evalAlt]⟩)
    -- Helper: `P_pred → S_pred` (`!P_pred || S_pred`) lies in `Σ_k^P`:
    have hImpPS : ∀ {P1 S1 : Word → Bool},
        InPiP k emptyOracle P1 → InSigmaP k emptyOracle S1 →
        InSigmaP k emptyOracle (fun u => !P1 u || S1 u) := fun h1 h2 =>
      inSigmaP_or ((inPiP_iff_complement_inSigmaP k emptyOracle _).mp h1) h2
    -- Helper: `S_pred → P_pred` (`!S_pred || P_pred`) lies in `Π_k^P`:
    have hImpSP : ∀ {S1 P1 : Word → Bool},
        InSigmaP k emptyOracle S1 → InPiP k emptyOracle P1 →
        InPiP k emptyOracle (fun u => !S1 u || P1 u) := fun h1 h2 =>
      inPiP_or ((inSigmaP_iff_complement_inPiP k emptyOracle _).mp h1) h2
    -- Guard checking valid `(y₁, done, pref)` with `done.length = j`:
    let gValidAt (j : Nat) : OracleBoolOp :=
      .and (.leLen eY1 (.polyPad c₀ d₀ eX))
        (.and (.eq (wCanonListFrom eDone 0 j) eDone)
          (.and (.allEntries eDone (.leLen (.snd .id) (.polyPad c d (.comp eXY1 (.fst .id)))))
            (.leLen ePref (.polyPad c d eXY1))))
    have hgValidAt_iff : ∀ (j : Nat) (x adv y₁ doneW pref : Word), j ≤ k + 1 →
        (evalB emptyOracle (gValidAt j) (pairWord (pairWord x adv) (pairWord y₁ (pairWord doneW pref))) = true ↔
          y₁.length ≤ c₀ * (x.length + 1) ^ d₀ ∧
          ∃ done : List Word, doneW = encodeWordList done ∧ done.length = j ∧
            ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) done pref) := by
      intro j x adv y₁ doneW pref hj
      constructor
      · intro h
        simp only [gValidAt, eY1, eX, eDone, ePref, eXY1, evalB, evalW, unpairWord_pairWord,
          Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          decide_eq_true_eq, List.length_replicate] at h
        obtain ⟨hy₁, hcan, hall, hpref⟩ := h
        have hcan' : evalW emptyOracle (wCanonListFrom .id 0 j) doneW = doneW := by
          rw [evalW_wCanonListFrom] at hcan ⊢
          simpa [evalW, unpairWord_pairWord] using hcan
        obtain ⟨done, hlen, rfl⟩ := (evalW_wCanonListFrom_eq_self_iff emptyOracle j doneW).mp hcan'
        refine ⟨hy₁, done, rfl, hlen, by omega, fun w hw => ?_, hpref⟩
        have hwm : w ∈ decodeWordList (encodeWordList done) := by
          rwa [decodeWordList_encodeWordList]
        simpa [unpairWord_pairWord] using hall w hwm
      · rintro ⟨hy₁, done, rfl, hlen, hv⟩
        simp only [gValidAt, eY1, eX, eDone, ePref, eXY1, evalB, evalW, unpairWord_pairWord,
          Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          decide_eq_true_eq, List.length_replicate, decodeWordList_encodeWordList]
        refine ⟨hy₁, ?_, fun w hw => hv.2.1 w hw, hv.2.2⟩
        have h := (evalW_wCanonListFrom_eq_self_iff emptyOracle j (encodeWordList done)).mpr
          ⟨done, hlen, rfl⟩
        rw [evalW_wCanonListFrom] at h ⊢
        simpa [evalW, unpairWord_pairWord] using h
    -- Length bound on `st = pairWord y₁ (pairWord (encodeWordList done) pref)` for `∀ st`:
    have hStLen : ∀ (x y₁ : Word) (done : List Word) (pref : Word),
        y₁.length ≤ c₀ * (x.length + 1) ^ d₀ →
        ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) done pref →
        (pairWord y₁ (pairWord (encodeWordList done) pref)).length ≤ N_bound x.length := by
      intro x y₁ done pref hy₁ hv
      have hs := hStateLe x y₁ done pref hy₁ hv
      simp only [stateWord, pairWord_length] at hs ⊢
      omega
    -- Quantifier bound on `pairWord x adv` exceeds `N_bound x.length`:
    have hBoundAdv : ∀ (x adv : Word), N_bound x.length ≤ cState * ((pairWord x adv).length + 1) ^ dState := by
      intro x adv
      refine Nat.mul_le_mul_left cState (Nat.pow_le_pow_left ?_ dState)
      rw [pairWord_length]; omega
    -- Build each `Π_{k+1}^P` clause on `z = pairWord x adv`:
    -- (1) Agreement `S → P` (`∀ st, valid_j → S_a → P_a`) and `P → S` (`∀ st, valid_j → P_a → S_a`):
    let clauseAt (j : Nat) : Word → Bool := fun z =>
      decide (∀ st : Word, st.length ≤ cState * (z.length + 1) ^ dState →
        evalB emptyOracle (gValidAt j) (pairWord z st) = true →
        (mkS eCurSt (pairWord z st) = true → mkP eCurSt (pairWord z st) = true) ∧
        (mkP eCurSt (pairWord z st) = true → mkS eCurSt (pairWord z st) = true) ∧
        (j = k + 1 →
          (mkP eCurSt (pairWord z st) = true →
            evalB emptyOracle (.comp V (wNestBlocks eXY1 eDone (k + 1))) (pairWord z st) = true) ∧
          (evalB emptyOracle (.comp V (wNestBlocks eXY1 eDone (k + 1))) (pairWord z st) = true →
            mkS eCurSt (pairWord z st) = true)) ∧
        (j < k + 1 →
          evalB emptyOracle (.eq (wUnaryLen ePref) (.polyPad c d eXY1)) (pairWord z st) = true →
          (mkP eCurSt (pairWord z st) = true → mkS ePushSt (pairWord z st) = true) ∧
          (mkP ePushSt (pairWord z st) = true → mkS eCurSt (pairWord z st) = true)) ∧
        (j < k + 1 → j % 2 = 0 →
          evalB emptyOracle (.not (.eq (wUnaryLen ePref) (.polyPad c d eXY1))) (pairWord z st) = true →
          (mkP eCurSt (pairWord z st) = true →
            mkS ePushSt (pairWord z st) = true ∨ mkS eExt0St (pairWord z st) = true ∨
            mkS eExt1St (pairWord z st) = true) ∧
          ((mkP ePushSt (pairWord z st) = true ∨ mkP eExt0St (pairWord z st) = true ∨
            mkP eExt1St (pairWord z st) = true) → mkS eCurSt (pairWord z st) = true)) ∧
        (j < k + 1 → j % 2 = 1 →
          evalB emptyOracle (.not (.eq (wUnaryLen ePref) (.polyPad c d eXY1))) (pairWord z st) = true →
          (mkP eCurSt (pairWord z st) = true →
            mkS ePushSt (pairWord z st) = true ∧ mkS eExt0St (pairWord z st) = true ∧
            mkS eExt1St (pairWord z st) = true) ∧
          ((mkP ePushSt (pairWord z st) = true ∧ mkP eExt0St (pairWord z st) = true ∧
            mkP eExt1St (pairWord z st) = true) → mkS eCurSt (pairWord z st) = true)))
    have hClausePi : ∀ j : Nat, InPiP (k + 1) emptyOracle (clauseAt j) := by
      intro j
      -- Split into two `∀ st` conjuncts: the `S → P` part (`Π_k` body) and the Bellman `P → S` part (`Σ_k` body)!
      let bodySP : Word → Bool := fun u =>
        !evalB emptyOracle (gValidAt j) u || (!mkS eCurSt u || mkP eCurSt u)
      have hBodySP : InPiP k emptyOracle bodySP :=
        inPiP_or (hOpP (.not (gValidAt j))) (hImpSP (hmkS eCurSt) (hmkP eCurSt))
      let pAtMax : OracleBoolOp := .eq (wUnaryLen ePref) (.polyPad c d eXY1)
      let pBaseV : OracleBoolOp := .comp V (wNestBlocks eXY1 eDone (k + 1))
      let bodyBell : Word → Bool := fun u =>
        !evalB emptyOracle (gValidAt j) u ||
        ((!mkP eCurSt u || mkS eCurSt u) &&
         (if j = k + 1 then
            (!mkP eCurSt u || evalB emptyOracle pBaseV u) &&
            (!evalB emptyOracle pBaseV u || mkS eCurSt u)
          else true) &&
         (if j < k + 1 then
            (!evalB emptyOracle pAtMax u ||
              ((!mkP eCurSt u || mkS ePushSt u) && (!mkP ePushSt u || mkS eCurSt u))) &&
            (if j % 2 = 0 then
              (evalB emptyOracle pAtMax u ||
                ((!mkP eCurSt u || (mkS ePushSt u || (mkS eExt0St u || mkS eExt1St u))) &&
                 (!(mkP ePushSt u || (mkP eExt0St u || mkP eExt1St u)) || mkS eCurSt u)))
            else if j % 2 = 1 then
              (evalB emptyOracle pAtMax u ||
                ((!mkP eCurSt u || (mkS ePushSt u && (mkS eExt0St u && mkS eExt1St u))) &&
                 (!(mkP ePushSt u && (mkP eExt0St u && mkP eExt1St u)) || mkS eCurSt u)))
            else true)
          else true))
      have hBodyBell : InSigmaP k emptyOracle bodyBell := by
        have hTrueS : InSigmaP k emptyOracle (fun _ => true) := hOpS (.const true)
        have hPS0 : InSigmaP k emptyOracle (fun u => !mkP eCurSt u || mkS eCurSt u) :=
          hImpPS (hmkP eCurSt) (hmkS eCurSt)
        have hBaseS : InSigmaP k emptyOracle (fun u =>
            if j = k + 1 then
              (!mkP eCurSt u || evalB emptyOracle pBaseV u) &&
              (!evalB emptyOracle pBaseV u || mkS eCurSt u)
            else true) := by
          split_ifs
          · exact inSigmaP_and (hImpPS (hmkP eCurSt) (hOpS pBaseV))
              (hImpPS (hOpP pBaseV) (hmkS eCurSt))
          · exact hTrueS
        have hStepS : InSigmaP k emptyOracle (fun u =>
            if j < k + 1 then
              (!evalB emptyOracle pAtMax u ||
                ((!mkP eCurSt u || mkS ePushSt u) && (!mkP ePushSt u || mkS eCurSt u))) &&
              (if j % 2 = 0 then
                (evalB emptyOracle pAtMax u ||
                  ((!mkP eCurSt u || (mkS ePushSt u || (mkS eExt0St u || mkS eExt1St u))) &&
                   (!(mkP ePushSt u || (mkP eExt0St u || mkP eExt1St u)) || mkS eCurSt u)))
              else if j % 2 = 1 then
                (evalB emptyOracle pAtMax u ||
                  ((!mkP eCurSt u || (mkS ePushSt u && (mkS eExt0St u && mkS eExt1St u))) &&
                   (!(mkP ePushSt u && (mkP eExt0St u && mkP eExt1St u)) || mkS eCurSt u)))
              else true)
            else true) := by
          split_ifs
          · refine inSigmaP_and
              (inSigmaP_or (hOpS (.not pAtMax))
                (inSigmaP_and (hImpPS (hmkP eCurSt) (hmkS ePushSt))
                  (hImpPS (hmkP ePushSt) (hmkS eCurSt))))
              (inSigmaP_or (hOpS pAtMax)
                (inSigmaP_and
                  (hImpPS (hmkP eCurSt) (inSigmaP_or (hmkS ePushSt)
                    (inSigmaP_or (hmkS eExt0St) (hmkS eExt1St))))
                  (hImpPS (inPiP_or (hmkP ePushSt) (inPiP_or (hmkP eExt0St) (hmkP eExt1St)))
                    (hmkS eCurSt))))
          · refine inSigmaP_and
              (inSigmaP_or (hOpS (.not pAtMax))
                (inSigmaP_and (hImpPS (hmkP eCurSt) (hmkS ePushSt))
                  (hImpPS (hmkP ePushSt) (hmkS eCurSt))))
              (inSigmaP_or (hOpS pAtMax)
                (inSigmaP_and
                  (hImpPS (hmkP eCurSt) (inSigmaP_and (hmkS ePushSt)
                    (inSigmaP_and (hmkS eExt0St) (hmkS eExt1St))))
                  (hImpPS (inPiP_and (hmkP ePushSt) (inPiP_and (hmkP eExt0St) (hmkP eExt1St)))
                    (hmkS eCurSt))))
          · refine inSigmaP_and
              (inSigmaP_or (hOpS (.not pAtMax))
                (inSigmaP_and (hImpPS (hmkP eCurSt) (hmkS ePushSt))
                  (hImpPS (hmkP ePushSt) (hmkS eCurSt))))
              hTrueS
          · exact hTrueS
        exact inSigmaP_or (hOpS (.not (gValidAt j)))
          (inSigmaP_and (inSigmaP_and hPS0 hBaseS) hStepS)
      let allSP : Word → Bool := fun z =>
        decide (∀ st : Word, st.length ≤ cState * (z.length + 1) ^ dState → bodySP (pairWord z st) = true)
      let allBell : Word → Bool := fun z =>
        decide (∀ st : Word, st.length ≤ cState * (z.length + 1) ^ dState → bodyBell (pairWord z st) = true)
      have hAllSP : InPiP (k + 1) emptyOracle allSP :=
        inPiP_forall_any_level (c := cState) (d := dState) hBodySP fun z => by simp [allSP]
      have hAllBell : InPiP (k + 1) emptyOracle allBell :=
        (inPiP_succ_iff k emptyOracle allBell).mpr ⟨bodyBell, cState, dState, hBodyBell,
          fun z => by simp [allBell]⟩
      have hComb := inPiP_and hAllSP hAllBell
      have heqC : (fun z => allSP z && allBell z) = clauseAt j := by
        funext z
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, allSP, allBell, clauseAt, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩ st hst hv
          have h1' := h1 st hst
          have h2' := h2 st hst
          simp only [bodySP, bodyBell, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1' h2'
          have himp : ∀ {a b : Bool}, (!a || b) = true → a = true → b = true := by
            intro a b h ha; simp [ha] at h; exact h
          refine ⟨fun hS => himp h1' hS, fun hP => himp h2'.1.1 hP, ?_, ?_, ?_, ?_⟩
          · intro hjk
            have hb := h2'.1.2
            simp only [hjk, ↓reduceIte, Bool.and_eq_true] at hb
            exact ⟨fun hP => himp hb.1 hP, fun hV => himp hb.2 hV⟩
          · intro hlt hmax
            have hs := h2'.2
            simp only [hlt, ↓reduceIte, Bool.and_eq_true] at hs
            have hm := hs.1
            change (!evalB emptyOracle pAtMax (pairWord z st) || _) = true at hm
            rw [show evalB emptyOracle pAtMax (pairWord z st) = true from hmax] at hm
            simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hm
            exact ⟨fun hP => himp hm.1 hP, fun hP => himp hm.2 hP⟩
          · intro hlt hpar hnotmax
            have hmf : evalB emptyOracle pAtMax (pairWord z st) = false := by
              simpa only [pAtMax, evalB, Bool.not_eq_true'] using hnotmax
            have hs := h2'.2
            simp only [hlt, hpar, hmf, ↓reduceIte, Bool.false_or, Bool.and_eq_true] at hs
            constructor
            · intro hP
              have hres := himp hs.2.1 hP
              simp only [Bool.or_eq_true] at hres
              rcases hres with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            · rintro (h | h | h)
              · exact himp hs.2.2 (by simp only [h, Bool.true_or])
              · exact himp hs.2.2 (by simp only [h, Bool.true_or, Bool.or_true])
              · exact himp hs.2.2 (by simp only [h, Bool.or_true])
          · intro hlt hpar hnotmax
            have hmf : evalB emptyOracle pAtMax (pairWord z st) = false := by
              simpa only [pAtMax, evalB, Bool.not_eq_true'] using hnotmax
            have hs := h2'.2
            simp only [hlt, hpar, Nat.one_ne_zero, hmf, ↓reduceIte, Bool.false_or,
              Bool.and_eq_true] at hs
            constructor
            · intro hP
              have hres := himp hs.2.1 hP
              simp only [Bool.and_eq_true] at hres
              exact ⟨hres.1, hres.2.1, hres.2.2⟩
            · rintro ⟨h1p, h2p, h3p⟩
              exact himp hs.2.2 (by simp only [h1p, h2p, h3p, Bool.and_self])
        · intro hall
          refine ⟨fun st hst => ?_, fun st hst => ?_⟩
          · by_cases hv : evalB emptyOracle (gValidAt j) (pairWord z st) = true
            · have h := (hall st hst hv).1
              simp only [bodySP, hv, Bool.not_true, Bool.false_or, Bool.or_eq_true,
                Bool.not_eq_true']
              cases hS : mkS eCurSt (pairWord z st)
              · exact Or.inl rfl
              · exact Or.inr (h hS)
            · simp only [bodySP, Bool.eq_false_iff.mpr hv, Bool.not_false, Bool.true_or]
          · by_cases hv : evalB emptyOracle (gValidAt j) (pairWord z st) = true
            · obtain ⟨_, hPS, hB, hM, hE, hA⟩ := hall st hst hv
              simp only [bodyBell, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true]
              have hMkImp : ∀ {a b : Bool}, (a = true → b = true) → (!a || b) = true := by
                intro a b h; cases a with
                | false => rfl
                | true => simp only [Bool.not_true, Bool.false_or, h rfl]
              refine ⟨⟨hMkImp hPS, ?_⟩, ?_⟩
              · split_ifs with hjk
                · obtain ⟨hB1, hB2⟩ := hB hjk
                  simp only [Bool.and_eq_true]
                  exact ⟨hMkImp hB1, hMkImp hB2⟩
                · rfl
              · split_ifs with hlt hpar hpar1
                · simp only [Bool.and_eq_true]
                  refine ⟨?_, ?_⟩
                  · cases hmx : evalB emptyOracle pAtMax (pairWord z st)
                    · simp only [Bool.not_false, Bool.true_or]
                    · obtain ⟨hM1, hM2⟩ := hM hlt hmx
                      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true]
                      exact ⟨hMkImp hM1, hMkImp hM2⟩
                  · cases hmx : evalB emptyOracle pAtMax (pairWord z st)
                    · obtain ⟨hE1, hE2⟩ := hE hlt hpar (by
                        show (!evalB emptyOracle pAtMax (pairWord z st)) = true
                        rw [hmx]; rfl)
                      simp only [Bool.false_or, Bool.and_eq_true]
                      refine ⟨hMkImp fun hP => ?_, hMkImp fun hOr => ?_⟩
                      · rcases hE1 hP with h | h | h
                        · simp only [h, Bool.true_or]
                        · simp only [h, Bool.true_or, Bool.or_true]
                        · simp only [h, Bool.or_true]
                      · simp only [Bool.or_eq_true] at hOr
                        rcases hOr with h | h | h
                        · exact hE2 (Or.inl h)
                        · exact hE2 (Or.inr (Or.inl h))
                        · exact hE2 (Or.inr (Or.inr h))
                    · simp only [Bool.true_or]
                · simp only [Bool.and_eq_true]
                  refine ⟨?_, ?_⟩
                  · cases hmx : evalB emptyOracle pAtMax (pairWord z st)
                    · simp only [Bool.not_false, Bool.true_or]
                    · obtain ⟨hM1, hM2⟩ := hM hlt hmx
                      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true]
                      exact ⟨hMkImp hM1, hMkImp hM2⟩
                  · cases hmx : evalB emptyOracle pAtMax (pairWord z st)
                    · obtain ⟨hA1, hA2⟩ := hA hlt hpar1 (by
                        show (!evalB emptyOracle pAtMax (pairWord z st)) = true
                        rw [hmx]; rfl)
                      simp only [Bool.false_or, Bool.and_eq_true]
                      refine ⟨hMkImp fun hP => ?_, hMkImp fun hAnd => ?_⟩
                      · obtain ⟨r1, r2, r3⟩ := hA1 hP
                        simp only [r1, r2, r3, Bool.and_self]
                      · simp only [Bool.and_eq_true] at hAnd
                        exact hA2 ⟨hAnd.1, hAnd.2.1, hAnd.2.2⟩
                    · simp only [Bool.true_or]
                · simp only [Bool.and_true]
                  cases hmx : evalB emptyOracle pAtMax (pairWord z st)
                  · simp only [Bool.not_false, Bool.true_or]
                  · obtain ⟨hM1, hM2⟩ := hM hlt hmx
                    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true]
                    exact ⟨hMkImp hM1, hMkImp hM2⟩
                · rfl
            · simp only [bodyBell, Bool.eq_false_iff.mpr hv, Bool.not_false, Bool.true_or]
      rwa [heqC] at hComb
    -- Conjoin `clauseAt j` over all `j = 0 .. k + 1`:
    let goodAdv : Word → Bool := fun z => (List.range (k + 2)).all fun j => clauseAt j z
    have hGoodPi : InPiP (k + 1) emptyOracle goodAdv := by
      have hAll : ∀ N : Nat,
          InPiP (k + 1) emptyOracle (fun z => (List.range (N + 1)).all fun j => clauseAt j z) := by
        intro N
        induction N with
        | zero =>
          have heq : (fun z => (List.range 1).all fun j => clauseAt j z) = clauseAt 0 := by
            funext z; simp [List.range_succ]
          rw [heq]; exact hClausePi 0
        | succ N ih =>
          have heq : (fun z => (List.range (N + 2)).all fun j => clauseAt j z) =
              (fun z => ((List.range (N + 1)).all fun j => clauseAt j z) && clauseAt (N + 1) z) := by
            funext z; simp [List.range_succ, Bool.and_assoc]
          rw [heq]; exact inPiP_and ih (hClausePi (N + 1))
      exact hAll (k + 1)
    -- Root acceptance check: `∀ y₁ (|y₁| ≤ c₀ * (|x| + 1)^d₀), S_a (stateWord (pairWord x y₁) [] [])`:
    let eRootQuery : OracleWordOp :=
      .pair (.pair (.pair (.fst (.fst .id)) (.snd .id)) (.pair (.const []) (.const [])))
        (.fst (.snd (.fst .id)))
    let rootBody : Word → Bool := fun u =>
      !evalB emptyOracle (.leLen (.snd .id) (.polyPad c₀ d₀ (.fst (.fst .id)))) u ||
        L_S (evalW emptyOracle eRootQuery u)
    have hRootBody : InSigmaP k emptyOracle rootBody :=
      inSigmaP_or (hOpS (.not (.leLen (.snd .id) (.polyPad c₀ d₀ (.fst (.fst .id))))))
        (inSigmaP_comp eRootQuery hLS_in)
    let rootCheck : Word → Bool := fun z =>
      decide (∀ y₁ : Word, y₁.length ≤ c₀ * (z.length + 1) ^ d₀ → rootBody (pairWord z y₁) = true)
    have hRootPi : InPiP (k + 1) emptyOracle rootCheck :=
      (inPiP_succ_iff k emptyOracle rootCheck).mpr ⟨rootBody, c₀, d₀, hRootBody,
        fun z => by simp [rootCheck]⟩
    -- Put `L ∈ Σ_{k+2}^P` via `inSigmaP_succ_iff`!
    rw [inSigmaP_succ_iff]
    refine ⟨fun z => goodAdv z && rootCheck z, cAdv, dAdv, inPiP_and hGoodPi hRootPi, fun x => ?_⟩
    rw [hLiff x]
    constructor
    · intro hallY
      let aS := A_S (N_bound x.length)
      let aP := A_P (N_bound x.length)
      let adv := pairWord aS aP
      refine ⟨adv, hAdvLen x, ?_⟩
      simp only [Bool.and_eq_true, goodAdv, rootCheck, List.all_eq_true, List.mem_range,
        decide_eq_true_eq]
      refine ⟨fun j hj => ?_, fun y₁ hy₁ => ?_⟩
      · simp only [clauseAt, decide_eq_true_eq]
        intro st _ hv
        simp only [gValidAt, eY1, eX, eDone, ePref, eXY1, evalB, evalW, unpairWord_pairWord,
          Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          decide_eq_true_eq, List.length_replicate] at hv
        obtain ⟨hy1, hcan, halld, hpref⟩ := hv
        set y₁ := ((unpairWord st).map Prod.fst).getD []
        set r1 := ((unpairWord st).map Prod.snd).getD []
        set doneW := ((unpairWord r1).map Prod.fst).getD []
        set pref := ((unpairWord r1).map Prod.snd).getD []
        have hcan' : evalW emptyOracle (wCanonListFrom .id 0 j) doneW = doneW := by
          rw [evalW_wCanonListFrom] at hcan ⊢
          simpa [evalW, unpairWord_pairWord] using hcan
        obtain ⟨done, hlen, hdoneW⟩ :=
          (evalW_wCanonListFrom_eq_self_iff emptyOracle j doneW).mp hcan'
        have hval : ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) done pref := by
          refine ⟨by omega, fun w hw => ?_, hpref⟩
          have hwm : w ∈ decodeWordList doneW := by
            rw [hdoneW, decodeWordList_encodeWordList]; exact hw
          simpa [unpairWord_pairWord] using halld w hwm
        have hEvCur : evalW emptyOracle (.pair eCurSt eAS) (pairWord (pairWord x adv) st) =
            pairWord (stateWord (pairWord x y₁) done pref) aS := by
          simp [eCurSt, eAS, eXY1, eX, eY1, eDone, ePref, stateWord, evalW, unpairWord_pairWord,
            hdoneW, y₁, r1, doneW, pref, adv]
        have hEvCurP : evalW emptyOracle (.pair eCurSt eAP) (pairWord (pairWord x adv) st) =
            pairWord (stateWord (pairWord x y₁) done pref) aP := by
          simp [eCurSt, eAP, eXY1, eX, eY1, eDone, ePref, stateWord, evalW, unpairWord_pairWord,
            hdoneW, y₁, r1, doneW, pref, adv]
        have hScur : mkS eCurSt (pairWord (pairWord x adv) st) = true ↔
            prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) done pref := by
          simp only [mkS, hEvCur]
          rw [← hLS_iff (N_bound x.length) _ (hStateLe x y₁ done pref hy1 hval)]
          exact prefixLang_stateWord_iff V c d k hval
        have hPcur : mkP eCurSt (pairWord (pairWord x adv) st) = true ↔
            prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) done pref := by
          simp only [mkP, hEvCurP]
          rw [← hLP_iff (N_bound x.length) _ (hStateLe x y₁ done pref hy1 hval)]
          exact prefixLang_stateWord_iff V c d k hval
        refine ⟨fun h => hPcur.mpr (hScur.mp h), fun h => hScur.mpr (hPcur.mp h), ?_, ?_, ?_, ?_⟩
        · intro hjk
          have hdn : done.length = k + 1 := by omega
          have hnest := evalW_wNestBlocks emptyOracle eXY1 eDone (pairWord (pairWord x adv) st)
            (k + 1) done (by simp [eDone, evalW, unpairWord_pairWord, hdoneW, r1, doneW])
            (by omega)
          have hnest' : evalW emptyOracle (wNestBlocks eXY1 eDone (k + 1))
              (pairWord (pairWord x adv) st) = nestBlocks (pairWord x y₁) done := by
            simpa [eXY1, eX, eY1, evalW, unpairWord_pairWord, ← hdn, List.take_length, y₁]
              using hnest
          simp only [evalB, hnest']
          rw [hPcur, hScur, prefixEval_base V _ (k + 1) _ hdn pref]
          exact ⟨id, id⟩
        · intro hlt hmax
          have hplen : pref.length = c * ((pairWord x y₁).length + 1) ^ d := by
            simp only [evalB, evalW_wUnaryLen, evalW, ePref, eXY1, eX, eY1, unpairWord_pairWord,
              Option.map_some, Option.getD_some, beq_iff_eq] at hmax
            have := congrArg List.length hmax
            simpa [List.length_replicate] using this
          have hvP : ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1)
              (done ++ [pref]) [] := by
            refine ⟨by simp; omega, fun w hw => ?_, Nat.zero_le _⟩
            simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with h | rfl
            · exact hval.2.1 w h
            · exact hval.2.2
          have hEvPushS : evalW emptyOracle (.pair ePushSt eAS) (pairWord (pairWord x adv) st) =
              pairWord (stateWord (pairWord x y₁) (done ++ [pref]) []) aS := by
            simp [ePushSt, eAS, eXY1, eX, eY1, eDone, ePref, stateWord, evalW, unpairWord_pairWord,
              hdoneW, encodeWordList_append, encodeWordList, y₁, r1, doneW, pref, adv]
          have hEvPushP : evalW emptyOracle (.pair ePushSt eAP) (pairWord (pairWord x adv) st) =
              pairWord (stateWord (pairWord x y₁) (done ++ [pref]) []) aP := by
            simp [ePushSt, eAP, eXY1, eX, eY1, eDone, ePref, stateWord, evalW, unpairWord_pairWord,
              hdoneW, encodeWordList_append, encodeWordList, y₁, r1, doneW, pref, adv]
          have hSpush : mkS ePushSt (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁)
                (done ++ [pref]) [] := by
            simp only [mkS, hEvPushS]
            rw [← hLS_iff (N_bound x.length) _ (hStateLe x y₁ (done ++ [pref]) [] hy1 hvP)]
            exact prefixLang_stateWord_iff V c d k hvP
          have hPpush : mkP ePushSt (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁)
                (done ++ [pref]) [] := by
            simp only [mkP, hEvPushP]
            rw [← hLP_iff (N_bound x.length) _ (hStateLe x y₁ (done ++ [pref]) [] hy1 hvP)]
            exact prefixLang_stateWord_iff V c d k hvP
          rw [hPcur, hScur, hSpush, hPpush, prefixEval_boundary V _ (k + 1) _ (by omega) hplen]
          exact ⟨id, id⟩
        · intro hlt hpar hnotmax
          have hplt : pref.length < c * ((pairWord x y₁).length + 1) ^ d := by
            simp only [evalB, evalW_wUnaryLen, evalW, ePref, eXY1, eX, eY1, unpairWord_pairWord,
              Option.map_some, Option.getD_some, Bool.not_eq_true', beq_eq_false_iff_ne] at hnotmax
            by_contra hge
            have heq : pref.length = c * ((pairWord x y₁).length + 1) ^ d := by omega
            exact hnotmax (by rw [heq])
          have hvP : ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1)
              (done ++ [pref]) [] := by
            refine ⟨by simp; omega, fun w hw => ?_, Nat.zero_le _⟩
            simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with h | rfl
            · exact hval.2.1 w h
            · exact hval.2.2
          have hv0 : ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1)
              done (pref ++ [false]) :=
            ⟨hval.1, hval.2.1, by simp only [List.length_append, List.length_singleton]; omega⟩
          have hv1 : ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1)
              done (pref ++ [true]) :=
            ⟨hval.1, hval.2.1, by simp only [List.length_append, List.length_singleton]; omega⟩
          have hSpush : mkS ePushSt (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) (done ++ [pref]) [] := by
            have he : evalW emptyOracle (.pair ePushSt eAS) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) (done ++ [pref]) []) aS := by
              simp [ePushSt, eAS, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, encodeWordList_append, encodeWordList, y₁, r1,
                doneW, pref, adv]
            simp only [mkS, he]
            rw [← hLS_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hvP)]
            exact prefixLang_stateWord_iff V c d k hvP
          have hPpush : mkP ePushSt (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) (done ++ [pref]) [] := by
            have he : evalW emptyOracle (.pair ePushSt eAP) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) (done ++ [pref]) []) aP := by
              simp [ePushSt, eAP, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, encodeWordList_append, encodeWordList, y₁, r1,
                doneW, pref, adv]
            simp only [mkP, he]
            rw [← hLP_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hvP)]
            exact prefixLang_stateWord_iff V c d k hvP
          have hS0 : mkS eExt0St (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) done (pref ++ [false]) := by
            have he : evalW emptyOracle (.pair eExt0St eAS) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) done (pref ++ [false])) aS := by
              simp [eExt0St, eAS, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, y₁, r1, doneW, pref, adv]
            simp only [mkS, he]
            rw [← hLS_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hv0)]
            exact prefixLang_stateWord_iff V c d k hv0
          have hP0 : mkP eExt0St (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) done (pref ++ [false]) := by
            have he : evalW emptyOracle (.pair eExt0St eAP) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) done (pref ++ [false])) aP := by
              simp [eExt0St, eAP, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, y₁, r1, doneW, pref, adv]
            simp only [mkP, he]
            rw [← hLP_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hv0)]
            exact prefixLang_stateWord_iff V c d k hv0
          have hS1 : mkS eExt1St (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) done (pref ++ [true]) := by
            have he : evalW emptyOracle (.pair eExt1St eAS) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) done (pref ++ [true])) aS := by
              simp [eExt1St, eAS, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, y₁, r1, doneW, pref, adv]
            simp only [mkS, he]
            rw [← hLS_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hv1)]
            exact prefixLang_stateWord_iff V c d k hv1
          have hP1 : mkP eExt1St (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) done (pref ++ [true]) := by
            have he : evalW emptyOracle (.pair eExt1St eAP) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) done (pref ++ [true])) aP := by
              simp [eExt1St, eAP, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, y₁, r1, doneW, pref, adv]
            simp only [mkP, he]
            rw [← hLP_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hv1)]
            exact prefixLang_stateWord_iff V c d k hv1
          rw [hPcur, hScur, hSpush, hPpush, hS0, hP0, hS1, hP1,
            prefixEval_step_exist V _ (k + 1) _ (by omega) (by omega) hplt]
          exact ⟨id, id⟩
        · intro hlt hpar hnotmax
          have hplt : pref.length < c * ((pairWord x y₁).length + 1) ^ d := by
            simp only [evalB, evalW_wUnaryLen, evalW, ePref, eXY1, eX, eY1, unpairWord_pairWord,
              Option.map_some, Option.getD_some, Bool.not_eq_true', beq_eq_false_iff_ne] at hnotmax
            by_contra hge
            have heq : pref.length = c * ((pairWord x y₁).length + 1) ^ d := by omega
            exact hnotmax (by rw [heq])
          have hvP : ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1)
              (done ++ [pref]) [] := by
            refine ⟨by simp; omega, fun w hw => ?_, Nat.zero_le _⟩
            simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with h | rfl
            · exact hval.2.1 w h
            · exact hval.2.2
          have hv0 : ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1)
              done (pref ++ [false]) :=
            ⟨hval.1, hval.2.1, by simp only [List.length_append, List.length_singleton]; omega⟩
          have hv1 : ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1)
              done (pref ++ [true]) :=
            ⟨hval.1, hval.2.1, by simp only [List.length_append, List.length_singleton]; omega⟩
          have hSpush : mkS ePushSt (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) (done ++ [pref]) [] := by
            have he : evalW emptyOracle (.pair ePushSt eAS) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) (done ++ [pref]) []) aS := by
              simp [ePushSt, eAS, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, encodeWordList_append, encodeWordList, y₁, r1,
                doneW, pref, adv]
            simp only [mkS, he]
            rw [← hLS_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hvP)]
            exact prefixLang_stateWord_iff V c d k hvP
          have hPpush : mkP ePushSt (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) (done ++ [pref]) [] := by
            have he : evalW emptyOracle (.pair ePushSt eAP) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) (done ++ [pref]) []) aP := by
              simp [ePushSt, eAP, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, encodeWordList_append, encodeWordList, y₁, r1,
                doneW, pref, adv]
            simp only [mkP, he]
            rw [← hLP_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hvP)]
            exact prefixLang_stateWord_iff V c d k hvP
          have hS0 : mkS eExt0St (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) done (pref ++ [false]) := by
            have he : evalW emptyOracle (.pair eExt0St eAS) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) done (pref ++ [false])) aS := by
              simp [eExt0St, eAS, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, y₁, r1, doneW, pref, adv]
            simp only [mkS, he]
            rw [← hLS_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hv0)]
            exact prefixLang_stateWord_iff V c d k hv0
          have hP0 : mkP eExt0St (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) done (pref ++ [false]) := by
            have he : evalW emptyOracle (.pair eExt0St eAP) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) done (pref ++ [false])) aP := by
              simp [eExt0St, eAP, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, y₁, r1, doneW, pref, adv]
            simp only [mkP, he]
            rw [← hLP_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hv0)]
            exact prefixLang_stateWord_iff V c d k hv0
          have hS1 : mkS eExt1St (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) done (pref ++ [true]) := by
            have he : evalW emptyOracle (.pair eExt1St eAS) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) done (pref ++ [true])) aS := by
              simp [eExt1St, eAS, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, y₁, r1, doneW, pref, adv]
            simp only [mkS, he]
            rw [← hLS_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hv1)]
            exact prefixLang_stateWord_iff V c d k hv1
          have hP1 : mkP eExt1St (pairWord (pairWord x adv) st) = true ↔
              prefixEval V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) (pairWord x y₁) done (pref ++ [true]) := by
            have he : evalW emptyOracle (.pair eExt1St eAP) (pairWord (pairWord x adv) st) =
                pairWord (stateWord (pairWord x y₁) done (pref ++ [true])) aP := by
              simp [eExt1St, eAP, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
                unpairWord_pairWord, hdoneW, y₁, r1, doneW, pref, adv]
            simp only [mkP, he]
            rw [← hLP_iff (N_bound x.length) _ (hStateLe x y₁ _ _ hy1 hv1)]
            exact prefixLang_stateWord_iff V c d k hv1
          rw [hPcur, hScur, hSpush, hPpush, hS0, hP0, hS1, hP1,
            prefixEval_step_univ V _ (k + 1) _ (by omega) (by omega) hplt]
          exact ⟨id, id⟩
      · simp only [rootBody, evalB, evalW, eRootQuery, adv, unpairWord_pairWord, Option.map_some,
          Option.getD_some, List.length_replicate, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
        by_cases hyx : y₁.length ≤ c₀ * (x.length + 1) ^ d₀
        · right
          have hvRoot : ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) [] [] :=
            ⟨Nat.zero_le _, fun _ h => by simp at h, Nat.zero_le _⟩
          change L_S (pairWord (stateWord (pairWord x y₁) [] []) aS) = true
          rw [← hLS_iff (N_bound x.length) _ (hStateLe x y₁ [] [] hyx hvRoot)]
          rw [prefixLang_stateWord_iff V c d k hvRoot, prefixEval_root]
          have h1 := (hacc₁ (pairWord x y₁)).mp (hallY y₁ hyx)
          simpa [OracleAltMachine.accepts, hlev₁, hpol₁, V, c, d] using h1
        · exact Or.inl hyx
    · -- Backward direction: any passing advice `adv` forces `∀ y₁, L₁ (pairWord x y₁) = true`
      -- via `bellman_advice_sound`!
      rintro ⟨adv, _, hboth⟩
      simp only [Bool.and_eq_true, goodAdv, rootCheck, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at hboth
      obtain ⟨hGood, hRoot⟩ := hboth
      set aS := evalW emptyOracle (.fst .id) adv
      set aP := evalW emptyOracle (.snd .id) adv
      intro y₁ hy₁
      let Sa : Word → Bool := fun w => L_S (pairWord w aS)
      let Pa : Word → Bool := fun w => L_P (pairWord w aP)
      have hSound := bellman_advice_sound V (c * ((pairWord x y₁).length + 1) ^ d) (k + 1)
        (pairWord x y₁) Sa Pa
        -- Agreement
        (fun done pref hv => by
          have hj : done.length < k + 2 := by have := hv.1; omega
          have hcl := hGood done.length hj
          simp only [clauseAt, decide_eq_true_eq] at hcl
          let st := pairWord y₁ (pairWord (encodeWordList done) pref)
          have hstLen : st.length ≤ cState * ((pairWord x adv).length + 1) ^ dState :=
            Nat.le_trans (hStLen x y₁ done pref hy₁ hv) (hBoundAdv x adv)
          have hvg := (hgValidAt_iff done.length x adv y₁ (encodeWordList done) pref hv.1).mpr
            ⟨hy₁, done, rfl, rfl, hv⟩
          obtain ⟨hSP, hPS, _, _, _, _⟩ := hcl st hstLen hvg
          have hS' : mkS eCurSt (pairWord (pairWord x adv) st) = Sa (stateWord (pairWord x y₁) done pref) := by
            simp [mkS, Sa, eCurSt, eAS, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
              unpairWord_pairWord, st, aS]
          have hP' : mkP eCurSt (pairWord (pairWord x adv) st) = Pa (stateWord (pairWord x y₁) done pref) := by
            simp [mkP, Pa, eCurSt, eAP, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
              unpairWord_pairWord, st, aP]
          rw [hS', hP'] at hSP hPS
          cases hs : Sa (stateWord (pairWord x y₁) done pref) <;>
            cases hp : Pa (stateWord (pairWord x y₁) done pref)
          · rfl
          · exact absurd (hPS hp) (by simp [hs])
          · exact absurd (hSP hs) (by simp [hp])
          · rfl)
        -- Base case
        (fun done pref hv hd => by
          have hj : done.length < k + 2 := by omega
          have hcl := hGood done.length hj
          simp only [clauseAt, decide_eq_true_eq] at hcl
          let st := pairWord y₁ (pairWord (encodeWordList done) pref)
          have hstLen : st.length ≤ cState * ((pairWord x adv).length + 1) ^ dState :=
            Nat.le_trans (hStLen x y₁ done pref hy₁ hv) (hBoundAdv x adv)
          have hvg := (hgValidAt_iff done.length x adv y₁ (encodeWordList done) pref hv.1).mpr
            ⟨hy₁, done, rfl, rfl, hv⟩
          obtain ⟨hSP, _, hB, _, _, _⟩ := hcl st hstLen hvg
          obtain ⟨hB1, hB2⟩ := hB hd
          have hS' : mkS eCurSt (pairWord (pairWord x adv) st) = Sa (stateWord (pairWord x y₁) done pref) := by
            simp [mkS, Sa, eCurSt, eAS, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
              unpairWord_pairWord, st, aS]
          have hP' : mkP eCurSt (pairWord (pairWord x adv) st) = Pa (stateWord (pairWord x y₁) done pref) := by
            simp [mkP, Pa, eCurSt, eAP, eXY1, eX, eY1, eDone, ePref, stateWord, evalW,
              unpairWord_pairWord, st, aP]
          have hnest := evalW_wNestBlocks emptyOracle eXY1 eDone (pairWord (pairWord x adv) st)
            (k + 1) done (by simp [eDone, evalW, unpairWord_pairWord, st]) (by omega)
          have hnest' : evalW emptyOracle (wNestBlocks eXY1 eDone (k + 1))
              (pairWord (pairWord x adv) st) = nestBlocks (pairWord x y₁) done := by
            simpa [eXY1, eX, eY1, evalW, unpairWord_pairWord, ← hd, List.take_length, st]
              using hnest
          rw [hS', hP'] at hSP
          rw [hP'] at hB1
          rw [hS'] at hB2
          simp only [evalB, hnest'] at hB1 hB2
          cases hs : Sa (stateWord (pairWord x y₁) done pref) <;>
            cases hvB : evalB emptyOracle V (nestBlocks (pairWord x y₁) done)
          · rfl
          · exact absurd (hB2 hvB) (by simp [hs])
          · exact absurd (hB1 (hSP hs)) (by simp [hvB])
          · rfl)
        -- Boundary case
        (fun done pref hv hlt hp => by
          have hj : done.length < k + 2 := by omega
          have hcl := hGood done.length hj
          simp only [clauseAt, decide_eq_true_eq] at hcl
          let st := pairWord y₁ (pairWord (encodeWordList done) pref)
          have hstLen : st.length ≤ cState * ((pairWord x adv).length + 1) ^ dState :=
            Nat.le_trans (hStLen x y₁ done pref hy₁ hv) (hBoundAdv x adv)
          have hvg := (hgValidAt_iff done.length x adv y₁ (encodeWordList done) pref hv.1).mpr
            ⟨hy₁, done, rfl, rfl, hv⟩
          obtain ⟨_, _, _, hM, _, _⟩ := hcl st hstLen hvg
          have hmax : evalB emptyOracle (.eq (wUnaryLen ePref) (.polyPad c d eXY1))
              (pairWord (pairWord x adv) st) = true := by
            simp [evalB, evalW_wUnaryLen, evalW, ePref, eXY1, eX, eY1, unpairWord_pairWord, st, hp]
          obtain ⟨hM1, hM2⟩ := hM hlt hmax
          simpa [mkS, mkP, Sa, Pa, eCurSt, ePushSt, eAS, eAP, eXY1, eX, eY1, eDone, ePref,
            stateWord, evalW, unpairWord_pairWord, encodeWordList_append, encodeWordList,
            st, aS, aP] using And.intro hM1 hM2)
        -- Existential step
        (fun done pref hv hlt hpar hplt => by
          have hj : done.length < k + 2 := by omega
          have hcl := hGood done.length hj
          simp only [clauseAt, decide_eq_true_eq] at hcl
          let st := pairWord y₁ (pairWord (encodeWordList done) pref)
          have hstLen : st.length ≤ cState * ((pairWord x adv).length + 1) ^ dState :=
            Nat.le_trans (hStLen x y₁ done pref hy₁ hv) (hBoundAdv x adv)
          have hvg := (hgValidAt_iff done.length x adv y₁ (encodeWordList done) pref hv.1).mpr
            ⟨hy₁, done, rfl, rfl, hv⟩
          obtain ⟨_, _, _, _, hE, _⟩ := hcl st hstLen hvg
          have hnotmax : evalB emptyOracle (.not (.eq (wUnaryLen ePref) (.polyPad c d eXY1)))
              (pairWord (pairWord x adv) st) = true := by
            simp only [evalB, evalW_wUnaryLen, evalW, ePref, eXY1, eX, eY1, unpairWord_pairWord,
              Option.map_some, Option.getD_some, Bool.not_eq_true', beq_eq_false_iff_ne, st]
            intro heq
            have := congrArg List.length heq
            simp only [List.length_replicate] at this
            omega
          obtain ⟨hE1, hE2⟩ := hE hlt hpar hnotmax
          simpa [mkS, mkP, Sa, Pa, eCurSt, ePushSt, eExt0St, eExt1St, eAS, eAP, eXY1, eX, eY1,
            eDone, ePref, stateWord, evalW, unpairWord_pairWord, encodeWordList_append,
            encodeWordList, st, aS, aP] using And.intro hE1 hE2)
        -- Universal step
        (fun done pref hv hlt hpar hplt => by
          have hj : done.length < k + 2 := by omega
          have hcl := hGood done.length hj
          simp only [clauseAt, decide_eq_true_eq] at hcl
          let st := pairWord y₁ (pairWord (encodeWordList done) pref)
          have hstLen : st.length ≤ cState * ((pairWord x adv).length + 1) ^ dState :=
            Nat.le_trans (hStLen x y₁ done pref hy₁ hv) (hBoundAdv x adv)
          have hvg := (hgValidAt_iff done.length x adv y₁ (encodeWordList done) pref hv.1).mpr
            ⟨hy₁, done, rfl, rfl, hv⟩
          obtain ⟨_, _, _, _, _, hA⟩ := hcl st hstLen hvg
          have hnotmax : evalB emptyOracle (.not (.eq (wUnaryLen ePref) (.polyPad c d eXY1)))
              (pairWord (pairWord x adv) st) = true := by
            simp only [evalB, evalW_wUnaryLen, evalW, ePref, eXY1, eX, eY1, unpairWord_pairWord,
              Option.map_some, Option.getD_some, Bool.not_eq_true', beq_eq_false_iff_ne, st]
            intro heq
            have := congrArg List.length heq
            simp only [List.length_replicate] at this
            omega
          obtain ⟨hA1, hA2⟩ := hA hlt hpar hnotmax
          simpa [mkS, mkP, Sa, Pa, eCurSt, ePushSt, eExt0St, eExt1St, eAS, eAP, eXY1, eX, eY1,
            eDone, ePref, stateWord, evalW, unpairWord_pairWord, encodeWordList_append,
            encodeWordList, st, aS, aP] using And.intro hA1 hA2)
      have hvRoot : ValidPrefixState (c * ((pairWord x y₁).length + 1) ^ d) (k + 1) [] [] :=
        ⟨Nat.zero_le _, fun _ h => by simp at h, Nat.zero_le _⟩
      have hy1_le_adv : y₁.length ≤ c₀ * ((pairWord x adv).length + 1) ^ d₀ := by
        refine Nat.le_trans hy₁ (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left ?_ d₀))
        rw [pairWord_length]; omega
      have hrb := hRoot y₁ hy1_le_adv
      simp only [rootBody, evalB, evalW, eRootQuery, unpairWord_pairWord, Option.map_some,
        Option.getD_some, List.length_replicate, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hrb
      have hSaRoot : Sa (stateWord (pairWord x y₁) [] []) = true := by
        rcases hrb with hno | hok
        · exact absurd hy₁ hno
        · simpa [Sa, stateWord, aS, evalW, encodeWordList] using hok
      have hpe := (hSound [] [] hvRoot).mp hSaRoot
      rw [prefixEval_root] at hpe
      exact (hacc₁ (pairWord x y₁)).mpr (by
        simpa [OracleAltMachine.accepts, hlev₁, hpol₁, V, c, d] using hpe)
  have hEquiv : ∀ L : Word → Bool, InSigmaP (k + 2) emptyOracle L ↔ InPiP (k + 2) emptyOracle L := by
    intro L
    refine ⟨fun hS => ?_, hCollapsePi L⟩
    rw [inPiP_iff_complement_inSigmaP]
    exact hCollapsePi _ ((inSigmaP_iff_complement_inPiP (k + 2) emptyOracle L).mp hS)
  exact ⟨hEquiv, (bounded_quantifier_collapse_transfer (by omega) hEquiv).1⟩

/-- **Classic Karp–Lipton Corollary (`k = 0`):**
If `NP ⊆ P/poly`, then `Σ_2^P = Π_2^P` and `PH` collapses to `Σ_2^P`. -/
theorem karp_lipton_np_in_ppoly_implies_ph_sigma2
    (hNP : ∀ L : Word → Bool, InSigmaP 1 emptyOracle L → InPPolyAdvice L) :
    (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InPiP 2 emptyOracle L) ∧
    PHCollapsesTo 2 := by
  refine generalized_karp_lipton_advice_collapse 0 hNP fun L hPi => ?_
  have hS : InPPolyAdvice (fun x => !L x) :=
    hNP _ ((inPiP_iff_complement_inSigmaP 1 emptyOracle L).mp hPi)
  obtain ⟨a, ca, da, M, ha, hlev, _, hacc⟩ := hS
  refine ⟨a, ca, da, ⟨0, true, 0, 0, .not M.verifier⟩, ha, rfl, rfl, fun x => ?_⟩
  have hx := hacc x
  simp only [OracleAltMachine.accepts, hlev, evalAlt, evalB, Bool.not_eq_true',
    Bool.eq_false_iff] at hx ⊢
  constructor
  · intro hL hV; exact (hx.mpr hV) hL
  · intro hne; by_contra hL; exact hne (hx.mp hL)

/-- **BBS86 Advice-Level Collapse:**
If `PH ⊆ Σ_k^P/poly`, then `Σ_{k+2}^P = Π_{k+2}^P` and `PH` collapses to `Σ_{k+2}^P`. -/
theorem bbs86_ph_in_sigma_advice_collapse {k : Nat} (hPH : PHInSigmaPAdvice k) :
    (∀ L : Word → Bool, InSigmaP (k + 2) emptyOracle L ↔ InPiP (k + 2) emptyOracle L) ∧
    PHCollapsesTo (k + 2) :=
  generalized_karp_lipton_advice_collapse k
    (fun L hL => hPH L ⟨k + 1, hL⟩)
    (fun L hL => hPH L ⟨k + 2, inPiP_subset_inSigmaP_succ hL⟩)

/-- **Flagship Theorem 1B (Balcázar–Book–Schöning 1986 Sparse-Oracle `PH` Collapse Criterion):**
1. Quantitatively, if `S` is sparse and `PH ⊆ Σ_k^P(S)`, then `Σ_{k+2}^P = Π_{k+2}^P` and
   `PH` collapses to `Σ_{k+2}^P`.
2. Globally, `PH` collapses iff there exists a sparse oracle `S` and level `k` such that
   `PH ⊆ Σ_k^P(S)` (and equivalently iff `∃ k, PH ⊆ Σ_k^P/poly`). -/
theorem bbs86_sparse_oracle_ph_collapse_iff :
    (∀ (S : Word → Bool) (k : Nat), IsSparse S → PHInSigmaP k S →
      (∀ L : Word → Bool, InSigmaP (k + 2) emptyOracle L ↔ InPiP (k + 2) emptyOracle L) ∧
      PHCollapsesTo (k + 2)) ∧
    (PHCollapses ↔ ∃ S : Word → Bool, IsSparse S ∧ ∃ k : Nat, PHInSigmaP k S) ∧
    (PHCollapses ↔ ∃ k : Nat, PHInSigmaPAdvice k) := by
  have hQuant : ∀ (S : Word → Bool) (k : Nat), IsSparse S → PHInSigmaP k S →
      (∀ L : Word → Bool, InSigmaP (k + 2) emptyOracle L ↔ InPiP (k + 2) emptyOracle L) ∧
      PHCollapsesTo (k + 2) :=
    fun S k hS hPH => bbs86_ph_in_sigma_advice_collapse
      (fun L hL => inSigmaP_sparse_subset_advice hS (hPH L hL))
  refine ⟨hQuant, ?_, ?_⟩
  · constructor
    · rintro ⟨k, hk⟩
      exact ⟨emptyOracle, isSparse_emptyOracle, k, fun L hL => hk L hL⟩
    · rintro ⟨S, hS, k, hPH⟩
      exact ⟨k + 2, (hQuant S k hS hPH).2⟩
  · constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, fun L hL => inSigmaP_sparse_subset_advice isSparse_emptyOracle (hk L hL)⟩
    · rintro ⟨k, hPH⟩
      exact ⟨k + 2, (bbs86_ph_in_sigma_advice_collapse hPH).2⟩

/-! ## Section 4: Flagship Theorem 2 — Lowness & Extended Lowness of Sparse and Tally Sets -/

/-- **Flagship Theorem 2A (Sparse Sets in `NP` Are in `L_2`):**
Every sparse language `S ∈ NP` belongs to the second level `L_2` of Schöning's low hierarchy:
`Σ_2^P(S) ⊆ Σ_2^P`. Proved constructively by guessing the exact table of `(w, witness_w)` pairs
for `S^{≤ qBound |x|}`, verifying all `≤ p(n)` entries via the `NP` verifier for `S`, and
universally certifying completeness against all `(u, v_u)` up to the query bound. -/
theorem bbs86_sparse_np_in_L2 {S : Word → Bool}
    (hSparse : IsSparse S) (hNP : InSigmaP 1 emptyOracle S) : InLow 2 S := by
  classical
  refine ⟨hNP, fun L hL => ?_⟩
  obtain ⟨MS, hlevS, hpolS, haccS⟩ := hNP
  obtain ⟨ML, hlevL, hpolL, haccL⟩ := hL
  let VS := MS.verifier
  let cS := MS.wConst
  let dS := MS.wDeg
  let VL := ML.verifier
  let cL := ML.wConst
  let dL := ML.wDeg
  -- Query-length bound `qBound |x|` for `VL` on `pairWord (pairWord x y₁) y₂`:
  obtain ⟨cV, dV, hVagree⟩ := evalB_congr_of_agree_upto VL
  let dTot := max 1 dL
  let cTot := 7 + 3 * cL
  let qC := cV * (cTot + 1) ^ dV
  let qD := dTot * dV
  let qBound (n : Nat) : Nat := qC * (n + 1) ^ qD
  have hqBound : ∀ (x y₁ y₂ : Word),
      y₁.length ≤ cL * (x.length + 1) ^ dL →
      y₂.length ≤ cL * (x.length + 1) ^ dL →
      cV * ((pairWord (pairWord x y₁) y₂).length + 1) ^ dV ≤ qBound x.length := by
    intro x y₁ y₂ hy₁ hy₂
    have hlen : (pairWord (pairWord x y₁) y₂).length ≤ cTot * (x.length + 1) ^ dTot := by
      simp only [pairWord_length]
      have h1 : x.length + 1 ≤ (x.length + 1) ^ dTot :=
        Nat.le_self_pow (by omega : dTot ≠ 0) (x.length + 1)
      have h2 : y₁.length ≤ cL * (x.length + 1) ^ dTot :=
        Nat.le_trans hy₁ (Nat.mul_le_mul_left cL
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 dL)))
      have h3 : y₂.length ≤ cL * (x.length + 1) ^ dTot :=
        Nat.le_trans hy₂ (Nat.mul_le_mul_left cL
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 dL)))
      have hd : cTot * (x.length + 1) ^ dTot =
          7 * (x.length + 1) ^ dTot + 3 * (cL * (x.length + 1) ^ dTot) := by ring
      omega
    exact poly_comp_le hlen
  -- Upper bound on `NP` witness length for any `w` of length `≤ qBound |x|`:
  let cWS := cS * (qC + 1) ^ dS
  let dWS := qD * dS
  have hWSBound : ∀ (x w : Word), w.length ≤ qBound x.length →
      cS * (w.length + 1) ^ dS ≤ cWS * (x.length + 1) ^ dWS :=
    fun x w hw => poly_comp_le hw
  -- Upper bound on `W_pairs = encodeWordList [pairWord w v_w | w ∈ sparseTableList S (qBound |x|)]`:
  obtain ⟨cs, ds, hcs⟩ := hSparse
  let cEntry := 2 * qC + cWS + 1
  let dEntry := max qD dWS
  have hEntryLe : ∀ (x w v : Word), w.length ≤ qBound x.length →
      v.length ≤ cWS * (x.length + 1) ^ dWS →
      (pairWord w v).length ≤ cEntry * (x.length + 1) ^ dEntry := by
    intro x w v hw hv
    rw [pairWord_length]
    set M := (x.length + 1) ^ dEntry
    have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1 := poly_mono_M2 M hw (le_max_left qD dWS) rfl
    have h2 := poly_mono_M2 M hv (le_max_right qD dWS) rfl
    have hd : cEntry * M = 2 * (qC * M) + cWS * M + M := by ring
    omega
  have hWPairsLen : ∃ cW dW : Nat, ∀ (x : Word) (ps : List Word),
      ps.length ≤ censusUpTo S (qBound x.length) →
      (∀ p ∈ ps, p.length ≤ cEntry * (x.length + 1) ^ dEntry) →
      (encodeWordList ps).length ≤ cW * (x.length + 1) ^ dW := by
    let cCens := 2 * (cs + 1) * (qC + 1) ^ (ds + 1)
    let dCens := qD * (ds + 1)
    refine ⟨cCens * (2 * cEntry + 1), dCens + dEntry, fun x ps hlen hmem => ?_⟩
    have h1 := encodeWordList_length_le (cEntry * (x.length + 1) ^ dEntry) ps hmem
    have h2 : censusUpTo S (qBound x.length) ≤ cCens * (x.length + 1) ^ dCens := by
      have hc := censusUpTo_le_poly hcs (qBound x.length)
      have hpow : (qBound x.length) ^ ds ≤ (qBound x.length + 1) ^ ds :=
        Nat.pow_le_pow_left (Nat.le_succ _) ds
      have h1p : 1 ≤ (qBound x.length + 1) ^ ds := Nat.one_le_pow ds _ (Nat.succ_pos _)
      have hcm : cs * (qBound x.length) ^ ds + cs ≤ 2 * (cs + 1) * (qBound x.length + 1) ^ ds := by
        have hl : cs * (qBound x.length) ^ ds ≤ cs * (qBound x.length + 1) ^ ds :=
          Nat.mul_le_mul_left cs hpow
        have hr : cs ≤ cs * (qBound x.length + 1) ^ ds := Nat.le_mul_of_pos_right cs h1p
        nlinarith
      have hstep : (qBound x.length + 1) * (cs * (qBound x.length) ^ ds + cs) ≤
          2 * (cs + 1) * (qBound x.length + 1) ^ (ds + 1) := by
        calc (qBound x.length + 1) * (cs * (qBound x.length) ^ ds + cs)
            ≤ (qBound x.length + 1) * (2 * (cs + 1) * (qBound x.length + 1) ^ ds) :=
              Nat.mul_le_mul_left _ hcm
          _ = 2 * (cs + 1) * (qBound x.length + 1) ^ (ds + 1) := by rw [pow_succ]; ring
      exact Nat.le_trans hc (Nat.le_trans hstep (poly_comp_le (Nat.le_refl (qBound x.length))))
    have h1e : 1 ≤ (x.length + 1) ^ dEntry := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have he2 : 2 * (cEntry * (x.length + 1) ^ dEntry) + 1 ≤
        (2 * cEntry + 1) * (x.length + 1) ^ dEntry := by
      have : (2 * cEntry + 1) * (x.length + 1) ^ dEntry =
          2 * (cEntry * (x.length + 1) ^ dEntry) + (x.length + 1) ^ dEntry := by ring
      omega
    calc (encodeWordList ps).length
        ≤ ps.length * (2 * (cEntry * (x.length + 1) ^ dEntry) + 1) := h1
      _ ≤ (cCens * (x.length + 1) ^ dCens) * ((2 * cEntry + 1) * (x.length + 1) ^ dEntry) :=
          Nat.mul_le_mul (Nat.le_trans hlen h2) he2
      _ = (cCens * (2 * cEntry + 1)) * (x.length + 1) ^ (dCens + dEntry) := by rw [pow_add]; ring
  obtain ⟨cW, dW, hWBound⟩ := hWPairsLen
  -- Combined outer `∃` bound for `Y = pairWord W_pairs y₁` and inner `∀` bound for
  -- `Z = pairWord (pairWord u vu) y₂`:
  let cOuter := 2 * cW + cL + 1
  let dOuter := max dW dL
  let cInner := 2 * cEntry + cL + 1
  let dInner := max dEntry dL
  let cAll := cOuter + cInner
  let dAll := max dOuter dInner
  -- Build the concrete oracle-free `Σ_2^P` verifier on `pairWord (pairWord x Y) Z`:
  let eX : OracleWordOp := .fst (.fst .id)
  let eW : OracleWordOp := .fst (.snd (.fst .id))
  let eY1 : OracleWordOp := .snd (.snd (.fst .id))
  let eU : OracleWordOp := .fst (.fst (.snd .id))
  let eVU : OracleWordOp := .snd (.fst (.snd .id))
  let eY2 : OracleWordOp := .snd (.snd .id)
  -- Lookup predicate `q ∈ fst '' decodeWordList W`:
  let qPairLookup : OracleBoolOp :=
    .existsEntry (.fst .id) (.eq (.fst (.snd .id)) (.snd (.fst .id)))
  -- Verifier checks:
  -- (1) `|y₁| ≤ cL * (|x| + 1)^dL`
  -- (2) Soundness of `W`: every `p ∈ decodeWordList W` passes `VS` and has `|snd p| ≤ cS * (|fst p| + 1)^dS`
  -- (3) Completeness of `W`: if `|u| ≤ qBound |x|`, `|vu| ≤ cS * (|u| + 1)^dS`, and `VS (pairWord u vu)`,
  --     then `qPairLookup (pairWord W u)`
  -- (4) Simulation of `VL` on `pairWord (pairWord x y₁) y₂` when `|y₂| ≤ cL * (|x| + 1)^dL`.
  let checkSoundW : OracleBoolOp :=
    .allEntries eW (.and (.leLen (.snd (.snd .id)) (.polyPad cS dS (.fst (.snd .id))))
      (.comp VS (.pair (.fst (.snd .id)) (.snd (.snd .id)))))
  let checkCompW : OracleBoolOp :=
    .or (.not (.leLen eU (.polyPad qC qD eX)))
      (.or (.not (.leLen eVU (.polyPad cS dS eU)))
        (.or (.not (.comp VS (.pair eU eVU)))
          (.comp qPairLookup (.pair eW eU))))
  let checkSimL : OracleBoolOp :=
    .or (.not (.leLen eY2 (.polyPad cL dL eX)))
      (.comp (substB qPairLookup VL) (.pair eW (.pair (.pair eX eY1) eY2)))
  let V2 : OracleBoolOp :=
    .and (.leLen eY1 (.polyPad cL dL eX))
      (.and checkSoundW (.and checkCompW checkSimL))
  refine ⟨⟨2, true, cAll, dAll, V2⟩, rfl, rfl, fun x => ?_⟩
  have hx := haccL x
  simp only [OracleAltMachine.accepts, hlevL, hpolL, evalAlt] at hx ⊢
  rw [hx]
  have hLookupEq : ∀ (W q : Word),
      evalB emptyOracle qPairLookup (pairWord W q) = true ↔
        ∃ p ∈ decodeWordList W, evalW emptyOracle (.fst .id) p = q := by
    intro W q
    simp [qPairLookup, evalB, evalW, unpairWord_pairWord, List.any_eq_true]
  constructor
  · rintro ⟨y₁, hy₁, hAllY2⟩
    let mkPair (w : Word) : Word :=
      if h : S w = true then
        let hEx := (haccS w).mp h
        let v := Classical.choose
          (by simpa [OracleAltMachine.accepts, hlevS, hpolS, evalAlt] using hEx)
        pairWord w v
      else pairWord w []
    let ps : List Word := (sparseTableList S (qBound x.length)).map mkPair
    let W := encodeWordList ps
    have hpsMem : ∀ p ∈ ps, p.length ≤ cEntry * (x.length + 1) ^ dEntry ∧
        (evalW emptyOracle (.snd .id) p).length ≤
          cS * ((evalW emptyOracle (.fst .id) p).length + 1) ^ dS ∧
        evalB emptyOracle VS
          (pairWord (evalW emptyOracle (.fst .id) p) (evalW emptyOracle (.snd .id) p)) = true := by
      intro p hp
      simp only [ps, List.mem_map] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      simp only [sparseTableList, List.mem_filter, mem_wordsUpTo_iff] at hw
      rcases hw with ⟨hwlen, hSw⟩
      have hspec := Classical.choose_spec
        (by simpa [OracleAltMachine.accepts, hlevS, hpolS, evalAlt] using (haccS w).mp hSw)
      simp only [mkPair, hSw, ↓reduceDIte]
      refine ⟨hEntryLe x w _ hwlen (Nat.le_trans hspec.1 (hWSBound x w hwlen)), ?_, ?_⟩
      · simpa [evalW, unpairWord_pairWord] using hspec.1
      · simpa [evalW, unpairWord_pairWord] using hspec.2
    have hWlen : W.length ≤ cW * (x.length + 1) ^ dW :=
      hWBound x ps (by simp [ps, censusUpTo, sparseTableList]) fun p hp => (hpsMem p hp).1
    have hYlen : (pairWord W y₁).length ≤ cAll * (x.length + 1) ^ dAll := by
      have hY1 : (pairWord W y₁).length ≤ cOuter * (x.length + 1) ^ dOuter := by
        rw [pairWord_length]
        set M := (x.length + 1) ^ dOuter
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h1 := poly_mono_M2 M hWlen (le_max_left dW dL) rfl
        have h2 : y₁.length ≤ cL * M := poly_mono_M2 M hy₁ (le_max_right dW dL) rfl
        have hd : cOuter * M = 2 * (cW * M) + cL * M + M := by ring
        omega
      calc (pairWord W y₁).length
          ≤ cOuter * (x.length + 1) ^ dOuter := hY1
        _ ≤ cOuter * (x.length + 1) ^ dAll :=
            Nat.mul_le_mul_left cOuter
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dOuter dInner))
        _ ≤ cAll * (x.length + 1) ^ dAll := Nat.mul_le_mul_right _ (Nat.le_add_right cOuter cInner)
    refine ⟨pairWord W y₁, hYlen, fun Z _ => ?_⟩
    set u := evalW emptyOracle (.fst (.fst .id)) Z
    set vu := evalW emptyOracle (.snd (.fst .id)) Z
    set y₂ := evalW emptyOracle (.snd .id) Z
    have hAgreeW : ∀ q : Word, q.length ≤ qBound x.length →
        evalB emptyOracle qPairLookup (pairWord W q) = S q := by
      intro q hqlen
      apply Bool.eq_iff_iff.mpr
      rw [hLookupEq]
      simp only [W, decodeWordList_encodeWordList, ps, List.mem_map]
      constructor
      · rintro ⟨p, ⟨w, hw, rfl⟩, hfst⟩
        simp only [sparseTableList, List.mem_filter, mem_wordsUpTo_iff] at hw
        simp only [mkPair, hw.2, ↓reduceDIte, evalW, unpairWord_pairWord, Option.map_some,
          Option.getD_some] at hfst
        subst hfst
        exact hw.2
      · intro hSq
        refine ⟨mkPair q, ⟨q, ?_, rfl⟩, ?_⟩
        · simp [sparseTableList, mem_wordsUpTo_iff, hqlen, hSq]
        · simp [mkPair, hSq, evalW, unpairWord_pairWord]
    simp only [V2, checkSoundW, checkCompW, checkSimL, evalB, evalW, eX, eW, eY1, eU, eVU, eY2,
      unpairWord_pairWord, Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.length_replicate,
      List.all_eq_true]
    refine ⟨hy₁, fun p hp => ?_, ?_, ?_⟩
    · rw [show decodeWordList W = ps by simp [W, decodeWordList_encodeWordList]] at hp
      have h := hpsMem p hp
      simpa [evalW, unpairWord_pairWord] using And.intro h.2.1 h.2.2
    · by_cases hu : u.length ≤ qBound x.length
      · by_cases hvu : vu.length ≤ cS * (u.length + 1) ^ dS
        · by_cases hVS : evalB emptyOracle VS (pairWord u vu) = true
          · right; right; right
            have hSu : S u = true := (haccS u).mpr (by
              simpa [OracleAltMachine.accepts, hlevS, hpolS, evalAlt, VS, cS, dS]
                using ⟨vu, hvu, hVS⟩)
            change evalB emptyOracle qPairLookup (pairWord W u) = true
            rw [hAgreeW u hu, hSu]
          · right; right; left; exact Bool.eq_false_iff.mpr hVS
        · right; left; exact hvu
      · left; exact hu
    · by_cases hy2 : y₂.length ≤ cL * (x.length + 1) ^ dL
      · right
        change evalB emptyOracle (substB qPairLookup VL)
          (pairWord W (pairWord (pairWord x y₁) y₂)) = true
        rw [evalB_substB]
        have heq := hVagree (fun q => evalB emptyOracle qPairLookup (pairWord W q)) S
          (pairWord (pairWord x y₁) y₂) fun q hql =>
            hAgreeW q (Nat.le_trans hql (hqBound x y₁ y₂ hy₁ hy2))
        rw [heq]
        exact hAllY2 y₂ hy2
      · left; exact hy2
  · rintro ⟨Y, _, hAllZ⟩
    set W := evalW emptyOracle (.fst .id) Y
    set y₁ := evalW emptyOracle (.snd .id) Y
    have hZ0 := hAllZ (pairWord (pairWord [] []) []) (by
      have hp0 := hEntryLe x [] [] (Nat.zero_le _) (Nat.zero_le _)
      have h1 : (pairWord (pairWord [] []) []).length ≤ cInner * (x.length + 1) ^ dInner := by
        rw [pairWord_length, List.length_nil]
        set M := (x.length + 1) ^ dInner
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h1' := poly_mono_M2 M hp0 (le_max_left dEntry dL) rfl
        have hd : cInner * M = 2 * (cEntry * M) + cL * M + M := by ring
        omega
      calc (pairWord (pairWord [] []) []).length
          ≤ cInner * (x.length + 1) ^ dInner := h1
        _ ≤ cInner * (x.length + 1) ^ dAll :=
            Nat.mul_le_mul_left cInner
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dOuter dInner))
        _ ≤ cAll * (x.length + 1) ^ dAll := Nat.mul_le_mul_right _ (Nat.le_add_left cInner cOuter))
    simp only [V2, checkSoundW, checkCompW, checkSimL, evalB, evalW, eX, eW, eY1, eU, eVU, eY2,
      unpairWord_pairWord, Option.map_some, Option.getD_some, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, List.length_replicate] at hZ0
    have hy₁ : y₁.length ≤ cL * (x.length + 1) ^ dL := hZ0.1
    have hSoundW : ∀ p ∈ decodeWordList W,
        (evalW emptyOracle (.snd .id) p).length ≤
          cS * ((evalW emptyOracle (.fst .id) p).length + 1) ^ dS ∧
        evalB emptyOracle VS
          (pairWord (evalW emptyOracle (.fst .id) p) (evalW emptyOracle (.snd .id) p)) = true := by
      intro p hp
      have h := hZ0.2.1 p hp
      simpa [evalW, unpairWord_pairWord, W] using h
    have hAgreeW : ∀ q : Word, q.length ≤ qBound x.length →
        evalB emptyOracle qPairLookup (pairWord W q) = S q := by
      intro q hqlen
      apply Bool.eq_iff_iff.mpr
      rw [hLookupEq]
      constructor
      · rintro ⟨p, hp, hfst⟩
        obtain ⟨hvl, hvp⟩ := hSoundW p hp
        rw [hfst] at hvl hvp
        exact (haccS q).mpr (by
          simpa [OracleAltMachine.accepts, hlevS, hpolS, evalAlt, VS, cS, dS]
            using ⟨evalW emptyOracle (.snd .id) p, hvl, hvp⟩)
      · intro hSq
        have hEx := (haccS q).mp hSq
        simp only [OracleAltMachine.accepts, hlevS, hpolS, evalAlt] at hEx
        obtain ⟨vq, hvq, hVq⟩ := hEx
        have hZlen : (pairWord (pairWord q vq) []).length ≤ cAll * (x.length + 1) ^ dAll := by
          have hpq := hEntryLe x q vq hqlen (Nat.le_trans hvq (hWSBound x q hqlen))
          have h1 : (pairWord (pairWord q vq) []).length ≤ cInner * (x.length + 1) ^ dInner := by
            rw [pairWord_length, List.length_nil]
            set M := (x.length + 1) ^ dInner
            have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
            have h1' := poly_mono_M2 M hpq (le_max_left dEntry dL) rfl
            have hd : cInner * M = 2 * (cEntry * M) + cL * M + M := by ring
            omega
          calc (pairWord (pairWord q vq) []).length
              ≤ cInner * (x.length + 1) ^ dInner := h1
            _ ≤ cInner * (x.length + 1) ^ dAll :=
                Nat.mul_le_mul_left cInner
                  (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dOuter dInner))
            _ ≤ cAll * (x.length + 1) ^ dAll := Nat.mul_le_mul_right _ (Nat.le_add_left cInner cOuter)
        have hZq := hAllZ (pairWord (pairWord q vq) []) hZlen
        simp only [V2, checkSoundW, checkCompW, checkSimL, evalB, evalW, eX, eW, eY1, eU, eVU, eY2,
          unpairWord_pairWord, Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.length_replicate] at hZq
        rcases hZq.2.2.1 with hno | hno | hno | hok
        · exact absurd hqlen hno
        · exact absurd hvq hno
        · exact absurd hVq (by change evalB emptyOracle VS (pairWord q vq) ≠ true; simp [hno])
        · change evalB emptyOracle qPairLookup (pairWord W q) = true at hok
          exact (hLookupEq W q).mp hok
    refine ⟨y₁, hy₁, fun y₂ hy₂ => ?_⟩
    have hZ2len : (pairWord (pairWord [] []) y₂).length ≤ cAll * (x.length + 1) ^ dAll := by
      have hp0 := hEntryLe x [] [] (Nat.zero_le _) (Nat.zero_le _)
      have h1 : (pairWord (pairWord [] []) y₂).length ≤ cInner * (x.length + 1) ^ dInner := by
        rw [pairWord_length]
        set M := (x.length + 1) ^ dInner
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h1' := poly_mono_M2 M hp0 (le_max_left dEntry dL) rfl
        have h2' : y₂.length ≤ cL * M := poly_mono_M2 M hy₂ (le_max_right dEntry dL) rfl
        have hd : cInner * M = 2 * (cEntry * M) + cL * M + M := by ring
        omega
      calc (pairWord (pairWord [] []) y₂).length
          ≤ cInner * (x.length + 1) ^ dInner := h1
        _ ≤ cInner * (x.length + 1) ^ dAll :=
            Nat.mul_le_mul_left cInner
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dOuter dInner))
        _ ≤ cAll * (x.length + 1) ^ dAll := Nat.mul_le_mul_right _ (Nat.le_add_left cInner cOuter)
    have hZ2 := hAllZ (pairWord (pairWord [] []) y₂) hZ2len
    simp only [V2, checkSoundW, checkCompW, checkSimL, evalB, evalW, eX, eW, eY1, eU, eVU, eY2,
      unpairWord_pairWord, Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.length_replicate] at hZ2
    rcases hZ2.2.2.2 with hno | hsim
    · exact absurd hy₂ hno
    · change evalB emptyOracle (substB qPairLookup VL)
        (pairWord W (pairWord (pairWord x y₁) y₂)) = true at hsim
      rw [evalB_substB] at hsim
      have heq := hVagree (fun q => evalB emptyOracle qPairLookup (pairWord W q)) S
        (pairWord (pairWord x y₁) y₂) fun q hql =>
          hAgreeW q (Nat.le_trans hql (hqBound x y₁ y₂ hy₁ hy₂))
      rwa [heq] at hsim

/-- **Flagship Theorem 2B (Every Tally Set Is in `EL_2`):**
For every tally language `T`, `Σ_2^P(T) ⊆ Σ_1^P(T ⊕ B)` for an explicit `NP` language `B`
(hence `Σ_2^P(T) ⊆ Σ_1^P(T ⊕ K)` for every `NP`-hard oracle `K`). -/
theorem bbs86_tally_in_EL2 {T : Word → Bool} (hT : IsTally T) : InExtLow 2 T := by
  classical
  intro L hL
  obtain ⟨ML, hlevL, hpolL, haccL⟩ := hL
  let VL := ML.verifier
  let cL := ML.wConst
  let dL := ML.wDeg
  obtain ⟨cV, dV, hVagree⟩ := evalB_congr_of_agree_upto VL
  let dTot := max 1 dL
  let cTot := 7 + 3 * cL
  let qC := cV * (cTot + 1) ^ dV
  let qD := dTot * dV
  let qBound (n : Nat) : Nat := qC * (n + 1) ^ qD
  have hqBound : ∀ (x y₁ y₂ : Word),
      y₁.length ≤ cL * (x.length + 1) ^ dL →
      y₂.length ≤ cL * (x.length + 1) ^ dL →
      cV * ((pairWord (pairWord x y₁) y₂).length + 1) ^ dV ≤ qBound x.length := by
    intro x y₁ y₂ hy₁ hy₂
    have hlen : (pairWord (pairWord x y₁) y₂).length ≤ cTot * (x.length + 1) ^ dTot := by
      simp only [pairWord_length]
      have h1 : x.length + 1 ≤ (x.length + 1) ^ dTot :=
        Nat.le_self_pow (by omega : dTot ≠ 0) (x.length + 1)
      have h2 : y₁.length ≤ cL * (x.length + 1) ^ dTot :=
        Nat.le_trans hy₁ (Nat.mul_le_mul_left cL
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 dL)))
      have h3 : y₂.length ≤ cL * (x.length + 1) ^ dTot :=
        Nat.le_trans hy₂ (Nat.mul_le_mul_left cL
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 dL)))
      have hd : cTot * (x.length + 1) ^ dTot =
          7 * (x.length + 1) ^ dTot + 3 * (cL * (x.length + 1) ^ dTot) := by ring
      omega
    exact poly_comp_le hlen
  let qTallyLookup : OracleBoolOp := .and (.isTally (.snd .id)) (.bitAt (.fst .id) (.snd .id))
  -- Oracle-free `NP` language `B` checking `∃ y₂ (≤ cL * (|x| + 1)^dL), !VL_tbl(x, y₁, y₂)`:
  let VB : OracleBoolOp :=
    .and (.leLen (.snd .id) (.polyPad cL dL (.fst (.fst (.fst .id)))))
      (.not (.comp (substB qTallyLookup VL)
        (.pair (.snd (.fst .id)) (.pair (.fst (.fst .id)) (.snd .id)))))
  let MB : OracleAltMachine := ⟨1, true, cL, dL, VB⟩
  let B : Word → Bool := fun u => decide (MB.accepts emptyOracle u)
  have hB_NP : InSigmaP 1 emptyOracle B := ⟨MB, rfl, rfl, fun u => by simp [B]⟩
  -- Build the tally table `T(1^0), ..., T(1^{qBound |x|})` deterministically using `T` queries:
  let wBuildTally : OracleWordOp :=
    .filterBits (.cons true (.polyPad qC qD (.fst .id)))
      (.const true)
      (.query (.cons false (.snd .id)))
  let V1 : OracleBoolOp := .not (.query (.cons true (.pair .id wBuildTally)))
  refine ⟨B, hB_NP, ⟨1, true, cL, dL, V1⟩, rfl, rfl, fun x => ?_⟩
  have hx := haccL x
  simp only [OracleAltMachine.accepts, hlevL, hpolL, evalAlt] at hx ⊢
  rw [hx]
  refine exists_congr fun y₁ => and_congr_right fun hy₁ => ?_
  let tbl : Word := (List.range (qBound x.length + 1)).map fun i => T (List.replicate i true)
  have hBuild : evalW (oracleJoin T B) wBuildTally (pairWord x y₁) = tbl := by
    unfold wBuildTally tbl
    simp only [evalW, evalB, unpairWord_pairWord, Option.map_some, Option.getD_some,
      List.length_cons, List.length_replicate, ↓reduceIte, oracleJoin, qBound]
    have hfm : ∀ (xs : List Nat) (f : Nat → Bool),
        xs.filterMap (fun i => some (f i)) = xs.map f := by
      intro xs f
      induction xs with
      | nil => rfl
      | cons a as ih => simp [ih]
    exact hfm _ _
  have hAgreeT : ∀ q : Word, q.length ≤ qBound x.length →
      evalB emptyOracle qTallyLookup (pairWord tbl q) = T q := by
    intro q hql
    have hlt : q.length < qBound x.length + 1 := by omega
    have hget : listAt? tbl q.length = some (T (List.replicate q.length true)) := by
      simp [tbl, listAt?, List.getElem?_map, List.getElem?_range hlt]
    simp only [qTallyLookup, evalB, evalW, unpairWord_pairWord, Option.map_some,
      Option.getD_some, hget, Option.getD_some]
    cases hall : q.all (· == true)
    · simp only [Bool.false_and]
      cases hTq : T q
      · rfl
      · have htrue := hT q hTq
        rw [htrue] at hall
        cases hall
    · rw [← eq_replicate_true_of_all_true hall]
      simp
  have hBiff : B (pairWord (pairWord x y₁) tbl) = false ↔
      ∀ y₂ : Word, y₂.length ≤ cL * (x.length + 1) ^ dL →
        evalB T VL (pairWord (pairWord x y₁) y₂) = true := by
    have hleU : cL * (x.length + 1) ^ dL ≤
        cL * ((pairWord (pairWord x y₁) tbl).length + 1) ^ dL := by
      refine Nat.mul_le_mul_left cL (Nat.pow_le_pow_left ?_ dL)
      simp only [pairWord_length]; omega
    simp only [B, MB, OracleAltMachine.accepts, evalAlt, VB, evalB, evalW, unpairWord_pairWord,
      Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq,
      List.length_replicate, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
    constructor
    · intro hno y₂ hy₂
      have h1 := hno y₂ (Nat.le_trans hy₂ hleU)
      have h2 : evalB emptyOracle (substB qTallyLookup VL)
          (pairWord tbl (pairWord (pairWord x y₁) y₂)) = true := by
        cases hv : evalB emptyOracle (substB qTallyLookup VL)
            (pairWord tbl (pairWord (pairWord x y₁) y₂))
        · exact absurd hv (h1 hy₂)
        · rfl
      rw [evalB_substB] at h2
      have heq := hVagree (fun q => evalB emptyOracle qTallyLookup (pairWord tbl q)) T
        (pairWord (pairWord x y₁) y₂) fun q hql =>
          hAgreeT q (Nat.le_trans hql (hqBound x y₁ y₂ hy₁ hy₂))
      rwa [heq] at h2
    · intro hall y₂ _ hy₂ hf
      rw [evalB_substB] at hf
      have heq := hVagree (fun q => evalB emptyOracle qTallyLookup (pairWord tbl q)) T
        (pairWord (pairWord x y₁) y₂) fun q hql =>
          hAgreeT q (Nat.le_trans hql (hqBound x y₁ y₂ hy₁ hy₂))
      rw [heq] at hf
      exact absurd (hall y₂ hy₂) (by simp [hf])
  simp only [V1, evalB, evalW, hBuild, oracleJoin, Bool.not_eq_true']
  exact hBiff.symm

/-- **Flagship Theorem 2C (Every Sparse Set Is in `EL_3`):**
For every sparse language `S`, `Σ_3^P(S) ⊆ Σ_2^P(S ⊕ B)` for an explicit `NP` language `B`
(hence `Σ_3^P(S) ⊆ Σ_2^P(S ⊕ K)` for every `NP`-hard oracle `K`). -/
theorem bbs86_sparse_in_EL3 {S : Word → Bool} (hSparse : IsSparse S) : InExtLow 3 S := by
  classical
  intro L hL
  obtain ⟨ML, hlevL, hpolL, haccL⟩ := hL
  let VL := ML.verifier
  let cL := ML.wConst
  let dL := ML.wDeg
  obtain ⟨cV, dV, hVagree⟩ := evalB_congr_of_agree_upto VL
  let dTot := max 1 dL
  let cTot := 15 + 7 * cL
  let qC := cV * (cTot + 1) ^ dV
  let qD := dTot * dV
  let qBound (n : Nat) : Nat := qC * (n + 1) ^ qD
  have hqBound : ∀ (x y₁ y₂ y₃ : Word),
      y₁.length ≤ cL * (x.length + 1) ^ dL →
      y₂.length ≤ cL * (x.length + 1) ^ dL →
      y₃.length ≤ cL * (x.length + 1) ^ dL →
      cV * ((pairWord (pairWord (pairWord x y₁) y₂) y₃).length + 1) ^ dV ≤ qBound x.length := by
    intro x y₁ y₂ y₃ hy₁ hy₂ hy₃
    have hlen : (pairWord (pairWord (pairWord x y₁) y₂) y₃).length ≤ cTot * (x.length + 1) ^ dTot := by
      simp only [pairWord_length]
      have h1 : x.length + 1 ≤ (x.length + 1) ^ dTot :=
        Nat.le_self_pow (by omega : dTot ≠ 0) (x.length + 1)
      have h2 : y₁.length ≤ cL * (x.length + 1) ^ dTot :=
        Nat.le_trans hy₁ (Nat.mul_le_mul_left cL
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 dL)))
      have h3 : y₂.length ≤ cL * (x.length + 1) ^ dTot :=
        Nat.le_trans hy₂ (Nat.mul_le_mul_left cL
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 dL)))
      have h4 : y₃.length ≤ cL * (x.length + 1) ^ dTot :=
        Nat.le_trans hy₃ (Nat.mul_le_mul_left cL
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 dL)))
      have hd : cTot * (x.length + 1) ^ dTot =
          15 * (x.length + 1) ^ dTot + 7 * (cL * (x.length + 1) ^ dTot) := by ring
      omega
    exact poly_comp_le hlen
  obtain ⟨cE, dE, hEncLen⟩ := encode_len_poly hSparse
  let cW := cE * (qC + 1) ^ dE
  let dW := qD * dE
  have hWLen : ∀ x : Word, (encodeSparseTable S (qBound x.length)).length ≤
      cW * (x.length + 1) ^ dW := fun x =>
    Nat.le_trans (hEncLen (qBound x.length)) (poly_comp_le (Nat.le_refl (qBound x.length)))
  let qListLookup : OracleBoolOp :=
    .existsEntry (.fst .id) (.eq (.snd .id) (.snd (.fst .id)))
  -- Oracle-free `NP` language `B` on `u = pairWord W (pairWord (pairWord x y₁) y₂)`:
  let VB : OracleBoolOp :=
    .and (.leLen (.snd .id) (.polyPad cL dL (.fst (.fst (.snd (.fst .id))))))
      (.comp (substB qListLookup VL)
        (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))))
  let MB : OracleAltMachine := ⟨1, true, cL, dL, VB⟩
  let B : Word → Bool := fun u => decide (MB.accepts emptyOracle u)
  have hB_NP : InSigmaP 1 emptyOracle B := ⟨MB, rfl, rfl, fun u => by simp [B]⟩
  -- Build the `Σ_2^P(oracleJoin S B)` machine for `L`:
  let cOuter := 2 * cW + cL + 1
  let dOuter := max dW dL
  let cInner := 2 * qC + cL + 1
  let dInner := max qD dL
  let cAll := cOuter + cInner
  let dAll := max dOuter dInner
  let eX : OracleWordOp := .fst (.fst .id)
  let eW : OracleWordOp := .fst (.snd (.fst .id))
  let eY1 : OracleWordOp := .snd (.snd (.fst .id))
  let eU : OracleWordOp := .fst (.snd .id)
  let eY2 : OracleWordOp := .snd (.snd .id)
  let V2 : OracleBoolOp :=
    .and (.leLen eY1 (.polyPad cL dL eX))
      (.and (.allEntries eW (.query (.cons false (.snd .id))))
        (.and (.or (.not (.leLen eU (.polyPad qC qD eX)))
                (.or (.not (.query (.cons false eU)))
                  (.comp qListLookup (.pair eW eU))))
          (.or (.not (.leLen eY2 (.polyPad cL dL eX)))
            (.query (.cons true (.pair eW (.pair (.pair eX eY1) eY2)))))))
  refine ⟨B, hB_NP, ⟨2, true, cAll, dAll, V2⟩, rfl, rfl, fun x => ?_⟩
  have hx := haccL x
  simp only [OracleAltMachine.accepts, hlevL, hpolL, evalAlt] at hx ⊢
  rw [hx]
  have hLookupIff : ∀ (W q : Word),
      evalB emptyOracle qListLookup (pairWord W q) = true ↔ q ∈ decodeWordList W := by
    intro W q
    simp [qListLookup, evalB, evalW, unpairWord_pairWord, List.any_eq_true]
  have hBIff : ∀ (W y₁ y₂ : Word),
      y₁.length ≤ cL * (x.length + 1) ^ dL →
      y₂.length ≤ cL * (x.length + 1) ^ dL →
      (∀ q : Word, q.length ≤ qBound x.length →
        evalB emptyOracle qListLookup (pairWord W q) = S q) →
      (B (pairWord W (pairWord (pairWord x y₁) y₂)) = true ↔
        ∃ y₃ : Word, y₃.length ≤ cL * (x.length + 1) ^ dL ∧
          evalB S VL (pairWord (pairWord (pairWord x y₁) y₂) y₃) = true) := by
    intro W y₁ y₂ hy₁ hy₂ hAgreeW
    have hleU : cL * (x.length + 1) ^ dL ≤
        cL * ((pairWord W (pairWord (pairWord x y₁) y₂)).length + 1) ^ dL := by
      refine Nat.mul_le_mul_left cL (Nat.pow_le_pow_left ?_ dL)
      simp only [pairWord_length]; omega
    simp only [B, MB, OracleAltMachine.accepts, evalAlt, VB, evalB, evalW, unpairWord_pairWord,
      Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq,
      List.length_replicate]
    constructor
    · rintro ⟨y₃, _, hy₃, hsim⟩
      rw [evalB_substB] at hsim
      have heq := hVagree (fun q => evalB emptyOracle qListLookup (pairWord W q)) S
        (pairWord (pairWord (pairWord x y₁) y₂) y₃) fun q hql =>
          hAgreeW q (Nat.le_trans hql (hqBound x y₁ y₂ y₃ hy₁ hy₂ hy₃))
      rw [heq] at hsim
      exact ⟨y₃, hy₃, hsim⟩
    · rintro ⟨y₃, hy₃, hsim⟩
      refine ⟨y₃, Nat.le_trans hy₃ hleU, hy₃, ?_⟩
      rw [evalB_substB]
      have heq := hVagree (fun q => evalB emptyOracle qListLookup (pairWord W q)) S
        (pairWord (pairWord (pairWord x y₁) y₂) y₃) fun q hql =>
          hAgreeW q (Nat.le_trans hql (hqBound x y₁ y₂ y₃ hy₁ hy₂ hy₃))
      rwa [heq]
  constructor
  · rintro ⟨y₁, hy₁, hAllY2⟩
    let W := encodeSparseTable S (qBound x.length)
    have hAgreeW : ∀ q : Word, q.length ≤ qBound x.length →
        evalB emptyOracle qListLookup (pairWord W q) = S q := by
      intro q hql
      apply Bool.eq_iff_iff.mpr
      rw [hLookupIff]
      exact decodeSparse_iff S hql
    have hYlen : (pairWord W y₁).length ≤ cAll * (x.length + 1) ^ dAll := by
      have hY1 : (pairWord W y₁).length ≤ cOuter * (x.length + 1) ^ dOuter := by
        rw [pairWord_length]
        set M := (x.length + 1) ^ dOuter
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h1 : W.length ≤ cW * M := poly_mono_M2 M (hWLen x) (le_max_left dW dL) rfl
        have h2 : y₁.length ≤ cL * M := poly_mono_M2 M hy₁ (le_max_right dW dL) rfl
        have hd : cOuter * M = 2 * (cW * M) + cL * M + M := by ring
        omega
      calc (pairWord W y₁).length
          ≤ cOuter * (x.length + 1) ^ dOuter := hY1
        _ ≤ cOuter * (x.length + 1) ^ dAll :=
            Nat.mul_le_mul_left cOuter
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dOuter dInner))
        _ ≤ cAll * (x.length + 1) ^ dAll := Nat.mul_le_mul_right _ (Nat.le_add_right cOuter cInner)
    refine ⟨pairWord W y₁, hYlen, fun Z _ => ?_⟩
    set u := evalW (oracleJoin S B) (.fst .id) Z
    set y₂ := evalW (oracleJoin S B) (.snd .id) Z
    simp only [V2, evalB, evalW, eX, eW, eY1, eU, eY2, unpairWord_pairWord, Option.map_some,
      Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, List.length_replicate, List.all_eq_true,
      oracleJoin]
    refine ⟨hy₁, fun w hw => ?_, ?_, ?_⟩
    · simp only [W, encodeSparseTable, decodeWordList_encodeWordList, sparseTableList,
        List.mem_filter] at hw
      exact hw.2
    · by_cases hu : u.length ≤ qBound x.length
      · by_cases hSu : S u = true
        · right; right
          have hmem : u ∈ decodeWordList W := (decodeSparse_iff S hu).mpr hSu
          change evalB emptyOracle qListLookup (pairWord W u) = true
          exact (hLookupIff W u).mpr hmem
        · right; left; exact Bool.eq_false_iff.mpr hSu
      · left; exact hu
    · by_cases hy2 : y₂.length ≤ cL * (x.length + 1) ^ dL
      · right
        exact (hBIff W y₁ y₂ hy₁ hy2 hAgreeW).mpr (hAllY2 y₂ hy2)
      · left; exact hy2
  · rintro ⟨Y, _, hAllZ⟩
    set W := evalW (oracleJoin S B) (.fst .id) Y
    set y₁ := evalW (oracleJoin S B) (.snd .id) Y
    have hZ0len : (pairWord [] []).length ≤ cAll * (x.length + 1) ^ dAll := by
      have h1 : (pairWord [] []).length ≤ cInner * (x.length + 1) ^ dInner := by
        rw [pairWord_length, List.length_nil]
        set M := (x.length + 1) ^ dInner
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hd : cInner * M = 2 * (qC * M) + cL * M + M := by ring
        omega
      calc (pairWord [] []).length
          ≤ cInner * (x.length + 1) ^ dInner := h1
        _ ≤ cInner * (x.length + 1) ^ dAll :=
            Nat.mul_le_mul_left cInner
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dOuter dInner))
        _ ≤ cAll * (x.length + 1) ^ dAll := Nat.mul_le_mul_right _ (Nat.le_add_left cInner cOuter)
    have hZ0 := hAllZ (pairWord [] []) hZ0len
    simp only [V2, evalB, evalW, eX, eW, eY1, eU, eY2, unpairWord_pairWord, Option.map_some,
      Option.getD_some, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.length_replicate, oracleJoin] at hZ0
    have hy₁ : y₁.length ≤ cL * (x.length + 1) ^ dL := hZ0.1
    have hSoundW : ∀ w ∈ decodeWordList W, S w = true := fun w hw => hZ0.2.1 w hw
    have hAgreeW : ∀ q : Word, q.length ≤ qBound x.length →
        evalB emptyOracle qListLookup (pairWord W q) = S q := by
      intro q hql
      apply Bool.eq_iff_iff.mpr
      rw [hLookupIff]
      constructor
      · exact hSoundW q
      · intro hSq
        have hZqlen : (pairWord q []).length ≤ cAll * (x.length + 1) ^ dAll := by
          have h1 : (pairWord q []).length ≤ cInner * (x.length + 1) ^ dInner := by
            rw [pairWord_length, List.length_nil]
            set M := (x.length + 1) ^ dInner
            have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
            have h1' := poly_mono_M2 M hql (le_max_left qD dL) rfl
            have hd : cInner * M = 2 * (qC * M) + cL * M + M := by ring
            omega
          calc (pairWord q []).length
              ≤ cInner * (x.length + 1) ^ dInner := h1
            _ ≤ cInner * (x.length + 1) ^ dAll :=
                Nat.mul_le_mul_left cInner
                  (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dOuter dInner))
            _ ≤ cAll * (x.length + 1) ^ dAll := Nat.mul_le_mul_right _ (Nat.le_add_left cInner cOuter)
        have hZq := hAllZ (pairWord q []) hZqlen
        simp only [V2, evalB, evalW, eX, eW, eY1, eU, eY2, unpairWord_pairWord, Option.map_some,
          Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not, List.length_replicate, oracleJoin] at hZq
        rcases hZq.2.2.1 with hno | hno | hok
        · exact absurd hql hno
        · exact absurd hSq (by simp [hno])
        · change evalB emptyOracle qListLookup (pairWord W q) = true at hok
          exact (hLookupIff W q).mp hok
    refine ⟨y₁, hy₁, fun y₂ hy₂ => ?_⟩
    have hZ2len : (pairWord [] y₂).length ≤ cAll * (x.length + 1) ^ dAll := by
      have h1 : (pairWord [] y₂).length ≤ cInner * (x.length + 1) ^ dInner := by
        rw [pairWord_length, List.length_nil]
        set M := (x.length + 1) ^ dInner
        have h1M : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h2' : y₂.length ≤ cL * M := poly_mono_M2 M hy₂ (le_max_right qD dL) rfl
        have hd : cInner * M = 2 * (qC * M) + cL * M + M := by ring
        omega
      calc (pairWord [] y₂).length
          ≤ cInner * (x.length + 1) ^ dInner := h1
        _ ≤ cInner * (x.length + 1) ^ dAll :=
            Nat.mul_le_mul_left cInner
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dOuter dInner))
        _ ≤ cAll * (x.length + 1) ^ dAll := Nat.mul_le_mul_right _ (Nat.le_add_left cInner cOuter)
    have hZ2 := hAllZ (pairWord [] y₂) hZ2len
    simp only [V2, evalB, evalW, eX, eW, eY1, eU, eY2, unpairWord_pairWord, Option.map_some,
      Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, List.length_replicate, oracleJoin] at hZ2
    rcases hZ2.2.2.2 with hno | hok
    · exact absurd hy₂ hno
    · exact (hBIff W y₁ y₂ hy₁ hy₂ hAgreeW).mp hok

/-- **Sparse `Σ_2^P(S)` Advice-Elimination and Join Transfer:**
For every sparse set `S`, `Σ_2^P(S) ⊆ Σ_2^P/poly` and `Σ_2^P(S) ⊆ Σ_2^P(S ⊕ K)` for every `K`. -/
theorem bbs86_sparse_sigma2_advice_and_join {S : Word → Bool} (hS : IsSparse S) :
    (∀ L : Word → Bool, InSigmaP 2 S L → InSigmaPAdvice 2 L) ∧
    (∀ (K L : Word → Bool), InSigmaP 2 S L → InSigmaP 2 (oracleJoin S K) L) :=
  ⟨fun _ hL => inSigmaP_sparse_subset_advice hS hL, fun _ _ hL => inSigmaP_oracleJoin_left hL⟩

end PNP.BBS86
