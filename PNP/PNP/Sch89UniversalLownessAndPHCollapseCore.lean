/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Sch89OracleMachineAndClassesCore
import PNP.Sch89BPOperatorAndAmplificationCore

/-!
# Universal `BPP` and `AM ∩ co-AM` Lowness and All-Level `BP`-PH Collapse (Schöning 1989 Flagships)

Building on `PNP.Sch89OracleMachineAndClassesCore` and `PNP.Sch89BPOperatorAndAmplificationCore`,
this module proves the three flagship theorems of Uwe Schöning, *"Probabilistic complexity classes
and lowness"*, *Journal of Computer and System Sciences* **39**(1):84–100, 1989
(`doi:10.1016/0022-0000(89)90020-2`; preliminary version in *SCT '87*, pp. 2–8, 1987,
`doi:10.1109/psct.1987.10319246`):

1. **Section 1 — Existential Merging, `Σ_k` Decomposition, and Upward Lowness Lifting:**
   - Merging an outer polynomial-length `∃` into `Σ_k^{P, O}` (`k ≥ 1`) (`inSigmaP_exists_merge`),
     decomposing `Σ_{k+1}^{P, O}` into `∃ · Π_k^{P, O}` (`inSigmaP_succ_iff_exists_inPiP`),
     oracle monotonicity from `emptyOracle`, and upward lowness lifting
     (`sch89_low_sigma2_lifts_all_levels`: `IsLowFor (InSigmaP 2) A ⇒ ∀ k ≥ 2, Low(Σ_k^P) ∩ Low(Π_k^P)`).
2. **Section 2 — Flagship Theorem 1: Universal `BPP` Lowness (`sch89_bpp_low_for_bpp_am_and_sigma2`):**
   - Without assuming `A ∈ NP`, for every `A ∈ BPP`:
     - `P^A ⊆ BPP` (`sch89_p_oracle_bpp_in_bpp`) and `BPP^A = BPP` (`sch89_bpp_low_for_bpp`);
     - `AM^A = AM` (`BPP ⊆ Low(AM)`);
     - `Σ_k^{P, A} = Σ_k^P` and `Π_k^{P, A} = Π_k^P` for every `k ≥ 2`.
3. **Section 3 — Flagship Theorem 2: Universal `AM ∩ co-AM` Lowness (`sch89_am_inter_coam_low_for_am_and_sigma2`):**
   - Without assuming `A ∈ NP`, for every `A ∈ AM ∩ co-AM`:
     - Amplify both `AM` and `co-AM` protocols for `A` to error `≤ 2^{-(L_max(|x|) + 5)}`, draw a
       single shared Arthur coin string `r` simultaneously valid for all `< 2^{L_max(|x|) + 1}`
       possible queries of length `≤ L_max(|x|)` via a pure-`ℕ` union bound, let Merlin supply
       both the oracle answers and their valid `AM`/`co-AM` certificates, and verify every query
       in the simulated execution deterministically via `checkQueriesB` and `substB`, proving
       `NP^A ⊆ AM` (`sch89_np_oracle_am_inter_coam_in_am`);
     - Deduce `AM^A = AM`, `Σ_2^{P, A} = Σ_2^P`, `Π_2^{P, A} = Π_2^P`, and `Σ_k^{P, A} = Σ_k^P`
       for all `k ≥ 2`.
4. **Section 4 — Flagship Theorem 3: All-Level `BP`-PH Collapse & `BP · PH = PH`:**
   - Quantifier swapping `∃ · BP · Σ_k^{P, O} ⊆ BP · Σ_k^{P, O}` for every `k ≥ 1`
     (`sch89_exists_bp_sigma_subset_bp_sigma`);
   - All-level collapse (`sch89_all_level_bp_ph_collapse`): for every `k ≥ 1`,
     `Π_k^{P, O} ⊆ BP · Σ_k^{P, O} ⇒ PH^O = Σ_{k+1}^{P, O} = Π_{k+1}^{P, O} = BP · Σ_k^{P, O}`,
     specializing at `k = 1` to `co-NP ⊆ AM ⇒ PH = Σ_2^P = Π_2^P = AM = co-AM`
     (`sch89_conp_in_am_collapses_ph`);
   - Unconditional `BP · (Σ_k^P ∩ Π_k^P) ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P` (`k ≥ 1`) and `BP · PH = PH`
     (`sch89_bp_ph_eq_ph`).
-/

set_option autoImplicit false

namespace PNP.Sch89

private theorem poly_mono_deg {n c d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    c * (n + 1) ^ d₁ ≤ c * (n + 1) ^ d₂ :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos n) hd)

private theorem list_filter_any_le_sum {α β : Type} (xs : List α) (f : β → α → Bool) :
    ∀ ys : List β,
      (xs.filter fun x => ys.any fun y => f y x).length ≤
        (ys.map fun y => (xs.filter fun x => f y x).length).sum
  | [] => by simp
  | y :: ys => by
    have ih := list_filter_any_le_sum xs f ys
    have hsplit : ∀ l : List α,
        (l.filter fun x => f y x || ys.any fun z => f z x).length ≤
          (l.filter fun x => f y x).length + (l.filter fun x => ys.any fun z => f z x).length := by
      intro l; induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.filter_cons]
        cases f y a <;> cases ys.any (fun z => f z a) <;> simp <;> omega
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact (hsplit xs).trans (Nat.add_le_add_left ih _)

private theorem list_sum_le_mul_const {α : Type} (f : α → Nat) (M : Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ M) → (l.map f).sum ≤ l.length * M
  | [], _ => Nat.zero_le _
  | a :: t, h => by
    have ha := h a (List.mem_cons_self ..)
    have ht := list_sum_le_mul_const f M t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem evalAltList_len_congr {m : Nat} {Q₁ Q₂ : List Word → Prop} :
    ∀ (n : Nat) (ex : Bool) (acc : List Word),
      (∀ ws, ws.length = acc.length + n → (Q₁ ws ↔ Q₂ ws)) →
      (evalAltList Q₁ m n ex acc ↔ evalAltList Q₂ m n ex acc)
  | 0, _, acc, h => h acc (by simp)
  | n + 1, true, acc, h => by
    simp only [evalAltList]
    exact exists_congr fun w => and_congr_right fun _ =>
      evalAltList_len_congr n false (acc ++ [w]) fun ws hws => h ws (by simp at hws; omega)
  | n + 1, false, acc, h => by
    simp only [evalAltList]
    exact forall_congr' fun w => imp_congr_right fun _ =>
      evalAltList_len_congr n true (acc ++ [w]) fun ws hws => h ws (by simp at hws; omega)

/-! ## Section 1: Existential Merging, `Σ_k` Decomposition, and Upward Lowness Lifting -/

/-- Replaces every oracle `.query` node with constant `false`, producing an oracle-free program
equivalent to the original program under `emptyOracle`. -/
def clearOracleProg (p : OracleBoolProg) : OracleBoolProg :=
  .comp (substB (.const false) p) (.pair (.const []) .id)

/-- `clearOracleProg p` is syntactically oracle-free. -/
theorem clearOracleProg_oracleFree (p : OracleBoolProg) :
    IsOracleFreeB (clearOracleProg p) :=
  ⟨(subst_oracleFree_mutual (op := .const false) trivial).2 p, trivial, trivial⟩

/-- Under any oracle `O`, `clearOracleProg p` computes `evalB emptyOracle p`. -/
theorem evalB_clearOracleProg (O : Word → Bool) (p : OracleBoolProg) (x : Word) :
    evalB O (clearOracleProg p) x = evalB emptyOracle p x := by
  have hsub := (eval_subst_mutual O (.const false) []).2 p x
  have hO : (fun q => evalB O (.const false) (pairWord [] q)) = emptyOracle := rfl
  rw [hO] at hsub
  simpa only [clearOracleProg, evalB, evalW] using hsub

/-- Every `P` language embeds into `P^A` for any oracle `A`. -/
theorem inP_emptyOracle_subset (A L : Word → Bool) (h : InP emptyOracle L) : InP A L := by
  rcases h with ⟨p, hp⟩
  exact ⟨clearOracleProg p, fun x => by rw [evalB_clearOracleProg, hp]⟩

/-- Every `Σ_k^P` language embeds into `Σ_k^{P, A}` for any oracle `A`. -/
theorem inSigmaP_emptyOracle_subset (k : Nat) (A L : Word → Bool)
    (h : InSigmaP k emptyOracle L) : InSigmaP k A L := by
  rcases h with ⟨p, c, d, hp⟩
  refine ⟨clearOracleProg p, c, d, fun x => ?_⟩
  have hgen : ∀ (n : Nat) (ex : Bool) (y : Word),
      evalAlt A (clearOracleProg p) (c * (x.length + 1) ^ d) n ex y ↔
        evalAlt emptyOracle p (c * (x.length + 1) ^ d) n ex y := by
    intro n
    induction n with
    | zero => intro _ y; simp [evalAlt, evalB_clearOracleProg]
    | succ n ih =>
      intro ex y
      cases ex
      · exact forall_congr' fun w => imp_congr_right fun _ => ih true (pairWord y w)
      · exact exists_congr fun w => and_congr_right fun _ => ih false (pairWord y w)
  exact (hgen k true x).trans (hp x)

/-- Every `Π_k^P` language embeds into `Π_k^{P, A}` for any oracle `A`. -/
theorem inPiP_emptyOracle_subset (k : Nat) (A L : Word → Bool)
    (h : InPiP k emptyOracle L) : InPiP k A L :=
  (inPiP_iff_compl_inSigmaP k A L).mpr
    (inSigmaP_emptyOracle_subset k A _ ((inPiP_iff_compl_inSigmaP k emptyOracle L).mp h))

/-- Every `BPP` language embeds into `BPP^A` for any oracle `A`. -/
theorem inBPP_emptyOracle_subset (A L : Word → Bool) (h : InBPP emptyOracle L) : InBPP A L :=
  inBP_mono (fun _ => inP_emptyOracle_subset A _) h

/-- Every `AM` language embeds into `AM^A` for any oracle `A`. -/
theorem inAM_emptyOracle_subset (A L : Word → Bool) (h : InAM emptyOracle L) : InAM A L :=
  inBP_mono (fun _ => inSigmaP_emptyOracle_subset 1 A _) h

/-- Unpacks a merged first existential block `pairWord x (pairWord w w₁)` into
`pairWord (pairWord x w) (w₁.take m₁)` while truncating the remaining `k'` blocks to length `m₁`. -/
def unpackMergedExists (cW dW cp dp : Nat) : Nat → OracleWordProg
  | 0 =>
    let eX := .fst .id
    let eU := .snd .id
    let eW := .takeLen (.polyPad cW dW eX) (.fst eU)
    let eBase := .pair eX eW
    .pair eBase (.takeLen (.polyPad cp dp eBase) (.snd eU))
  | k' + 1 =>
    let eCur := .fst .id
    let eTop := .comp (peelPairs (k' + 1)) .id
    let eX := .fst eTop
    let eU := .snd eTop
    let eW := .takeLen (.polyPad cW dW eX) (.fst eU)
    let eBase := .pair eX eW
    .pair (.comp (unpackMergedExists cW dW cp dp k') eCur)
      (.takeLen (.polyPad cp dp eBase) (.snd .id))

/-- Exact evaluation law for `unpackMergedExists`. -/
theorem evalW_unpackMergedExists (O : Word → Bool) (cW dW cp dp : Nat) :
    ∀ (k' : Nat) (x u : Word) (ws : List Word), ws.length = k' →
      let w := (fstWord u).take (cW * (x.length + 1) ^ dW)
      let m₁ := cp * ((pairWord x w).length + 1) ^ dp
      evalW O (unpackMergedExists cW dW cp dp k') (foldPairs (pairWord x u) ws) =
        foldPairs (pairWord (pairWord x w) ((sndWord u).take m₁)) (ws.map fun z => z.take m₁)
  | 0, x, u, ws, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp [unpackMergedExists, foldPairs, evalW]
  | k' + 1, x, u, ws, hlen => by
    cases ws using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton init last =>
      simp only [List.length_append, List.length_singleton, Nat.succ.injEq] at hlen
      have hpeel := evalW_peelPairs O (k' + 1) (pairWord x u) (init ++ [last]) (by simp [hlen])
      rw [foldPairs_append_singleton] at hpeel
      simp only [unpackMergedExists, evalW, foldPairs_append_singleton, fstWord_pairWord,
        sndWord_pairWord, List.map_append, List.map_singleton]
      rw [hpeel]
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
      rw [evalW_unpackMergedExists O cW dW cp dp k' x u init hlen]

/-- **Existential Quantifier Merging (`inSigmaP_exists_merge`):**
For every `k ≥ 1`, prepending a polynomial-length `∃ w` in front of a `Σ_k^{P, O}` predicate
merges into the outermost `∃` block and stays in `Σ_k^{P, O}`. -/
theorem inSigmaP_exists_merge {k : Nat} (hk : 1 ≤ k) {O B L : Word → Bool} {cW dW : Nat}
    (hB : InSigmaP k O B)
    (hL : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cW * (x.length + 1) ^ dW ∧ B (pairWord x w) = true) :
    InSigmaP k O L := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rcases hB with ⟨p, cp, dp, hp⟩
  set cM := cp * (2 + cW + 2) ^ dp
  set dM := max 1 dW * dp
  set cBnd := 2 * cW + cM + 1
  set dBnd := max dW dM
  refine ⟨.comp p (unpackMergedExists cW dW cp dp k'), cBnd, dBnd, fun x => ?_⟩
  set mW := cW * (x.length + 1) ^ dW
  set M := cM * (x.length + 1) ^ dM
  set Bnd := cBnd * (x.length + 1) ^ dBnd
  have hm1_le : ∀ w : Word, w.length ≤ mW → cp * ((pairWord x w).length + 1) ^ dp ≤ M := by
    intro w hw
    have h1D : 1 ≤ (x.length + 1) ^ max 1 dW := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hxD : x.length ≤ (x.length + 1) ^ max 1 dW := by
      have : x.length + 1 ≤ (x.length + 1) ^ max 1 dW := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_left 1 dW)
      omega
    have hmWD : mW ≤ cW * (x.length + 1) ^ max 1 dW := poly_mono_deg (Nat.le_max_right 1 dW)
    have hpw : (pairWord x w).length ≤ (2 + cW + 1) * (x.length + 1) ^ max 1 dW := by
      simp only [pairWord_length]; nlinarith
    exact poly_comp_le hpw
  have hM_le_Bnd : M ≤ Bnd := by
    have h1B : 1 ≤ (x.length + 1) ^ dBnd := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hM' : M ≤ cM * (x.length + 1) ^ dBnd := poly_mono_deg (Nat.le_max_right dW dM)
    dsimp only [Bnd, cBnd]
    have hdist : (2 * cW + cM + 1) * (x.length + 1) ^ dBnd =
        2 * cW * (x.length + 1) ^ dBnd + cM * (x.length + 1) ^ dBnd + (x.length + 1) ^ dBnd := by
      ring
    omega
  have hpair_le : ∀ w w₁ : Word, w.length ≤ mW → w₁.length ≤ M → (pairWord w w₁).length ≤ Bnd := by
    intro w w₁ hw hw₁
    have h1B : 1 ≤ (x.length + 1) ^ dBnd := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hmW' : mW ≤ cW * (x.length + 1) ^ dBnd := poly_mono_deg (Nat.le_max_left dW dM)
    have hM' : M ≤ cM * (x.length + 1) ^ dBnd := poly_mono_deg (Nat.le_max_right dW dM)
    dsimp only [Bnd, cBnd]
    have hdist : (2 * cW + cM + 1) * (x.length + 1) ^ dBnd =
        2 * (cW * (x.length + 1) ^ dBnd) + cM * (x.length + 1) ^ dBnd + (x.length + 1) ^ dBnd := by
      ring
    simp only [pairWord_length]; omega
  have hinner : ∀ u : Word,
      evalAlt O (.comp p (unpackMergedExists cW dW cp dp k')) Bnd k' false (pairWord x u) ↔
        let w := (fstWord u).take mW
        let m₁ := cp * ((pairWord x w).length + 1) ^ dp
        evalAlt O p m₁ k' false (pairWord (pairWord x w) ((sndWord u).take m₁)) := by
    intro u
    set w := (fstWord u).take mW
    set m₁ := cp * ((pairWord x w).length + 1) ^ dp
    have hm1Bnd : m₁ ≤ Bnd := (hm1_le w (by simp [w])).trans hM_le_Bnd
    have hA := evalAlt_iff_evalAltList O (.comp p (unpackMergedExists cW dW cp dp k')) Bnd
      (pairWord x u) k' false []
    have hB' := evalAlt_iff_evalAltList O p m₁ (pairWord (pairWord x w) ((sndWord u).take m₁))
      k' false []
    have htr := evalAltList_trunc_mono hm1Bnd
      (fun ws => evalB O p (foldPairs (pairWord (pairWord x w) ((sndWord u).take m₁)) ws) = true)
      k' false []
    rw [show foldPairs (pairWord x u) [] = pairWord x u from rfl] at hA
    rw [show foldPairs (pairWord (pairWord x w) ((sndWord u).take m₁)) [] =
      pairWord (pairWord x w) ((sndWord u).take m₁) from rfl] at hB'
    rw [List.map_nil] at htr
    rw [hA, hB', htr]
    refine evalAltList_len_congr k' false [] fun ws hws => ?_
    simp only [List.length_nil, Nat.zero_add] at hws
    have hev := evalW_unpackMergedExists O cW dW cp dp k' x u ws hws
    simp only [evalB, hev, w, m₁, mW]
  rw [hL x]
  simp only [evalAlt, hinner]
  constructor
  · rintro ⟨u, _, hu⟩
    have hw_len : ((fstWord u).take mW).length ≤ mW := by simp
    have hsw_len : ((sndWord u).take (cp * ((pairWord x ((fstWord u).take mW)).length + 1) ^ dp)).length ≤
        cp * ((pairWord x ((fstWord u).take mW)).length + 1) ^ dp := by simp
    exact ⟨(fstWord u).take mW, hw_len, (hp _).mp ⟨_, hsw_len, hu⟩⟩
  · rintro ⟨w, hw, hBw⟩
    rcases (hp (pairWord x w)).mpr hBw with ⟨w₁, hw₁, h⟩
    have hw₁M : w₁.length ≤ M := hw₁.trans (hm1_le w hw)
    refine ⟨pairWord w w₁, hpair_le w w₁ hw hw₁M, ?_⟩
    simp only [fstWord_pairWord, sndWord_pairWord]
    rw [List.take_of_length_le hw, List.take_of_length_le hw₁]
    exact h

/-- Prepending a polynomial-length `∃ w` in front of a `Π_k^{P, O}` predicate lands in
`Σ_{k+1}^{P, O}`. -/
theorem inSigmaP_succ_of_exists_inPiP {k : Nat} {O B L : Word → Bool} {cW dW : Nat}
    (hB : InPiP k O B)
    (hL : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cW * (x.length + 1) ^ dW ∧ B (pairWord x w) = true) :
    InSigmaP (k + 1) O L := by
  rcases hB with ⟨p, cp, dp, hp⟩
  set cM := cp * (2 + cW + 2) ^ dp
  set dM := max 1 dW * dp
  set cBnd := cW + cM
  set dBnd := max dW dM
  let eF : OracleWordProg := .pair (.fst .id) (.takeLen (.polyPad cW dW (.fst .id)) (.snd .id))
  let eM : OracleWordProg := .polyPad cp dp eF
  refine ⟨.comp p (truncPairsFold eF eM k), cBnd, dBnd, fun x => ?_⟩
  set mW := cW * (x.length + 1) ^ dW
  set M := cM * (x.length + 1) ^ dM
  set Bnd := cBnd * (x.length + 1) ^ dBnd
  have hmW_Bnd : mW ≤ Bnd :=
    (poly_mono_deg (Nat.le_max_left dW dM)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right cW cM))
  have hm1_Bnd : ∀ w : Word, w.length ≤ mW → cp * ((pairWord x w).length + 1) ^ dp ≤ Bnd := by
    intro w hw
    have h1D : 1 ≤ (x.length + 1) ^ max 1 dW := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hxD : x.length ≤ (x.length + 1) ^ max 1 dW := by
      have : x.length + 1 ≤ (x.length + 1) ^ max 1 dW := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_left 1 dW)
      omega
    have hmWD : mW ≤ cW * (x.length + 1) ^ max 1 dW := poly_mono_deg (Nat.le_max_right 1 dW)
    have hpw : (pairWord x w).length ≤ (2 + cW + 1) * (x.length + 1) ^ max 1 dW := by
      simp only [pairWord_length]; nlinarith
    exact ((poly_comp_le hpw).trans (poly_mono_deg (Nat.le_max_right dW dM))).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left cM cW))
  have hinner : ∀ w : Word,
      evalAlt O (.comp p (truncPairsFold eF eM k)) Bnd k false (pairWord x w) ↔
        evalAlt O p (cp * ((pairWord x (w.take mW)).length + 1) ^ dp) k false
          (pairWord x (w.take mW)) := by
    intro w
    set w' := w.take mW
    set m₁ := cp * ((pairWord x w').length + 1) ^ dp
    have h12 : m₁ ≤ Bnd := hm1_Bnd w' (by simp [w'])
    have hA := evalAlt_iff_evalAltList O (.comp p (truncPairsFold eF eM k)) Bnd (pairWord x w) k false []
    have hB' := evalAlt_iff_evalAltList O p m₁ (pairWord x w') k false []
    have htr := evalAltList_trunc_mono h12
      (fun ws => evalB O p (foldPairs (pairWord x w') ws) = true) k false []
    rw [show foldPairs (pairWord x w) [] = pairWord x w from rfl] at hA
    rw [show foldPairs (pairWord x w') [] = pairWord x w' from rfl] at hB'
    rw [List.map_nil] at htr
    rw [hA, hB', htr]
    refine evalAltList_len_congr k false [] fun ws hws => ?_
    simp only [List.length_nil, Nat.zero_add] at hws
    have hev := evalW_truncPairsFold O eF eM k (pairWord x w) ws hws
    have heF : evalW O eF (pairWord x w) = pairWord x w' := by
      simp [eF, evalW, w', mW]
    have heM : (evalW O eM (pairWord x w)).length = m₁ := by
      simp [eM, evalW, heF, m₁]
    simp only [evalB, hev, heF, heM]
  rw [hL x]
  simp only [evalAlt, hinner]
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨w.take mW, List.length_take_le mW w, (hp _).mp hw⟩
  · rintro ⟨w, hw, hBw⟩
    refine ⟨w, hw.trans hmW_Bnd, ?_⟩
    rw [List.take_of_length_le hw]
    exact (hp _).mpr hBw

/-- Decomposes any `L ∈ Σ_{k+1}^{P, O}` into `∃ w (|w| ≤ m), B (pairWord x w)` with
`B ∈ Π_k^{P, O}`. -/
theorem exists_inPiP_of_inSigmaP_succ {k : Nat} {O L : Word → Bool} (hL : InSigmaP (k + 1) O L) :
    ∃ (B : Word → Bool) (c d : Nat), InPiP k O B ∧
      ∀ x : Word, L x = true ↔
        ∃ w : Word, w.length ≤ c * (x.length + 1) ^ d ∧ B (pairWord x w) = true := by
  classical
  rcases hL with ⟨p, c, d, hp⟩
  let B : Word → Bool := fun y =>
    decide (evalAlt O p (c * ((fstWord y).length + 1) ^ d) k false y)
  have hB : InPiP k O B := by
    let eM : OracleWordProg := .polyPad c d (.fst .id)
    refine ⟨.comp p (truncPairsFold .id eM k), c, d, fun y => ?_⟩
    set m₁ := c * ((fstWord y).length + 1) ^ d
    set m₂ := c * (y.length + 1) ^ d
    have h12 : m₁ ≤ m₂ :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by have := fstWord_length_le y; omega) d)
    have hA := evalAlt_iff_evalAltList O (.comp p (truncPairsFold .id eM k)) m₂ y k false []
    have hB' := evalAlt_iff_evalAltList O p m₁ y k false []
    have htr := evalAltList_trunc_mono h12 (fun ws => evalB O p (foldPairs y ws) = true) k false []
    rw [show foldPairs y [] = y from rfl] at hA hB'
    rw [List.map_nil] at htr
    simp only [B, decide_eq_true_eq]
    rw [hA, hB', htr]
    refine evalAltList_len_congr k false [] fun ws hws => ?_
    simp only [List.length_nil, Nat.zero_add] at hws
    have hev := evalW_truncPairsFold O .id eM k y ws hws
    simp only [evalB, hev, eM, evalW, List.length_replicate, m₁]
  refine ⟨B, c, d, hB, fun x => ?_⟩
  rw [← hp x]
  simp only [evalAlt, B, fstWord_pairWord, decide_eq_true_eq]

/-- **Upward Lowness Lifting (`sch89_low_sigma2_lifts_all_levels`):**
For any arbitrary oracle `A` (without assuming `A ∈ NP`), if `A ∈ Low(Σ_2^P)`, then `A` is low
for `Σ_k^P` and `Π_k^P` at EVERY level `k ≥ 2` (with exact equalities `Σ_k^{P, A} = Σ_k^P` and
`Π_k^{P, A} = Π_k^P`). -/
theorem sch89_low_sigma2_lifts_all_levels {A : Word → Bool}
    (hlow2 : IsLowFor (InSigmaP 2) A) :
    ∀ k : Nat, 2 ≤ k →
      IsLowFor (InSigmaP k) A ∧ IsLowFor (InPiP k) A ∧
      (∀ L : Word → Bool, InSigmaP k A L ↔ InSigmaP k emptyOracle L) ∧
      (∀ L : Word → Bool, InPiP k A L ↔ InPiP k emptyOracle L) := by
  have hSigma : ∀ n : Nat, IsLowFor (InSigmaP (n + 2)) A := by
    intro n
    induction n with
    | zero => exact hlow2
    | succ n ih =>
      intro L hL
      obtain ⟨B, c, d, hBpi, hiff⟩ := exists_inPiP_of_inSigmaP_succ hL
      have hBcomp : InSigmaP (n + 2) emptyOracle (fun y => !B y) :=
        ih _ ((inPiP_iff_compl_inSigmaP (n + 2) A B).mp hBpi)
      have hB0 : InPiP (n + 2) emptyOracle B := (inPiP_iff_compl_inSigmaP (n + 2) emptyOracle B).mpr hBcomp
      exact inSigmaP_succ_of_exists_inPiP hB0 hiff
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hS : IsLowFor (InSigmaP (n + 2)) A := hSigma n
  have hP : IsLowFor (InPiP (n + 2)) A := fun L hL =>
    (inPiP_iff_compl_inSigmaP (n + 2) emptyOracle L).mpr
      (hS _ ((inPiP_iff_compl_inSigmaP (n + 2) A L).mp hL))
  exact ⟨hS, hP,
    fun L => ⟨hS L, inSigmaP_emptyOracle_subset (n + 2) A L⟩,
    fun L => ⟨hP L, inPiP_emptyOracle_subset (n + 2) A L⟩⟩

/-! ## Section 2: Flagship Theorem 1 — Universal `BPP` Lowness (`BPP ⊆ Low(BPP) ∩ Low(AM) ∩ Low(Σ_k^P)`) -/

/-- Oracle-free majority-amplified `BPP` simulator for oracle `A` on `pairWord (pairWord x r) q`:
takes `2 * H(|x|) + 1` contiguous `R_max(|x|)`-bit blocks of `r`, truncates each block to
`R_A(|q|)`, runs `pA`, and returns the majority vote. -/
def bppAmpOracleProg (pA : OracleBoolProg) (cA dA cRm dRm cH dH : Nat) : OracleBoolProg :=
  let eCtx : OracleWordProg := .fst .id
  let eX : OracleWordProg := .fst eCtx
  let eH : OracleWordProg := .polyPad cH dH eX
  let eS : OracleWordProg := .append (.append eH eH) (.const [true])
  let eT : OracleWordProg := .append eH (.const [true])
  -- Inside `countGe eS eT`, input is `pairWord (pairWord (pairWord x r) q) jW`:
  let eOut : OracleWordProg := .fst .id
  let eCtxJ : OracleWordProg := .fst eOut
  let eXJ : OracleWordProg := .fst eCtxJ
  let eRJ : OracleWordProg := .snd eCtxJ
  let eQJ : OracleWordProg := .snd eOut
  let eRmax : OracleWordProg := .polyPad cRm dRm eXJ
  let eRA : OracleWordProg := .polyPad cA dA eQJ
  let eBlock : OracleWordProg := .takeLen eRA (sliceBlockProg eRmax (.snd .id) eRJ)
  .countGe eS eT (.comp pA (.pair eQJ eBlock))

/-- `bppAmpOracleProg` is syntactically oracle-free whenever `pA` is. -/
theorem bppAmpOracleProg_oracleFree {pA : OracleBoolProg} (hpA : IsOracleFreeB pA)
    (cA dA cRm dRm cH dH : Nat) :
    IsOracleFreeB (bppAmpOracleProg pA cA dA cRm dRm cH dH) := by
  simp [bppAmpOracleProg, sliceBlockProg, IsOracleFreeB, IsOracleFreeW, hpA]

/-- Exact evaluation law for `bppAmpOracleProg`. -/
theorem evalB_bppAmpOracleProg (O : Word → Bool) (pA : OracleBoolProg)
    (cA dA cRm dRm cH dH : Nat) (x r q : Word) :
    evalB O (bppAmpOracleProg pA cA dA cRm dRm cH dH) (pairWord (pairWord x r) q) =
      decide (cH * (x.length + 1) ^ dH + 1 ≤
        blockCount (fun u => evalB O pA (pairWord q (u.take (cA * (q.length + 1) ^ dA))))
          (cRm * (x.length + 1) ^ dRm) (2 * (cH * (x.length + 1) ^ dH) + 1) r) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [bppAmpOracleProg, evalB, evalW, evalW_sliceBlockProg, fstWord_pairWord,
    sndWord_pairWord, List.length_append, List.length_replicate, List.length_singleton,
    blockCount, decide_eq_true_eq]
  rw [show cH * (x.length + 1) ^ dH + cH * (x.length + 1) ^ dH + 1 =
    2 * (cH * (x.length + 1) ^ dH) + 1 by omega]

private theorem four_mul_le_two_pow_add_three (n : Nat) : 4 * n ≤ 2 ^ (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 4 ≤ 2 ^ (n + 3) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.pow_succ]
    omega

/-- **Union-Bound `P^{BPP} ⊆ BPP` (`sch89_p_oracle_bpp_in_bpp`):**
For every `A ∈ BPP` (without assuming `A ∈ NP`), every language in `P^A` lies in `BPP` via
union-bound amplification of `A`-queries to error `≤ 2^{-(Q(|x|) + 3)} < 1 / (4 Q(|x|))`. -/
theorem sch89_p_oracle_bpp_in_bpp {A L : Word → Bool}
    (hA : InBPP emptyOracle A) (hL : InP A L) : InBPP emptyOracle L := by
  rcases (inBPP_iff_clocked_prob emptyOracle A).mp hA with ⟨pA_raw, cA, dA, hpA_raw⟩
  let pA : OracleBoolProg := clearOracleProg pA_raw
  have hpA_free : IsOracleFreeB pA := clearOracleProg_oracleFree pA_raw
  have hpA : ∀ q : Word,
      4 * ((wordsOfLen (cA * (q.length + 1) ^ dA)).filter
        fun u => evalB emptyOracle pA (pairWord q u) != A q).length ≤
        2 ^ (cA * (q.length + 1) ^ dA) := fun q => by
    have h := hpA_raw q
    have heq : ∀ u, evalB emptyOracle pA (pairWord q u) = evalB emptyOracle pA_raw (pairWord q u) :=
      fun u => evalB_clearOracleProg emptyOracle pA_raw (pairWord q u)
    simpa only [heq] using h
  rcases hL with ⟨p, hp⟩
  obtain ⟨cp, dp, hpb⟩ := poly_bounds_mutual.2 p
  set cRm := cA * (cp + 1) ^ dA
  set dRm := dp * dA
  set cT := cp + 3
  set cH := 8 * cT
  set cTot := (2 * cH + 1) * cRm
  set dTot := dp + dRm
  let simA : OracleBoolProg := bppAmpOracleProg pA cA dA cRm dRm cH dp
  let simP : OracleBoolProg := .comp (substB simA p) (.pair .id (.fst .id))
  refine (inBPP_iff_clocked_prob emptyOracle L).mpr ⟨simP, cTot, dTot, fun x => ?_⟩
  set Rmax := cRm * (x.length + 1) ^ dRm
  set T := cT * (x.length + 1) ^ dp
  set H := cH * (x.length + 1) ^ dp
  set S := 2 * H + 1
  set Ruse := S * Rmax
  set Rtot := cTot * (x.length + 1) ^ dTot
  have h1dp : 1 ≤ (x.length + 1) ^ dp := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hRle : Ruse ≤ Rtot := by
    dsimp only [Ruse, Rtot, S, H, Rmax, cTot, dTot]
    have hstep : 2 * (cH * (x.length + 1) ^ dp) + 1 ≤ (2 * cH + 1) * (x.length + 1) ^ dp := by
      have : (2 * cH + 1) * (x.length + 1) ^ dp =
          2 * (cH * (x.length + 1) ^ dp) + (x.length + 1) ^ dp := by ring
      omega
    calc (2 * (cH * (x.length + 1) ^ dp) + 1) * (cRm * (x.length + 1) ^ dRm)
        ≤ ((2 * cH + 1) * (x.length + 1) ^ dp) * (cRm * (x.length + 1) ^ dRm) :=
          Nat.mul_le_mul_right _ hstep
      _ = (2 * cH + 1) * cRm * (x.length + 1) ^ (dp + dRm) := by
          rw [Nat.pow_add (x.length + 1) dp dRm]; ring
  -- Per-query error bound on `wordsOfLen Ruse` for every `q` with `q.length ≤ cp * (x.length + 1)^dp`.
  have hq_err : ∀ q : Word, q.length ≤ cp * (x.length + 1) ^ dp →
      2 ^ T * ((wordsOfLen Ruse).filter fun r =>
        evalB emptyOracle simA (pairWord (pairWord x r) q) != A q).length ≤ 2 ^ Ruse := by
    intro q hqlen
    set RA := cA * (q.length + 1) ^ dA
    have hRA_le : RA ≤ Rmax := poly_comp_le hqlen
    have hbias : 2 * 2 * ((wordsOfLen Rmax).filter fun u =>
        evalB emptyOracle pA (pairWord q (u.take RA)) != A q).length ≤ (2 - 1) * 2 ^ Rmax := by
      have hsp : Rmax = RA + (Rmax - RA) := (Nat.add_sub_of_le hRA_le).symm
      rw [hsp, filter_wordsOfLen_take_add (fun v => evalB emptyOracle pA (pairWord q v) != A q)
        RA (Rmax - RA), Nat.pow_add]
      have h4 := hpA q
      calc 2 * 2 * (((wordsOfLen RA).filter fun v =>
              evalB emptyOracle pA (pairWord q v) != A q).length * 2 ^ (Rmax - RA))
          = (4 * ((wordsOfLen RA).filter fun v =>
              evalB emptyOracle pA (pairWord q v) != A q).length) * 2 ^ (Rmax - RA) := by ring
        _ ≤ 2 ^ RA * 2 ^ (Rmax - RA) := Nat.mul_le_mul_right _ h4
        _ = (2 - 1) * (2 ^ RA * 2 ^ (Rmax - RA)) := by simp
    have htail := majority_amp_tail_bound
      (fun u => evalB emptyOracle pA (pairWord q (u.take RA)) != A q) (G := 2) (by decide)
      Rmax T hbias
    have hH_eq : H = 2 * 2 ^ 2 * T := by dsimp only [H, cH, T]; ring
    have hfilt : ((wordsOfLen Ruse).filter fun r =>
          evalB emptyOracle simA (pairWord (pairWord x r) q) != A q) =
        ((wordsOfLen Ruse).filter fun r =>
          decide (H + 1 ≤ blockCount (fun u => evalB emptyOracle pA (pairWord q (u.take RA)) != A q)
            Rmax S r)) := by
      apply List.filter_congr; intro r _
      rw [evalB_bppAmpOracleProg emptyOracle pA cA dA cRm dRm cH dp x r q]
      have hsum := blockCount_add_not (fun u => evalB emptyOracle pA (pairWord q (u.take RA)))
        Rmax S r
      cases hAq : A q with
      | false =>
        simp [S, H, Rmax, RA]
      | true =>
        have hfn : (fun u : Word => evalB emptyOracle pA (pairWord q (u.take RA)) != true) =
            (fun u : Word => !evalB emptyOracle pA (pairWord q (u.take RA))) := by
          funext u; cases evalB emptyOracle pA (pairWord q (u.take RA)) <;> rfl
        rw [hfn]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.bne_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        dsimp only [Rmax, RA, H, S] at hsum ⊢
        omega
    rw [hfilt]
    simpa only [Ruse, S, ← hH_eq] using htail
  -- Any `r` on which `simP (pairWord x r) ≠ L x` must fail on some query `q ∈ queriesB A p x`.
  let qs : List Word := queriesB A p x
  have hqs_len : qs.length ≤ cp * (x.length + 1) ^ dp := (hpb A x).2.1
  have hqs_mem : ∀ q ∈ qs, q.length ≤ cp * (x.length + 1) ^ dp := (hpb A x).2.2
  have hsub_err : ∀ r : Word,
      (evalB emptyOracle simP (pairWord x r) != L x) = true →
      qs.any (fun q => evalB emptyOracle simA (pairWord (pairWord x r) q) != A q) = true := by
    intro r hne
    by_contra hnot
    have hall : ∀ q ∈ qs, evalB emptyOracle simA (pairWord (pairWord x r) q) = A q := by
      intro q hq
      by_contra hqne
      have hbt : (evalB emptyOracle simA (pairWord (pairWord x r) q) != A q) = true := by
        cases h1 : evalB emptyOracle simA (pairWord (pairWord x r) q) <;> cases h2 : A q <;>
          simp_all
      exact hnot (List.any_eq_true.mpr ⟨q, hq, hbt⟩)
    have hsim : evalB emptyOracle simP (pairWord x r) =
        evalB (fun q => evalB emptyOracle simA (pairWord (pairWord x r) q)) p x := by
      have h := (eval_subst_mutual emptyOracle simA (pairWord x r)).2 p x
      simpa [simP, evalB, evalW] using h
    have hloc := ((eval_and_queries_congr_mutual A
      (fun q => evalB emptyOracle simA (pairWord (pairWord x r) q))).2 p x
      (fun q hq => (hall q hq).symm)).1
    have heq : evalB emptyOracle simP (pairWord x r) = L x := hsim.trans (hloc.symm.trans (hp x))
    rw [heq] at hne; simp at hne
  -- Note `simA` only reads `r.take Ruse`, so `simP` only reads `r.take Ruse`!
  have hsimA_dep : ∀ r q : Word,
      evalB emptyOracle simA (pairWord (pairWord x r) q) =
        evalB emptyOracle simA (pairWord (pairWord x (r.take Ruse)) q) := by
    intro r q
    rw [evalB_bppAmpOracleProg, evalB_bppAmpOracleProg]
    congr 1; congr 1
    unfold blockCount
    apply List.countP_congr; intro j hj
    have hj' : j < S := List.mem_range.mp hj
    have hjb : (j + 1) * Rmax ≤ Ruse := Nat.mul_le_mul_right Rmax (by omega)
    have hslice : sliceBlock (r.take Ruse) Rmax j = sliceBlock r Rmax j := by
      unfold sliceBlock
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by rw [Nat.succ_mul] at hjb; omega)]
    rw [hslice]
  have hsimP_dep : ∀ r : Word,
      evalB emptyOracle simP (pairWord x r) = evalB emptyOracle simP (pairWord x (r.take Ruse)) := by
    intro r
    have h1 := (eval_subst_mutual emptyOracle simA (pairWord x r)).2 p x
    have h2 := (eval_subst_mutual emptyOracle simA (pairWord x (r.take Ruse))).2 p x
    have hf : (fun q => evalB emptyOracle simA (pairWord (pairWord x r) q)) =
        (fun q => evalB emptyOracle simA (pairWord (pairWord x (r.take Ruse)) q)) :=
      funext (hsimA_dep r)
    simp only [simP, evalB, evalW, fstWord_pairWord, h1, h2, hf]
  -- Bound error count on `Ruse`, then pad to `Rtot`.
  have herr_use : 4 * ((wordsOfLen Ruse).filter fun r =>
      evalB emptyOracle simP (pairWord x r) != L x).length ≤ 2 ^ Ruse := by
    have hfilt_le : ((wordsOfLen Ruse).filter fun r =>
          evalB emptyOracle simP (pairWord x r) != L x).length ≤
        ((wordsOfLen Ruse).filter fun r =>
          qs.any fun q => evalB emptyOracle simA (pairWord (pairWord x r) q) != A q).length := by
      have hgen : ∀ l : List Word,
          (l.filter fun r => evalB emptyOracle simP (pairWord x r) != L x).length ≤
          (l.filter fun r => qs.any fun q =>
            evalB emptyOracle simA (pairWord (pairWord x r) q) != A q).length := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons]
          cases h1 : (evalB emptyOracle simP (pairWord x a) != L x) with
          | false =>
            cases qs.any (fun q => evalB emptyOracle simA (pairWord (pairWord x a) q) != A q) <;>
              simp <;> omega
          | true =>
            rw [hsub_err a h1]; simp; omega
      exact hgen (wordsOfLen Ruse)
    have hunion := hfilt_le.trans (list_filter_any_le_sum (wordsOfLen Ruse)
      (fun q r => evalB emptyOracle simA (pairWord (pairWord x r) q) != A q) qs)
    have hsum_bd : 2 ^ T * (qs.map fun q => ((wordsOfLen Ruse).filter fun r =>
        evalB emptyOracle simA (pairWord (pairWord x r) q) != A q).length).sum ≤
        qs.length * 2 ^ Ruse := by
      have hmul_sum : ∀ l : List Word,
          2 ^ T * (l.map fun q => ((wordsOfLen Ruse).filter fun r =>
            evalB emptyOracle simA (pairWord (pairWord x r) q) != A q).length).sum =
          (l.map fun q => 2 ^ T * ((wordsOfLen Ruse).filter fun r =>
            evalB emptyOracle simA (pairWord (pairWord x r) q) != A q).length).sum := by
        intro l; induction l with
        | nil => simp
        | cons _ t ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
      rw [hmul_sum]
      exact list_sum_le_mul_const _ (2 ^ Ruse) qs fun q hq => hq_err q (hqs_mem q hq)
    have h4qs_le : 4 * qs.length ≤ 2 ^ T := by
      have hqT : qs.length + 3 ≤ T := by
        dsimp only [T, cT]
        have : (cp + 3) * (x.length + 1) ^ dp =
            cp * (x.length + 1) ^ dp + 3 * (x.length + 1) ^ dp := by ring
        omega
      exact (four_mul_le_two_pow_add_three qs.length).trans (Nat.pow_le_pow_right (by decide) hqT)
    have hbig : 2 ^ T * (4 * ((wordsOfLen Ruse).filter fun r =>
        evalB emptyOracle simP (pairWord x r) != L x).length) ≤ 2 ^ T * 2 ^ Ruse := by
      calc 2 ^ T * (4 * ((wordsOfLen Ruse).filter fun r =>
              evalB emptyOracle simP (pairWord x r) != L x).length)
          = 4 * (2 ^ T * ((wordsOfLen Ruse).filter fun r =>
              evalB emptyOracle simP (pairWord x r) != L x).length) := by ring
        _ ≤ 4 * (2 ^ T * (qs.map fun q => ((wordsOfLen Ruse).filter fun r =>
              evalB emptyOracle simA (pairWord (pairWord x r) q) != A q).length).sum) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (2 ^ T) hunion)
        _ ≤ 4 * (qs.length * 2 ^ Ruse) := Nat.mul_le_mul_left 4 hsum_bd
        _ = (4 * qs.length) * 2 ^ Ruse := by ring
        _ ≤ 2 ^ T * 2 ^ Ruse := Nat.mul_le_mul_right _ h4qs_le
    exact Nat.le_of_mul_le_mul_left hbig (Nat.pow_pos (by decide))
  have hpad : ((wordsOfLen Rtot).filter fun r => evalB emptyOracle simP (pairWord x r) != L x).length =
      ((wordsOfLen Ruse).filter fun r => evalB emptyOracle simP (pairWord x r) != L x).length *
        2 ^ (Rtot - Ruse) := by
    have hsp : Rtot = Ruse + (Rtot - Ruse) := (Nat.add_sub_of_le hRle).symm
    conv_lhs => rw [hsp]
    have hfilt : ((wordsOfLen (Ruse + (Rtot - Ruse))).filter fun r =>
          evalB emptyOracle simP (pairWord x r) != L x) =
        ((wordsOfLen (Ruse + (Rtot - Ruse))).filter fun r =>
          evalB emptyOracle simP (pairWord x (r.take Ruse)) != L x) := by
      apply List.filter_congr; intro r _; rw [hsimP_dep r]
    rw [hfilt, filter_wordsOfLen_take_add (fun u => evalB emptyOracle simP (pairWord x u) != L x)
      Ruse (Rtot - Ruse)]
  rw [hpad]
  calc 4 * (((wordsOfLen Ruse).filter fun r => evalB emptyOracle simP (pairWord x r) != L x).length *
        2 ^ (Rtot - Ruse))
      = (4 * ((wordsOfLen Ruse).filter fun r => evalB emptyOracle simP (pairWord x r) != L x).length) *
        2 ^ (Rtot - Ruse) := by ring
    _ ≤ 2 ^ Ruse * 2 ^ (Rtot - Ruse) := Nat.mul_le_mul_right _ herr_use
    _ = 2 ^ Rtot := by rw [← Nat.pow_add, Nat.add_sub_of_le hRle]

/-- **`BPP ⊆ Low(BPP)` (`sch89_bpp_low_for_bpp`):**
For every `A ∈ BPP` (without assuming `A ∈ NP`), `BPP^A = BPP`. -/
theorem sch89_bpp_low_for_bpp {A : Word → Bool} (hA : InBPP emptyOracle A) :
    IsLowFor InBPP A ∧ ∀ L : Word → Bool, InBPP A L ↔ InBPP emptyOracle L := by
  have hlow : IsLowFor InBPP A := fun L hL =>
    (sch89_bp_idempotent_P emptyOracle L).mp
      (inBP_mono (fun _ hB => sch89_p_oracle_bpp_in_bpp hA hB) hL)
  exact ⟨hlow, fun L => ⟨hlow L, inBPP_emptyOracle_subset A L⟩⟩

/-! ## Section 3: Flagship Theorem 2 — Universal `AM ∩ co-AM` Lowness (`AM ∩ co-AM ⊆ Low(AM) ∩ Low(Σ_k^P)`) -/

/-- Enumerates all binary words of length at most `L`. -/
def allWordsUpTo : Nat → List Word
  | 0 => wordsOfLen 0
  | L + 1 => allWordsUpTo L ++ wordsOfLen (L + 1)

/-- Strict upper bound `(allWordsUpTo L).length < 2 ^ (L + 1)`. -/
theorem allWordsUpTo_length_lt : ∀ L : Nat, (allWordsUpTo L).length < 2 ^ (L + 1)
  | 0 => by decide
  | L + 1 => by
    have ih := allWordsUpTo_length_lt L
    simp only [allWordsUpTo, List.length_append, wordsOfLen_length]
    rw [Nat.pow_succ 2 (L + 1)]
    omega

/-- Membership in `allWordsUpTo L` characterizes exact length bound `w.length ≤ L`. -/
theorem mem_allWordsUpTo_iff : ∀ (L : Nat) (w : Word), w ∈ allWordsUpTo L ↔ w.length ≤ L
  | 0, w => by simp [allWordsUpTo]
  | L + 1, w => by
    simp only [allWordsUpTo, List.mem_append, mem_allWordsUpTo_iff L w, mem_wordsOfLen_iff]
    omega

/-- Oracle-free table lookup program `lookupAns` on `pairWord (pairWord (pairWord x r) tbl) q`:
returns `true` iff `tbl` contains an entry `pairWord q (pairWord [true] cert)`. -/
def amLookupProg : OracleBoolProg :=
  let eTbl : OracleWordProg := .snd (.fst .id)
  let eQ : OracleWordProg := .snd .id
  anyEntries eTbl (.and (.eq (.fst (.snd .id)) (.comp eQ (.fst .id)))
    (.eq (.fst (.snd (.snd .id))) (.const [true])))

/-- `amLookupProg` is syntactically oracle-free. -/
theorem amLookupProg_oracleFree : IsOracleFreeB amLookupProg := by
  simp [amLookupProg, anyEntries, IsOracleFreeB, IsOracleFreeW]

/-- Evaluation rule for `amLookupProg`. -/
theorem evalB_amLookupProg (O : Word → Bool) (x r tbl q : Word) :
    evalB O amLookupProg (pairWord (pairWord (pairWord x r) tbl) q) =
      (decodeWordList tbl).any fun e => fstWord e == q && fstWord (sndWord e) == [true] := by
  simp [amLookupProg, evalB, evalW]

/-- Oracle-free majority-certificate checker `amCertProg pV` for an amplified `AM` verifier `pV`:
on input `pairWord (pairWord (pairWord x r) q) cert` (with `cert = pairWord mask W`), checks that
`mask` has at least `H(|x|) + 1` true bits in `0 ..< 2 * H(|x|) + 1` and for every selected `j`,
`pV` accepts `(q, block_j(r).take (R_V(|q|)), nthWord W j)` with `|nthWord W j| ≤ W_V(|q|)`. -/
def amCertProg (pV : OracleBoolProg) (cV dV cW dW cRm dRm cH dH : Nat) : OracleBoolProg :=
  let eXRQ : OracleWordProg := .fst .id
  let eCert : OracleWordProg := .snd .id
  let eXR : OracleWordProg := .fst eXRQ
  let eX : OracleWordProg := .fst eXR
  let eH : OracleWordProg := .polyPad cH dH eX
  let eS : OracleWordProg := .append (.append eH eH) (.const [true])
  let eT : OracleWordProg := .append eH (.const [true])
  let eMask : OracleWordProg := .fst eCert
  let eMaskOk : OracleBoolProg := .countGe eS eT (.bitAt (.comp eMask (.fst .id)) (.snd .id))
  -- Inside `allRange eS`, input is `pairWord (pairWord (pairWord (pairWord x r) q) cert) jW`:
  let eOut : OracleWordProg := .fst .id
  let eJ : OracleWordProg := .snd .id
  let eXRQJ : OracleWordProg := .fst eOut
  let eCertJ : OracleWordProg := .snd eOut
  let eXRJ : OracleWordProg := .fst eXRQJ
  let eXJ : OracleWordProg := .fst eXRJ
  let eRJ : OracleWordProg := .snd eXRJ
  let eQJ : OracleWordProg := .snd eXRQJ
  let eRmax : OracleWordProg := .polyPad cRm dRm eXJ
  let eRV : OracleWordProg := .polyPad cV dV eQJ
  let eBlock : OracleWordProg := .takeLen eRV (sliceBlockProg eRmax eJ eRJ)
  let ePairQR : OracleWordProg := .pair eQJ eBlock
  let eWV : OracleWordProg := .polyPad cW dW ePairQR
  let eWit : OracleWordProg := .nthEntry (.snd eCertJ) eJ
  let eBranch : OracleBoolProg := .and (.leLen eWit eWV) (.comp pV (.pair ePairQR eWit))
  .and eMaskOk (.allRange eS (bImp (.bitAt (.comp eMask (.fst .id)) eJ) eBranch))

/-- `amCertProg` is syntactically oracle-free whenever `pV` is. -/
theorem amCertProg_oracleFree {pV : OracleBoolProg} (hpV : IsOracleFreeB pV)
    (cV dV cW dW cRm dRm cH dH : Nat) :
    IsOracleFreeB (amCertProg pV cV dV cW dW cRm dRm cH dH) := by
  simp [amCertProg, bImp, bOr, sliceBlockProg, IsOracleFreeB, IsOracleFreeW, hpV]

/-- Exact evaluation semantics of `amCertProg`. -/
theorem evalB_amCertProg (O : Word → Bool) (pV : OracleBoolProg)
    (cV dV cW dW cRm dRm cH dH : Nat) (x r q cert : Word) :
    evalB O (amCertProg pV cV dV cW dW cRm dRm cH dH) (pairWord (pairWord (pairWord x r) q) cert) =
      true ↔
      (cH * (x.length + 1) ^ dH + 1 ≤
        (List.range (2 * (cH * (x.length + 1) ^ dH) + 1)).countP fun j =>
          (fstWord cert).getD j false) ∧
      ∀ j < 2 * (cH * (x.length + 1) ^ dH) + 1, (fstWord cert).getD j false = true →
        let z := pairWord q ((sliceBlock r (cRm * (x.length + 1) ^ dRm) j).take
          (cV * (q.length + 1) ^ dV))
        let w := nthWord (sndWord cert) j
        w.length ≤ cW * (z.length + 1) ^ dW ∧ evalB O pV (pairWord z w) = true := by
  have hS : cH * (x.length + 1) ^ dH + cH * (x.length + 1) ^ dH + 1 =
      2 * (cH * (x.length + 1) ^ dH) + 1 := by omega
  simp only [amCertProg, evalB, evalW, evalW_sliceBlockProg, evalB_bImp, fstWord_pairWord,
    sndWord_pairWord, List.length_append, List.length_replicate, List.length_singleton,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, hS]
  apply and_congr_right
  intro _
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq]
  cases (fstWord cert).getD j false <;> simp

/-- Oracle-free query-certificate verifier `amVerifyQueryProg` on
`pairWord (pairWord (pairWord x r) tbl) q`: checks that `tbl` contains at least one entry for `q`
and that EVERY entry for `q` carries a valid `Pos` certificate (if bit = `true`) or `Neg`
certificate (if bit = `false`). -/
def amVerifyQueryProg (pPos pNeg : OracleBoolProg) : OracleBoolProg :=
  let eCtx : OracleWordProg := .fst .id
  let eXR : OracleWordProg := .fst eCtx
  let eTbl : OracleWordProg := .snd eCtx
  let eQ : OracleWordProg := .snd .id
  let eHas : OracleBoolProg := anyEntries eTbl (.eq (.fst (.snd .id)) (.comp eQ (.fst .id)))
  -- Inside `allEntries eTbl`, input is `pairWord (pairWord ctx q) e`:
  let eOut : OracleWordProg := .fst .id
  let eE : OracleWordProg := .snd .id
  let eXR_E : OracleWordProg := .comp eXR eOut
  let eQ_E : OracleWordProg := .comp eQ eOut
  let eBit : OracleBoolProg := .eq (.fst (.snd eE)) (.const [true])
  let eCert : OracleWordProg := .snd (.snd eE)
  let eArg : OracleWordProg := .pair (.pair eXR_E eQ_E) eCert
  let eCertOk : OracleBoolProg := bOr (.and eBit (.comp pPos eArg)) (.and (.not eBit) (.comp pNeg eArg))
  let eAll : OracleBoolProg := .allEntries eTbl (bImp (.eq (.fst eE) eQ_E) eCertOk)
  .and eHas eAll

/-- `amVerifyQueryProg` is syntactically oracle-free whenever `pPos` and `pNeg` are. -/
theorem amVerifyQueryProg_oracleFree {pPos pNeg : OracleBoolProg}
    (hPos : IsOracleFreeB pPos) (hNeg : IsOracleFreeB pNeg) :
    IsOracleFreeB (amVerifyQueryProg pPos pNeg) := by
  simp [amVerifyQueryProg, anyEntries, bImp, bOr, IsOracleFreeB, IsOracleFreeW, hPos, hNeg]

/-- Exact evaluation semantics of `amVerifyQueryProg`. -/
theorem evalB_amVerifyQueryProg (O : Word → Bool) (pPos pNeg : OracleBoolProg)
    (x r tbl q : Word) :
    evalB O (amVerifyQueryProg pPos pNeg) (pairWord (pairWord (pairWord x r) tbl) q) = true ↔
      (∃ e ∈ decodeWordList tbl, fstWord e = q) ∧
      ∀ e ∈ decodeWordList tbl, fstWord e = q →
        (fstWord (sndWord e) = [true] ∧
          evalB O pPos (pairWord (pairWord (pairWord x r) q) (sndWord (sndWord e))) = true) ∨
        (fstWord (sndWord e) ≠ [true] ∧
          evalB O pNeg (pairWord (pairWord (pairWord x r) q) (sndWord (sndWord e))) = true) := by
  simp only [amVerifyQueryProg, evalB, evalW, evalB_anyEntries, evalB_bImp, evalB_bOr,
    fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  apply and_congr_right
  intro _
  refine forall_congr' fun e => imp_congr_right fun _ => ?_
  by_cases h : fstWord (sndWord e) = [true] <;> simp [h, imp_iff_not_or]

/-- Top-level oracle-free verifier for `sch89_np_oracle_am_inter_coam_in_am`, taking
`pairWord (pairWord x r) (pairWord w tbl)` and checking `|w| ≤ cL * (|x| + 1) ^ dL`,
`checkQueriesB lookup vQuery p`, and `substB lookup p`. -/
def amSimMainProg (lookup vQuery p : OracleBoolProg) (cL dL : Nat) : OracleBoolProg :=
  .and (.leLen (.fst (.snd .id)) (.polyPad cL dL (.fst (.fst .id))))
    (.and (.comp (checkQueriesB lookup vQuery p)
        (.pair (.pair (.fst .id) (.snd (.snd .id))) (.pair (.fst (.fst .id)) (.fst (.snd .id)))))
      (.comp (substB lookup p)
        (.pair (.pair (.fst .id) (.snd (.snd .id))) (.pair (.fst (.fst .id)) (.fst (.snd .id))))))

/-- Exact evaluation semantics of `amSimMainProg`. -/
theorem evalB_amSimMainProg (O : Word → Bool) (lookup vQuery p : OracleBoolProg)
    (cL dL : Nat) (x r wit : Word) :
    evalB O (amSimMainProg lookup vQuery p cL dL) (pairWord (pairWord x r) wit) = true ↔
      (fstWord wit).length ≤ cL * (x.length + 1) ^ dL ∧
      evalB O (checkQueriesB lookup vQuery p)
        (pairWord (pairWord (pairWord x r) (sndWord wit)) (pairWord x (fstWord wit))) = true ∧
      evalB O (substB lookup p)
        (pairWord (pairWord (pairWord x r) (sndWord wit)) (pairWord x (fstWord wit))) = true := by
  simp only [amSimMainProg, evalB, evalW, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
    decide_eq_true_eq, List.length_replicate]

/-- **Master `AM ∩ co-AM` Oracle-Elimination (`sch89_np_oracle_am_inter_coam_in_am`):**
For EVERY oracle `A ∈ AM ∩ co-AM` (without assuming `A ∈ NP`), every `L ∈ NP^A` belongs to `AM`.
Amplifies both `AM` and `co-AM` protocols for `A` to error `≤ 2^{-(L_max(|x|) + 5)}`, picks a
single shared Arthur coin string `r` simultaneously valid for all `< 2^{L_max(|x|) + 1}` queries
of length `≤ L_max(|x|)`, and lets Merlin supply the query-answer table and certificates verified
deterministically via `checkQueriesB` and `substB`. -/
theorem sch89_np_oracle_am_inter_coam_in_am {A L : Word → Bool}
    (hPosAM : InAM emptyOracle A) (hNegCoAM : InCoAM emptyOracle A) (hL : InNP A L) :
    InAM emptyOracle L := by
  -- Unpack `A ∈ AM` and `!A ∈ AM`.
  rcases hPosAM with ⟨Bpos, cRp, dRp, ⟨pPos_raw, cWp, dWp, hBp⟩, herrPos⟩
  rcases (inCoAM_iff_compl_inAM emptyOracle A).mp hNegCoAM with
    ⟨Bneg, cRn, dRn, ⟨pNeg_raw, cWn, dWn, hBn⟩, herrNeg⟩
  let pPos := clearOracleProg pPos_raw
  let pNeg := clearOracleProg pNeg_raw
  have hpPos_free : IsOracleFreeB pPos := clearOracleProg_oracleFree pPos_raw
  have hpNeg_free : IsOracleFreeB pNeg := clearOracleProg_oracleFree pNeg_raw
  have hBp' : ∀ y : Word,
      (∃ w : Word, w.length ≤ cWp * (y.length + 1) ^ dWp ∧
        evalB emptyOracle pPos (pairWord y w) = true) ↔ Bpos y = true := fun y => by
    have h := hBp y
    simp only [evalAlt] at h
    simpa only [pPos, evalB_clearOracleProg] using h
  have hBn' : ∀ y : Word,
      (∃ w : Word, w.length ≤ cWn * (y.length + 1) ^ dWn ∧
        evalB emptyOracle pNeg (pairWord y w) = true) ↔ Bneg y = true := fun y => by
    have h := hBn y
    simp only [evalAlt] at h
    simpa only [pNeg, evalB_clearOracleProg] using h
  -- Unpack `L ∈ NP^A`.
  rcases hL with ⟨p, cL, dL, hp⟩
  obtain ⟨cp, dp, hpb⟩ := poly_bounds_mutual.2 p
  -- Uniform oracle-independent polynomial bounds on query count and query length of `p(x, w)`.
  set dIn := max 1 dL
  set cIn := 2 + cL + 1
  set cQ := cp * (cIn + 1) ^ dp
  set dQ := dIn * dp
  -- Shared coin block length `R_max(|x|) ≥ max(Rpos(L_max), Rneg(L_max))`.
  set cRm := cRp * (cQ + 1) ^ dRp + cRn * (cQ + 1) ^ dRn
  set dRm := max (dQ * dRp) (dQ * dRn)
  -- Amplification exponent `T(|x|) = L_max(|x|) + 5` (so `2^T ≥ 32 * 2^{L_max}`), `H = 8 * T`.
  set cT := cQ + 5
  set cH := 8 * cT
  set cRtot := (2 * cH + 1) * cRm
  set dRtot := dQ + dRm
  -- Certificate & transcript size bounds.
  set cCertP := amCertProg pPos cRp dRp cWp dWp cRm dRm cH dQ
  set cCertN := amCertProg pNeg cRn dRn cWn dWn cRm dRm cH dQ
  let vQuery := amVerifyQueryProg cCertP cCertN
  let simMain : OracleBoolProg := amSimMainProg amLookupProg vQuery p cL dL
  -- Compute polynomial witness bound `cWit * (|pairWord x r| + 1) ^ dWit` covering `(w, tbl)`.
  set dWmax := max dWp dWn
  set cWmax := cWp + cWn
  set dZ := max dQ dRm
  set cZ := 2 * cQ + cRm + 1
  set cW0 := cWmax * (cZ + 1) ^ dWmax
  set dW0 := dZ * dWmax
  set cS := 2 * cH + 1
  set cCertSz := 2 * cS + cS * (2 * cW0 + 1) + 1
  set dCertSz := dQ + dW0
  set cEntSz := 2 * cQ + 2 + cCertSz + 2
  set dEntSz := max dQ dCertSz
  set cTblSz := cQ * (2 * cEntSz + 1)
  set dTblSz := dQ + dEntSz
  set cWit := 2 * cL + cTblSz + 1
  set dWit := max dL dTblSz
  -- Define the `NP` base language `B_AM(y) := evalAlt emptyOracle simMain (cWit * (|y|+1)^dWit) 1 true y`.
  let B_AM : Word → Bool := fun y =>
    @decide (evalAlt emptyOracle simMain (cWit * (y.length + 1) ^ dWit) 1 true y)
      (Classical.propDecidable _)
  have hB_AM : InNP emptyOracle B_AM :=
    ⟨simMain, cWit, dWit, fun y => by simp only [B_AM, decide_eq_true_eq]⟩
  refine ⟨B_AM, cRtot, dRtot, hB_AM, fun x => ?_⟩
  set mL := cL * (x.length + 1) ^ dL
  set Lmax := cQ * (x.length + 1) ^ dQ
  set Rmax := cRm * (x.length + 1) ^ dRm
  set T := cT * (x.length + 1) ^ dQ
  set H := cH * (x.length + 1) ^ dQ
  set S := 2 * H + 1
  set Ruse := S * Rmax
  set Rtot := cRtot * (x.length + 1) ^ dRtot
  have h1dQ : 1 ≤ (x.length + 1) ^ dQ := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hRle : Ruse ≤ Rtot := by
    dsimp only [Ruse, Rtot, S, H, Rmax, cRtot, dRtot]
    have hstep : 2 * (cH * (x.length + 1) ^ dQ) + 1 ≤ (2 * cH + 1) * (x.length + 1) ^ dQ := by
      have : (2 * cH + 1) * (x.length + 1) ^ dQ =
          2 * (cH * (x.length + 1) ^ dQ) + (x.length + 1) ^ dQ := by ring
      omega
    calc (2 * (cH * (x.length + 1) ^ dQ) + 1) * (cRm * (x.length + 1) ^ dRm)
        ≤ ((2 * cH + 1) * (x.length + 1) ^ dQ) * (cRm * (x.length + 1) ^ dRm) :=
          Nat.mul_le_mul_right _ hstep
      _ = (2 * cH + 1) * cRm * (x.length + 1) ^ (dQ + dRm) := by
          rw [Nat.pow_add (x.length + 1) dQ dRm]; ring
  -- Query bounds for every `w` with `|w| ≤ mL` and EVERY oracle `O`.
  have hq_bds : ∀ (O : Word → Bool) (w : Word), w.length ≤ mL →
      (queriesB O p (pairWord x w)).length ≤ Lmax ∧
      ∀ q ∈ queriesB O p (pairWord x w), q.length ≤ Lmax := by
    intro O w hw
    have h1In : 1 ≤ (x.length + 1) ^ dIn := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hxIn : x.length ≤ (x.length + 1) ^ dIn := by
      have : x.length + 1 ≤ (x.length + 1) ^ dIn := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_left 1 dL)
      omega
    have hmLIn : mL ≤ cL * (x.length + 1) ^ dIn := poly_mono_deg (Nat.le_max_right 1 dL)
    have hpw : (pairWord x w).length ≤ cIn * (x.length + 1) ^ dIn := by
      simp only [pairWord_length, cIn]; nlinarith
    obtain ⟨_, hql, hqm⟩ := hpb O (pairWord x w)
    have hcomp := poly_comp_le (c₁ := cp) (d₁ := dp) hpw
    exact ⟨hql.trans hcomp, fun q hq => (hqm q hq).trans hcomp⟩
  -- For any `q` with `|q| ≤ Lmax`, both `Rpos |q|` and `Rneg |q|` are `≤ Rmax`.
  have hRp_le : ∀ q : Word, q.length ≤ Lmax → cRp * (q.length + 1) ^ dRp ≤ Rmax := by
    intro q hq
    have h1 := (poly_comp_le (c₁ := cRp) (d₁ := dRp) hq).trans
      (poly_mono_deg (Nat.le_max_left (dQ * dRp) (dQ * dRn)))
    have h2 : cRp * (cQ + 1) ^ dRp * (x.length + 1) ^ dRm ≤ Rmax :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    exact h1.trans h2
  have hRn_le : ∀ q : Word, q.length ≤ Lmax → cRn * (q.length + 1) ^ dRn ≤ Rmax := by
    intro q hq
    have h1 := (poly_comp_le (c₁ := cRn) (d₁ := dRn) hq).trans
      (poly_mono_deg (Nat.le_max_right (dQ * dRp) (dQ * dRn)))
    have h2 : cRn * (cQ + 1) ^ dRn * (x.length + 1) ^ dRm ≤ Rmax :=
      Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    exact h1.trans h2
  -- Define majority predicates `posMaj r q` and `negMaj r q` on `r ∈ wordsOfLen Ruse`.
  let posMaj : Word → Word → Bool := fun r q =>
    decide (H + 1 ≤ blockCount (fun u => Bpos (pairWord q (u.take (cRp * (q.length + 1) ^ dRp))))
      Rmax S r)
  let negMaj : Word → Word → Bool := fun r q =>
    decide (H + 1 ≤ blockCount (fun u => Bneg (pairWord q (u.take (cRn * (q.length + 1) ^ dRn))))
      Rmax S r)
  -- Per-query tail bounds on `wordsOfLen Ruse`.
  have hpos_tail : ∀ q : Word, q.length ≤ Lmax →
      2 ^ T * ((wordsOfLen Ruse).filter fun r => posMaj r q != A q).length ≤ 2 ^ Ruse := by
    intro q hq
    set RV := cRp * (q.length + 1) ^ dRp
    have hRV : RV ≤ Rmax := hRp_le q hq
    have h4 := (errFrac_le_div_iff Bpos A RV q (a := 1) (b := 4) (by decide)).mp
      (by simpa using herrPos q)
    have hbias : 2 * 2 * ((wordsOfLen Rmax).filter fun u =>
        Bpos (pairWord q (u.take RV)) != A q).length ≤ (2 - 1) * 2 ^ Rmax := by
      have hsp : Rmax = RV + (Rmax - RV) := (Nat.add_sub_of_le hRV).symm
      rw [hsp, filter_wordsOfLen_take_add (fun v => Bpos (pairWord q v) != A q) RV (Rmax - RV),
        Nat.pow_add]
      calc 2 * 2 * (errCount Bpos A RV q * 2 ^ (Rmax - RV))
          = (4 * errCount Bpos A RV q) * 2 ^ (Rmax - RV) := by ring
        _ ≤ (1 * 2 ^ RV) * 2 ^ (Rmax - RV) := Nat.mul_le_mul_right _ h4
        _ = (2 - 1) * (2 ^ RV * 2 ^ (Rmax - RV)) := by simp
    have htail := majority_amp_tail_bound (fun u => Bpos (pairWord q (u.take RV)) != A q)
      (G := 2) (by decide) Rmax T hbias
    have hH_eq : H = 2 * 2 ^ 2 * T := by dsimp only [H, cH, T]; ring
    have hfilt : ((wordsOfLen Ruse).filter fun r => posMaj r q != A q) =
        ((wordsOfLen Ruse).filter fun r =>
          decide (H + 1 ≤ blockCount (fun u => Bpos (pairWord q (u.take RV)) != A q) Rmax S r)) := by
      apply List.filter_congr; intro r _
      have hsum := blockCount_add_not (fun u => Bpos (pairWord q (u.take RV))) Rmax S r
      cases hAq : A q with
      | false =>
        simp [posMaj, RV]
      | true =>
        have hfn : (fun u : Word => Bpos (pairWord q (u.take RV)) != true) =
            (fun u : Word => !Bpos (pairWord q (u.take RV))) := by
          funext u; cases Bpos (pairWord q (u.take RV)) <;> rfl
        rw [hfn]
        apply Bool.eq_iff_iff.mpr
        simp only [posMaj, Bool.bne_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq]
        dsimp only [S, RV] at hsum ⊢
        omega
    rw [hfilt]; simpa only [Ruse, S, ← hH_eq] using htail
  have hneg_tail : ∀ q : Word, q.length ≤ Lmax →
      2 ^ T * ((wordsOfLen Ruse).filter fun r => negMaj r q != (!A q)).length ≤ 2 ^ Ruse := by
    intro q hq
    set RV := cRn * (q.length + 1) ^ dRn
    have hRV : RV ≤ Rmax := hRn_le q hq
    have h4 := (errFrac_le_div_iff Bneg (fun z => !A z) RV q (a := 1) (b := 4) (by decide)).mp
      (by simpa using herrNeg q)
    have hbias : 2 * 2 * ((wordsOfLen Rmax).filter fun u =>
        Bneg (pairWord q (u.take RV)) != (!A q)).length ≤ (2 - 1) * 2 ^ Rmax := by
      have hsp : Rmax = RV + (Rmax - RV) := (Nat.add_sub_of_le hRV).symm
      rw [hsp, filter_wordsOfLen_take_add (fun v => Bneg (pairWord q v) != (!A q)) RV (Rmax - RV),
        Nat.pow_add]
      calc 2 * 2 * (errCount Bneg (fun z => !A z) RV q * 2 ^ (Rmax - RV))
          = (4 * errCount Bneg (fun z => !A z) RV q) * 2 ^ (Rmax - RV) := by ring
        _ ≤ (1 * 2 ^ RV) * 2 ^ (Rmax - RV) := Nat.mul_le_mul_right _ h4
        _ = (2 - 1) * (2 ^ RV * 2 ^ (Rmax - RV)) := by simp
    have htail := majority_amp_tail_bound (fun u => Bneg (pairWord q (u.take RV)) != (!A q))
      (G := 2) (by decide) Rmax T hbias
    have hH_eq : H = 2 * 2 ^ 2 * T := by dsimp only [H, cH, T]; ring
    have hfilt : ((wordsOfLen Ruse).filter fun r => negMaj r q != (!A q)) =
        ((wordsOfLen Ruse).filter fun r =>
          decide (H + 1 ≤ blockCount (fun u => Bneg (pairWord q (u.take RV)) != (!A q)) Rmax S r)) := by
      apply List.filter_congr; intro r _
      have hsum := blockCount_add_not (fun u => Bneg (pairWord q (u.take RV))) Rmax S r
      cases hAq : A q with
      | true =>
        simp [negMaj, RV]
      | false =>
        have hfn : (fun u : Word => Bneg (pairWord q (u.take RV)) != !false) =
            (fun u : Word => !Bneg (pairWord q (u.take RV))) := by
          funext u; cases Bneg (pairWord q (u.take RV)) <;> rfl
        rw [hfn]
        apply Bool.eq_iff_iff.mpr
        simp only [negMaj, Bool.not_false, Bool.bne_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq]
        dsimp only [S, RV] at hsum ⊢
        omega
    rw [hfilt]; simpa only [Ruse, S, ← hH_eq] using htail
  -- Universal goodness predicate on `r`: `posMaj r q = A q ∧ negMaj r q = !A q` for ALL `|q| ≤ Lmax`!
  let isBadR : Word → Bool := fun r =>
    (allWordsUpTo Lmax).any fun q => (posMaj r q != A q) || (negMaj r q != (!A q))
  -- Correctness of `B_AM (pairWord x r)` for EVERY good `r` (`isBadR r = false`, `r.length = Rtot`)!
  have hgood_correct : ∀ r : Word, r.length = Rtot → isBadR r = false →
      B_AM (pairWord x r) = L x := by
    intro r hr_len hgood
    have hall_ok : ∀ q : Word, q.length ≤ Lmax → posMaj r q = A q ∧ negMaj r q = !A q := by
      intro q hq
      have hqmem : q ∈ allWordsUpTo Lmax := (mem_allWordsUpTo_iff Lmax q).mpr hq
      have hno : ((posMaj r q != A q) || (negMaj r q != (!A q))) = false := by
        by_contra hne
        have ht : ((posMaj r q != A q) || (negMaj r q != (!A q))) = true := by
          cases h : ((posMaj r q != A q) || (negMaj r q != (!A q))) <;> simp_all
        have hany : isBadR r = true := List.any_eq_true.mpr ⟨q, hqmem, ht⟩
        rw [hany] at hgood; cases hgood
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hno
      exact hno
    -- Soundness of `cCertP` / `cCertN` on any good `r` and any `|q| ≤ Lmax`:
    have hcertP_sound : ∀ q cert : Word, q.length ≤ Lmax →
        evalB emptyOracle cCertP (pairWord (pairWord (pairWord x r) q) cert) = true → A q = true := by
      intro q cert hq hok
      obtain ⟨hcnt, hall⟩ := (evalB_amCertProg emptyOracle pPos cRp dRp cWp dWp cRm dRm cH dQ
        x r q cert).mp hok
      have hpm : posMaj r q = true := by
        simp only [posMaj, decide_eq_true_eq]
        have hle : (List.range S).countP (fun j => (fstWord cert).getD j false) ≤
            blockCount (fun u => Bpos (pairWord q (u.take (cRp * (q.length + 1) ^ dRp)))) Rmax S r := by
          unfold blockCount
          have hgen : ∀ l : List Nat, (∀ j ∈ l, j < S) →
              l.countP (fun j => (fstWord cert).getD j false) ≤
              l.countP (fun j => Bpos (pairWord q ((sliceBlock r Rmax j).take
                (cRp * (q.length + 1) ^ dRp)))) := by
            intro l hl; induction l with
            | nil => simp
            | cons a t ih =>
              have ht := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
              have ha := hl a (List.mem_cons_self ..)
              simp only [List.countP_cons]
              cases hm : (fstWord cert).getD a false with
              | false =>
                cases Bpos (pairWord q ((sliceBlock r Rmax a).take (cRp * (q.length + 1) ^ dRp))) <;>
                  simp only [↓reduceIte, Bool.false_eq_true] <;> omega
              | true =>
                obtain ⟨hwl, hpev⟩ := hall a ha hm
                have hBp_true : Bpos (pairWord q ((sliceBlock r Rmax a).take
                    (cRp * (q.length + 1) ^ dRp))) = true :=
                  (hBp' _).mp ⟨nthWord (sndWord cert) a, hwl, hpev⟩
                rw [hBp_true]; simp only [↓reduceIte]; omega
          exact hgen (List.range S) fun j hj => List.mem_range.mp hj
        have hcnt' : H + 1 ≤ (List.range S).countP fun j => (fstWord cert).getD j false := hcnt
        exact hcnt'.trans hle
      rw [← (hall_ok q hq).1]; exact hpm
    have hcertN_sound : ∀ q cert : Word, q.length ≤ Lmax →
        evalB emptyOracle cCertN (pairWord (pairWord (pairWord x r) q) cert) = true → A q = false := by
      intro q cert hq hok
      obtain ⟨hcnt, hall⟩ := (evalB_amCertProg emptyOracle pNeg cRn dRn cWn dWn cRm dRm cH dQ
        x r q cert).mp hok
      have hnm : negMaj r q = true := by
        simp only [negMaj, decide_eq_true_eq]
        have hle : (List.range S).countP (fun j => (fstWord cert).getD j false) ≤
            blockCount (fun u => Bneg (pairWord q (u.take (cRn * (q.length + 1) ^ dRn)))) Rmax S r := by
          unfold blockCount
          have hgen : ∀ l : List Nat, (∀ j ∈ l, j < S) →
              l.countP (fun j => (fstWord cert).getD j false) ≤
              l.countP (fun j => Bneg (pairWord q ((sliceBlock r Rmax j).take
                (cRn * (q.length + 1) ^ dRn)))) := by
            intro l hl; induction l with
            | nil => simp
            | cons a t ih =>
              have ht := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
              have ha := hl a (List.mem_cons_self ..)
              simp only [List.countP_cons]
              cases hm : (fstWord cert).getD a false with
              | false =>
                cases Bneg (pairWord q ((sliceBlock r Rmax a).take (cRn * (q.length + 1) ^ dRn))) <;>
                  simp only [↓reduceIte, Bool.false_eq_true] <;> omega
              | true =>
                obtain ⟨hwl, hnev⟩ := hall a ha hm
                have hBn_true : Bneg (pairWord q ((sliceBlock r Rmax a).take
                    (cRn * (q.length + 1) ^ dRn))) = true :=
                  (hBn' _).mp ⟨nthWord (sndWord cert) a, hwl, hnev⟩
                rw [hBn_true]; simp only [↓reduceIte]; omega
          exact hgen (List.range S) fun j hj => List.mem_range.mp hj
        have hcnt' : H + 1 ≤ (List.range S).countP fun j => (fstWord cert).getD j false := hcnt
        exact hcnt'.trans hle
      have hnotA := (hall_ok q hq).2
      rw [hnm] at hnotA
      cases hAq : A q
      · rfl
      · rw [hAq] at hnotA; cases hnotA
    -- Completeness of `cCertP` / `cCertN` with explicit polynomial certificate length bound:
    have hcert_complete : ∀ q : Word, q.length ≤ Lmax →
        ∃ cert : Word, cert.length ≤ cCertSz * (x.length + 1) ^ dCertSz ∧
          (if A q then evalB emptyOracle cCertP (pairWord (pairWord (pairWord x r) q) cert)
           else evalB emptyOracle cCertN (pairWord (pairWord (pairWord x r) q) cert)) = true := by
      intro q hq
      have h1dW : 1 ≤ (x.length + 1) ^ dW0 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h1dZ : 1 ≤ (x.length + 1) ^ dZ := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hS_bd : S ≤ cS * (x.length + 1) ^ dQ := by
        dsimp only [S, H, cS]; nlinarith
      have hW_bd : ∀ (u : Word), u.length ≤ Rmax →
          cWp * ((pairWord q u).length + 1) ^ dWp ≤ cW0 * (x.length + 1) ^ dW0 ∧
          cWn * ((pairWord q u).length + 1) ^ dWn ≤ cW0 * (x.length + 1) ^ dW0 := by
        intro u hu
        have hqZ : q.length ≤ cQ * (x.length + 1) ^ dZ :=
          hq.trans (poly_mono_deg (Nat.le_max_left dQ dRm))
        have huZ : u.length ≤ cRm * (x.length + 1) ^ dZ :=
          hu.trans (poly_mono_deg (Nat.le_max_right dQ dRm))
        have hqu : (pairWord q u).length ≤ cZ * (x.length + 1) ^ dZ := by
          simp only [pairWord_length, cZ]; nlinarith
        have hbase : (pairWord q u).length + 1 ≤ (cZ + 1) * (x.length + 1) ^ dZ := by nlinarith
        have hp1 : cWp * ((pairWord q u).length + 1) ^ dWp ≤ cW0 * (x.length + 1) ^ dW0 := by
          calc cWp * ((pairWord q u).length + 1) ^ dWp
              ≤ cWp * ((pairWord q u).length + 1) ^ dWmax :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _))
            _ ≤ cWmax * ((pairWord q u).length + 1) ^ dWmax :=
                Nat.mul_le_mul_right _ (Nat.le_add_right cWp cWn)
            _ ≤ cW0 * (x.length + 1) ^ dW0 := poly_comp_le hqu
        have hp2 : cWn * ((pairWord q u).length + 1) ^ dWn ≤ cW0 * (x.length + 1) ^ dW0 := by
          calc cWn * ((pairWord q u).length + 1) ^ dWn
              ≤ cWn * ((pairWord q u).length + 1) ^ dWmax :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _))
            _ ≤ cWmax * ((pairWord q u).length + 1) ^ dWmax :=
                Nat.mul_le_mul_right _ (Nat.le_add_left cWn cWp)
            _ ≤ cW0 * (x.length + 1) ^ dW0 := poly_comp_le hqu
        exact ⟨hp1, hp2⟩
      have hpair_cert : ∀ mask W : Word, mask.length ≤ S →
          W.length ≤ S * (2 * (cW0 * (x.length + 1) ^ dW0) + 1) →
          (pairWord mask W).length ≤ cCertSz * (x.length + 1) ^ dCertSz := by
        intro mask W hmk hW
        have h1C : 1 ≤ (x.length + 1) ^ dCertSz := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hS_C : S ≤ cS * (x.length + 1) ^ dCertSz :=
          hS_bd.trans (poly_mono_deg (Nat.le_add_right dQ dW0))
        have hSW : S * (2 * (cW0 * (x.length + 1) ^ dW0) + 1) ≤
            (cS * (2 * cW0 + 1)) * (x.length + 1) ^ dCertSz := by
          have h2W : 2 * (cW0 * (x.length + 1) ^ dW0) + 1 ≤ (2 * cW0 + 1) * (x.length + 1) ^ dW0 := by
            nlinarith
          calc S * (2 * (cW0 * (x.length + 1) ^ dW0) + 1)
              ≤ (cS * (x.length + 1) ^ dQ) * ((2 * cW0 + 1) * (x.length + 1) ^ dW0) :=
                Nat.mul_le_mul hS_bd h2W
            _ = (cS * (2 * cW0 + 1)) * (x.length + 1) ^ dCertSz := by
                dsimp only [dCertSz]; rw [Nat.pow_add]; ring
        have hdist : cCertSz * (x.length + 1) ^ dCertSz =
            2 * (cS * (x.length + 1) ^ dCertSz) +
            (cS * (2 * cW0 + 1)) * (x.length + 1) ^ dCertSz + (x.length + 1) ^ dCertSz := by
          dsimp only [cCertSz]; ring
        simp only [pairWord_length]; omega
      cases hAq : A q with
      | true =>
        simp only [↓reduceIte]
        have hpm : H + 1 ≤ (List.range S).countP fun j =>
            Bpos (pairWord q ((sliceBlock r Rmax j).take (cRp * (q.length + 1) ^ dRp))) := by
          have h := (hall_ok q hq).1; rw [hAq] at h
          exact of_decide_eq_true h
        let mask : Word := (List.range S).map fun j =>
          Bpos (pairWord q ((sliceBlock r Rmax j).take (cRp * (q.length + 1) ^ dRp)))
        have hex : ∀ j < S, ∃ w : Word,
            w.length ≤ cW0 * (x.length + 1) ^ dW0 ∧
            (mask.getD j false = true →
              w.length ≤ cWp * ((pairWord q ((sliceBlock r Rmax j).take
                (cRp * (q.length + 1) ^ dRp))).length + 1) ^ dWp ∧
              evalB emptyOracle pPos (pairWord (pairWord q ((sliceBlock r Rmax j).take
                (cRp * (q.length + 1) ^ dRp))) w) = true) := by
          intro j hj
          by_cases hm : mask.getD j false = true
          · have hBj : Bpos (pairWord q ((sliceBlock r Rmax j).take
                (cRp * (q.length + 1) ^ dRp))) = true := by
              simpa [mask, List.getD_eq_getElem?_getD, List.getElem?_range hj] using hm
            obtain ⟨w, hwl, hpev⟩ := (hBp' _).mpr hBj
            have hbl : ((sliceBlock r Rmax j).take (cRp * (q.length + 1) ^ dRp)).length ≤ Rmax := by
              have := sliceBlock_length_le r Rmax j; simp; omega
            exact ⟨w, hwl.trans (hW_bd _ hbl).1, fun _ => ⟨hwl, hpev⟩⟩
          · exact ⟨[], Nat.zero_le _, fun h => False.elim (hm h)⟩
        choose w hw hP using hex
        let ws : List Word := (List.range S).map fun j => if hj : j < S then w j hj else []
        let W : Word := encodeWordList ws
        have hWlen : W.length ≤ S * (2 * (cW0 * (x.length + 1) ^ dW0) + 1) := by
          have h := encodeWordList_length_le (M := cW0 * (x.length + 1) ^ dW0) (ws := ws)
            (fun v hv => by
              rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
              have hj' := List.mem_range.mp hj
              simp only [hj', ↓reduceDIte]; exact hw j hj')
          simpa [W, ws] using h
        refine ⟨pairWord mask W, hpair_cert mask W (by simp [mask]) hWlen, ?_⟩
        rw [evalB_amCertProg]
        refine ⟨?_, fun j hj hget => ?_⟩
        · change H + 1 ≤ (List.range S).countP fun j => (fstWord (pairWord mask W)).getD j false
          have hceq : (List.range S).countP (fun j => mask.getD j false) =
              (List.range S).countP fun j =>
                Bpos (pairWord q ((sliceBlock r Rmax j).take (cRp * (q.length + 1) ^ dRp))) := by
            refine List.countP_congr fun j hj => ?_
            have hj' := List.mem_range.mp hj
            simp [mask, List.getD_eq_getElem?_getD, List.getElem?_range hj']
          simp only [fstWord_pairWord, hceq]; exact hpm
        · have hjS : j < S := hj
          simp only [fstWord_pairWord, sndWord_pairWord] at hget ⊢
          have hnth : nthWord W j = w j hjS := by
            simp only [W, nthWord, decodeWordList_encodeWordList, ws, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_range hjS, Option.map_some, Option.getD_some, hjS,
              ↓reduceDIte]
          rw [hnth]; exact hP j hjS hget
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnm : H + 1 ≤ (List.range S).countP fun j =>
            Bneg (pairWord q ((sliceBlock r Rmax j).take (cRn * (q.length + 1) ^ dRn))) := by
          have h := (hall_ok q hq).2; rw [hAq] at h
          exact of_decide_eq_true h
        let mask : Word := (List.range S).map fun j =>
          Bneg (pairWord q ((sliceBlock r Rmax j).take (cRn * (q.length + 1) ^ dRn)))
        have hex : ∀ j < S, ∃ w : Word,
            w.length ≤ cW0 * (x.length + 1) ^ dW0 ∧
            (mask.getD j false = true →
              w.length ≤ cWn * ((pairWord q ((sliceBlock r Rmax j).take
                (cRn * (q.length + 1) ^ dRn))).length + 1) ^ dWn ∧
              evalB emptyOracle pNeg (pairWord (pairWord q ((sliceBlock r Rmax j).take
                (cRn * (q.length + 1) ^ dRn))) w) = true) := by
          intro j hj
          by_cases hm : mask.getD j false = true
          · have hBj : Bneg (pairWord q ((sliceBlock r Rmax j).take
                (cRn * (q.length + 1) ^ dRn))) = true := by
              simpa [mask, List.getD_eq_getElem?_getD, List.getElem?_range hj] using hm
            obtain ⟨w, hwl, hnev⟩ := (hBn' _).mpr hBj
            have hbl : ((sliceBlock r Rmax j).take (cRn * (q.length + 1) ^ dRn)).length ≤ Rmax := by
              have := sliceBlock_length_le r Rmax j; simp; omega
            exact ⟨w, hwl.trans (hW_bd _ hbl).2, fun _ => ⟨hwl, hnev⟩⟩
          · exact ⟨[], Nat.zero_le _, fun h => False.elim (hm h)⟩
        choose w hw hP using hex
        let ws : List Word := (List.range S).map fun j => if hj : j < S then w j hj else []
        let W : Word := encodeWordList ws
        have hWlen : W.length ≤ S * (2 * (cW0 * (x.length + 1) ^ dW0) + 1) := by
          have h := encodeWordList_length_le (M := cW0 * (x.length + 1) ^ dW0) (ws := ws)
            (fun v hv => by
              rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
              have hj' := List.mem_range.mp hj
              simp only [hj', ↓reduceDIte]; exact hw j hj')
          simpa [W, ws] using h
        refine ⟨pairWord mask W, hpair_cert mask W (by simp [mask]) hWlen, ?_⟩
        rw [evalB_amCertProg]
        refine ⟨?_, fun j hj hget => ?_⟩
        · change H + 1 ≤ (List.range S).countP fun j => (fstWord (pairWord mask W)).getD j false
          have hceq : (List.range S).countP (fun j => mask.getD j false) =
              (List.range S).countP fun j =>
                Bneg (pairWord q ((sliceBlock r Rmax j).take (cRn * (q.length + 1) ^ dRn))) := by
            refine List.countP_congr fun j hj => ?_
            have hj' := List.mem_range.mp hj
            simp [mask, List.getD_eq_getElem?_getD, List.getElem?_range hj']
          simp only [fstWord_pairWord, hceq]; exact hnm
        · have hjS : j < S := hj
          simp only [fstWord_pairWord, sndWord_pairWord] at hget ⊢
          have hnth : nthWord W j = w j hjS := by
            simp only [W, nthWord, decodeWordList_encodeWordList, ws, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_range hjS, Option.map_some, Option.getD_some, hjS,
              ↓reduceDIte]
          rw [hnth]; exact hP j hjS hget
    -- Prove `B_AM (pairWord x r) = L x` via `Bool.eq_iff_iff`.
    apply Bool.eq_iff_iff.mpr
    have hBAM_iff : B_AM (pairWord x r) = true ↔
        evalAlt emptyOracle simMain (cWit * ((pairWord x r).length + 1) ^ dWit) 1 true (pairWord x r) := by
      simp only [B_AM, decide_eq_true_eq]
    rw [hBAM_iff, ← hp x]
    simp only [evalAlt]
    constructor
    · rintro ⟨wit, _, hsim⟩
      set w := fstWord wit
      set tbl := sndWord wit
      set ctx := pairWord (pairWord x r) tbl
      set O_tbl : Word → Bool := fun q => evalB emptyOracle amLookupProg (pairWord ctx q)
      have hchk : evalB emptyOracle simMain (pairWord (pairWord x r) wit) = true := hsim
      obtain ⟨hw_le, hcq, hsub⟩ :=
        (evalB_amSimMainProg emptyOracle amLookupProg vQuery p cL dL x r wit).mp hchk
      have hcq' := (eval_checkQueries_mutual emptyOracle amLookupProg vQuery ctx).2 p
        (pairWord x w) |>.mp hcq
      have hsub' : evalB O_tbl p (pairWord x w) = true := by
        have h := (eval_subst_mutual emptyOracle amLookupProg ctx).2 p (pairWord x w)
        simpa only [O_tbl] using h.symm.trans hsub
      -- Every query `q ∈ queriesB O_tbl p (pairWord x w)` satisfies `O_tbl q = A q`!
      have hagree : ∀ q ∈ queriesB O_tbl p (pairWord x w), O_tbl q = A q := by
        intro q hq
        have hqlen : q.length ≤ Lmax := (hq_bds O_tbl w hw_le).2 q hq
        have hvq := (evalB_amVerifyQueryProg emptyOracle cCertP cCertN x r tbl q).mp (hcq' q hq)
        obtain ⟨⟨e₀, he₀_mem, he₀_q⟩, hall_e⟩ := hvq
        have hOeq : O_tbl q =
            (decodeWordList tbl).any fun e => fstWord e == q && fstWord (sndWord e) == [true] :=
          evalB_amLookupProg emptyOracle x r tbl q
        rw [hOeq]
        cases hAq : A q with
        | true =>
          apply List.any_eq_true.mpr
          refine ⟨e₀, he₀_mem, ?_⟩
          rcases hall_e e₀ he₀_mem he₀_q with ⟨hbit, _⟩ | ⟨_, hneg_ok⟩
          · simp [he₀_q, hbit]
          · have hfalse := hcertN_sound q _ hqlen hneg_ok
            rw [hAq] at hfalse; cases hfalse
        | false =>
          apply Bool.eq_false_iff.mpr
          intro hany
          rcases List.any_eq_true.mp hany with ⟨e, he_mem, he_ok⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at he_ok
          rcases hall_e e he_mem he_ok.1 with ⟨_, hpos_ok⟩ | ⟨hne, _⟩
          · have htrue := hcertP_sound q _ hqlen hpos_ok
            rw [hAq] at htrue; cases htrue
          · exact hne he_ok.2
      have heq := ((eval_and_queries_congr_mutual O_tbl A).2 p (pairWord x w) hagree).1
      exact ⟨w, hw_le, heq.symm.trans hsub'⟩
    · rintro ⟨w, hw_le, hAp⟩
      let qs : List Word := queriesB A p (pairWord x w)
      have hqs_len : qs.length ≤ Lmax := (hq_bds A w hw_le).1
      have hqs_mem : ∀ q ∈ qs, q.length ≤ Lmax := (hq_bds A w hw_le).2
      have hex_cert : ∀ q : Word, q.length ≤ Lmax →
          ∃ cert : Word, cert.length ≤ cCertSz * (x.length + 1) ^ dCertSz ∧
            (if A q then evalB emptyOracle cCertP (pairWord (pairWord (pairWord x r) q) cert)
             else evalB emptyOracle cCertN (pairWord (pairWord (pairWord x r) q) cert)) = true :=
        hcert_complete
      choose certOf hcert_len hcert_ok using hex_cert
      let entries : List Word := qs.attach.map fun ⟨q, hq⟩ =>
        pairWord q (pairWord [A q] (certOf q (hqs_mem q hq)))
      let tbl : Word := encodeWordList entries
      have htbl_len : tbl.length ≤ cTblSz * (x.length + 1) ^ dTblSz := by
        have h1E : 1 ≤ (x.length + 1) ^ dEntSz := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hent_bd : ∀ e ∈ entries, e.length ≤ cEntSz * (x.length + 1) ^ dEntSz := by
          intro e he
          rcases List.mem_map.mp he with ⟨⟨q, hq⟩, _, rfl⟩
          have hqL : q.length ≤ cQ * (x.length + 1) ^ dEntSz :=
            (hqs_mem q hq).trans (poly_mono_deg (Nat.le_max_left dQ dCertSz))
          have hcL : (certOf q (hqs_mem q hq)).length ≤ cCertSz * (x.length + 1) ^ dEntSz :=
            (hcert_len q (hqs_mem q hq)).trans (poly_mono_deg (Nat.le_max_right dQ dCertSz))
          simp only [pairWord_length, List.length_singleton, cEntSz]; nlinarith
        have hraw := encodeWordList_length_le (M := cEntSz * (x.length + 1) ^ dEntSz) hent_bd
        have h2E : 2 * (cEntSz * (x.length + 1) ^ dEntSz) + 1 ≤
            (2 * cEntSz + 1) * (x.length + 1) ^ dEntSz := by
          nlinarith
        have hlen_ent : entries.length ≤ Lmax := by simpa [entries] using hqs_len
        calc tbl.length ≤ entries.length * (2 * (cEntSz * (x.length + 1) ^ dEntSz) + 1) := hraw
          _ ≤ (cQ * (x.length + 1) ^ dQ) * ((2 * cEntSz + 1) * (x.length + 1) ^ dEntSz) :=
              Nat.mul_le_mul hlen_ent h2E
          _ = cTblSz * (x.length + 1) ^ dTblSz := by dsimp only [cTblSz, dTblSz]; rw [Nat.pow_add]; ring
      have hwit_len : (pairWord w tbl).length ≤ cWit * ((pairWord x r).length + 1) ^ dWit := by
        have hxr : x.length ≤ (pairWord x r).length := by simp; omega
        have h1W : 1 ≤ ((pairWord x r).length + 1) ^ dWit := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hwW : w.length ≤ cL * ((pairWord x r).length + 1) ^ dWit :=
          (hw_le.trans (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (by omega) dL))).trans
            (poly_mono_deg (Nat.le_max_left dL dTblSz))
        have htblW : tbl.length ≤ cTblSz * ((pairWord x r).length + 1) ^ dWit :=
          (htbl_len.trans (Nat.mul_le_mul_left cTblSz (Nat.pow_le_pow_left (by omega) dTblSz))).trans
            (poly_mono_deg (Nat.le_max_right dL dTblSz))
        rw [pairWord_length]; dsimp only [cWit]; nlinarith
      refine ⟨pairWord w tbl, hwit_len, ?_⟩
      set ctx := pairWord (pairWord x r) tbl
      set O_tbl : Word → Bool := fun q => evalB emptyOracle amLookupProg (pairWord ctx q)
      have hagreeA : ∀ q ∈ qs, A q = O_tbl q := by
        intro q hq
        rw [show O_tbl q = (decodeWordList tbl).any
          (fun e => fstWord e == q && fstWord (sndWord e) == [true]) from
          evalB_amLookupProg emptyOracle x r tbl q]
        rw [show decodeWordList tbl = entries from decodeWordList_encodeWordList entries]
        cases hAq : A q with
        | true =>
          symm; apply List.any_eq_true.mpr
          refine ⟨pairWord q (pairWord [A q] (certOf q (hqs_mem q hq))),
            List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_attach _ _, rfl⟩, ?_⟩
          simp [hAq]
        | false =>
          symm; apply Bool.eq_false_iff.mpr
          intro hany
          rcases List.any_eq_true.mp hany with ⟨e, he_mem, he_ok⟩
          rcases List.mem_map.mp he_mem with ⟨⟨q', hq'⟩, _, rfl⟩
          simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, beq_iff_eq,
            List.cons.injEq, and_true] at he_ok
          rcases he_ok with ⟨rfl, hbit⟩
          rw [hAq] at hbit; cases hbit
      have hloc := (eval_and_queries_congr_mutual A O_tbl).2 p (pairWord x w) hagreeA
      have hsub_ok : evalB emptyOracle (substB amLookupProg p) (pairWord ctx (pairWord x w)) = true := by
        rw [(eval_subst_mutual emptyOracle amLookupProg ctx).2 p (pairWord x w)]
        exact hloc.1.symm.trans hAp
      have hcq_ok : evalB emptyOracle (checkQueriesB amLookupProg vQuery p)
          (pairWord ctx (pairWord x w)) = true := by
        rw [(eval_checkQueries_mutual emptyOracle amLookupProg vQuery ctx).2 p (pairWord x w)]
        intro q hq
        have hqA : q ∈ qs := by simpa [qs, hloc.2] using hq
        rw [evalB_amVerifyQueryProg]
        rw [show decodeWordList tbl = entries from decodeWordList_encodeWordList entries]
        refine ⟨⟨pairWord q (pairWord [A q] (certOf q (hqs_mem q hqA))),
          List.mem_map.mpr ⟨⟨q, hqA⟩, List.mem_attach _ _, rfl⟩, by simp⟩, ?_⟩
        intro e he_mem he_q
        rcases List.mem_map.mp he_mem with ⟨⟨q', hq'⟩, _, rfl⟩
        simp only [fstWord_pairWord, sndWord_pairWord] at he_q ⊢
        subst q'
        have hok := hcert_ok q (hqs_mem q hq')
        cases hAq : A q with
        | true =>
          rw [hAq] at hok; exact Or.inl ⟨rfl, hok⟩
        | false =>
          rw [hAq] at hok; exact Or.inr ⟨by decide, hok⟩
      exact (evalB_amSimMainProg emptyOracle amLookupProg vQuery p cL dL x r (pairWord w tbl)).mpr
        (by simpa only [fstWord_pairWord, sndWord_pairWord] using ⟨hw_le, hcq_ok, hsub_ok⟩)
  -- Bound `4 * errCount B_AM L Rtot x ≤ 2 ^ Rtot` via `isBadR` on `Ruse`, then pad to `Rtot`!
  have hisBad_dep : ∀ r : Word, isBadR r = isBadR (r.take Ruse) := by
    intro r
    have hslice_eq : ∀ j < S, sliceBlock (r.take Ruse) Rmax j = sliceBlock r Rmax j := by
      intro j hj
      have hjb : (j + 1) * Rmax ≤ Ruse := Nat.mul_le_mul_right Rmax (by omega)
      unfold sliceBlock
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by rw [Nat.succ_mul] at hjb; omega)]
    have hpm_eq : ∀ q, posMaj r q = posMaj (r.take Ruse) q := fun q => by
      simp only [posMaj, blockCount]
      congr 1; congr 1; apply List.countP_congr; intro j hj
      rw [hslice_eq j (List.mem_range.mp hj)]
    have hnm_eq : ∀ q, negMaj r q = negMaj (r.take Ruse) q := fun q => by
      simp only [negMaj, blockCount]
      congr 1; congr 1; apply List.countP_congr; intro j hj
      rw [hslice_eq j (List.mem_range.mp hj)]
    simp only [isBadR]
    have hcongr : ∀ l : List Word,
        l.any (fun q => (posMaj r q != A q) || (negMaj r q != !A q)) =
        l.any (fun q => (posMaj (r.take Ruse) q != A q) || (negMaj (r.take Ruse) q != !A q)) := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp only [List.any_cons, hpm_eq a, hnm_eq a, ih]
    exact hcongr (allWordsUpTo Lmax)
  have hbad_use : 4 * ((wordsOfLen Ruse).filter isBadR).length ≤ 2 ^ Ruse := by
    have hunion := list_filter_any_le_sum (wordsOfLen Ruse)
      (fun q r => (posMaj r q != A q) || (negMaj r q != !A q)) (allWordsUpTo Lmax)
    have hper : ∀ q ∈ allWordsUpTo Lmax,
        2 ^ T * ((wordsOfLen Ruse).filter fun r =>
          (posMaj r q != A q) || (negMaj r q != !A q)).length ≤ 2 * 2 ^ Ruse := by
      intro q hq
      have hqlen := (mem_allWordsUpTo_iff Lmax q).mp hq
      have hsplit : ∀ l : List Word,
          (l.filter fun r => (posMaj r q != A q) || (negMaj r q != !A q)).length ≤
            (l.filter fun r => posMaj r q != A q).length +
            (l.filter fun r => negMaj r q != !A q).length := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons]
          cases (posMaj a q != A q) <;> cases (negMaj a q != !A q) <;>
            simp only [Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true,
              List.length_cons] <;> omega
      have h1 := hpos_tail q hqlen
      have h2 := hneg_tail q hqlen
      calc 2 ^ T * ((wordsOfLen Ruse).filter fun r =>
              (posMaj r q != A q) || (negMaj r q != !A q)).length
          ≤ 2 ^ T * (((wordsOfLen Ruse).filter fun r => posMaj r q != A q).length +
              ((wordsOfLen Ruse).filter fun r => negMaj r q != !A q).length) :=
            Nat.mul_le_mul_left _ (hsplit (wordsOfLen Ruse))
        _ = 2 ^ T * ((wordsOfLen Ruse).filter fun r => posMaj r q != A q).length +
            2 ^ T * ((wordsOfLen Ruse).filter fun r => negMaj r q != !A q).length := by ring
        _ ≤ 2 ^ Ruse + 2 ^ Ruse := Nat.add_le_add h1 h2
        _ = 2 * 2 ^ Ruse := by ring
    have hsum_bd : 2 ^ T * ((allWordsUpTo Lmax).map fun q =>
        ((wordsOfLen Ruse).filter fun r =>
          (posMaj r q != A q) || (negMaj r q != !A q)).length).sum ≤
        (allWordsUpTo Lmax).length * (2 * 2 ^ Ruse) := by
      have hmul : ∀ l : List Word,
          2 ^ T * (l.map fun q => ((wordsOfLen Ruse).filter fun r =>
            (posMaj r q != A q) || (negMaj r q != !A q)).length).sum =
          (l.map fun q => 2 ^ T * ((wordsOfLen Ruse).filter fun r =>
            (posMaj r q != A q) || (negMaj r q != !A q)).length).sum := by
        intro l; induction l with
        | nil => simp
        | cons _ t ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
      rw [hmul]
      exact list_sum_le_mul_const _ (2 * 2 ^ Ruse) (allWordsUpTo Lmax) hper
    have hcoeff : 8 * (allWordsUpTo Lmax).length ≤ 2 ^ T := by
      have hlt := allWordsUpTo_length_lt Lmax
      have hTge : Lmax + 4 ≤ T := by
        dsimp only [T, cT, Lmax]
        have : (cQ + 5) * (x.length + 1) ^ dQ =
            cQ * (x.length + 1) ^ dQ + 5 * (x.length + 1) ^ dQ := by ring
        omega
      calc 8 * (allWordsUpTo Lmax).length ≤ 8 * 2 ^ (Lmax + 1) := Nat.mul_le_mul_left 8 (le_of_lt hlt)
        _ = 2 ^ 3 * 2 ^ (Lmax + 1) := by ring
        _ = 2 ^ (Lmax + 4) := by
            rw [← Nat.pow_add, Nat.add_comm 3, show Lmax + 1 + 3 = Lmax + 4 by omega]
        _ ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) hTge
    have hbig : 2 ^ T * (4 * ((wordsOfLen Ruse).filter isBadR).length) ≤ 2 ^ T * 2 ^ Ruse := by
      calc 2 ^ T * (4 * ((wordsOfLen Ruse).filter isBadR).length)
          = 4 * (2 ^ T * ((wordsOfLen Ruse).filter isBadR).length) := by ring
        _ ≤ 4 * (2 ^ T * ((allWordsUpTo Lmax).map fun q => ((wordsOfLen Ruse).filter fun r =>
              (posMaj r q != A q) || (negMaj r q != !A q)).length).sum) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (2 ^ T) hunion)
        _ ≤ 4 * ((allWordsUpTo Lmax).length * (2 * 2 ^ Ruse)) := Nat.mul_le_mul_left 4 hsum_bd
        _ = (8 * (allWordsUpTo Lmax).length) * 2 ^ Ruse := by ring
        _ ≤ 2 ^ T * 2 ^ Ruse := Nat.mul_le_mul_right _ hcoeff
    exact Nat.le_of_mul_le_mul_left hbig (Nat.pow_pos (by decide))
  have herr_le_bad : errCount B_AM L Rtot x ≤ ((wordsOfLen Rtot).filter isBadR).length := by
    unfold errCount
    have hgen : ∀ l : List Word, (∀ r ∈ l, r.length = Rtot) →
        (l.filter fun r => B_AM (pairWord x r) != L x).length ≤ (l.filter isBadR).length := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        have ha := hl a (List.mem_cons_self ..)
        have ht := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
        simp only [List.filter_cons]
        cases hba : isBadR a with
        | false =>
          rw [hgood_correct a ha hba]; simp; omega
        | true =>
          cases B_AM (pairWord x a) != L x <;> simp <;> omega
    exact hgen (wordsOfLen Rtot) fun r hr => (mem_wordsOfLen_iff Rtot r).mp hr
  have hbad_tot : 4 * ((wordsOfLen Rtot).filter isBadR).length ≤ 2 ^ Rtot := by
    have hsp : Rtot = Ruse + (Rtot - Ruse) := (Nat.add_sub_of_le hRle).symm
    have hpad : ((wordsOfLen Rtot).filter isBadR).length =
        ((wordsOfLen Ruse).filter isBadR).length * 2 ^ (Rtot - Ruse) := by
      conv_lhs => rw [hsp]
      have hfilt : ((wordsOfLen (Ruse + (Rtot - Ruse))).filter isBadR) =
          ((wordsOfLen (Ruse + (Rtot - Ruse))).filter fun r => isBadR (r.take Ruse)) := by
        apply List.filter_congr; intro r _; exact hisBad_dep r
      rw [hfilt, filter_wordsOfLen_take_add isBadR Ruse (Rtot - Ruse)]
    rw [hpad]
    calc 4 * (((wordsOfLen Ruse).filter isBadR).length * 2 ^ (Rtot - Ruse))
        = (4 * ((wordsOfLen Ruse).filter isBadR).length) * 2 ^ (Rtot - Ruse) := by ring
      _ ≤ 2 ^ Ruse * 2 ^ (Rtot - Ruse) := Nat.mul_le_mul_right _ hbad_use
      _ = 2 ^ Rtot := by rw [← Nat.pow_add, Nat.add_sub_of_le hRle]
  have h4 : 4 * errCount B_AM L Rtot x ≤ 1 * 2 ^ Rtot := by
    calc 4 * errCount B_AM L Rtot x ≤ 4 * ((wordsOfLen Rtot).filter isBadR).length :=
          Nat.mul_le_mul_left 4 herr_le_bad
      _ ≤ 2 ^ Rtot := hbad_tot
      _ = 1 * 2 ^ Rtot := (Nat.one_mul _).symm
  simpa using (errFrac_le_div_iff B_AM L Rtot x (a := 1) (b := 4) (by decide)).mpr h4

/-- **Flagship Theorem 2 (Schöning 1989 — `AM ∩ co-AM` Universal Lowness):**
WITHOUT assuming `A ∈ NP`, for EVERY `A ∈ AM ∩ co-AM`:
1. `AM^A = AM` (`IsLowFor InAM A`);
2. `Σ_2^{P, A} = Σ_2^P` and `Π_2^{P, A} = Π_2^P` (`IsLowFor (InSigmaP 2) A ∧ IsLowFor (InPiP 2) A`);
3. `Σ_k^{P, A} = Σ_k^P` and `Π_k^{P, A} = Π_k^P` for ALL `k ≥ 2`. -/
theorem sch89_am_inter_coam_low_for_am_and_sigma2 {A : Word → Bool}
    (hAM : InAM emptyOracle A) (hCoAM : InCoAM emptyOracle A) :
    IsLowFor InAM A ∧
    (∀ L : Word → Bool, InAM A L ↔ InAM emptyOracle L) ∧
    IsLowFor (InSigmaP 2) A ∧
    IsLowFor (InPiP 2) A ∧
    (∀ k : Nat, 2 ≤ k →
      IsLowFor (InSigmaP k) A ∧ IsLowFor (InPiP k) A ∧
      (∀ L : Word → Bool, InSigmaP k A L ↔ InSigmaP k emptyOracle L) ∧
      (∀ L : Word → Bool, InPiP k A L ↔ InPiP k emptyOracle L)) := by
  have hlowAM : IsLowFor InAM A := fun L hL =>
    (sch89_bp_idempotent_NP emptyOracle L).mp
      (inBP_mono (fun _ hB => sch89_np_oracle_am_inter_coam_in_am hAM hCoAM hB) hL)
  have hlowSigma2 : IsLowFor (InSigmaP 2) A := by
    intro L hL
    obtain ⟨B, c, d, hBcoNP, hiff⟩ := exists_inPiP_of_inSigmaP_succ hL
    have hBcompAM : InAM emptyOracle (fun y => !B y) :=
      sch89_np_oracle_am_inter_coam_in_am hAM hCoAM ((inPiP_iff_compl_inSigmaP 1 A B).mp hBcoNP)
    have hBcoAM : InCoAM emptyOracle B := (inCoAM_iff_compl_inAM emptyOracle B).mpr hBcompAM
    have hBSigma2 : InSigmaP 2 emptyOracle B := sch89_coam_in_sigma2 emptyOracle B hBcoAM
    exact inSigmaP_exists_merge (by decide : 1 ≤ 2) hBSigma2 hiff
  have hAll := sch89_low_sigma2_lifts_all_levels hlowSigma2
  exact ⟨hlowAM, fun L => ⟨hlowAM L, inAM_emptyOracle_subset A L⟩,
    hlowSigma2, (hAll 2 (Nat.le_refl 2)).2.1, hAll⟩

/-- **Flagship Theorem 1 (Schöning 1989 — `BPP` Universal Lowness):**
WITHOUT assuming `A ∈ NP`, for EVERY `A ∈ BPP`:
1. `BPP^A = BPP` (`IsLowFor InBPP A`);
2. `AM^A = AM` (`IsLowFor InAM A`);
3. `Σ_2^{P, A} = Σ_2^P` and `Π_2^{P, A} = Π_2^P`, and in fact `Σ_k^{P, A} = Σ_k^P` and
   `Π_k^{P, A} = Π_k^P` for ALL `k ≥ 2`. -/
theorem sch89_bpp_low_for_bpp_am_and_sigma2 {A : Word → Bool} (hA : InBPP emptyOracle A) :
    IsLowFor InBPP A ∧
    (∀ L : Word → Bool, InBPP A L ↔ InBPP emptyOracle L) ∧
    IsLowFor InAM A ∧
    (∀ L : Word → Bool, InAM A L ↔ InAM emptyOracle L) ∧
    IsLowFor (InSigmaP 2) A ∧
    IsLowFor (InPiP 2) A ∧
    (∀ k : Nat, 2 ≤ k →
      IsLowFor (InSigmaP k) A ∧ IsLowFor (InPiP k) A ∧
      (∀ L : Word → Bool, InSigmaP k A L ↔ InSigmaP k emptyOracle L) ∧
      (∀ L : Word → Bool, InPiP k A L ↔ InPiP k emptyOracle L)) := by
  have hBPP := sch89_bpp_low_for_bpp hA
  have hAMCo := sch89_am_inter_coam_low_for_am_and_sigma2
    (inBPP_subset_inAM hA) (inBPP_subset_inCoAM hA)
  exact ⟨hBPP.1, hBPP.2, hAMCo.1, hAMCo.2.1, hAMCo.2.2.1, hAMCo.2.2.2.1, hAMCo.2.2.2.2⟩

/-! ## Section 4: Flagship Theorem 3 — All-Level `BP`-Hierarchy Collapse and `BP · PH = PH` -/

/-- **Existential-`BP` Quantifier Swapping (`sch89_exists_bp_sigma_subset_bp_sigma`):**
For every level `k ≥ 1` and oracle `O`, prepending a polynomial-length `∃ w` in front of a
`BP · Σ_k^{P, O}` language yields a language in `BP · Σ_k^{P, O}` (`∃ · BP · Σ_k^P ⊆ BP · Σ_k^P`). -/
theorem sch89_exists_bp_sigma_subset_bp_sigma {k : Nat} (hk : 1 ≤ k) {O B L : Word → Bool}
    {cW dW : Nat} (hB : InBP (InSigmaP k O) B)
    (hL : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cW * (x.length + 1) ^ dW ∧ B (pairWord x w) = true) :
    InBP (InSigmaP k O) L := by
  rcases hB with ⟨B₀, cR₀, dR₀, hB₀, herr₀⟩
  set dIn := max 1 dW
  set cIn := 2 + cW + 1
  -- Amplify `B` directly via `sch89_bp_error_amplification` with exponent `cQ := cW + 3`, `dQ := dW`:
  -- for every `y = pairWord x w`, `|y| ≥ |x|`, so `2^{-(cQ * (|y| + 1)^dQ)} ≤ 2^{-(mW(|x|) + 3)}`.
  obtain ⟨B₁, cR₁, dR₁, hB₁, herr₁⟩ := sch89_bp_error_amplification
    (sch89_inSigmaP_closedUnderPolyMaj k O) (by norm_num) ⟨B₀, cR₀, dR₀, hB₀, herr₀⟩ (cW + 3) dW
  -- Now for EVERY `w` with `|w| ≤ mW(|x|)`, `errFrac B₁ B (R₁ |pairWord x w|) (pairWord x w) ≤ 2^{-(mW(|x|) + 3)}`!
  -- Pad `r` to uniform length `R_big(|x|) = cBig * (|x| + 1)^dBig ≥ R₁(|pairWord x w|)`!
  set cBig := cR₁ * (cIn + 1) ^ dR₁
  set dBig := dIn * dR₁
  let fSlice : WordProg :=
    ⟨.pair (.pair (.fst (.fst .id)) (.snd .id))
      (.takeLen (.polyPad cR₁ dR₁ (.pair (.fst (.fst .id)) (.snd .id))) (.snd (.fst .id))),
     by simp [IsOracleFreeW]⟩
  let Bslice : Word → Bool := fun z => B₁ (evalW emptyOracle fSlice.prog z)
  have hBslice : InSigmaP k O Bslice := sch89_inSigmaP_closedUnderPolyPreimage k O B₁ fSlice hB₁
  classical
  let C_ex : Word → Bool := fun y =>
    decide (∃ w : Word, w.length ≤ cW * ((fstWord y).length + 1) ^ dW ∧ Bslice (pairWord y w) = true)
  -- `C_ex ∈ InSigmaP k O` via `inSigmaP_exists_merge`!
  have hC_ex : InSigmaP k O C_ex := by
    let fTruncW : WordProg :=
      ⟨.pair (.fst .id) (.takeLen (.polyPad cW dW (.fst (.fst .id))) (.snd .id)),
       by simp [IsOracleFreeW]⟩
    let Bslice' : Word → Bool := fun z => Bslice (evalW emptyOracle fTruncW.prog z)
    have hBslice' : InSigmaP k O Bslice' :=
      sch89_inSigmaP_closedUnderPolyPreimage k O Bslice fTruncW hBslice
    refine inSigmaP_exists_merge hk hBslice' (cW := cW) (dW := dW) fun y => ?_
    simp only [C_ex, decide_eq_true_eq, Bslice', fTruncW, evalW, fstWord_pairWord, sndWord_pairWord,
      List.length_replicate]
    have hxy : (fstWord y).length ≤ y.length := fstWord_length_le y
    have hmle : cW * ((fstWord y).length + 1) ^ dW ≤ cW * (y.length + 1) ^ dW :=
      Nat.mul_le_mul_left cW (Nat.pow_le_pow_left (by omega) dW)
    constructor
    · rintro ⟨w, hw, hBw⟩
      refine ⟨w, hw.trans hmle, ?_⟩
      rwa [List.take_of_length_le hw]
    · rintro ⟨w, _, hBw⟩
      exact ⟨w.take (cW * ((fstWord y).length + 1) ^ dW), List.length_take_le _ _, hBw⟩
  refine ⟨C_ex, cBig, dBig, hC_ex, fun x => ?_⟩
  set mW := cW * (x.length + 1) ^ dW
  set Rbig := cBig * (x.length + 1) ^ dBig
  have hR1_le : ∀ w : Word, w.length ≤ mW → cR₁ * ((pairWord x w).length + 1) ^ dR₁ ≤ Rbig := by
    intro w hw
    have h1In : 1 ≤ (x.length + 1) ^ dIn := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hxIn : x.length ≤ (x.length + 1) ^ dIn := by
      have : x.length + 1 ≤ (x.length + 1) ^ dIn := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_left 1 dW)
      omega
    have hmWIn : mW ≤ cW * (x.length + 1) ^ dIn := poly_mono_deg (Nat.le_max_right 1 dW)
    have hpw : (pairWord x w).length ≤ cIn * (x.length + 1) ^ dIn := by
      simp only [pairWord_length, cIn]; nlinarith
    exact poly_comp_le hpw
  -- Per-witness error bound on `wordsOfLen Rbig`:
  have hw_err : ∀ w : Word, w.length ≤ mW →
      2 ^ (mW + 3) * ((wordsOfLen Rbig).filter fun r =>
        Bslice (pairWord (pairWord x r) w) != B (pairWord x w)).length ≤ 2 ^ Rbig := by
    intro w hw
    set R₁ := cR₁ * ((pairWord x w).length + 1) ^ dR₁
    have hle := hR1_le w hw
    have hQ : mW + 3 ≤ (cW + 3) * ((pairWord x w).length + 1) ^ dW := by
      have hxp : x.length ≤ (pairWord x w).length := by simp; omega
      have h1 : 1 ≤ ((pairWord x w).length + 1) ^ dW := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpow : (x.length + 1) ^ dW ≤ ((pairWord x w).length + 1) ^ dW :=
        Nat.pow_le_pow_left (by omega) dW
      have hdist : (cW + 3) * ((pairWord x w).length + 1) ^ dW =
          cW * ((pairWord x w).length + 1) ^ dW + 3 * ((pairWord x w).length + 1) ^ dW := by ring
      dsimp only [mW]; nlinarith
    have hr := (errFrac_le_div_iff B₁ B R₁ (pairWord x w) (a := 1)
      (b := 2 ^ ((cW + 3) * ((pairWord x w).length + 1) ^ dW)) (Nat.pow_pos (by decide))).mp
      (by simpa only [Nat.cast_one] using herr₁ (pairWord x w))
    have hmono : 2 ^ (mW + 3) * errCount B₁ B R₁ (pairWord x w) ≤ 2 ^ R₁ := by
      have hpow_le : 2 ^ (mW + 3) ≤ 2 ^ ((cW + 3) * ((pairWord x w).length + 1) ^ dW) :=
        Nat.pow_le_pow_right (by decide) hQ
      have h1 := Nat.mul_le_mul_right (errCount B₁ B R₁ (pairWord x w)) hpow_le
      omega
    have hsp : Rbig = R₁ + (Rbig - R₁) := (Nat.add_sub_of_le hle).symm
    have hcnt : ((wordsOfLen Rbig).filter fun r =>
          Bslice (pairWord (pairWord x r) w) != B (pairWord x w)).length =
        errCount B₁ B R₁ (pairWord x w) * 2 ^ (Rbig - R₁) := by
      conv_lhs => rw [hsp]
      have hfilt : ((wordsOfLen (R₁ + (Rbig - R₁))).filter fun r =>
            Bslice (pairWord (pairWord x r) w) != B (pairWord x w)) =
          ((wordsOfLen (R₁ + (Rbig - R₁))).filter fun r =>
            B₁ (pairWord (pairWord x w) (r.take R₁)) != B (pairWord x w)) := by
        apply List.filter_congr; intro r _
        simp [Bslice, fSlice, evalW, R₁]
      rw [hfilt, filter_wordsOfLen_take_add (fun u => B₁ (pairWord (pairWord x w) u) != B (pairWord x w))
        R₁ (Rbig - R₁)]
      rfl
    rw [hcnt]
    calc 2 ^ (mW + 3) * (errCount B₁ B R₁ (pairWord x w) * 2 ^ (Rbig - R₁))
        = (2 ^ (mW + 3) * errCount B₁ B R₁ (pairWord x w)) * 2 ^ (Rbig - R₁) := by ring
      _ ≤ 2 ^ R₁ * 2 ^ (Rbig - R₁) := Nat.mul_le_mul_right _ hmono
      _ = 2 ^ Rbig := by rw [← Nat.pow_add, Nat.add_sub_of_le hle]
  -- If `r` is good for all `w ∈ allWordsUpTo mW`, then `C_ex (pairWord x r) = L x`!
  let badR : Word → Bool := fun r =>
    (allWordsUpTo mW).any fun w => Bslice (pairWord (pairWord x r) w) != B (pairWord x w)
  have hgood : ∀ r : Word, badR r = false → C_ex (pairWord x r) = L x := by
    intro r hok
    apply Bool.eq_iff_iff.mpr
    simp only [C_ex, fstWord_pairWord, decide_eq_true_eq, hL x]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    have hmem : w ∈ allWordsUpTo mW := (mem_allWordsUpTo_iff mW w).mpr hw
    have heq : Bslice (pairWord (pairWord x r) w) = B (pairWord x w) := by
      by_contra hne
      have hbt : (Bslice (pairWord (pairWord x r) w) != B (pairWord x w)) = true := by
        cases h1 : Bslice (pairWord (pairWord x r) w) <;> cases h2 : B (pairWord x w) <;> simp_all
      have hany : badR r = true := List.any_eq_true.mpr ⟨w, hmem, hbt⟩
      rw [hany] at hok; cases hok
    rw [heq]
  have herr_le : errCount C_ex L Rbig x ≤ ((wordsOfLen Rbig).filter badR).length := by
    unfold errCount
    have hgen : ∀ l : List Word,
        (l.filter fun r => C_ex (pairWord x r) != L x).length ≤ (l.filter badR).length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons]
        cases hb : badR a with
        | false => rw [hgood a hb]; simp; omega
        | true => cases C_ex (pairWord x a) != L x <;> simp <;> omega
    exact hgen (wordsOfLen Rbig)
  have h4 : 4 * errCount C_ex L Rbig x ≤ 1 * 2 ^ Rbig := by
    have hunion := list_filter_any_le_sum (wordsOfLen Rbig)
      (fun w r => Bslice (pairWord (pairWord x r) w) != B (pairWord x w)) (allWordsUpTo mW)
    have hsum : 2 ^ (mW + 3) * ((allWordsUpTo mW).map fun w =>
        ((wordsOfLen Rbig).filter fun r =>
          Bslice (pairWord (pairWord x r) w) != B (pairWord x w)).length).sum ≤
        (allWordsUpTo mW).length * 2 ^ Rbig := by
      have hmul : ∀ l : List Word,
          2 ^ (mW + 3) * (l.map fun w => ((wordsOfLen Rbig).filter fun r =>
            Bslice (pairWord (pairWord x r) w) != B (pairWord x w)).length).sum =
          (l.map fun w => 2 ^ (mW + 3) * ((wordsOfLen Rbig).filter fun r =>
            Bslice (pairWord (pairWord x r) w) != B (pairWord x w)).length).sum := by
        intro l; induction l with
        | nil => simp
        | cons _ t ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
      rw [hmul]
      exact list_sum_le_mul_const _ (2 ^ Rbig) (allWordsUpTo mW) fun w hw =>
        hw_err w ((mem_allWordsUpTo_iff mW w).mp hw)
    have hcoeff : 4 * (allWordsUpTo mW).length ≤ 2 ^ (mW + 3) := by
      have hlt := allWordsUpTo_length_lt mW
      calc 4 * (allWordsUpTo mW).length ≤ 4 * 2 ^ (mW + 1) := Nat.mul_le_mul_left 4 (le_of_lt hlt)
        _ = 2 ^ 2 * 2 ^ (mW + 1) := by ring
        _ = 2 ^ (mW + 3) := by rw [← Nat.pow_add, Nat.add_comm 2, show mW + 1 + 2 = mW + 3 by omega]
    have hbig : 2 ^ (mW + 3) * (4 * errCount C_ex L Rbig x) ≤ 2 ^ (mW + 3) * (1 * 2 ^ Rbig) := by
      calc 2 ^ (mW + 3) * (4 * errCount C_ex L Rbig x)
          = 4 * (2 ^ (mW + 3) * errCount C_ex L Rbig x) := by ring
        _ ≤ 4 * (2 ^ (mW + 3) * ((wordsOfLen Rbig).filter badR).length) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ herr_le)
        _ ≤ 4 * (2 ^ (mW + 3) * ((allWordsUpTo mW).map fun w => ((wordsOfLen Rbig).filter fun r =>
              Bslice (pairWord (pairWord x r) w) != B (pairWord x w)).length).sum) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hunion)
        _ ≤ 4 * ((allWordsUpTo mW).length * 2 ^ Rbig) := Nat.mul_le_mul_left 4 hsum
        _ = (4 * (allWordsUpTo mW).length) * 2 ^ Rbig := by ring
        _ ≤ 2 ^ (mW + 3) * (1 * 2 ^ Rbig) := by
            rw [Nat.one_mul]; exact Nat.mul_le_mul_right _ hcoeff
    exact Nat.le_of_mul_le_mul_left hbig (Nat.pow_pos (by decide))
  simpa using (errFrac_le_div_iff C_ex L Rbig x (a := 1) (b := 4) (by decide)).mpr h4

/-- **Upward Polynomial Hierarchy Collapse (`sch89_sigma_eq_pi_collapses_ph`):**
For every `m ≥ 1` and oracle `O`, if `Σ_m^{P, O} = Π_m^{P, O}`, then `PH^O = Σ_m^{P, O}`. -/
theorem sch89_sigma_eq_pi_collapses_ph {m : Nat} (hm : 1 ≤ m) (O : Word → Bool)
    (heq : ∀ L : Word → Bool, InSigmaP m O L ↔ InPiP m O L) :
    ∀ L : Word → Bool, InPH O L ↔ InSigmaP m O L := by
  have hall : ∀ j : Nat, ∀ L : Word → Bool, InSigmaP j O L → InSigmaP m O L := by
    intro j
    induction j with
    | zero => intro L hL; exact inSigmaP_mono (Nat.zero_le m) hL
    | succ j ih =>
      intro L hL
      obtain ⟨B, c, d, hBpi, hiff⟩ := exists_inPiP_of_inSigmaP_succ hL
      have hBcomp : InSigmaP m O (fun y => !B y) := ih _ ((inPiP_iff_compl_inSigmaP j O B).mp hBpi)
      have hBsigma : InSigmaP m O B := (heq B).mpr ((inPiP_iff_compl_inSigmaP m O B).mpr hBcomp)
      exact inSigmaP_exists_merge hm hBsigma hiff
  intro L
  exact ⟨fun ⟨j, hj⟩ => hall j L hj, fun h => ⟨m, h⟩⟩

/-- **Flagship Theorem 3 (Schöning 1989 — All-Level `BP`-Hierarchy Collapse):**
For EVERY level `k ≥ 1` and oracle `O`:
If `Π_k^{P, O} ⊆ BP · Σ_k^{P, O}`, then
`PH^O = Σ_{k+1}^{P, O} = Π_{k+1}^{P, O} = BP · Σ_k^{P, O}`. -/
theorem sch89_all_level_bp_ph_collapse {k : Nat} (hk : 1 ≤ k) (O : Word → Bool)
    (hhyp : ∀ L : Word → Bool, InPiP k O L → InBP (InSigmaP k O) L) :
    (∀ L : Word → Bool, InSigmaP (k + 1) O L ↔ InBP (InSigmaP k O) L) ∧
    (∀ L : Word → Bool, InSigmaP (k + 1) O L ↔ InPiP (k + 1) O L) ∧
    (∀ L : Word → Bool, InPH O L ↔ InSigmaP (k + 1) O L) ∧
    (∀ L : Word → Bool, InPH O L ↔ InPiP (k + 1) O L) ∧
    (∀ L : Word → Bool, InPH O L ↔ InBP (InSigmaP k O) L) := by
  have hS_in_BP : ∀ L : Word → Bool, InSigmaP (k + 1) O L → InBP (InSigmaP k O) L := by
    intro L hL
    obtain ⟨B, c, d, hBpi, hiff⟩ := exists_inPiP_of_inSigmaP_succ hL
    exact sch89_exists_bp_sigma_subset_bp_sigma hk (hhyp B hBpi) hiff
  have hBP_in_Pi : ∀ L : Word → Bool, InBP (InSigmaP k O) L → InPiP (k + 1) O L :=
    fun L hL => sch89_bp_sigma_in_pi_next k hk O L hL
  have hS_iff_Pi : ∀ L : Word → Bool, InSigmaP (k + 1) O L ↔ InPiP (k + 1) O L := by
    intro L
    constructor
    · intro hL; exact hBP_in_Pi L (hS_in_BP L hL)
    · intro hL
      have h1 : InSigmaP (k + 1) O (fun x => !L x) := (inPiP_iff_compl_inSigmaP (k + 1) O L).mp hL
      have h2 : InPiP (k + 1) O (fun x => !L x) := hBP_in_Pi _ (hS_in_BP _ h1)
      exact (inSigmaP_iff_compl_inPiP (k + 1) O L).mpr h2
  have hS_iff_BP : ∀ L : Word → Bool, InSigmaP (k + 1) O L ↔ InBP (InSigmaP k O) L :=
    fun L => ⟨hS_in_BP L, fun hL => (hS_iff_Pi L).mpr (hBP_in_Pi L hL)⟩
  have hPH := sch89_sigma_eq_pi_collapses_ph (by omega : 1 ≤ k + 1) O hS_iff_Pi
  exact ⟨hS_iff_BP, hS_iff_Pi, hPH,
    fun L => (hPH L).trans (hS_iff_Pi L),
    fun L => (hPH L).trans (hS_iff_BP L)⟩

/-- **Flagship `k = 1` Corollary (`sch89_conp_in_am_collapses_ph`):**
If `co-NP ⊆ AM`, then `PH = Σ_2^P = Π_2^P = AM = co-AM`. -/
theorem sch89_conp_in_am_collapses_ph
    (h : ∀ L : Word → Bool, InCoNP emptyOracle L → InAM emptyOracle L) :
    (∀ L : Word → Bool, InPH emptyOracle L ↔ InSigmaP 2 emptyOracle L) ∧
    (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InPiP 2 emptyOracle L) ∧
    (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InAM emptyOracle L) ∧
    (∀ L : Word → Bool, InAM emptyOracle L ↔ InCoAM emptyOracle L) := by
  have hc := sch89_all_level_bp_ph_collapse (k := 1) (Nat.le_refl 1) emptyOracle h
  have hAM_eq_coAM : ∀ L : Word → Bool, InAM emptyOracle L ↔ InCoAM emptyOracle L := by
    intro L
    rw [inCoAM_iff_compl_inAM]
    calc InAM emptyOracle L ↔ InSigmaP 2 emptyOracle L := (hc.1 L).symm
      _ ↔ InPiP 2 emptyOracle L := hc.2.1 L
      _ ↔ InSigmaP 2 emptyOracle (fun x => !L x) := inPiP_iff_compl_inSigmaP 2 emptyOracle L
      _ ↔ InAM emptyOracle (fun x => !L x) := hc.1 (fun x => !L x)
  exact ⟨hc.2.2.1, hc.2.1, hc.1, hAM_eq_coAM⟩

/-- **Unconditional Intersection Bound (`sch89_bp_sigma_inter_pi_in_next`):**
For every `k ≥ 1` and oracle `O`, `BP · (Σ_k^{P, O} ∩ Π_k^{P, O}) ⊆ Σ_{k+1}^{P, O} ∩ Π_{k+1}^{P, O}`. -/
theorem sch89_bp_sigma_inter_pi_in_next {k : Nat} (hk : 1 ≤ k) (O L : Word → Bool)
    (hL : InBP (fun B => InSigmaP k O B ∧ InPiP k O B) L) :
    InSigmaP (k + 1) O L ∧ InPiP (k + 1) O L :=
  ⟨sch89_bp_pi_in_sigma_next k hk O L (inBP_mono (fun _ h => h.2) hL),
   sch89_bp_sigma_in_pi_next k hk O L (inBP_mono (fun _ h => h.1) hL)⟩

/-- **Closure of `PH` Under the `BP` Operator (`sch89_bp_ph_eq_ph`):**
For every oracle `O`, `BP · PH^O = PH^O`. -/
theorem sch89_bp_ph_eq_ph (O L : Word → Bool) : InBP (InPH O) L ↔ InPH O L := by
  constructor
  · rintro ⟨B, c, d, ⟨k, hBk⟩, herr⟩
    have hB1 : InSigmaP (max 1 k) O B := inSigmaP_mono (Nat.le_max_right 1 k) hBk
    have hBP : InBP (InSigmaP (max 1 k) O) L := ⟨B, c, d, hB1, herr⟩
    have hPi : InPiP (max 1 k + 1) O L :=
      sch89_bp_sigma_in_pi_next (max 1 k) (Nat.le_max_left 1 k) O L hBP
    exact ⟨max 1 k + 2, inPiP_subset_inSigmaP_succ hPi⟩
  · intro ⟨k, hk⟩
    have hfst : ∀ B, InPH O B → InPH O (fun y => B (fstWord y)) := by
      rintro B ⟨j, hj⟩
      exact ⟨j, sch89_inSigmaP_closedUnderPolyPreimage j O B
        ⟨.fst .id, trivial⟩ hj⟩
    exact sch89_class_subset_bp hfst ⟨k, hk⟩

end PNP.Sch89
