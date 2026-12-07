/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the Apache-2.0 or MIT license as described in the file LICENSE.
-/

import PNP.BBF98ParityOracleAndGF2PolyCore

/-!
# Beigel–Buhrman–Fortnow (1998): `𝔽₂` Chevalley–Warning, Parity Closure, and Oracle Construction

This module implements the core algebraic and oracle-construction machinery of Beigel, Buhrman,
and Fortnow (1998, STOC 1998, pp. 203–208, `doi:10.1145/276698.276737`):

1. **Elementary `𝔽₂` Chevalley–Warning Non-Zero Root Engine** (`gf2_chevalley_warning_even_roots`,
   `gf2_chevalley_warning_nonzero_root`): for any list of multilinear `GF(2)` polynomials
   `P₁, …, Pₖ` on `M` Boolean variables with `∑ᵢ deg(Pᵢ) < M`, the set of inputs `x : Fin M → Bool`
   matching `zeroVec` on every `Pᵢ` has even cardinality, yielding a non-zero root `x* ≠ zeroVec`.
2. **Papadimitriou–Zachos Closure `⊕P^{⊕P^A} = ⊕P^A`** (`inParityP_parityP_eq_inParityP`):
   tape-replay correspondence (`runProgReplay_tape_split`, `runProgReplay_of_runProg`,
   `runProg_of_runProgReplay`) and parity-preserving witness multiplication.
3. **Inductive Parity-Closure Operator `closeParity`** (`closeParity_P_eq_ParityP`,
   `closeParity_gf2_degree_le_len`): places every `t`-step `⊕P^A` coding bit at length `> t²`,
   forcing `P^{closeParity W} = UP^{closeParity W} = ⊕P^{closeParity W}` for every witness oracle
   `W` while guaranteeing exact `GF(2)` degree `≤ |q|` over any patched witness block.
4. **Universal `EXP^A` Language & Stage-by-Stage Oracle `bbf98Oracle`** (`univEXP_complete`,
   `bbf98_P_eq_ParityP`, `bbf98_NP_eq_EXP`, `bbf98_P_ne_NP`): constructs the unconditional oracle
   `bbf98Oracle` satisfying `P^A = UP^A = ⊕P^A ∧ NP^A = EXP^A` and `P^A ≠ NP^A`.
-/

namespace PNP.BBF98

/-! ## Section 1: Elementary `𝔽₂` Chevalley–Warning Non-Zero Root Engine -/

/-- The all-false Boolean vector on `M` coordinates. -/
def zeroVec {M : Nat} : Fin M → Bool := fun _ => false

/-- Flips coordinate `j` of a Boolean vector `x : Fin M → Bool`. -/
def flipCoord {M : Nat} (j : Fin M) (x : Fin M → Bool) : Fin M → Bool :=
  Function.update x j (!x j)

/-- `flipCoord j` is an involution on `Fin M → Bool`. -/
theorem flipCoord_involutive {M : Nat} (j : Fin M) (x : Fin M → Bool) :
    flipCoord j (flipCoord j x) = x := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [flipCoord]
  · simp [flipCoord, hi]

/-- `flipCoord j` has no fixed points. -/
theorem flipCoord_ne {M : Nat} (j : Fin M) (x : Fin M → Bool) :
    flipCoord j x ≠ x := by
  intro h
  have hj := congrFun h j
  simp only [flipCoord, Function.update_self] at hj
  cases hx : x j <;> simp [hx] at hj

/-- Flipping a coordinate outside monomial `m` preserves `evalMono m`. -/
theorem evalMono_flipCoord_of_not_mem {M : Nat} {m : Finset (Fin M)} {j : Fin M}
    (hj : j ∉ m) (x : Fin M → Bool) :
    evalMono m (flipCoord j x) = evalMono m x := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalMono, decide_eq_true_eq]
  constructor
  · intro h i hi
    have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    have := h i hi
    simpa [flipCoord, hne] using this
  · intro h i hi
    have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    simpa [flipCoord, hne] using h i hi

/-- Any finite set closed under a fixed-point-free involution has even cardinality. -/
theorem card_even_of_fixed_point_free_involution {α : Type} [DecidableEq α]
    (f : α → α) (hinv : ∀ a, f (f a) = a) (hne : ∀ a, f a ≠ a)
    (S : Finset α) (hclosed : ∀ a ∈ S, f a ∈ S) :
    S.card % 2 = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
      by_cases hneS : S.Nonempty
      · rcases hneS with ⟨a, ha⟩
        have hfa : f a ∈ S := hclosed a ha
        have hfa_ne : f a ≠ a := hne a
        let S' := (S.erase a).erase (f a)
        have hfa_mem_e : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hfa_ne, hfa⟩
        have hS'_ssub : S' ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · exact fun b hb => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
          · intro heq
            have : a ∈ S' := heq ▸ ha
            exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl
        have hS'_closed : ∀ b ∈ S', f b ∈ S' := by
          intro b hb
          have hb1 := Finset.mem_erase.mp hb
          have hb2 := Finset.mem_erase.mp hb1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed b hb2.2⟩⟩
          · intro hfb; apply hb2.1; rw [← hinv b, hfb, hinv a]
          · intro hfb; apply hb1.1; rw [← hinv b, hfb]
        have hcard_eq : S.card = S'.card + 2 := by
          have h1 := Finset.card_erase_add_one ha
          have h2 := Finset.card_erase_add_one hfa_mem_e
          dsimp only [S']; omega
        have hih := ih S' hS'_ssub hS'_closed
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hneS]; simp

/-- Every monomial of degree strictly less than `M` evaluates to `true` on an even number of
inputs in `Fin M → Bool`. -/
theorem gf2_monomial_sum_even_of_card_lt {M : Nat} (m : Finset (Fin M)) (hcard : m.card < M) :
    (Finset.univ.filter (fun x : Fin M → Bool => evalMono m x = true)).card % 2 = 0 := by
  have hex : ∃ j : Fin M, j ∉ m := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin M)) ⊆ m := fun j _ => hall j
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  rcases hex with ⟨j, hj⟩
  refine card_even_of_fixed_point_free_involution (flipCoord j) (flipCoord_involutive j)
    (flipCoord_ne j) _ (fun x hx => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rw [evalMono_flipCoord_of_not_mem hj x, hx]

/-- Parity linearity of filtering under Boolean XOR:
`|{x ∈ S | P x ⊕ Q x}| ≡ |{x ∈ S | P x}| + |{x ∈ S | Q x}| (mod 2)`. -/
theorem card_filter_xor_mod_two {α : Type} [DecidableEq α] (S : Finset α) (P Q : α → Bool) :
    (S.filter (fun x => Bool.xor (P x) (Q x) = true)).card % 2 =
      ((S.filter (fun x => P x = true)).card + (S.filter (fun x => Q x = true)).card) % 2 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.filter_insert]
      have hna1 : a ∉ s.filter (fun x => Bool.xor (P x) (Q x) = true) :=
        fun h => ha (Finset.mem_filter.mp h).1
      have hna2 : a ∉ s.filter (fun x => P x = true) :=
        fun h => ha (Finset.mem_filter.mp h).1
      have hna3 : a ∉ s.filter (fun x => Q x = true) :=
        fun h => ha (Finset.mem_filter.mp h).1
      cases hPa : P a <;> cases hQa : Q a
      · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte,
          Finset.card_insert_of_notMem hna1, Finset.card_insert_of_notMem hna3]; omega
      · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte,
          Finset.card_insert_of_notMem hna1, Finset.card_insert_of_notMem hna2]; omega
      · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte,
          Finset.card_insert_of_notMem hna2, Finset.card_insert_of_notMem hna3]; omega

/-- Every multilinear `GF(2)` polynomial of degree strictly less than `M` has an even number of
inputs in `Fin M → Bool` where it evaluates to `true`. -/
theorem gf2_poly_sum_even_of_deg_lt {M : Nat} (p : GF2Poly M) (hdeg : degPoly p < M) :
    (Finset.univ.filter (fun x : Fin M → Bool => evalPoly p x = true)).card % 2 = 0 := by
  induction p with
  | nil => simp [evalPoly]
  | cons m rest ih =>
      have hm_lt : m.card < M := lt_of_le_of_lt (card_le_degPoly (by simp)) hdeg
      have hrest_lt : degPoly rest < M := by
        have hle : degPoly rest ≤ degPoly (m :: rest) := by
          conv_rhs => rw [degPoly, List.foldl_cons, Nat.zero_max, foldl_max_init]
          exact le_max_right _ _
        exact lt_of_le_of_lt hle hdeg
      have hfilt : Finset.univ.filter (fun x : Fin M → Bool => evalPoly (m :: rest) x = true) =
          Finset.univ.filter (fun x : Fin M → Bool => Bool.xor (evalMono m x) (evalPoly rest x) = true) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [evalPoly, List.foldl_cons, Bool.false_xor, foldl_xor_init]; rfl
      rw [hfilt, card_filter_xor_mod_two]
      have h1 := gf2_monomial_sum_even_of_card_lt m hm_lt
      have h2 := ih hrest_lt
      omega

/-- Agreement indicator polynomial `∏_{P ∈ ps} (1 ⊕ P(0) ⊕ P(x))` over `GF(2)`: evaluates to
`true` on `x` iff every polynomial `P ∈ ps` agrees with its value at `zeroVec`. -/
def agreeIndicator {M : Nat} : List (GF2Poly M) → GF2Poly M
  | [] => polyOne
  | P :: rest => polyMul (polyAdd (polyConst (!evalPoly P zeroVec)) P) (agreeIndicator rest)

/-- Total degree of `agreeIndicator ps` is at most the sum of the degrees in `ps`. -/
theorem degPoly_agreeIndicator_le {M : Nat} (ps : List (GF2Poly M)) :
    degPoly (agreeIndicator ps) ≤ (ps.map degPoly).sum := by
  induction ps with
  | nil => simp [agreeIndicator, polyOne, degPoly]
  | cons P rest ih =>
      simp only [agreeIndicator, List.map_cons, List.sum_cons]
      have h1 := degPoly_polyMul_le (polyAdd (polyConst (!evalPoly P zeroVec)) P) (agreeIndicator rest)
      rw [degPoly_polyAdd, degPoly_polyConst, Nat.zero_max] at h1
      exact le_trans h1 (Nat.add_le_add_left ih (degPoly P))

/-- `agreeIndicator ps` evaluates to `true` on `x` iff `∀ P ∈ ps, evalPoly P x = evalPoly P zeroVec`. -/
theorem evalPoly_agreeIndicator {M : Nat} (ps : List (GF2Poly M)) (x : Fin M → Bool) :
    evalPoly (agreeIndicator ps) x = true ↔ ∀ P ∈ ps, evalPoly P x = evalPoly P zeroVec := by
  induction ps with
  | nil => simp [agreeIndicator, polyOne, evalPoly, evalMono]
  | cons P rest ih =>
      simp only [agreeIndicator, evalPoly_polyMul, evalPoly_polyAdd, evalPoly_polyConst,
        Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]
      have hxor : Bool.xor (!evalPoly P zeroVec) (evalPoly P x) = true ↔
          evalPoly P x = evalPoly P zeroVec := by
        cases evalPoly P zeroVec <;> cases evalPoly P x <;> decide
      rw [hxor]

/-- **Elementary `𝔽₂` Chevalley–Warning Parity Theorem.**
For any list `ps` of multilinear `GF(2)` polynomials on `M` variables whose degree sum is strictly
less than `M`, the number of assignments matching `zeroVec` on all `P ∈ ps` is even. -/
theorem gf2_chevalley_warning_even_roots {M : Nat} (ps : List (GF2Poly M))
    (hsum : (ps.map degPoly).sum < M) :
    (Finset.univ.filter (fun x : Fin M → Bool =>
      decide (∀ P ∈ ps, evalPoly P x = evalPoly P zeroVec) = true)).card % 2 = 0 := by
  have hdeg : degPoly (agreeIndicator ps) < M := lt_of_le_of_lt (degPoly_agreeIndicator_le ps) hsum
  have hfilt : Finset.univ.filter (fun x : Fin M → Bool =>
      decide (∀ P ∈ ps, evalPoly P x = evalPoly P zeroVec) = true) =
      Finset.univ.filter (fun x : Fin M → Bool => evalPoly (agreeIndicator ps) x = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      evalPoly_agreeIndicator]
  rw [hfilt]
  exact gf2_poly_sum_even_of_deg_lt (agreeIndicator ps) hdeg

/-- **Elementary `𝔽₂` Chevalley–Warning Non-Zero Root Theorem.**
Whenever `∑_{P ∈ ps} deg(P) < M`, there exists a non-zero Boolean vector `x* ≠ zeroVec` on which
every polynomial `P ∈ ps` takes the exact same value as at `zeroVec`. -/
theorem gf2_chevalley_warning_nonzero_root {M : Nat} (ps : List (GF2Poly M))
    (hsum : (ps.map degPoly).sum < M) :
    ∃ x : Fin M → Bool, x ≠ zeroVec ∧ ∀ P ∈ ps, evalPoly P x = evalPoly P zeroVec := by
  let S := Finset.univ.filter (fun x : Fin M → Bool =>
    decide (∀ P ∈ ps, evalPoly P x = evalPoly P zeroVec) = true)
  have heven : S.card % 2 = 0 := gf2_chevalley_warning_even_roots ps hsum
  have h0mem : zeroVec ∈ S := by
    simp [S]
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨zeroVec, h0mem⟩
  have hge2 : 2 ≤ S.card := by omega
  have herase_pos : 0 < (S.erase zeroVec).card := by
    have := Finset.card_erase_add_one h0mem; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp herase_pos
  rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hxS
  exact ⟨x, hne, hxS⟩

/-! ## Section 2: Tape-Replay Correspondence and Papadimitriou–Zachos Closure `⊕P^{⊕P^A} = ⊕P^A` -/

/-- Tape decomposition of `runProgReplay`: `tape = used ++ r.state` with `used.length = r.queries.length`. -/
theorem runProgReplay_tape_split (tape : Word) (fuel : Nat) (p : OracleProg) (x : Word) :
    let r := runProgReplay tape fuel p x
    ∃ used : Word, used.length = r.queries.length ∧ tape = used ++ r.state := by
  induction fuel using Nat.strong_induction_on generalizing tape p x with
  | h fuel ih =>
      cases fuel with
      | zero => exact ⟨[], by simp [runProgReplay, runProgGen], by simp [runProgReplay, runProgGen]⟩
      | succ f' =>
          cases p with
          | prim op | replay => simp only [runProgReplay, runProgGen]; split <;> exact ⟨[], rfl, rfl⟩
          | query =>
              simp only [runProgReplay, runProgGen]; split
              · cases tape with
                | nil => exact ⟨[], rfl, rfl⟩
                | cons a tl => exact ⟨[a], rfl, rfl⟩
              · exact ⟨[], rfl, rfl⟩
          | seq p₁ p₂ =>
              simp only [runProgReplay, runProgGen]
              obtain ⟨u₁, hl1, ht1⟩ := ih f' (by omega) tape p₁ x
              cases ho₁ : (runProgGen tapeResp tape f' p₁ x).out with
              | none => exact ⟨u₁, hl1, ht1⟩
              | some y =>
                  obtain ⟨u₂, hl2, ht2⟩ := ih (f' - (runProgGen tapeResp tape f' p₁ x).steps) (by omega)
                    (runProgGen tapeResp tape f' p₁ x).state p₂ y
                  exact ⟨u₁ ++ u₂, by simp [runProgReplay] at hl1 hl2 ⊢; omega,
                    by simp [runProgReplay] at ht1 ht2 ⊢; rw [← ht2, ← ht1]⟩
          | pair p₁ p₂ =>
              simp only [runProgReplay, runProgGen]
              obtain ⟨u₁, hl1, ht1⟩ := ih f' (by omega) tape p₁ x
              cases ho₁ : (runProgGen tapeResp tape f' p₁ x).out with
              | none => exact ⟨u₁, hl1, ht1⟩
              | some y₁ =>
                  obtain ⟨u₂, hl2, ht2⟩ := ih (f' - (runProgGen tapeResp tape f' p₁ x).steps) (by omega)
                    (runProgGen tapeResp tape f' p₁ x).state p₂ x
                  exact ⟨u₁ ++ u₂, by simp [runProgReplay] at hl1 hl2 ⊢; omega,
                    by simp [runProgReplay] at ht1 ht2 ⊢; rw [← ht2, ← ht1]⟩
          | ite pc pt pe =>
              simp only [runProgReplay, runProgGen]
              obtain ⟨u₁, hl1, ht1⟩ := ih f' (by omega) tape pc x
              cases ho₁ : (runProgGen tapeResp tape f' pc x).out with
              | none => exact ⟨u₁, hl1, ht1⟩
              | some yc =>
                  obtain ⟨u₂, hl2, ht2⟩ := ih (f' - (runProgGen tapeResp tape f' pc x).steps) (by omega)
                    (runProgGen tapeResp tape f' pc x).state (if headBit yc then pt else pe) x
                  exact ⟨u₁ ++ u₂, by simp [runProgReplay] at hl1 hl2 ⊢; omega,
                    by simp [runProgReplay] at ht1 ht2 ⊢; rw [← ht2, ← ht1]⟩
          | loop body =>
              simp only [runProgReplay, runProgGen]
              obtain ⟨u₁, hl1, ht1⟩ := ih f' (by omega) tape body x
              cases ho₁ : (runProgGen tapeResp tape f' body x).out with
              | none => exact ⟨u₁, hl1, ht1⟩
              | some y₁ =>
                  dsimp only; split
                  · exact ⟨u₁, hl1, ht1⟩
                  · dsimp only
                    obtain ⟨u₂, hl2, ht2⟩ := ih (f' - (runProgGen tapeResp tape f' body x).steps)
                      (by omega) (runProgGen tapeResp tape f' body x).state (.loop body) (sndWord y₁)
                    exact ⟨u₁ ++ u₂, by simp [runProgReplay] at hl1 hl2 ⊢; omega,
                      by simp [runProgReplay] at ht1 ht2 ⊢; rw [← ht2, ← ht1]⟩
          | sim =>
              simp only [runProgReplay, runProgGen]; split
              · rename_i hbl
                exact ih (bitsToNat (sndWord (sndWord x))) (by omega) tape _ _
              · exact ⟨[], rfl, rfl⟩

/-- Exact forward correspondence between `runProg` and `runProgReplay`: supplying
`(runProg A fuel p x).queries.map A ++ rest` reproduces the exact output, steps, queries, and
leaves `rest` intact. -/
theorem runProgReplay_of_runProg (A : Oracle) (fuel : Nat) (p : OracleProg) (x : Word)
    (rest : Word) :
    let r := runProg A fuel p x
    runProgReplay (r.queries.map A ++ rest) fuel p x = ⟨r.out, r.steps, r.queries, rest⟩ := by
  induction fuel using Nat.strong_induction_on generalizing p x rest with
  | h fuel ih =>
      cases fuel with
      | zero => simp [runProg, runProgReplay, runProgGen]
      | succ f' =>
          cases p with
          | prim op | replay =>
              simp only [runProg, runProgReplay, runProgGen]; split <;> rfl
          | query =>
              simp only [runProg, runProgReplay, runProgGen]; split <;> simp [tapeResp]
          | seq p₁ p₂ =>
              simp only [runProg, runProgReplay, runProgGen]
              cases ho₁ : (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).out with
              | none =>
                  have h1 := ih f' (by omega) p₁ x rest
                  simp only [runProg, runProgReplay] at h1
                  rw [h1, ho₁]
              | some y =>
                  have h1 := ih f' (by omega) p₁ x
                    ((runProgGen (fun _ q => some (A q, ())) ()
                      (f' - (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).steps) p₂ y).queries.map A ++ rest)
                  have h2 := ih (f' - (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).steps)
                    (by omega) p₂ y rest
                  simp only [runProg, runProgReplay] at h1 h2
                  simp only [List.map_append, List.append_assoc]
                  rw [h1, ho₁]; simp only; rw [h2]
          | pair p₁ p₂ =>
              simp only [runProg, runProgReplay, runProgGen]
              cases ho₁ : (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).out with
              | none =>
                  have h1 := ih f' (by omega) p₁ x rest
                  simp only [runProg, runProgReplay] at h1; rw [h1, ho₁]
              | some y₁ =>
                  have h1 := ih f' (by omega) p₁ x
                    ((runProgGen (fun _ q => some (A q, ())) ()
                      (f' - (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).steps) p₂ x).queries.map A ++ rest)
                  have h2 := ih (f' - (runProgGen (fun _ q => some (A q, ())) () f' p₁ x).steps)
                    (by omega) p₂ x rest
                  simp only [runProg, runProgReplay] at h1 h2
                  simp only [List.map_append, List.append_assoc]
                  rw [h1, ho₁]; simp only; rw [h2]
          | ite pc pt pe =>
              simp only [runProg, runProgReplay, runProgGen]
              cases hoc : (runProgGen (fun _ q => some (A q, ())) () f' pc x).out with
              | none =>
                  have h1 := ih f' (by omega) pc x rest
                  simp only [runProg, runProgReplay] at h1; rw [h1, hoc]
              | some yc =>
                  have h1 := ih f' (by omega) pc x
                    ((runProgGen (fun _ q => some (A q, ())) ()
                      (f' - (runProgGen (fun _ q => some (A q, ())) () f' pc x).steps)
                      (if headBit yc then pt else pe) x).queries.map A ++ rest)
                  have h2 := ih (f' - (runProgGen (fun _ q => some (A q, ())) () f' pc x).steps)
                    (by omega) (if headBit yc then pt else pe) x rest
                  simp only [runProg, runProgReplay] at h1 h2
                  simp only [List.map_append, List.append_assoc]
                  rw [h1, hoc]; simp only; rw [h2]
          | loop body =>
              simp only [runProg, runProgReplay, runProgGen]
              cases ho₁ : (runProgGen (fun _ q => some (A q, ())) () f' body x).out with
              | none =>
                  have h1 := ih f' (by omega) body x rest
                  simp only [runProg, runProgReplay] at h1; rw [h1, ho₁]
              | some y₁ =>
                  by_cases hf : headBit (fstWord y₁) = true
                  · have h1 := ih f' (by omega) body x rest
                    simp only [runProg, runProgReplay] at h1
                    simp only [hf, ↓reduceIte]; rw [h1, ho₁]; simp [hf]
                  · have hff : headBit (fstWord y₁) = false := Bool.eq_false_iff.mpr hf
                    have h1 := ih f' (by omega) body x
                      ((runProgGen (fun _ q => some (A q, ())) ()
                        (f' - (runProgGen (fun _ q => some (A q, ())) () f' body x).steps)
                        (.loop body) (sndWord y₁)).queries.map A ++ rest)
                    have h2 := ih (f' - (runProgGen (fun _ q => some (A q, ())) () f' body x).steps)
                      (by omega) (.loop body) (sndWord y₁) rest
                    simp only [runProg, runProgReplay] at h1 h2
                    simp only [hff, Bool.false_eq_true, ↓reduceIte, List.map_append, List.append_assoc]
                    rw [h1, ho₁]; simp [hff, h2]
          | sim =>
              simp only [runProg, runProgReplay, runProgGen]
              by_cases hbl : bitsToNat (sndWord (sndWord x)) ≤ f'
              · simp only [hbl, ↓reduceIte]
                have h1 := ih (bitsToNat (sndWord (sndWord x))) (by omega)
                  (decodeProg (fstWord x).length) (fstWord (sndWord x)) rest
                simp only [runProg, runProgReplay] at h1; rw [h1]
              · simp [hbl]

/-- Exact backward correspondence between `runProgReplay` and `runProg`: if `tape` starts with the
true answers `r.queries.map A` followed by `r.state`, and `tape.length ≥ fuel`, then `runProg A`
produces the identical output, steps, and queries. -/
theorem runProg_of_runProgReplay (A : Oracle) (tape : Word) (fuel : Nat) (p : OracleProg) (x : Word)
    (htape : tape = (runProgReplay tape fuel p x).queries.map A ++ (runProgReplay tape fuel p x).state)
    (hlen : fuel ≤ tape.length) :
    let r := runProgReplay tape fuel p x
    runProg A fuel p x = ⟨r.out, r.steps, r.queries, ()⟩ := by
  induction fuel using Nat.strong_induction_on generalizing tape p x with
  | h fuel ih =>
      cases fuel with
      | zero => simp [runProg, runProgReplay, runProgGen]
      | succ f' =>
          have hsub_len : ∀ (t : Word) (k : Nat) (q : OracleProg) (u : Word),
              k ≤ t.length → (runProgReplay t k q u).queries.length ≤ (runProgReplay t k q u).steps →
              (runProgReplay t k q u).steps ≤ k →
              k - (runProgReplay t k q u).steps ≤ (runProgReplay t k q u).state.length := by
            intro t k q u hk hql hks
            obtain ⟨used, hu, hsp⟩ := runProgReplay_tape_split t k q u
            have : t.length = used.length + (runProgReplay t k q u).state.length := by
              rw [← List.length_append, ← hsp]
            omega
          -- Helper for splitting `tape = (qs₁ ++ qs₂).map A ++ rem` using `runProgReplay_tape_split`:
          have hsplit : ∀ (t₁ t₂ : Word) (k₁ k₂ : Nat) (q₁ q₂ : OracleProg) (u₁ u₂ : Word),
              t₂ = (runProgReplay t₁ k₁ q₁ u₁).state →
              t₁ = ((runProgReplay t₁ k₁ q₁ u₁).queries ++ (runProgReplay t₂ k₂ q₂ u₂).queries).map A ++
                (runProgReplay t₂ k₂ q₂ u₂).state →
              t₁ = (runProgReplay t₁ k₁ q₁ u₁).queries.map A ++ t₂ ∧
              t₂ = (runProgReplay t₂ k₂ q₂ u₂).queries.map A ++ (runProgReplay t₂ k₂ q₂ u₂).state := by
            intro t₁ t₂ k₁ k₂ q₁ q₂ u₁ u₂ ht2 hfull
            obtain ⟨us₁, hl₁, hs₁⟩ := runProgReplay_tape_split t₁ k₁ q₁ u₁
            obtain ⟨us₂, hl₂, hs₂⟩ := runProgReplay_tape_split t₂ k₂ q₂ u₂
            rw [← ht2] at hs₁
            have hcat : (runProgReplay t₁ k₁ q₁ u₁).queries.map A ++
                ((runProgReplay t₂ k₂ q₂ u₂).queries.map A ++ (runProgReplay t₂ k₂ q₂ u₂).state) =
                us₁ ++ (us₂ ++ (runProgReplay t₂ k₂ q₂ u₂).state) := by
              simpa [List.map_append, List.append_assoc] using hfull.symm.trans (hs₁.trans (congrArg (us₁ ++ ·) hs₂))
            have ⟨heq₁, htail⟩ := List.append_inj hcat (by simp [hl₁])
            have ht2_eq : t₂ = (runProgReplay t₂ k₂ q₂ u₂).queries.map A ++ (runProgReplay t₂ k₂ q₂ u₂).state :=
              hs₂.trans htail.symm
            exact ⟨hs₁.trans (congrArg (· ++ t₂) heq₁.symm), ht2_eq⟩
          cases p with
          | prim op | replay =>
              simp only [runProg, runProgReplay, runProgGen]; split <;> rfl
          | query =>
              simp only [runProg, runProgReplay, runProgGen] at htape ⊢; split
              · rename_i hc
                cases tape with
                | nil => simp at hlen
                | cons a tl =>
                    simp only [hc, ↓reduceIte, tapeResp, List.map_cons, List.map_nil,
                      List.cons_append, List.nil_append, List.cons.injEq] at htape
                    simp [tapeResp, htape.1]
              · rfl
          | seq p₁ p₂ =>
              have hb1 := runProgGen_bounded tapeResp tape f' p₁ x
              simp only [runProg, runProgReplay, runProgGen] at htape ⊢
              cases ho₁ : (runProgGen tapeResp tape f' p₁ x).out with
              | none =>
                  simp only [ho₁] at htape
                  have h1 := ih f' (by omega) tape p₁ x htape (by omega)
                  simp only [runProg, runProgReplay] at h1; rw [h1, ho₁]
              | some y =>
                  simp only [ho₁] at htape
                  obtain ⟨ht1, ht2⟩ := hsplit tape _ f' (f' - (runProgGen tapeResp tape f' p₁ x).steps)
                    p₁ p₂ x y rfl htape
                  have h1 := ih f' (by omega) tape p₁ x ht1 (by omega)
                  have hlen2 : f' - (runProgGen tapeResp tape f' p₁ x).steps ≤
                      (runProgGen tapeResp tape f' p₁ x).state.length :=
                    hsub_len tape f' p₁ x (by omega) hb1.2.1 hb1.1
                  have h2 := ih (f' - _) (by omega) _ p₂ y ht2 hlen2
                  simp only [runProg, runProgReplay] at h1 h2; rw [h1, ho₁]; simp only; rw [h2]
          | pair p₁ p₂ =>
              have hb1 := runProgGen_bounded tapeResp tape f' p₁ x
              simp only [runProg, runProgReplay, runProgGen] at htape ⊢
              cases ho₁ : (runProgGen tapeResp tape f' p₁ x).out with
              | none =>
                  simp only [ho₁] at htape
                  have h1 := ih f' (by omega) tape p₁ x htape (by omega)
                  simp only [runProg, runProgReplay] at h1; rw [h1, ho₁]
              | some y₁ =>
                  simp only [ho₁] at htape
                  obtain ⟨ht1, ht2⟩ := hsplit tape _ f' (f' - (runProgGen tapeResp tape f' p₁ x).steps)
                    p₁ p₂ x x rfl htape
                  have h1 := ih f' (by omega) tape p₁ x ht1 (by omega)
                  have hlen2 := hsub_len tape f' p₁ x (by omega) hb1.2.1 hb1.1
                  have h2 := ih (f' - _) (by omega) _ p₂ x ht2 hlen2
                  simp only [runProg, runProgReplay] at h1 h2; rw [h1, ho₁]; simp only; rw [h2]
          | ite pc pt pe =>
              have hb1 := runProgGen_bounded tapeResp tape f' pc x
              simp only [runProg, runProgReplay, runProgGen] at htape ⊢
              cases hoc : (runProgGen tapeResp tape f' pc x).out with
              | none =>
                  simp only [hoc] at htape
                  have h1 := ih f' (by omega) tape pc x htape (by omega)
                  simp only [runProg, runProgReplay] at h1; rw [h1, hoc]
              | some yc =>
                  simp only [hoc] at htape
                  obtain ⟨ht1, ht2⟩ := hsplit tape _ f' (f' - (runProgGen tapeResp tape f' pc x).steps)
                    pc (if headBit yc then pt else pe) x x rfl htape
                  have h1 := ih f' (by omega) tape pc x ht1 (by omega)
                  have hlen2 := hsub_len tape f' pc x (by omega) hb1.2.1 hb1.1
                  have h2 := ih (f' - _) (by omega) _ _ x ht2 hlen2
                  simp only [runProg, runProgReplay] at h1 h2; rw [h1, hoc]; simp only; rw [h2]
          | loop body =>
              have hb1 := runProgGen_bounded tapeResp tape f' body x
              simp only [runProg, runProgReplay, runProgGen] at htape ⊢
              cases ho₁ : (runProgGen tapeResp tape f' body x).out with
              | none =>
                  simp only [ho₁] at htape
                  have h1 := ih f' (by omega) tape body x htape (by omega)
                  simp only [runProg, runProgReplay] at h1; rw [h1, ho₁]
              | some y₁ =>
                  simp only [ho₁] at htape
                  by_cases hf : headBit (fstWord y₁) = true
                  · simp only [hf, ↓reduceIte] at htape ⊢
                    have h1 := ih f' (by omega) tape body x htape (by omega)
                    simp only [runProg, runProgReplay] at h1; rw [h1, ho₁]; simp [hf]
                  · have hff : headBit (fstWord y₁) = false := Bool.eq_false_iff.mpr hf
                    simp only [hff, Bool.false_eq_true, ↓reduceIte] at htape ⊢
                    obtain ⟨ht1, ht2⟩ := hsplit tape _ f' (f' - (runProgGen tapeResp tape f' body x).steps)
                      body (.loop body) x (sndWord y₁) rfl htape
                    have h1 := ih f' (by omega) tape body x ht1 (by omega)
                    have hlen2 := hsub_len tape f' body x (by omega) hb1.2.1 hb1.1
                    have h2 := ih (f' - _) (by omega) _ (.loop body) _ ht2 hlen2
                    simp only [runProg, runProgReplay] at h1 h2; rw [h1, ho₁]; simp [hff, h2]
          | sim =>
              simp only [runProg, runProgReplay, runProgGen] at htape ⊢; split
              · rename_i hbl; simp only [hbl, ↓reduceIte] at htape
                have h1 := ih _ (by omega) tape (decodeProg (fstWord x).length)
                  (fstWord (sndWord x)) htape (by omega)
                simp only [runProg, runProgReplay] at h1; rw [h1]
              · rfl



/-! ### Counting Helpers for Papadimitriou–Zachos Parity Multiplication -/

/-- Decomposes a filter count over `allWords (a + b)` into a sum over `a`-bit prefixes and
`b`-bit suffixes. -/
theorem count_allWords_append (a b : Nat) (Q : Word → Word → Bool) :
    ((allWords (a + b)).filter (fun w => Q (w.take a) (w.drop a))).length =
      ((allWords a).map (fun u => ((allWords b).filter (fun v => Q u v)).length)).sum := by
  induction a generalizing Q with
  | zero => simp [allWords]
  | succ a iha =>
      have hadd : a + 1 + b = (a + b) + 1 := by omega
      rw [hadd]
      simp only [allWords, List.filter_append, List.length_append, List.filter_map,
        List.length_map, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      exact congrArg₂ (· + ·) (iha (fun u v => Q (false :: u) v))
        (iha (fun u v => Q (true :: u) v))

/-- Exactly one word in `allWords n` equals the all-false word `List.replicate n false`. -/
theorem count_allWords_zeros (n : Nat) :
    ((allWords n).filter (fun w => w == List.replicate n false)).length = 1 := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
      simp only [allWords, List.replicate_succ, List.filter_append, List.length_append,
        List.filter_map, List.length_map, Function.comp_def]
      have hfalse : ((allWords n).filter (fun x => (false :: x) == (false :: List.replicate n false))).length = 1 := by
        simpa using ih
      have htrue : ((allWords n).filter (fun x => (true :: x) == (false :: List.replicate n false))).length = 0 := by
        have : (allWords n).filter (fun x => (true :: x) == (false :: List.replicate n false)) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro x _; simp
        rw [this]; rfl
      omega

/-- Checks `k` contiguous `s`-bit slots in `vs` against indexed slot predicates `P 0, …, P (k-1)`. -/
def checkSlots (s : Nat) (P : Nat → Word → Bool) : Nat → Word → Bool
  | 0, _ => true
  | k + 1, vs => P 0 (vs.take s) && checkSlots s (fun i => P (i + 1)) k (vs.drop s)

/-- Product counting lemma for `k` independent `s`-bit witness slots. -/
theorem count_allWords_checkSlots (k s : Nat) (P : Nat → Word → Bool) :
    ((allWords (k * s)).filter (checkSlots s P k)).length =
      ((List.range k).map (fun i => ((allWords s).filter (P i)).length)).prod := by
  induction k generalizing P with
  | zero => simp [allWords, checkSlots]
  | succ k ih =>
      have hmul : (k + 1) * s = s + k * s := by ring
      rw [hmul]
      have hsplit := count_allWords_append s (k * s)
        (fun u v => P 0 u && checkSlots s (fun i => P (i + 1)) k v)
      have heq : (allWords (s + k * s)).filter (checkSlots s P (k + 1)) =
          (allWords (s + k * s)).filter
            (fun w => P 0 (w.take s) && checkSlots s (fun i => P (i + 1)) k (w.drop s)) := by
        rfl
      rw [heq, hsplit]
      have hinner : ∀ u : Word,
          ((allWords (k * s)).filter (fun v => P 0 u && checkSlots s (fun i => P (i + 1)) k v)).length =
            if P 0 u then ((allWords (k * s)).filter (checkSlots s (fun i => P (i + 1)) k)).length else 0 := by
        intro u
        cases hPu : P 0 u with
        | true => simp
        | false => simp
      have hsum_const : ∀ (l : List Word) (c : Nat),
          (l.map (fun u => if P 0 u then c else 0)).sum = (l.filter (P 0)).length * c := by
        intro l c
        induction l with
        | nil => simp
        | cons u us ihu =>
            cases hPu : P 0 u
            · simp [hPu, ihu]
            · simp [hPu, ihu]; ring
      have hmap : (allWords s).map
          (fun u => ((allWords (k * s)).filter (fun v => P 0 u && checkSlots s (fun i => P (i + 1)) k v)).length) =
          (allWords s).map
            (fun u => if P 0 u then ((allWords (k * s)).filter (checkSlots s (fun i => P (i + 1)) k)).length else 0) :=
        List.map_congr_left (fun u _ => hinner u)
      rw [hmap, hsum_const, ih (fun i => P (i + 1))]
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
      rfl

/-- Length bound on `packWords qs` when every word in `qs` has length `< B`. -/
theorem packWords_length_le (qs : List Word) (B : Nat) (hB : ∀ q ∈ qs, q.length < B) :
    (packWords qs).length ≤ qs.length * (2 * B + 2) := by
  induction qs with
  | nil => simp [packWords]
  | cons q rest ih =>
      have hq : q.length < B := hB q (by simp)
      have hr := ih (fun u hu => hB u (by simp [hu]))
      simp only [packWords, pairWord_length, List.length_cons]
      have : (rest.length + 1) * (2 * B + 2) = rest.length * (2 * B + 2) + (2 * B + 2) := by ring
      omega

/-- Single-slot parity-verification predicate for query `(q, a)` with slot width `s` (`1 + mB ≤ s`):
if `a = true`, accepts iff `v = false :: u` with padding `u.drop mB = 0` and `pB` accepts `(q, u.take mB)`;
if `a = false`, additionally accepts the single dummy witness `v = true :: 0^(s-1)`. -/
def pzSlotPred (A : Oracle) (pB : OracleProg) (tB mB _s : Nat) (q : Word) (a : Bool) (v : Word) : Bool :=
  let b := headBit v
  let u := v.tail
  let u1 := u.take mB
  let u2 := u.drop mB
  let padZero := u2 == List.replicate u2.length false
  let uZero := u == List.replicate u.length false
  let pBacc := (runProg A tB pB (pairWord q u1)).accepts
  if a then (!b && padZero && pBacc)
  else ((b && uZero) || (!b && padZero && pBacc))

/-- Exact witness count of `pzSlotPred` over all `s`-bit slots (`1 + mB ≤ s`):
equals `acceptWitnessCount` when `a = true` and `1 + acceptWitnessCount` when `a = false`. -/
theorem count_pzSlotPred (A : Oracle) (pB : OracleProg) (tB mB s : Nat) (hs : 1 + mB ≤ s)
    (q : Word) (a : Bool) :
    ((allWords s).filter (pzSlotPred A pB tB mB s q a)).length =
      (if a then 0 else 1) + acceptWitnessCount A pB q mB tB := by
  obtain ⟨r, rfl⟩ : ∃ r, s = 1 + (mB + r) := ⟨s - (1 + mB), by omega⟩
  have h1 : (allWords (1 + (mB + r))).filter (pzSlotPred A pB tB mB (1 + (mB + r)) q a) =
      ((allWords (mB + r)).map (false :: ·)).filter (pzSlotPred A pB tB mB (1 + (mB + r)) q a) ++
      ((allWords (mB + r)).map (true :: ·)).filter (pzSlotPred A pB tB mB (1 + (mB + r)) q a) := by
    have hadd : 1 + (mB + r) = (mB + r) + 1 := by omega
    rw [hadd]; simp [allWords, List.filter_append]
  rw [h1, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
  -- Count `false :: u` branch (identical for `a = true` and `a = false`):
  have hFalse : ((allWords (mB + r)).filter
      (pzSlotPred A pB tB mB (1 + (mB + r)) q a ∘ (false :: ·))).length =
      acceptWitnessCount A pB q mB tB := by
    have hfilt : (allWords (mB + r)).filter (pzSlotPred A pB tB mB (1 + (mB + r)) q a ∘ (false :: ·)) =
        (allWords (mB + r)).filter (fun u =>
          ((runProg A tB pB (pairWord q (u.take mB))).accepts) &&
            (u.drop mB == List.replicate r false)) := by
      apply List.filter_congr
      intro u hu
      have hlen : u.length = mB + r := (mem_allWords _ _).mp hu
      have hdl : (u.drop mB).length = r := by simp [List.length_drop, hlen]
      cases a <;> simp [pzSlotPred, headBit, hdl, Bool.and_comm]
    rw [hfilt, count_allWords_append mB r
      (fun u1 u2 => (runProg A tB pB (pairWord q u1)).accepts && (u2 == List.replicate r false))]
    have hinner : ∀ u1 : Word,
        ((allWords r).filter (fun u2 =>
          (runProg A tB pB (pairWord q u1)).accepts && (u2 == List.replicate r false))).length =
          if (runProg A tB pB (pairWord q u1)).accepts then 1 else 0 := by
      intro u1
      cases hacc : (runProg A tB pB (pairWord q u1)).accepts with
      | true => simpa using count_allWords_zeros r
      | false => simp
    have hmap : (allWords mB).map (fun u1 => ((allWords r).filter (fun u2 =>
          (runProg A tB pB (pairWord q u1)).accepts && (u2 == List.replicate r false))).length) =
        (allWords mB).map (fun u1 => if (runProg A tB pB (pairWord q u1)).accepts then 1 else 0) :=
      List.map_congr_left (fun u1 _ => hinner u1)
    rw [hmap]
    unfold acceptWitnessCount
    generalize allWords mB = l
    induction l with
    | nil => simp
    | cons u us ih =>
        cases hacc : (runProg A tB pB (pairWord q u)).accepts
        · simp [hacc, ih]
        · simp [hacc, ih]; omega
  -- Count `true :: u` branch (`0` if `a = true`, `1` if `a = false`):
  have hTrue : ((allWords (mB + r)).filter
      (pzSlotPred A pB tB mB (1 + (mB + r)) q a ∘ (true :: ·))).length =
      if a then 0 else 1 := by
    cases a with
    | true =>
        have : (allWords (mB + r)).filter (pzSlotPred A pB tB mB (1 + (mB + r)) q true ∘ (true :: ·)) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro u _; simp [pzSlotPred, headBit]
        rw [this]; rfl
    | false =>
        have hfilt : (allWords (mB + r)).filter (pzSlotPred A pB tB mB (1 + (mB + r)) q false ∘ (true :: ·)) =
            (allWords (mB + r)).filter (fun u => u == List.replicate (mB + r) false) := by
          apply List.filter_congr
          intro u hu
          have hlen : u.length = mB + r := (mem_allWords _ _).mp hu
          simp [pzSlotPred, headBit, hlen]
        rw [hfilt, count_allWords_zeros (mB + r)]; rfl
  rw [hFalse, hTrue]; omega

/-- Main-branch checker for Papadimitriou–Zachos slot verification: runs `pB` on `(q, u₁)` and
verifies `!b ∧ (u₂ = 0*)` using `.ite` so `pB`'s output length incurs zero primitive cost. -/
def pzMainBranch (pB : OracleProg) (cwB dwB : Nat) : OracleProg :=
  let getSlotU : OracleProg := .prim .fst
  let r1 : OracleProg := .prim .snd
  let getQs : OracleProg := .seq r1 (.prim .fst)
  let r2 : OracleProg := .seq r1 (.prim .snd)
  let r3 : OracleProg := .seq r2 (.prim .snd)
  let getVs : OracleProg := .seq r3 (.prim .fst)
  let getQ : OracleProg := .seq getQs (.prim .fst)
  let getV : OracleProg := .seq (.pair getSlotU getVs) (.prim .takeUnary)
  let getNotB : OracleProg := .seq getV (.prim .notHead)
  let getU : OracleProg := .seq getV (.prim .tail)
  let getMB : OracleProg := .seq getQ (polyUnaryProg cwB dwB)
  let getU1 : OracleProg := .seq (.pair getMB getU) (.prim .takeUnary)
  let getU2 : OracleProg := .seq (.pair getMB getU) (.prim .dropUnary)
  let u2Zero : OracleProg := .seq (.pair getU2 (.seq getU2 (.prim .zerosOfLen))) (.prim .eqPair)
  let pBAcc : OracleProg := .seq (.pair getQ getU1) pB
  .ite pBAcc (.seq (.pair getNotB u2Zero) (.prim .andHead)) (constProg [false])

/-- Dummy-witness checker (`b = true ∧ u = 0*`) for Papadimitriou–Zachos `a = false` slots. -/
def pzDummyBranch : OracleProg :=
  let getSlotU : OracleProg := .prim .fst
  let r3 : OracleProg := .seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd)
  let getVs : OracleProg := .seq r3 (.prim .fst)
  let getV : OracleProg := .seq (.pair getSlotU getVs) (.prim .takeUnary)
  let getU : OracleProg := .seq getV (.prim .tail)
  let uZero : OracleProg := .seq (.pair getU (.seq getU (.prim .zerosOfLen))) (.prim .eqPair)
  .seq (.pair getV uZero) (.prim .andHead)

/-- Single-slot predicate program for Papadimitriou–Zachos verification. -/
def pzSlotOkProg (pB : OracleProg) (cwB dwB : Nat) : OracleProg :=
  let getTape : OracleProg := .seq (.seq (.prim .snd) (.prim .snd)) (.prim .fst)
  let mb := pzMainBranch pB cwB dwB
  .ite getTape mb (.ite pzDummyBranch (constProg [true]) mb)

/-- Done-branch output for Papadimitriou–Zachos loop (`qs = []`): checks `ok ∧ (vs = 0*)`. -/
def pzDoneOut : OracleProg :=
  let r3 : OracleProg := .seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd)
  let getVs : OracleProg := .seq r3 (.prim .fst)
  let getOk : OracleProg := .seq r3 (.prim .snd)
  let vsZero : OracleProg := .seq (.pair getVs (.seq getVs (.prim .zerosOfLen))) (.prim .eqPair)
  .pair (constProg [true]) (.seq (.pair getOk vsZero) (.prim .andHead))

/-- Loop body for Papadimitriou–Zachos slot verification.
State format: `pairWord slotU (pairWord qs (pairWord tape (pairWord vs [ok])))`. -/
def pzSlotLoopBody (pB : OracleProg) (cwB dwB : Nat) : OracleProg :=
  let getSlotU : OracleProg := .prim .fst
  let r1 : OracleProg := .prim .snd
  let getQs : OracleProg := .seq r1 (.prim .fst)
  let r2 : OracleProg := .seq r1 (.prim .snd)
  let getTape : OracleProg := .seq r2 (.prim .fst)
  let r3 : OracleProg := .seq r2 (.prim .snd)
  let getVs : OracleProg := .seq r3 (.prim .fst)
  let getOk : OracleProg := .seq r3 (.prim .snd)
  let qsEmpty : OracleProg := .seq (.pair getQs (constProg [])) (.prim .eqPair)
  let getQsNext : OracleProg := .seq getQs (.prim .snd)
  let getTapeNext : OracleProg := .seq getTape (.prim .tail)
  let getVsNext : OracleProg := .seq (.pair getSlotU getVs) (.prim .dropUnary)
  let nextOk : OracleProg := .seq (.pair getOk (pzSlotOkProg pB cwB dwB)) (.prim .andHead)
  let nextSt : OracleProg := .pair getSlotU (.pair getQsNext (.pair getTapeNext (.pair getVsNext nextOk)))
  .ite qsEmpty pzDoneOut (.pair (constProg [false]) nextSt)

/-- Helper: parity of a list product of natural numbers is `1` iff every element is odd. -/
theorem list_prod_mod_two (l : List Nat) :
    l.prod % 2 = if ∀ a ∈ l, a % 2 = 1 then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.prod_cons, List.mem_cons, forall_eq_or_imp]
      rw [Nat.mul_mod, ih]
      have ha := Nat.mod_two_eq_zero_or_one a
      by_cases hrest : ∀ b ∈ rest, b % 2 = 1
      · rcases ha with ha0 | ha1
        · simp [ha0]
        · rw [ha1, ite_eq_left_of_eq_true _ _ (eq_true hrest),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hrest⟩)]
      · rcases ha with ha0 | ha1
        · simp [ha0]
        · simp [hrest, ha1]

/-- Helper: modular sum of two functions matching modulo `2` at every element of a list. -/
theorem list_sum_mod_two_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a % 2 = g a % 2) :
    (l.map f).sum % 2 = (l.map g).sum % 2 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := h a (by simp)
      have hr := ih (fun b hb => h b (by simp [hb]))
      omega

/-- Checking `k` consecutive `s`-bit slots against all-zeros equals checking the full `k * s`-bit
word against `List.replicate (k * s) false`. -/
theorem checkSlots_zeros (s k : Nat) (remVs : Word) (hlen : remVs.length = k * s) :
    checkSlots s (fun _ v => v == List.replicate s false) k remVs =
      (remVs == List.replicate remVs.length false) := by
  induction k generalizing remVs with
  | zero =>
      have hnil : remVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hnil; rfl
  | succ k ih =>
      have hdrop_len : (remVs.drop s).length = k * s := by
        rw [List.length_drop, hlen]; have : (k + 1) * s = k * s + s := by ring
        omega
      simp only [checkSlots, ih (remVs.drop s) hdrop_len]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩
        rw [← List.take_append_drop s remVs, h1, h2, hdrop_len, ← List.replicate_add]
        congr 1; simp [List.length_replicate]
      · intro hall
        have hs_le : s ≤ remVs.length := by rw [hlen]; nlinarith
        have htake : remVs.take s = List.replicate s false := by
          rw [hall, List.take_replicate, Nat.min_eq_left hs_le]
        have hdrop : remVs.drop s = List.replicate (remVs.drop s).length false := by
          rw [hall, List.drop_replicate, List.length_replicate]
        exact ⟨htake, hdrop⟩

/-- Standalone polynomial-time execution specification for the Papadimitriou–Zachos slot loop
`.loop (pzSlotLoopBody pB cwB dwB)`. -/
theorem pzSlotLoop_eval (A : Oracle) (pB : OracleProg) (cwB dwB : Nat) (TB : Nat → Nat)
    (hTBp : PolyBound TB)
    (hBtot : ∀ q u, u.length = polyVal cwB dwB q.length →
      (runProg A (TB q.length) pB (pairWord q u)).out.isSome = true) :
    ∃ (cL dL : Nat), 1 ≤ cL ∧
      ∀ (sW tMax S : Nat) (k : Nat) (qs : List Word) (tp remVs : Word) (ok : Bool),
        qs.length ≤ k → k ≤ tMax →
        (∀ q ∈ qs, q.length < tMax ∧ 1 + polyVal cwB dwB q.length ≤ sW) →
        tp.length ≥ qs.length → tp.length ≤ tMax →
        remVs.length = k * sW →
        2 * sW + 4 * tMax * (2 * tMax + 2) + 4 * tMax + 4 * k * sW + 30 ≤ S →
        let stepB := 30 * polyVal cL dL S + 100
        let st := pairWord (unary sW) (pairWord (packWords qs) (pairWord tp (pairWord remVs [ok])))
        let pred : Nat → Word → Bool := fun i v =>
          match qs[i]? with
          | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tp.getD i false) v
          | none => v == List.replicate sW false
        ∃ s qsOut, s ≤ (qs.length + 1) * (stepB + 1) ∧
          runProg A ((qs.length + 1) * (stepB + 1)) (.loop (pzSlotLoopBody pB cwB dwB)) st =
            ⟨some [ok && checkSlots sW pred k remVs], s, qsOut, ()⟩ := by
  obtain ⟨cTB, dTB, _, hcTB⟩ := polyBound_exists_mono hTBp
  have lb_sU := polyQueryFree_prim .fst
  have lb_r1 := polyQueryFree_prim .snd
  have lb_qs := polyQueryFree_seq lb_r1 (polyQueryFree_prim .fst)
  have lb_r2 := polyQueryFree_seq lb_r1 (polyQueryFree_prim .snd)
  have lb_tp := polyQueryFree_seq lb_r2 (polyQueryFree_prim .fst)
  have lb_r3 := polyQueryFree_seq lb_r2 (polyQueryFree_prim .snd)
  have lb_vs := polyQueryFree_seq lb_r3 (polyQueryFree_prim .fst)
  have lb_ok := polyQueryFree_seq lb_r3 (polyQueryFree_prim .snd)
  have lb_empty := polyQueryFree_seq (polyQueryFree_pair lb_qs (polyQueryFree_prim (.constWord [])))
    (polyQueryFree_prim .eqPair)
  have lb_done := polyQueryFree_pair (polyQueryFree_prim (.constWord [true]))
    (polyQueryFree_seq (polyQueryFree_pair lb_ok
      (polyQueryFree_seq (polyQueryFree_pair lb_vs (polyQueryFree_seq lb_vs (polyQueryFree_prim .zerosOfLen)))
        (polyQueryFree_prim .eqPair))) (polyQueryFree_prim .andHead))
  have lb_q := polyQueryFree_seq lb_qs (polyQueryFree_prim .fst)
  have lb_qsN := polyQueryFree_seq lb_qs (polyQueryFree_prim .snd)
  have lb_tpN := polyQueryFree_seq lb_tp (polyQueryFree_prim .tail)
  have lb_v := polyQueryFree_seq (polyQueryFree_pair lb_sU lb_vs) (polyQueryFree_prim .takeUnary)
  have lb_vsN := polyQueryFree_seq (polyQueryFree_pair lb_sU lb_vs) (polyQueryFree_prim .dropUnary)
  have lb_notB := polyQueryFree_seq lb_v (polyQueryFree_prim .notHead)
  have lb_u := polyQueryFree_seq lb_v (polyQueryFree_prim .tail)
  have lb_mB := polyQueryFree_seq lb_q (polyQueryFree_polyUnaryProg cwB dwB)
  have lb_u1 := polyQueryFree_seq (polyQueryFree_pair lb_mB lb_u) (polyQueryFree_prim .takeUnary)
  have lb_u2 := polyQueryFree_seq (polyQueryFree_pair lb_mB lb_u) (polyQueryFree_prim .dropUnary)
  have lb_u2Z := polyQueryFree_seq (polyQueryFree_pair lb_u2
    (polyQueryFree_seq lb_u2 (polyQueryFree_prim .zerosOfLen))) (polyQueryFree_prim .eqPair)
  have lb_uZ := polyQueryFree_seq (polyQueryFree_pair lb_u
    (polyQueryFree_seq lb_u (polyQueryFree_prim .zerosOfLen))) (polyQueryFree_prim .eqPair)
  have lb_pBArg := polyQueryFree_pair lb_q lb_u1
  have lb_notBu2Z := polyQueryFree_seq (polyQueryFree_pair lb_notB lb_u2Z) (polyQueryFree_prim .andHead)
  have lb_dummy := polyQueryFree_seq (polyQueryFree_pair lb_v lb_uZ) (polyQueryFree_prim .andHead)
  rcases lb_empty with ⟨L1, _, hLP1, _, _, hLR1⟩
  rcases lb_done with ⟨L2, _, hLP2, _, _, hLR2⟩
  rcases lb_sU with ⟨L3, _, hLP3, _, _, hLR3⟩
  rcases lb_qsN with ⟨L4, _, hLP4, _, _, hLR4⟩
  rcases lb_tpN with ⟨L5, _, hLP5, _, _, hLR5⟩
  rcases lb_vsN with ⟨L6, _, hLP6, _, _, hLR6⟩
  rcases lb_ok with ⟨L7, _, hLP7, _, _, hLR7⟩
  rcases lb_tp with ⟨L8, _, hLP8, _, _, hLR8⟩
  rcases lb_pBArg with ⟨L9, _, hLP9, _, _, hLR9⟩
  rcases lb_notBu2Z with ⟨L10, _, hLP10, _, _, hLR10⟩
  rcases lb_dummy with ⟨L11, _, hLP11, _, _, hLR11⟩
  let Qraw : Nat → Nat := fun s =>
    L1 s + L2 s + L3 s + L4 s + L5 s + L6 s + L7 s + L8 s + L9 s + L10 s + L11 s +
      polyVal cTB dTB s + 4 * s + 100
  have hQrawP : PolyBound Qraw := by
    exact polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add
      (polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add
        (polyBound_add (polyBound_add (polyBound_add hLP1 hLP2) hLP3) hLP4) hLP5) hLP6)
        hLP7) hLP8) hLP9) hLP10) hLP11) (polyBound_polyVal cTB dTB))
      (polyBound_mul (polyBound_const 4) polyBound_id)) (polyBound_const 100)
  obtain ⟨cL, dL, hcL_pos, hcL⟩ := polyBound_exists_mono hQrawP
  refine ⟨cL, dL, hcL_pos, fun sW tMax S k qs => ?_⟩
  let F := polyVal cL dL S
  let stepB := 30 * F + 100
  have liftQ : ∀ {prog : OracleProg} {y : Word} {Tq : Nat → Nat} {z : Word},
      z.length ≤ S → (∃ s ≤ Tq z.length, runProg A (Tq z.length) prog z = ⟨some y, s, [], ()⟩) →
      (∀ s, Tq s ≤ Qraw s) →
      ∃ s ≤ F, runProg A F prog z = ⟨some y, s, [], ()⟩ := by
    intro prog y Tq z hz ⟨s, hs, hr⟩ hTq
    have hle : Tq z.length ≤ F := le_trans (hTq z.length) (le_trans (hcL z.length) (polyVal_mono cL dL hz))
    refine ⟨s, le_trans hs hle, ?_⟩
    rw [runProg_fuel_mono A hle prog z (by rw [hr]; rfl), hr]
  induction qs generalizing k with
  | nil =>
      intro tp remVs ok _ _ _ _ htp_le hrv_len hS
      let st := pairWord (unary sW) (pairWord (packWords []) (pairWord tp (pairWord remVs [ok])))
      have hst_len : st.length ≤ S := by
        have h4k : 4 * (k * sW) = 4 * k * sW := by ring
        simp only [st, packWords, pairWord_length, unary_length, List.length_nil, List.length_cons]
        omega
      obtain ⟨s1, hs1, hr1⟩ := liftQ (Tq := L1) hst_len (hLR1 A st) (fun s => by simp only [Qraw]; omega)
      obtain ⟨s2, hs2, hr2⟩ := liftQ (Tq := L2) hst_len (hLR2 A st) (fun s => by simp only [Qraw]; omega)
      have hr1' : runProg A F
          (.seq (.pair (.seq (.prim .snd) (.prim .fst)) (constProg [])) (.prim .eqPair)) st =
          ⟨some [true], s1, [], ()⟩ := by simpa [evalPrim, constProg, st, packWords] using hr1
      have hr2' : runProg A F pzDoneOut st =
          ⟨some (pairWord [true] [ok && (remVs == List.replicate remVs.length false)]), s2, [], ()⟩ := by
        simpa [pzDoneOut, evalPrim, st, constProg, headBit] using hr2
      have hbody : runProg A stepB (pzSlotLoopBody pB cwB dwB) st =
          ⟨some (pairWord [true] [ok && (remVs == List.replicate remVs.length false)]),
            s1 + s2 + 1, [], ()⟩ :=
        runProg_ite (pt := pzDoneOut) (pe := _) hr1' (by simpa [headBit] using hr2')
          (fuel := stepB) (by simp only [stepB]; omega)
      have hchk := checkSlots_zeros sW k remVs hrv_len
      refine ⟨s1 + s2 + 2, [], by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega, ?_⟩
      have hf : (([] : List Word).length + 1) * (stepB + 1) = stepB + 1 := by simp
      rw [hf, runProg, runProgGen]
      have hbody' : runProgGen (fun _ u => some (A u, ())) () stepB (pzSlotLoopBody pB cwB dwB) st = _ := hbody
      rw [hbody']
      simp [headBit, hchk]
  | cons q qrest ihq =>
      intro tp remVs ok hqle hkle hqlt htp_ge htp_le hrv_len hS
      cases k with
      | zero => simp at hqle
      | succ k' =>
          cases tp with
          | nil => simp at htp_ge
          | cons a tprest =>
              let st := pairWord (unary sW)
                (pairWord (packWords (q :: qrest)) (pairWord (a :: tprest) (pairWord remVs [ok])))
              have hpk_le : (packWords (q :: qrest)).length ≤ tMax * (2 * tMax + 2) :=
                le_trans (packWords_length_le (q :: qrest) tMax (fun u hu => (hqlt u hu).1))
                  (Nat.mul_le_mul_right _ (le_trans hqle hkle))
              have hst_len : st.length ≤ S := by
                have h4k : 4 * ((k' + 1) * sW) = 4 * (k' + 1) * sW := by ring
                have h4t : 4 * (tMax * (2 * tMax + 2)) = 4 * tMax * (2 * tMax + 2) := by ring
                simp only [st, pairWord_length, unary_length, List.length_cons, List.length_nil] at htp_le ⊢
                omega
              obtain ⟨s1, hs1, hr1⟩ := liftQ (Tq := L1) hst_len (hLR1 A st) (fun s => by simp only [Qraw]; omega)
              obtain ⟨s3, hs3, hr3⟩ := liftQ (Tq := L3) hst_len (hLR3 A st) (fun s => by simp only [Qraw]; omega)
              obtain ⟨s4, hs4, hr4⟩ := liftQ (Tq := L4) hst_len (hLR4 A st) (fun s => by simp only [Qraw]; omega)
              obtain ⟨s5, hs5, hr5⟩ := liftQ (Tq := L5) hst_len (hLR5 A st) (fun s => by simp only [Qraw]; omega)
              obtain ⟨s6, hs6, hr6⟩ := liftQ (Tq := L6) hst_len (hLR6 A st) (fun s => by simp only [Qraw]; omega)
              obtain ⟨s7, hs7, hr7⟩ := liftQ (Tq := L7) hst_len (hLR7 A st) (fun s => by simp only [Qraw]; omega)
              obtain ⟨s8, hs8, hr8⟩ := liftQ (Tq := L8) hst_len (hLR8 A st) (fun s => by simp only [Qraw]; omega)
              obtain ⟨s9, hs9, hr9⟩ := liftQ (Tq := L9) hst_len (hLR9 A st) (fun s => by simp only [Qraw]; omega)
              obtain ⟨s10, hs10, hr10⟩ := liftQ (Tq := L10) hst_len (hLR10 A st)
                (fun s => by simp only [Qraw]; omega)
              obtain ⟨s11, hs11, hr11⟩ := liftQ (Tq := L11) hst_len (hLR11 A st)
                (fun s => by simp only [Qraw]; omega)
              have hq_info := hqlt q (by simp)
              let v := remVs.take sW
              have hv_len : v.length = sW := by
                rw [List.length_take, hrv_len, Nat.min_eq_left (by nlinarith)]
              have hu1_len : (v.tail.take (polyVal cwB dwB q.length)).length = polyVal cwB dwB q.length := by
                rw [List.length_take, List.length_tail, hv_len]; omega
              have hpB_ok := hBtot q (v.tail.take (polyVal cwB dwB q.length)) hu1_len
              have hTB_le_F : TB q.length ≤ F := by
                have h1 : TB q.length ≤ polyVal cTB dTB q.length := hcTB q.length
                have h2 : q.length ≤ S := by omega
                have h3 : polyVal cTB dTB q.length ≤ polyVal cTB dTB S := polyVal_mono cTB dTB h2
                exact le_trans h1 (le_trans h3 (le_trans (by simp only [Qraw]; omega) (hcL S)))
              cases hpB : runProg A (TB q.length) pB (pairWord q (v.tail.take (polyVal cwB dwB q.length))) with
              | mk opB spB qpB upB =>
                  cases opB with
                  | none => simp [hpB] at hpB_ok
                  | some ypB =>
                      have hspB_le : spB ≤ F := le_trans (by
                        have hb := (runProgGen_bounded (fun _ u => some (A u, ())) () (TB q.length) pB
                          (pairWord q (v.tail.take (polyVal cwB dwB q.length)))).1
                        rw [show runProgGen (fun _ u => some (A u, ())) () (TB q.length) pB
                          (pairWord q (v.tail.take (polyVal cwB dwB q.length))) =
                          runProg A (TB q.length) pB (pairWord q (v.tail.take (polyVal cwB dwB q.length))) from rfl,
                          hpB] at hb; exact hb) hTB_le_F
                      have hpB' : runProg A F pB (pairWord q (v.tail.take (polyVal cwB dwB q.length))) =
                          ⟨some ypB, spB, qpB, ()⟩ := by
                        rw [runProg_fuel_mono A hTB_le_F pB (pairWord q (v.tail.take (polyVal cwB dwB q.length)))
                          (by simp [hpB]), hpB]
                      have hr9' : runProg A F
                          (.pair (.seq (.seq (.prim .snd) (.prim .fst)) (.prim .fst))
                            (.seq (.pair (.seq (.seq (.seq (.prim .snd) (.prim .fst)) (.prim .fst))
                                (polyUnaryProg cwB dwB))
                              (.seq (.seq (.pair (.prim .fst)
                                (.seq (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd)) (.prim .fst)))
                                (.prim .takeUnary)) (.prim .tail))) (.prim .takeUnary))) st =
                          ⟨some (pairWord q (v.tail.take (polyVal cwB dwB q.length))), s9, [], ()⟩ := by
                        simpa [evalPrim, st, packWords, unary_length, v] using hr9
                      have hSeqPB := runProg_seq hr9' hpB' (fuel := 2 * F + 2) (by omega)
                      have hC0_le : st.length + 3 ≤ F :=
                        le_trans (by simp only [Qraw]; omega) (le_trans (hcL st.length) (polyVal_mono cL dL hst_len))
                      have hC0F : runProg A F (constProg [false]) st = ⟨some [false], st.length + 2, [], ()⟩ := by
                        have hc := runProg_prim A (.constWord [false]) st (st.length + 3)
                          (by simp [primCost, evalPrim])
                        have hm := runProg_fuel_mono A hC0_le (constProg [false]) st (by simp [constProg, hc])
                        simpa [constProg, evalPrim, primCost] using hm.trans hc
                      have hC1F : runProg A F (constProg [true]) st = ⟨some [true], st.length + 2, [], ()⟩ := by
                        have hc := runProg_prim A (.constWord [true]) st (st.length + 3)
                          (by simp [primCost, evalPrim])
                        have hm := runProg_fuel_mono A hC0_le (constProg [true]) st (by simp [constProg, hc])
                        simpa [constProg, evalPrim, primCost] using hm.trans hc
                      let mainBit : Bool :=
                        !headBit v &&
                          ((v.tail.drop (polyVal cwB dwB q.length)) ==
                            List.replicate (v.tail.drop (polyVal cwB dwB q.length)).length false) &&
                          headBit ypB
                      have hMain : ∃ sm ≤ 4 * F + 6, ∃ qm,
                          runProg A (4 * F + 6) (pzMainBranch pB cwB dwB) st = ⟨some [mainBit], sm, qm, ()⟩ := by
                        let notBu2Z : OracleProg :=
                          .seq (.pair (.seq (.seq (.pair (.prim .fst)
                            (.seq (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd)) (.prim .fst)))
                            (.prim .takeUnary)) (.prim .notHead))
                            (.seq (.pair (.seq (.pair (.seq (.seq (.seq (.prim .snd) (.prim .fst)) (.prim .fst))
                                (polyUnaryProg cwB dwB))
                              (.seq (.seq (.pair (.prim .fst)
                                (.seq (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd)) (.prim .fst)))
                                (.prim .takeUnary)) (.prim .tail))) (.prim .dropUnary))
                              (.seq (.seq (.pair (.seq (.seq (.seq (.prim .snd) (.prim .fst)) (.prim .fst))
                                  (polyUnaryProg cwB dwB))
                                (.seq (.seq (.pair (.prim .fst)
                                  (.seq (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd)) (.prim .fst)))
                                  (.prim .takeUnary)) (.prim .tail))) (.prim .dropUnary))
                                (.prim .zerosOfLen))) (.prim .eqPair))) (.prim .andHead)
                        by_cases hy : headBit ypB = true
                        · have hr10' : runProg A F notBu2Z st =
                              ⟨some [!headBit v &&
                                ((v.tail.drop (polyVal cwB dwB q.length)) ==
                                  List.replicate (v.tail.drop (polyVal cwB dwB q.length)).length false)],
                                s10, [], ()⟩ := by
                            have hhb1 : ∀ b : Bool, headBit [b] = b := fun _ => rfl
                            simpa only [notBu2Z, evalPrim, fstWord_pairWord, sndWord_pairWord, st, packWords,
                              unary_length, hhb1, v] using hr10
                          have hi := runProg_ite (pt := notBu2Z) (pe := constProg [false]) hSeqPB
                            (by simp only [hy, ↓reduceIte]; exact hr10') (fuel := 4 * F + 6) (by omega)
                          refine ⟨s9 + spB + 1 + s10 + 1, by omega, ([] ++ qpB) ++ [], ?_⟩
                          simpa [pzMainBranch, notBu2Z, mainBit, hy] using hi
                        · have hyf : headBit ypB = false := Bool.eq_false_iff.mpr hy
                          have hi := runProg_ite (pt := notBu2Z) (pe := constProg [false]) hSeqPB
                            (by simp only [hyf, Bool.false_eq_true, ↓reduceIte]; exact hC0F)
                            (fuel := 4 * F + 6) (by omega)
                          refine ⟨s9 + spB + 1 + (st.length + 2) + 1, by omega, ([] ++ qpB) ++ [], ?_⟩
                          simpa [pzMainBranch, notBu2Z, mainBit, hyf] using hi
                      obtain ⟨sm, hsm, qm, hrm⟩ := hMain
                      let sOkBit := pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q a v
                      have hSlotOk : ∃ sso ≤ 10 * F + 20, ∃ qso,
                          runProg A (10 * F + 20) (pzSlotOkProg pB cwB dwB) st = ⟨some [sOkBit], sso, qso, ()⟩ := by
                        have hr8' : runProg A F (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .fst)) st =
                            ⟨some (a :: tprest), s8, [], ()⟩ := by simpa [evalPrim, st] using hr8
                        cases a with
                        | true =>
                            have hi := runProg_ite (pt := pzMainBranch pB cwB dwB)
                              (pe := .ite pzDummyBranch (constProg [true]) (pzMainBranch pB cwB dwB))
                              hr8' (by simpa [headBit] using hrm) (fuel := 10 * F + 20) (by omega)
                            refine ⟨s8 + sm + 1, by omega, [] ++ qm, ?_⟩
                            simpa [pzSlotOkProg, sOkBit, pzSlotPred, mainBit, hpB, ExecResult.accepts] using hi
                        | false =>
                            have hr11' : runProg A F pzDummyBranch st =
                                ⟨some [headBit v && (v.tail == List.replicate v.tail.length false)],
                                  s11, [], ()⟩ := by
                              simpa [pzDummyBranch, evalPrim, st, unary_length, headBit, v] using hr11
                            by_cases hd : (headBit v && (v.tail == List.replicate v.tail.length false)) = true
                            · have hite2 := runProg_ite (pt := constProg [true]) (pe := pzMainBranch pB cwB dwB)
                                hr11'
                                (by
                                  have hhb : headBit [headBit v && (v.tail == List.replicate v.tail.length false)] =
                                      true := hd
                                  rw [hhb]; exact hC1F)
                                (fuel := 6 * F + 10) (by omega)
                              have hi := runProg_ite (pt := pzMainBranch pB cwB dwB)
                                (pe := .ite pzDummyBranch (constProg [true]) (pzMainBranch pB cwB dwB))
                                hr8' (by simpa [headBit] using hite2) (fuel := 10 * F + 20) (by omega)
                              refine ⟨s8 + (s11 + (st.length + 2) + 1) + 1, by omega, [] ++ ([] ++ []), ?_⟩
                              have hsok_t : sOkBit = true := by
                                simp only [sOkBit, pzSlotPred, Bool.false_eq_true, ↓reduceIte, hd, Bool.true_or]
                              simpa only [pzSlotOkProg, hsok_t, List.nil_append] using hi
                            · have hdf : (headBit v && (v.tail == List.replicate v.tail.length false)) = false :=
                                Bool.eq_false_iff.mpr hd
                              have hite2 := runProg_ite (pt := constProg [true]) (pe := pzMainBranch pB cwB dwB)
                                hr11'
                                (by
                                  have hhb : headBit [headBit v && (v.tail == List.replicate v.tail.length false)] =
                                      false := hdf
                                  rw [hhb]; exact hrm)
                                (fuel := 6 * F + 10) (by omega)
                              have hi := runProg_ite (pt := pzMainBranch pB cwB dwB)
                                (pe := .ite pzDummyBranch (constProg [true]) (pzMainBranch pB cwB dwB))
                                hr8' (by simpa [headBit] using hite2) (fuel := 10 * F + 20) (by omega)
                              refine ⟨s8 + (s11 + sm + 1) + 1, by omega, [] ++ ([] ++ qm), ?_⟩
                              have hsok_m : sOkBit = mainBit := by
                                simp only [sOkBit, pzSlotPred, mainBit, Bool.false_eq_true, ↓reduceIte,
                                  hdf, Bool.false_or, hpB, ExecResult.accepts]
                              simpa only [pzSlotOkProg, hsok_m, List.nil_append] using hi
                      obtain ⟨sso, hsso, qso, hrso⟩ := hSlotOk
                      have hr7' : runProg A F
                          (.seq (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd)) (.prim .snd)) st =
                          ⟨some [ok], s7, [], ()⟩ := by simpa [evalPrim, st] using hr7
                      have hNextOkP := runProg_pair hr7' hrso (fuel := 12 * F + 24) (by omega)
                      have hAnd := runProg_prim A .andHead (pairWord [ok] [sOkBit]) 12
                        (by simp [primCost, evalPrim, pairWord_length])
                      have hNextOk := runProg_seq hNextOkP hAnd (fuel := 12 * F + 40) (by omega)
                      have hP1 := runProg_pair hr6 hNextOk (fuel := 14 * F + 45) (by omega)
                      have hP2 := runProg_pair hr5 hP1 (fuel := 16 * F + 50) (by omega)
                      have hP3 := runProg_pair hr4 hP2 (fuel := 18 * F + 55) (by omega)
                      have hP4 := runProg_pair hr3 hP3 (fuel := 20 * F + 60) (by omega)
                      have hStepPair := runProg_pair hC0F hP4 (fuel := 22 * F + 65) (by omega)
                      have hr1' : runProg A F
                          (.seq (.pair (.seq (.prim .snd) (.prim .fst)) (constProg [])) (.prim .eqPair)) st =
                          ⟨some [false], s1, [], ()⟩ := by
                        have hne : packWords (q :: qrest) ≠ [] := by
                          simp only [packWords]; intro heq
                          have := congrArg List.length heq; simp [pairWord_length] at this
                        simpa [evalPrim, constProg, st, beq_false_of_ne hne] using hr1
                      have hBody := runProg_ite (pt := pzDoneOut) (pe := _) hr1'
                        (by simpa [headBit] using hStepPair) (fuel := stepB)
                        (by simp only [stepB]; omega)
                      set sb := s1 + ((st.length + 2) + (s3 + (s4 + (s5 + (s6 +
                            (s7 + sso + 1 + primCost .andHead (pairWord [ok] [sOkBit]) + 1) +
                            1) + 1) + 1) + 1) + 1) + 1
                      have hBody' : runProg A stepB (pzSlotLoopBody pB cwB dwB) st =
                          ⟨some (pairWord [false]
                            (pairWord (unary sW) (pairWord (packWords qrest)
                              (pairWord tprest (pairWord (remVs.drop sW) [ok && sOkBit]))))),
                            sb, qso, ()⟩ := by
                        simpa [pzSlotLoopBody, evalPrim, st, packWords, unary_length, headBit, v, sb] using hBody
                      have hsb : sb ≤ stepB := by
                        simp only [sb, primCost, evalPrim, pairWord_length, List.length_cons,
                          List.length_nil, stepB]
                        omega
                      have hdrop_len : (remVs.drop sW).length = k' * sW := by
                        rw [List.length_drop, hrv_len]
                        have : (k' + 1) * sW = k' * sW + sW := by ring
                        omega
                      have hS' : 2 * sW + 4 * tMax * (2 * tMax + 2) + 4 * tMax + 4 * k' * sW + 30 ≤ S := by
                        have : 4 * k' * sW ≤ 4 * (k' + 1) * sW := Nat.mul_le_mul_right sW (by omega)
                        omega
                      obtain ⟨srec, qsrec, hsrec, hrec⟩ := ihq k' tprest (remVs.drop sW)
                        (ok && sOkBit) (by simp at hqle; omega) (by omega)
                        (fun u hu => hqlt u (by simp [hu])) (by simp at htp_ge; omega)
                        (by simp at htp_le; omega) hdrop_len hS'
                      have hfuel : ((q :: qrest).length + 1) * (stepB + 1) =
                          ((qrest.length + 1) * (stepB + 1) + stepB) + 1 := by
                        simp only [List.length_cons]; ring
                      have htot_s : sb + srec + 1 ≤ ((q :: qrest).length + 1) * (stepB + 1) := by
                        rw [hfuel]
                        have hsrec' : srec ≤ (qrest.length + 1) * (stepB + 1) := hsrec
                        omega
                      refine ⟨sb + srec + 1, qso ++ qsrec, htot_s, ?_⟩
                      rw [hfuel, runProg, runProgGen]
                      have hb_mono := runProg_fuel_mono A
                        (show stepB ≤ (qrest.length + 1) * (stepB + 1) + stepB by omega)
                        (pzSlotLoopBody pB cwB dwB) st (by rw [hBody']; rfl)
                      rw [hBody'] at hb_mono
                      change runProgGen (fun _ u => some (A u, ())) ()
                        ((qrest.length + 1) * (stepB + 1) + stepB)
                        (pzSlotLoopBody pB cwB dwB) st = _ at hb_mono
                      rw [hb_mono]
                      simp only [fstWord_pairWord, headBit, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
                      have hrem_ge : (qrest.length + 1) * (stepB + 1) ≤
                          (qrest.length + 1) * (stepB + 1) + stepB - sb := by omega
                      have hrec_mono := runProg_fuel_mono A hrem_ge (.loop (pzSlotLoopBody pB cwB dwB))
                        _ (by rw [hrec]; rfl)
                      rw [hrec] at hrec_mono
                      change runProgGen (fun _ u => some (A u, ())) ()
                        ((qrest.length + 1) * (stepB + 1) + stepB - sb)
                        (.loop (pzSlotLoopBody pB cwB dwB)) _ = _ at hrec_mono
                      rw [hrec_mono]
                      simp only [checkSlots, List.getElem?_cons_zero, List.getD_cons_zero,
                        List.getElem?_cons_succ, List.getD_cons_succ, Bool.and_assoc, sOkBit, v]

/-- Pure combinatorial parity-counting theorem for Papadimitriou–Zachos witness multiplication:
summing the slot-product counts over all `(w, tape, vs, extra)` modulo `2` equals the parity of
`acceptWitnessCount B pL x mL TL`. -/
theorem pzParity_count_mod_two (A B : Oracle) (pB pL : OracleProg)
    (cwB dwB : Nat) (TB : Nat → Nat)
    (hBpar : ∀ q : Word, B q = parityEval A pB q (polyVal cwB dwB q.length) (TB q.length))
    (x : Word) (mL tL TL sW totLen : Nat)
    (hTL_le : TL ≤ tL)
    (hslotW_ge : ∀ qLen, qLen ≤ tL → 1 + polyVal cwB dwB qLen ≤ sW)
    (hneed : mL + tL + tL * sW ≤ totLen)
    (hLtot : ∀ w, w.length = mL → (runProg B TL pL (pairWord x w)).out.isSome = true) :
    ((allWords totLen).filter (fun W =>
      let w := W.take mL
      let tape := (W.drop mL).take tL
      let vs := (W.drop (mL + tL)).take (tL * sW)
      let extra := W.drop (mL + tL + tL * sW)
      let rr := runProgReplay tape tL pL (pairWord x w)
      let pred : Nat → Word → Bool := fun i v =>
        match rr.queries[i]? with
        | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
        | none => v == List.replicate sW false
      rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
        (extra == List.replicate extra.length false) && checkSlots sW pred tL vs)).length % 2 =
    ((allWords mL).filter (fun w => (runProg B TL pL (pairWord x w)).accepts)).length % 2 := by
  let rExtra := totLen - (mL + tL + tL * sW)
  have hsplit_len : totLen = mL + (tL + (tL * sW + rExtra)) := by omega
  have hfilt1 : ((allWords totLen).filter (fun W =>
        let w := W.take mL
        let tape := (W.drop mL).take tL
        let vs := (W.drop (mL + tL)).take (tL * sW)
        let extra := W.drop (mL + tL + tL * sW)
        let rr := runProgReplay tape tL pL (pairWord x w)
        let pred : Nat → Word → Bool := fun i v =>
          match rr.queries[i]? with
          | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
          | none => v == List.replicate sW false
        rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
          (extra == List.replicate extra.length false) && checkSlots sW pred tL vs)).length =
      ((allWords mL).map (fun w =>
        ((allWords tL).map (fun tape =>
          let rr := runProgReplay tape tL pL (pairWord x w)
          let pred : Nat → Word → Bool := fun i v =>
            match rr.queries[i]? with
            | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
            | none => v == List.replicate sW false
          if rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) then
            ((allWords (tL * sW)).filter (checkSlots sW pred tL)).length
          else 0)).sum)).sum := by
    have hcongr : (allWords totLen).filter (fun W =>
          let w := W.take mL
          let tape := (W.drop mL).take tL
          let vs := (W.drop (mL + tL)).take (tL * sW)
          let extra := W.drop (mL + tL + tL * sW)
          let rr := runProgReplay tape tL pL (pairWord x w)
          let pred : Nat → Word → Bool := fun i v =>
            match rr.queries[i]? with
            | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
            | none => v == List.replicate sW false
          rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
            (extra == List.replicate extra.length false) && checkSlots sW pred tL vs) =
        (allWords totLen).filter (fun W =>
          let w := W.take mL
          let u := W.drop mL
          let tape := u.take tL
          let vs := (u.drop tL).take (tL * sW)
          let extra := (u.drop tL).drop (tL * sW)
          let rr := runProgReplay tape tL pL (pairWord x w)
          let pred : Nat → Word → Bool := fun i v =>
            match rr.queries[i]? with
            | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
            | none => v == List.replicate sW false
          rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
            (extra == List.replicate extra.length false) && checkSlots sW pred tL vs) := by
      apply List.filter_congr; intro W _
      simp only [List.drop_drop, Nat.add_assoc]
    rw [hcongr, hsplit_len]
    rw [count_allWords_append mL (tL + (tL * sW + rExtra)) (fun w u =>
      let tape := u.take tL
      let vs := (u.drop tL).take (tL * sW)
      let extra := (u.drop tL).drop (tL * sW)
      let rr := runProgReplay tape tL pL (pairWord x w)
      let pred : Nat → Word → Bool := fun i v =>
        match rr.queries[i]? with
        | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
        | none => v == List.replicate sW false
      rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
        (extra == List.replicate extra.length false) && checkSlots sW pred tL vs)]
    congr 1; apply List.map_congr_left; intro w _
    rw [count_allWords_append tL (tL * sW + rExtra) (fun tape u2 =>
      let vs := u2.take (tL * sW)
      let extra := u2.drop (tL * sW)
      let rr := runProgReplay tape tL pL (pairWord x w)
      let pred : Nat → Word → Bool := fun i v =>
        match rr.queries[i]? with
        | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
        | none => v == List.replicate sW false
      rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
        (extra == List.replicate extra.length false) && checkSlots sW pred tL vs)]
    congr 1; apply List.map_congr_left; intro tape _
    rw [count_allWords_append (tL * sW) rExtra (fun v e =>
      let rr := runProgReplay tape tL pL (pairWord x w)
      let pred : Nat → Word → Bool := fun i v =>
        match rr.queries[i]? with
        | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
        | none => v == List.replicate sW false
      rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
        (e == List.replicate e.length false) && checkSlots sW pred tL v)]
    let rr := runProgReplay tape tL pL (pairWord x w)
    let pred : Nat → Word → Bool := fun i v =>
      match rr.queries[i]? with
      | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
      | none => v == List.replicate sW false
    have hdrop_vs : ∀ (v : Word), ((allWords rExtra).filter (fun e =>
          rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
            (e == List.replicate e.length false) && checkSlots sW pred tL v)).length =
        if rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
            checkSlots sW pred tL v then 1 else 0 := by
      intro v
      by_cases hc : (rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
          checkSlots sW pred tL v) = true
      · simp only [hc, ↓reduceIte]
        have hcond : ∀ e ∈ allWords rExtra,
            (rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
              (e == List.replicate e.length false) && checkSlots sW pred tL v) =
            (e == List.replicate rExtra false) := by
          intro e he
          have hel : e.length = rExtra := (mem_allWords _ _).mp he
          simp only [Bool.and_eq_true] at hc
          simp [hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, hel]
        rw [List.filter_congr hcond, count_allWords_zeros rExtra]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hnil : (allWords rExtra).filter (fun e =>
            rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
              (e == List.replicate e.length false) && checkSlots sW pred tL v) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro e _
          simp only [Bool.and_eq_true] at hc ⊢
          intro h; exact hc ⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.2⟩
        rw [hnil]; rfl
    have hmap_v : (allWords (tL * sW)).map (fun v => ((allWords rExtra).filter (fun e =>
          rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
            (e == List.replicate e.length false) && checkSlots sW pred tL v)).length) =
        (allWords (tL * sW)).map (fun v =>
          if rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
              checkSlots sW pred tL v then 1 else 0) :=
      List.map_congr_left (fun v _ => hdrop_vs v)
    rw [hmap_v]
    have hsum_ite : ∀ (l : List Word) (P : Word → Bool),
        (l.map (fun u => if P u then 1 else 0)).sum = (l.filter P).length := by
      intro l P
      induction l with
      | nil => simp
      | cons u us ih =>
          cases hP : P u
          · simp [hP, ih]
          · simp [hP, ih]; omega
    change ((allWords (tL * sW)).map (fun v =>
          if rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
              checkSlots sW pred tL v then 1 else 0)).sum =
        if rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) then
          ((allWords (tL * sW)).filter (checkSlots sW pred tL)).length
        else 0
    by_cases hpre : (rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false)) = true
    · simp only [hpre, Bool.true_and, ↓reduceIte]
      exact hsum_ite (allWords (tL * sW)) (checkSlots sW pred tL)
    · simp only [hpre, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hzero : ∀ l : List Word, (l.map (fun _ => (0 : Nat))).sum = 0 := by
        intro l; induction l with | nil => rfl | cons _ _ _ => simp
      exact hzero (allWords (tL * sW))
  have hInnerMod : ∀ w ∈ allWords mL,
      ((allWords tL).map (fun tape =>
        let rr := runProgReplay tape tL pL (pairWord x w)
        let pred : Nat → Word → Bool := fun i v =>
          match rr.queries[i]? with
          | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
          | none => v == List.replicate sW false
        if rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) then
          ((allWords (tL * sW)).filter (checkSlots sW pred tL)).length
        else 0)).sum % 2 =
      (if (runProg B TL pL (pairWord x w)).accepts then 1 else 0) % 2 := by
    intro w hw
    have hw_len : w.length = mL := (mem_allWords _ _).mp hw
    let rTrue := runProg B tL pL (pairWord x w)
    have hrTrue_eq : rTrue = runProg B TL pL (pairWord x w) :=
      runProg_fuel_mono B hTL_le pL (pairWord x w) (hLtot w hw_len)
    have hrTrue_ok : rTrue.out.isSome = true := hrTrue_eq ▸ hLtot w hw_len
    have hrTrue_b := runProgGen_bounded (fun _ q => some (B q, ())) () tL pL (pairWord x w)
    have hrTrue_ql : rTrue.queries.length ≤ tL := le_trans hrTrue_b.2.1 hrTrue_b.1
    let trueTape : Word := rTrue.queries.map B ++ List.replicate (tL - rTrue.queries.length) false
    have htrueTape_len : trueTape.length = tL := by
      simp only [trueTape, List.length_append, List.length_map, List.length_replicate]; omega
    have htrueTape_mem : trueTape ∈ allWords tL := (mem_allWords _ _).mpr htrueTape_len
    have hEachTape : ∀ tape ∈ allWords tL,
        (let rr := runProgReplay tape tL pL (pairWord x w)
         let pred : Nat → Word → Bool := fun i v =>
           match rr.queries[i]? with
           | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
           | none => v == List.replicate sW false
         if rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) then
           ((allWords (tL * sW)).filter (checkSlots sW pred tL)).length
         else 0) % 2 =
        (if tape == trueTape then (if rTrue.accepts then 1 else 0) else 0) % 2 := by
      intro tape htape
      have htape_len : tape.length = tL := (mem_allWords _ _).mp htape
      dsimp only
      set rr := runProgReplay tape tL pL (pairWord x w)
      let pred : Nat → Word → Bool := fun i v =>
        match rr.queries[i]? with
        | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) sW q (tape.getD i false) v
        | none => v == List.replicate sW false
      have hrr_b := runProgGen_bounded tapeResp tape tL pL (pairWord x w)
      have hrr_ql : rr.queries.length ≤ tL := le_trans hrr_b.2.1 hrr_b.1
      have hrr_qlt : ∀ q ∈ rr.queries, q.length < tL :=
        fun q hq => lt_of_lt_of_le (hrr_b.2.2 q hq) hrr_b.1
      have hprod_mod :
          ((allWords (tL * sW)).filter (checkSlots sW pred tL)).length % 2 =
            if ∀ (i : Nat) (hi : i < rr.queries.length), tape.getD i false = B (rr.queries[i]'hi) then 1 else 0 := by
        rw [count_allWords_checkSlots, list_prod_mod_two]
        have hiff : (∀ a ∈ (List.range tL).map (fun i => ((allWords sW).filter (pred i)).length),
            a % 2 = 1) ↔
            ∀ (i : Nat) (hi : i < rr.queries.length), tape.getD i false = B (rr.queries[i]'hi) := by
          simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          constructor
          · intro hall i hi
            have hi' := hall i (lt_of_lt_of_le hi hrr_ql)
            have hq_mem : rr.queries[i]'hi ∈ rr.queries := List.getElem_mem hi
            have hslot := hslotW_ge (rr.queries[i]'hi).length (by have := hrr_qlt _ hq_mem; omega)
            have hcnt := count_pzSlotPred A pB (TB (rr.queries[i]'hi).length)
              (polyVal cwB dwB (rr.queries[i]'hi).length) sW hslot
              (rr.queries[i]'hi) (tape.getD i false)
            have hget : rr.queries[i]? = some (rr.queries[i]'hi) := List.getElem?_eq_getElem hi
            simp only [pred, hget] at hi'
            rw [hcnt] at hi'
            have hBq := hBpar (rr.queries[i]'hi)
            unfold parityEval at hBq
            cases ht : tape.getD i false
            · rw [ht] at hi'; simp only [Bool.false_eq_true, ↓reduceIte] at hi'
              rw [hBq]
              have h0 : acceptWitnessCount A pB (rr.queries[i]'hi)
                  (polyVal cwB dwB (rr.queries[i]'hi).length) (TB (rr.queries[i]'hi).length) % 2 = 0 := by omega
              simp [h0]
            · rw [ht] at hi'; simp only [↓reduceIte, Nat.zero_add] at hi'
              rw [hBq]
              have h1 : acceptWitnessCount A pB (rr.queries[i]'hi)
                  (polyVal cwB dwB (rr.queries[i]'hi).length) (TB (rr.queries[i]'hi).length) % 2 = 1 := by omega
              simp [h1]
          · intro hmatch i hi
            by_cases hlt : i < rr.queries.length
            · have hq_mem : rr.queries[i]'hlt ∈ rr.queries := List.getElem_mem hlt
              have hslot := hslotW_ge (rr.queries[i]'hlt).length (by have := hrr_qlt _ hq_mem; omega)
              have hcnt := count_pzSlotPred A pB (TB (rr.queries[i]'hlt).length)
                (polyVal cwB dwB (rr.queries[i]'hlt).length) sW hslot
                (rr.queries[i]'hlt) (tape.getD i false)
              have hget : rr.queries[i]? = some (rr.queries[i]'hlt) := List.getElem?_eq_getElem hlt
              simp only [pred, hget]
              rw [hcnt, hmatch i hlt]
              have hBq := hBpar (rr.queries[i]'hlt)
              unfold parityEval at hBq
              rw [hBq]
              have hm := Nat.mod_two_eq_zero_or_one (acceptWitnessCount A pB (rr.queries[i]'hlt)
                (polyVal cwB dwB (rr.queries[i]'hlt).length) (TB (rr.queries[i]'hlt).length))
              rcases hm with h0 | h1
              · simp [h0]; omega
              · simp [h1]
            · have hget : rr.queries[i]? = none := List.getElem?_eq_none (by omega)
              simp only [pred, hget, count_allWords_zeros]
        by_cases hcond : ∀ (i : Nat) (hi : i < rr.queries.length), tape.getD i false = B (rr.queries[i]'hi)
        · have h1 := hiff.mpr hcond
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        · have h0 := mt hiff.mp hcond
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      by_cases hteq : tape = trueTape
      · subst hteq
        have hrep := runProgReplay_of_runProg B tL pL (pairWord x w)
          (List.replicate (tL - rTrue.queries.length) false)
        have hrr_eq : rr = ⟨rTrue.out, rTrue.steps, rTrue.queries,
            List.replicate (tL - rTrue.queries.length) false⟩ := hrep
        have hmatch : ∀ (i : Nat) (hi : i < rr.queries.length),
            trueTape.getD i false = B (rr.queries[i]'hi) := by
          intro i hi
          have hi' : i < rTrue.queries.length := by rw [hrr_eq] at hi; exact hi
          have hmapl : i < (rTrue.queries.map B).length := by simp [hi']
          have hqeq : rr.queries[i]'hi = rTrue.queries[i]'hi' := by
            have hq : rr.queries = rTrue.queries := by rw [hrr_eq]
            simp [hq]
          rw [hqeq]
          simp only [trueTape, List.getD_eq_getElem?_getD, List.getElem?_append_left hmapl,
            List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
        have hst_zero : (rr.state == List.replicate rr.state.length false) = true := by
          rw [hrr_eq]; simp
        have hacc_eq : rr.accepts = rTrue.accepts := by
          cases hro : rTrue.out <;> simp [hrr_eq, ExecResult.accepts, hro]
        have hok_eq : rr.out.isSome = true := by rw [hrr_eq]; exact hrTrue_ok
        simp only [beq_self_eq_true, ↓reduceIte]
        change (if rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) then
          ((allWords (tL * sW)).filter (checkSlots sW pred tL)).length else 0) % 2 = _
        rw [hok_eq, hst_zero, hacc_eq]
        cases hr : rTrue.accepts
        · simp
        · rw [Bool.true_and, Bool.and_true, ite_eq_left_of_eq_true _ _ (eq_true rfl),
            hprod_mod, ite_eq_left_of_eq_true _ _ (eq_true hmatch)]; rfl
      · have hbeq : (tape == trueTape) = false := beq_false_of_ne hteq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]
        change (if rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) then
          ((allWords (tL * sW)).filter (checkSlots sW pred tL)).length else 0) % 2 = 0
        by_cases hpre : (rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false)) = true
        · simp only [hpre, ↓reduceIte, hprod_mod]
          have hnot_match : ¬ (∀ (i : Nat) (hi : i < rr.queries.length),
              tape.getD i false = B (rr.queries[i]'hi)) := by
            intro hmatch
            simp only [Bool.and_eq_true, beq_iff_eq] at hpre
            obtain ⟨used, hul, hsp⟩ := runProgReplay_tape_split tape tL pL (pairWord x w)
            change used.length = rr.queries.length at hul
            change tape = used ++ rr.state at hsp
            have hused_eq : used = rr.queries.map B := by
              apply List.ext_getElem (by simp [hul])
              intro i hi1 hi2
              have hget : tape.getD i false = used[i]'hi1 := by
                rw [hsp, List.getD_eq_getElem?_getD, List.getElem?_append_left hi1,
                  List.getElem?_eq_getElem hi1, Option.getD_some]
              rw [← hget, hmatch i (by omega), List.getElem_map]
            have htp_eq : tape = rr.queries.map B ++ rr.state := by rw [← hused_eq]; exact hsp
            have hback := runProg_of_runProgReplay B tape tL pL (pairWord x w) htp_eq (by omega)
            have hq_eq : rTrue.queries = rr.queries := by
              have hq := congrArg ExecResult.queries hback
              exact hq
            have hlen_st : rr.state.length = tL - rTrue.queries.length := by
              have hlen := congrArg List.length hsp
              rw [List.length_append, htape_len, hul, ← hq_eq] at hlen; omega
            apply hteq
            rw [htp_eq, hpre.2, hlen_st, ← hq_eq]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_match)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hpre)]
    rw [list_sum_mod_two_congr (allWords tL) _ _ hEachTape]
    have hzero_sum : ∀ (l : List Word) (c : Nat), (∀ v ∈ l, v ≠ trueTape) →
        (l.map (fun tape => if tape == trueTape then c else 0)).sum = 0 := by
      intro l c hne
      induction l with
      | nil => simp
      | cons v vs ihv =>
          have hv : v ≠ trueTape := hne v (by simp)
          simp only [List.map_cons, List.sum_cons, beq_false_of_ne hv, Bool.false_eq_true,
            ↓reduceIte, Nat.zero_add]
          exact ihv (fun z hz => hne z (by simp [hz]))
    have hsum_one : ∀ (l : List Word) (c : Nat), l.Nodup → trueTape ∈ l →
        (l.map (fun tape => if tape == trueTape then c else 0)).sum = c := by
      intro l c hnd hmem
      induction l with
      | nil => simp at hmem
      | cons u us ih =>
          rcases List.nodup_cons.mp hnd with ⟨hnu, hnd'⟩
          rcases List.mem_cons.mp hmem with rfl | hus
          · have hrest0 := hzero_sum us c (fun v hv heq => hnu (heq ▸ hv))
            simp only [List.map_cons, List.sum_cons, beq_self_eq_true, ↓reduceIte, hrest0, Nat.add_zero]
          · have hne : u ≠ trueTape := fun heq => hnu (heq ▸ hus)
            simp only [List.map_cons, List.sum_cons, beq_false_of_ne hne, Bool.false_eq_true,
              ↓reduceIte, Nat.zero_add]
            exact ih hnd' hus
    rw [hsum_one (allWords tL) _ (allWords_nodup tL) htrueTape_mem, hrTrue_eq]
  rw [hfilt1, list_sum_mod_two_congr (allWords mL) _ _ hInnerMod]
  have hsum_filter : ∀ (l : List Word) (P : Word → Bool),
      (l.map (fun w => if P w then 1 else 0)).sum = (l.filter P).length := by
    intro l P
    induction l with
    | nil => simp
    | cons u us ih =>
        cases hP : P u
        · simp [hP, ih]
        · simp [hP, ih]; omega
  rw [hsum_filter]

/-- **Papadimitriou–Zachos Closure Theorem (`⊕P^{⊕P^A} = ⊕P^A`).**
Every language in `⊕P^B` for an oracle `B ∈ ⊕P^A` already belongs to `⊕P^A`. -/
theorem inParityP_parityP_eq_inParityP (A B : Oracle) (L : Lang)
    (hB : InParityP A B) (hL : InParityP B L) : InParityP A L := by
  rcases hB with ⟨pB, cwB, dwB, TB, hTBp, hBtot, hBpar⟩
  rcases hL with ⟨pL, cwL, dwL, TL, hTLp, hLtot, hLpar⟩
  obtain ⟨cTL, dTL, _, hcTL⟩ := polyBound_exists_mono hTLp
  obtain ⟨cL, dL, _, hLoopSpec⟩ := pzSlotLoop_eval A pB cwB dwB TB hTBp hBtot
  have hmBmaxP : PolyBound (fun n => polyVal cwB dwB (polyVal cTL dTL n)) :=
    polyBound_comp (polyBound_polyVal cwB dwB) (polyBound_polyVal cTL dTL)
  obtain ⟨cm, dm, _, hcm⟩ := polyBound_exists_mono hmBmaxP
  let mL : Nat → Nat := polyVal cwL dwL
  let tL : Nat → Nat := polyVal cTL dTL
  let cs : Nat := cm + 1
  let ds : Nat := dm
  let slotW : Nat → Nat := polyVal cs ds
  let cVs : Nat := cTL * cs
  let dVs : Nat := dTL + ds
  let vsLen : Nat → Nat := polyVal cVs dVs
  have hvsLen_eq : ∀ n, vsLen n = tL n * slotW n := by
    intro n; simp only [vsLen, tL, slotW, cVs, dVs, polyVal, Nat.pow_add]; ring
  have hslotW_ge : ∀ n qLen, qLen ≤ tL n → 1 + polyVal cwB dwB qLen ≤ slotW n := by
    intro n qLen hq
    have h1 : polyVal cwB dwB qLen ≤ polyVal cwB dwB (tL n) := polyVal_mono cwB dwB hq
    have h2 : polyVal cwB dwB (tL n) ≤ polyVal cm dm n := hcm n
    have h3 : 1 ≤ (n + 1) ^ dm := Nat.one_le_pow dm (n + 1) (by omega)
    have h4 : polyVal cs ds n = polyVal cm dm n + (n + 1) ^ dm := by
      simp only [polyVal, cs, ds]; ring
    dsimp only [slotW]; omega
  have hTotLenP : PolyBound (fun n => mL n + tL n + vsLen n) :=
    polyBound_add (polyBound_add (polyBound_polyVal cwL dwL) (polyBound_polyVal cTL dTL))
      (polyBound_polyVal cVs dVs)
  obtain ⟨cwTot, dwTot, _, hcwTot⟩ := polyBound_exists_mono hTotLenP
  let eL := encodeProg pL
  let getX : OracleProg := .prim .fst
  let getWfull : OracleProg := .prim .snd
  let getML : OracleProg := .seq getX (polyUnaryProg cwL dwL)
  let getTL : OracleProg := .seq getX (polyUnaryProg cTL dTL)
  let getSlotU : OracleProg := .seq getX (polyUnaryProg cs ds)
  let getVsLen : OracleProg := .seq getX (polyUnaryProg cVs dVs)
  let getW : OracleProg := .seq (.pair getML getWfull) (.prim .takeUnary)
  let getRest1 : OracleProg := .seq (.pair getML getWfull) (.prim .dropUnary)
  let getTape : OracleProg := .seq (.pair getTL getRest1) (.prim .takeUnary)
  let getRest2 : OracleProg := .seq (.pair getTL getRest1) (.prim .dropUnary)
  let getVs : OracleProg := .seq (.pair getVsLen getRest2) (.prim .takeUnary)
  let getExtra : OracleProg := .seq (.pair getVsLen getRest2) (.prim .dropUnary)
  let extraZero : OracleProg := .seq (.pair getExtra (.seq getExtra (.prim .zerosOfLen))) (.prim .eqPair)
  let repArg : OracleProg :=
    .pair (constProg (unary eL)) (.pair (.pair getX getW) (.pair (.seq getTL (.prim .unaryToBin)) getTape))
  let repOut : OracleProg := .seq repArg .replay
  let repPost : OracleProg :=
    let rOk : OracleProg := .prim .fst
    let r1 : OracleProg := .prim .snd
    let rVal : OracleProg := .seq r1 (.prim .fst)
    let r2 : OracleProg := .seq r1 (.prim .snd)
    let rQs : OracleProg := .seq r2 (.prim .fst)
    let rRem : OracleProg := .seq r2 (.prim .snd)
    let remZ : OracleProg := .seq (.pair rRem (.seq rRem (.prim .zerosOfLen))) (.prim .eqPair)
    .pair rQs (.seq (.pair (.seq (.pair rOk rVal) (.prim .andHead)) remZ) (.prim .andHead))
  let repDecoded : OracleProg := .seq repOut repPost
  let initOk : OracleProg :=
    .seq (.pair (.seq repDecoded (.prim .snd)) extraZero) (.prim .andHead)
  let loopInit : OracleProg :=
    .pair getSlotU (.pair (.seq repDecoded (.prim .fst)) (.pair getTape (.pair getVs initOk)))
  let V : OracleProg := .seq loopInit (.loop (pzSlotLoopBody pB cwB dwB))
  have hQ_slotU := polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_polyUnaryProg cs ds)
  have hQ_mL := polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_polyUnaryProg cwL dwL)
  have hQ_tL := polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_polyUnaryProg cTL dTL)
  have hQ_vsLen := polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_polyUnaryProg cVs dVs)
  have hQ_W := polyQueryFree_seq (polyQueryFree_pair hQ_mL (polyQueryFree_prim .snd)) (polyQueryFree_prim .takeUnary)
  have hQ_r1 := polyQueryFree_seq (polyQueryFree_pair hQ_mL (polyQueryFree_prim .snd)) (polyQueryFree_prim .dropUnary)
  have hQ_tape := polyQueryFree_seq (polyQueryFree_pair hQ_tL hQ_r1) (polyQueryFree_prim .takeUnary)
  have hQ_r2 := polyQueryFree_seq (polyQueryFree_pair hQ_tL hQ_r1) (polyQueryFree_prim .dropUnary)
  have hQ_vs := polyQueryFree_seq (polyQueryFree_pair hQ_vsLen hQ_r2) (polyQueryFree_prim .takeUnary)
  have hQ_extra := polyQueryFree_seq (polyQueryFree_pair hQ_vsLen hQ_r2) (polyQueryFree_prim .dropUnary)
  have hQ_extraZ := polyQueryFree_seq (polyQueryFree_pair hQ_extra
    (polyQueryFree_seq hQ_extra (polyQueryFree_prim .zerosOfLen))) (polyQueryFree_prim .eqPair)
  have hQ_repArg := polyQueryFree_pair (polyQueryFree_prim (.constWord (unary eL)))
    (polyQueryFree_pair (polyQueryFree_pair (polyQueryFree_prim .fst) hQ_W)
      (polyQueryFree_pair (polyQueryFree_seq hQ_tL (polyQueryFree_prim .unaryToBin)) hQ_tape))
  have hQ_repPost : PolyQueryFree repPost (fun z =>
      let r1 := sndWord z
      let r2 := sndWord r1
      pairWord (fstWord r2) [headBit (fstWord z) && headBit (fstWord r1) &&
        (sndWord r2 == List.replicate (sndWord r2).length false)]) := by
    have p1 := polyQueryFree_prim .fst
    have pr1 := polyQueryFree_prim .snd
    have pVal := polyQueryFree_seq pr1 (polyQueryFree_prim .fst)
    have pr2 := polyQueryFree_seq pr1 (polyQueryFree_prim .snd)
    have pQs := polyQueryFree_seq pr2 (polyQueryFree_prim .fst)
    have pRem := polyQueryFree_seq pr2 (polyQueryFree_prim .snd)
    have pRemZ := polyQueryFree_seq (polyQueryFree_pair pRem
      (polyQueryFree_seq pRem (polyQueryFree_prim .zerosOfLen))) (polyQueryFree_prim .eqPair)
    simpa [repPost, evalPrim, headBit] using
      polyQueryFree_pair pQs (polyQueryFree_seq (polyQueryFree_pair
        (polyQueryFree_seq (polyQueryFree_pair p1 pVal) (polyQueryFree_prim .andHead)) pRemZ)
        (polyQueryFree_prim .andHead))
  rcases hQ_slotU with ⟨T1, _, hP1, _, _, hR1⟩
  rcases hQ_tape with ⟨T2, _, hP2, _, _, hR2⟩
  rcases hQ_vs with ⟨T3, _, hP3, _, _, hR3⟩
  rcases hQ_extraZ with ⟨T4, _, hP4, _, _, hR4⟩
  rcases hQ_repArg with ⟨T5, _, hP5, _, _, hR5⟩
  rcases hQ_repPost with ⟨T6, _, hP6, _, _, hR6⟩
  let Qraw : Nat → Nat := fun s => T1 s + T2 s + T3 s + T4 s + T5 s + T6 s + 4 * s + 100
  have hQrawP : PolyBound Qraw :=
    polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add
      (polyBound_add hP1 hP2) hP3) hP4) hP5) hP6) (polyBound_mul (polyBound_const 4) polyBound_id))
      (polyBound_const 100)
  obtain ⟨cQ, dQ, _, hcQ⟩ := polyBound_exists_mono hQrawP
  let S : Nat → Nat := fun n =>
    16 * (n + polyVal cwTot dwTot n + slotW n + tL n * (2 * tL n + 2) + vsLen n + eL + 20)
  have hSP : PolyBound S :=
    polyBound_mul (polyBound_const 16)
      (polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add
        polyBound_id (polyBound_polyVal cwTot dwTot)) (polyBound_polyVal cs ds))
        (polyBound_mul (polyBound_polyVal cTL dTL)
          (polyBound_add (polyBound_mul (polyBound_const 2) (polyBound_polyVal cTL dTL)) (polyBound_const 2))))
        (polyBound_polyVal cVs dVs)) (polyBound_const eL)) (polyBound_const 20))
  let stepB : Nat → Nat := fun n => 30 * polyVal cL dL (S n) + 100
  let TV : Nat → Nat := fun n =>
    (tL n + 2) * (stepB n + 1) + 40 * polyVal cQ dQ (S n) + 20 * tL n + 200
  have hTVp : PolyBound TV := by
    have hstepP : PolyBound stepB :=
      polyBound_add (polyBound_mul (polyBound_const 30) (polyBound_comp (polyBound_polyVal cL dL) hSP))
        (polyBound_const 100)
    exact polyBound_add (polyBound_add (polyBound_add
      (polyBound_mul (polyBound_add (polyBound_polyVal cTL dTL) (polyBound_const 2))
        (polyBound_add hstepP (polyBound_const 1)))
      (polyBound_mul (polyBound_const 40) (polyBound_comp (polyBound_polyVal cQ dQ) hSP)))
      (polyBound_mul (polyBound_const 20) (polyBound_polyVal cTL dTL))) (polyBound_const 200)
  have hV_eval : ∀ (x W : Word), W.length = polyVal cwTot dwTot x.length →
      let n := x.length
      let w := W.take (mL n)
      let tape := (W.drop (mL n)).take (tL n)
      let vs := (W.drop (mL n + tL n)).take (vsLen n)
      let extra := W.drop (mL n + tL n + vsLen n)
      let rr := runProgReplay tape (tL n) pL (pairWord x w)
      let pred : Nat → Word → Bool := fun i v =>
        match rr.queries[i]? with
        | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) (slotW n) q (tape.getD i false) v
        | none => v == List.replicate (slotW n) false
      (runProg A (TV n) V (pairWord x W)).out.isSome = true ∧
      (runProg A (TV n) V (pairWord x W)).accepts =
        (rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
          (extra == List.replicate extra.length false) &&
          checkSlots (slotW n) pred (tL n) vs) := by
    intro x W hW
    set n := x.length
    let w := W.take (mL n)
    let tape := (W.drop (mL n)).take (tL n)
    let vs := (W.drop (mL n + tL n)).take (vsLen n)
    let extra := W.drop (mL n + tL n + vsLen n)
    set rr := runProgReplay tape (tL n) pL (pairWord x w)
    let F := polyVal cQ dQ (S n)
    have hneed : mL n + tL n + vsLen n ≤ polyVal cwTot dwTot n := hcwTot n
    have htape_len : tape.length = tL n := by
      simp only [tape, List.length_take, List.length_drop, hW]; omega
    have hvs_len : vs.length = vsLen n := by
      simp only [vs, List.length_take, List.length_drop, hW]; omega
    have hrr_b := runProgGen_bounded tapeResp tape (tL n) pL (pairWord x w)
    have hrr_steps : rr.steps ≤ tL n := hrr_b.1
    have hrr_ql : rr.queries.length ≤ tL n := le_trans hrr_b.2.1 hrr_b.1
    have hrr_qlt : ∀ q ∈ rr.queries, q.length < tL n :=
      fun q hq => lt_of_lt_of_le (hrr_b.2.2 q hq) hrr_b.1
    have liftQ : ∀ {prog : OracleProg} {y : Word} {Tq : Nat → Nat} {z : Word},
        z.length ≤ S n → (∃ s ≤ Tq z.length, runProg A (Tq z.length) prog z = ⟨some y, s, [], ()⟩) →
        (∀ s, Tq s ≤ Qraw s) →
        ∃ s ≤ F, runProg A F prog z = ⟨some y, s, [], ()⟩ := by
      intro prog y Tq z hz ⟨s, hs, hr⟩ hTq
      have hle : Tq z.length ≤ F :=
        le_trans (hTq z.length) (le_trans (hcQ z.length) (polyVal_mono cQ dQ hz))
      refine ⟨s, le_trans hs hle, ?_⟩
      rw [runProg_fuel_mono A hle prog z (by rw [hr]; rfl), hr]
    let inp := pairWord x W
    have hinp_len : inp.length ≤ S n := by simp only [inp, pairWord_length, hW, S]; omega
    obtain ⟨si1, hsi1, hri1⟩ := liftQ (Tq := T1) hinp_len (hR1 A inp) (fun s => by simp only [Qraw]; omega)
    obtain ⟨si2, hsi2, hri2⟩ := liftQ (Tq := T2) hinp_len (hR2 A inp) (fun s => by simp only [Qraw]; omega)
    obtain ⟨si3, hsi3, hri3⟩ := liftQ (Tq := T3) hinp_len (hR3 A inp) (fun s => by simp only [Qraw]; omega)
    obtain ⟨si4, hsi4, hri4⟩ := liftQ (Tq := T4) hinp_len (hR4 A inp) (fun s => by simp only [Qraw]; omega)
    obtain ⟨si5, hsi5, hri5⟩ := liftQ (Tq := T5) hinp_len (hR5 A inp) (fun s => by simp only [Qraw]; omega)
    have hri5' : runProg A F repArg inp =
        ⟨some (pairWord (unary eL) (pairWord (pairWord x w) (pairWord (natToBits (tL n)) tape))),
          si5, [], ()⟩ := by
      simpa [repArg, evalPrim, inp, constProg, unary_length, w, tape, mL, tL] using hri5
    have hRepStep : runProg A (tL n + 1) .replay
        (pairWord (unary eL) (pairWord (pairWord x w) (pairWord (natToBits (tL n)) tape))) =
        ⟨some (pairWord [rr.out.isSome] (pairWord [rr.accepts] (pairWord (packWords rr.queries) rr.state))),
          rr.steps + 1, [], ()⟩ := by
      simp [runProg, runProgGen, rr, runProgReplay, eL]
    have hRepOut := runProg_seq hri5' hRepStep (fuel := 2 * F + tL n + 3) (by omega)
    let rWord := pairWord [rr.out.isSome] (pairWord [rr.accepts] (pairWord (packWords rr.queries) rr.state))
    have hrr_state_le : rr.state.length ≤ tL n := by
      obtain ⟨used, _, hsp⟩ := runProgReplay_tape_split tape (tL n) pL (pairWord x w)
      change tape = used ++ rr.state at hsp
      have := congrArg List.length hsp; rw [List.length_append, htape_len] at this; omega
    have hpk_rr : (packWords rr.queries).length ≤ tL n * (2 * tL n + 2) :=
      le_trans (packWords_length_le rr.queries (tL n) hrr_qlt) (Nat.mul_le_mul_right _ hrr_ql)
    have hrWord_len : rWord.length ≤ S n := by
      simp only [rWord, pairWord_length, List.length_cons, List.length_nil, S]
      have : tL n ≤ tL n * (2 * tL n + 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    obtain ⟨si6, hsi6, hri6⟩ := liftQ (Tq := T6) hrWord_len (hR6 A rWord) (fun s => by simp only [Qraw]; omega)
    let repOkBit : Bool :=
      rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false)
    have hri6' : runProg A F repPost rWord =
        ⟨some (pairWord (packWords rr.queries) [repOkBit]), si6, [], ()⟩ := by
      simpa [rWord, headBit, repOkBit] using hri6
    have hRepDec := runProg_seq hRepOut hri6' (fuel := 4 * F + 2 * tL n + 6) (by omega)
    let decW := pairWord (packWords rr.queries) [repOkBit]
    have hdecW_len : decW.length ≤ S n := by
      simp only [decW, pairWord_length, List.length_cons, List.length_nil, S]; omega
    have hDecFst_c : primCost .fst decW + 1 ≤ F := by
      have hle : primCost .fst decW + 1 ≤ Qraw decW.length := by
        have : (fstWord decW).length ≤ decW.length := by simp [decW, pairWord_length]; omega
        simp only [primCost, evalPrim, Qraw]; omega
      exact le_trans hle (le_trans (hcQ decW.length) (polyVal_mono cQ dQ hdecW_len))
    have hDecSnd_c : primCost .snd decW + 1 ≤ F := by
      have hle : primCost .snd decW + 1 ≤ Qraw decW.length := by
        have : (sndWord decW).length ≤ decW.length := by simp [decW, pairWord_length]
        simp only [primCost, evalPrim, Qraw]; omega
      exact le_trans hle (le_trans (hcQ decW.length) (polyVal_mono cQ dQ hdecW_len))
    have hDecFst := runProg_prim A .fst decW F hDecFst_c
    have hDecSnd := runProg_prim A .snd decW F hDecSnd_c
    have hQsProg := runProg_seq hRepDec hDecFst (fuel := 6 * F + 2 * tL n + 10) (by omega)
    have hOk1Prog := runProg_seq hRepDec hDecSnd (fuel := 6 * F + 2 * tL n + 10) (by omega)
    dsimp only [decW] at hDecFst_c hDecSnd_c
    have hri4' : runProg A F extraZero inp =
        ⟨some [extra == List.replicate extra.length false], si4, [], ()⟩ := by
      have hdrop2 : ((W.drop (mL n)).drop (tL n)).drop (vsLen n) = extra := by
        simp only [extra, List.drop_drop, Nat.add_assoc]
      simpa [extraZero, evalPrim, inp, unary_length, hdrop2, mL, tL, vsLen, extra, List.length_drop] using hri4
    have hInitOkP := runProg_pair (by simpa [evalPrim, decW] using hOk1Prog) hri4'
      (fuel := 8 * F + 4 * tL n + 14) (by omega)
    let initOkBit : Bool := repOkBit && (extra == List.replicate extra.length false)
    have hInitOkAnd := runProg_prim A .andHead
      (pairWord [repOkBit] [extra == List.replicate extra.length false]) 12
      (by simp [primCost, evalPrim, pairWord_length])
    have hInitOk := runProg_seq hInitOkP hInitOkAnd (fuel := 8 * F + 4 * tL n + 30) (by omega)
    have hri3' : runProg A F getVs inp = ⟨some vs, si3, [], ()⟩ := by
      have hdrop_eq : (W.drop (mL n)).drop (tL n) = W.drop (mL n + tL n) := by simp [List.drop_drop]
      simpa [getVs, evalPrim, inp, unary_length, vs, hdrop_eq, mL, tL, vsLen] using hri3
    have hri2' : runProg A F getTape inp = ⟨some tape, si2, [], ()⟩ := by
      simpa [getTape, evalPrim, inp, unary_length, tape, mL, tL] using hri2
    have hri1' : runProg A F getSlotU inp = ⟨some (unary (slotW n)), si1, [], ()⟩ := by
      simpa [getSlotU, evalPrim, inp, slotW] using hri1
    have hLP1 := runProg_pair hri3' (by simpa [evalPrim, headBit, initOkBit] using hInitOk)
      (fuel := 10 * F + 6 * tL n + 36) (by omega)
    have hLP2 := runProg_pair hri2' hLP1 (fuel := 12 * F + 6 * tL n + 40) (by omega)
    have hLP3 := runProg_pair (by simpa [evalPrim, decW] using hQsProg) hLP2
      (fuel := 20 * F + 8 * tL n + 52) (by omega)
    have hLoopInit := runProg_pair hri1' hLP3 (fuel := 22 * F + 8 * tL n + 56) (by omega)
    have hS_loop : 2 * slotW n + 4 * tL n * (2 * tL n + 2) + 4 * tL n + 4 * tL n * slotW n + 30 ≤ S n := by
      have : tL n ≤ tL n * (2 * tL n + 2) := Nat.le_mul_of_pos_right _ (by omega)
      have h4t : 4 * (tL n * (2 * tL n + 2)) = 4 * tL n * (2 * tL n + 2) := by ring
      have h4v : 4 * (tL n * slotW n) = 4 * tL n * slotW n := by ring
      have hmul : tL n * slotW n = vsLen n := (hvsLen_eq n).symm
      simp only [S]
      omega
    obtain ⟨sl, qsl, hsl, hloop_res⟩ := hLoopSpec (slotW n) (tL n) (S n) (tL n) rr.queries tape vs initOkBit
      hrr_ql le_rfl (fun q hq => ⟨hrr_qlt q hq, hslotW_ge n q.length (by have := hrr_qlt q hq; omega)⟩)
      (by omega) (by omega) (by rw [hvs_len, hvsLen_eq n]) hS_loop
    have hV_run := runProg_seq hLoopInit hloop_res (fuel := TV n) (by
      have hm1 : (rr.queries.length + 1) * (stepB n + 1) ≤ (tL n + 2) * (stepB n + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hstep_init : (runProg A (22 * F + 8 * tL n + 56) loopInit inp).steps ≤ 22 * F + 8 * tL n + 56 :=
        (runProgGen_bounded (fun _ u => some (A u, ())) () (22 * F + 8 * tL n + 56) loopInit inp).1
      rw [hLoopInit] at hstep_init
      dsimp only at hstep_init
      dsimp only [TV, F, stepB] at hm1 hstep_init ⊢
      omega)
    have hV_eq : runProg A (TV n) V (pairWord x W) =
        ⟨some [initOkBit && checkSlots (slotW n)
          (fun i v => match rr.queries[i]? with
            | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) (slotW n) q (tape.getD i false) v
            | none => v == List.replicate (slotW n) false) (tL n) vs], _, _, ()⟩ := hV_run
    exact ⟨by rw [hV_eq]; rfl, by rw [hV_eq]; rfl⟩
  refine ⟨V, cwTot, dwTot, TV, hTVp, fun x W hW => (hV_eval x W hW).1, fun x => ?_⟩
  let n := x.length
  have hcongr : (allWords (polyVal cwTot dwTot n)).filter
      (fun W => (runProg A (TV n) V (pairWord x W)).accepts) =
      (allWords (polyVal cwTot dwTot n)).filter (fun W =>
        let w := W.take (mL n)
        let tape := (W.drop (mL n)).take (tL n)
        let vs := (W.drop (mL n + tL n)).take (tL n * slotW n)
        let extra := W.drop (mL n + tL n + tL n * slotW n)
        let rr := runProgReplay tape (tL n) pL (pairWord x w)
        let pred : Nat → Word → Bool := fun i v =>
          match rr.queries[i]? with
          | some q => pzSlotPred A pB (TB q.length) (polyVal cwB dwB q.length) (slotW n) q (tape.getD i false) v
          | none => v == List.replicate (slotW n) false
        rr.out.isSome && rr.accepts && (rr.state == List.replicate rr.state.length false) &&
          (extra == List.replicate extra.length false) && checkSlots (slotW n) pred (tL n) vs) := by
    apply List.filter_congr; intro W hW
    rw [← hvsLen_eq n]
    exact (hV_eval x W ((mem_allWords _ _).mp hW)).2
  have hmod := pzParity_count_mod_two A B pB pL cwB dwB TB hBpar x (mL n) (tL n) (TL n) (slotW n)
    (polyVal cwTot dwTot n) (hcTL n) (hslotW_ge n) (by rw [← hvsLen_eq n]; exact hcwTot n) (hLtot x)
  rw [hLpar x]
  unfold parityEval acceptWitnessCount
  simp only [n] at hcongr hmod ⊢
  rw [hcongr, hmod]

/-! ## Section 3: Inductive Parity-Closure Oracle `closeParity` and Exact `GF(2)` Degree Bound -/

/-- Coding word encoding a `⊕P` query `(e, x, m, t)` at quadratic length `> t²`,
disjoint from `expWitWord` in its leading bit (`false`). -/
def codeWord (e : Nat) (x : Word) (m t : Nat) : Word :=
  false :: pairWord (unary e) (pairWord x (pairWord (unary m) (pairWord (unary t) (unary (t * t)))))

/-- Witness word encoding an `EXP` witness `(z, w)`, disjoint from `codeWord` in its leading bit (`true`). -/
def expWitWord (z w : Word) : Word :=
  true :: pairWord z w

/-- Exact length formula for `codeWord e x m t`. -/
theorem codeWord_length (e : Nat) (x : Word) (m t : Nat) :
    (codeWord e x m t).length = 2 * e + 2 * x.length + 2 * m + 2 * t + t * t + 9 := by
  simp only [codeWord, List.length_cons, pairWord_length, unary_length]; omega

/-- Exact length formula for `expWitWord z w`. -/
theorem expWitWord_length (z w : Word) :
    (expWitWord z w).length = 2 * z.length + w.length + 3 := by
  simp only [expWitWord, List.length_cons, pairWord_length]

/-- Injectivity of `expWitWord`. -/
theorem expWitWord_inj {z₁ w₁ z₂ w₂ : Word} (h : expWitWord z₁ w₁ = expWitWord z₂ w₂) :
    z₁ = z₂ ∧ w₁ = w₂ := by
  simp only [expWitWord, List.cons.injEq, true_and] at h
  exact pairWord_inj h

/-- Decodes a coding word back into `(e, x, m, t)`, returning `none` on all non-code words. -/
def decodeCodeWord (q : Word) : Option (Nat × Word × Nat × Nat) :=
  match q with
  | false :: body =>
      match unpairWord body with
      | some (eu, r1) =>
          if isUnary eu then
            match unpairWord r1 with
            | some (x, r2) =>
                match unpairWord r2 with
                | some (mu, r3) =>
                    if isUnary mu then
                      match unpairWord r3 with
                      | some (tu, pu) =>
                          if isUnary tu && isUnary pu && (pu.length == tu.length * tu.length) then
                            some (eu.length, x, mu.length, tu.length)
                          else none
                      | none => none
                    else none
                | none => none
            | none => none
          else none
      | none => none
  | _ => none

/-- `decodeCodeWord` is an exact left inverse to `codeWord`. -/
@[simp] theorem decodeCodeWord_codeWord (e : Nat) (x : Word) (m t : Nat) :
    decodeCodeWord (codeWord e x m t) = some (e, x, m, t) := by
  simp [decodeCodeWord, codeWord]

/-- Every `expWitWord` is a non-code word. -/
@[simp] theorem decodeCodeWord_expWitWord (z w : Word) :
    decodeCodeWord (expWitWord z w) = none := rfl

/-- If `decodeCodeWord q = some (e, x, m, t)`, then `q = codeWord e x m t`. -/
theorem eq_codeWord_of_decodeCodeWord {q : Word} {e m t : Nat} {x : Word}
    (h : decodeCodeWord q = some (e, x, m, t)) : q = codeWord e x m t := by
  cases q with
  | nil => simp [decodeCodeWord] at h
  | cons b body =>
      cases b with
      | true => simp [decodeCodeWord] at h
      | false =>
          simp only [decodeCodeWord] at h
          cases h1 : unpairWord body with
          | none => simp [h1] at h
          | some p1 =>
              rcases p1 with ⟨eu, r1⟩
              simp only [h1] at h
              by_cases heu : isUnary eu = true
              · simp only [heu, ↓reduceIte] at h
                cases h2 : unpairWord r1 with
                | none => simp [h2] at h
                | some p2 =>
                    rcases p2 with ⟨x', r2⟩
                    simp only [h2] at h
                    cases h3 : unpairWord r2 with
                    | none => simp [h3] at h
                    | some p3 =>
                        rcases p3 with ⟨mu, r3⟩
                        simp only [h3] at h
                        by_cases hmu : isUnary mu = true
                        · simp only [hmu, ↓reduceIte] at h
                          cases h4 : unpairWord r3 with
                          | none => simp [h4] at h
                          | some p4 =>
                              rcases p4 with ⟨tu, pu⟩
                              simp only [h4] at h
                              by_cases htp : (isUnary tu && isUnary pu && (pu.length == tu.length * tu.length)) = true
                              · simp only [htp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                                rcases h with ⟨rfl, rfl, rfl, rfl⟩
                                simp only [Bool.and_eq_true, beq_iff_eq] at htp
                                rw [eq_pairWord_of_unpairWord h1, eq_pairWord_of_unpairWord h2,
                                  eq_pairWord_of_unpairWord h3, eq_pairWord_of_unpairWord h4,
                                  eq_unary_of_isUnary heu, eq_unary_of_isUnary hmu,
                                  eq_unary_of_isUnary htp.1.1, eq_unary_of_isUnary htp.1.2, htp.2]
                                simp [codeWord]
                              · simp [htp] at h
                        · simp [hmu] at h
              · simp [heu] at h

/-- Strict length and quadratic degree bounds for any decoded coding word:
`t < q.length` and `t * t ≤ q.length`. -/
theorem decodeCodeWord_bounds {q : Word} {e m t : Nat} {x : Word}
    (h : decodeCodeWord q = some (e, x, m, t)) : t < q.length ∧ t * t ≤ q.length := by
  rw [eq_codeWord_of_decodeCodeWord h, codeWord_length]; omega

/-- Inductive parity-closure oracle `closeParity W`: agrees with `W` on all non-code words and
stores `parityEval (closeParity W) (decodeProg e) x m t` at every `codeWord e x m t`.
Well-foundedness follows from `t < q.length`. -/
def closeParity (W : Oracle) (q : Word) : Bool :=
  match decodeCodeWord q with
  | none => W q
  | some (e, x, m, t) =>
      let A_lt : Oracle := fun u => if u.length < q.length then closeParity W u else false
      parityEval A_lt (decodeProg e) x m t
termination_by q.length

/-- `closeParity W` agrees with `W` on every non-code word. -/
theorem closeParity_nonCode (W : Oracle) {q : Word} (h : decodeCodeWord q = none) :
    closeParity W q = W q := by
  unfold closeParity; simp [h]

/-- `closeParity W` agrees with `W` on every `expWitWord z w`. -/
@[simp] theorem closeParity_expWitWord (W : Oracle) (z w : Word) :
    closeParity W (expWitWord z w) = W (expWitWord z w) :=
  closeParity_nonCode W (decodeCodeWord_expWitWord z w)

/-- `closeParity W` evaluates to the exact `⊕P` parity on every `codeWord e x m t`. -/
theorem closeParity_codeWord (W : Oracle) (e : Nat) (x : Word) (m t : Nat) :
    closeParity W (codeWord e x m t) = parityEval (closeParity W) (decodeProg e) x m t := by
  conv_lhs => unfold closeParity
  simp only [decodeCodeWord_codeWord]
  unfold parityEval acceptWitnessCount
  congr 3
  apply List.filter_congr
  intro w _
  have hlt : t < (codeWord e x m t).length := (decodeCodeWord_bounds (decodeCodeWord_codeWord e x m t)).1
  have hcongr : runProg (fun u => if u.length < (codeWord e x m t).length then closeParity W u else false)
      t (decodeProg e) (pairWord x w) =
      runProg (closeParity W) t (decodeProg e) (pairWord x w) := by
    apply runProg_congr_lt
    intro u hu
    simp [lt_trans hu hlt]
  rw [hcongr]

/-- Length-horizon congruence for `closeParity`: if `W₁` and `W₂` agree on all strings of length `< L`,
then `closeParity W₁` and `closeParity W₂` agree on all strings of length `< L`. -/
theorem closeParity_congr_lt {W₁ W₂ : Oracle} {L : Nat}
    (h : ∀ u : Word, u.length < L → W₁ u = W₂ u) :
    ∀ q : Word, q.length < L → closeParity W₁ q = closeParity W₂ q := by
  intro q
  induction hlen : q.length using Nat.strong_induction_on generalizing q with
  | h n ih =>
      intro hn
      cases hd : decodeCodeWord q with
      | none =>
          rw [closeParity_nonCode W₁ hd, closeParity_nonCode W₂ hd]
          exact h q (hlen ▸ hn)
      | some p =>
          rcases p with ⟨e, x, m, t⟩
          have hq := eq_codeWord_of_decodeCodeWord hd
          have ht := (decodeCodeWord_bounds hd).1
          rw [hq, closeParity_codeWord, closeParity_codeWord]
          unfold parityEval acceptWitnessCount
          congr 3
          apply List.filter_congr
          intro w _
          have hrc : runProg (closeParity W₁) t (decodeProg e) (pairWord x w) =
              runProg (closeParity W₂) t (decodeProg e) (pairWord x w) := by
            apply runProg_congr_lt
            intro u hu
            exact ih u.length (by rw [← hlen]; exact lt_trans hu ht) u rfl
              (lt_trans (lt_trans hu ht) (hlen ▸ hn))
          rw [hrc]

/-- **Universal Parity Collapse of `closeParity` (`P^{closeParity W} = ⊕P^{closeParity W}`).**
For every witness oracle `W`, every `⊕P^{closeParity W}` language is decided in deterministic
polynomial time relative to `closeParity W`. -/
theorem closeParity_P_eq_ParityP (W : Oracle) (L : Lang) :
    InP (closeParity W) L ↔ InParityP (closeParity W) L := by
  constructor
  · exact inP_sub_inParityP (closeParity W)
  · rintro ⟨p, cw, dw, T, hTp, htot, hpar⟩
    obtain ⟨cT, dT, _, hcT⟩ := polyBound_exists_mono hTp
    let e := encodeProg p
    let tP : Nat → Nat := polyVal cT dT
    have htSq : ∀ n, tP n * tP n = polyVal (cT * cT) (2 * dT) n := by
      intro n; simp only [tP, polyVal, Nat.two_mul, Nat.pow_add]; ring
    let mkCode : OracleProg :=
      .seq (.pair (constProg (unary e))
        (.pair (.prim .id)
          (.pair (polyUnaryProg cw dw)
            (.pair (polyUnaryProg cT dT) (polyUnaryProg (cT * cT) (2 * dT))))))
        (.prim (.cons false))
    have hQF : PolyQueryFree mkCode (fun x => codeWord e x (polyVal cw dw x.length) (tP x.length)) := by
      have h := polyQueryFree_seq
        (polyQueryFree_pair (polyQueryFree_prim (.constWord (unary e)))
          (polyQueryFree_pair (polyQueryFree_prim .id)
            (polyQueryFree_pair (polyQueryFree_polyUnaryProg cw dw)
              (polyQueryFree_pair (polyQueryFree_polyUnaryProg cT dT)
                (polyQueryFree_polyUnaryProg (cT * cT) (2 * dT))))))
        (polyQueryFree_prim (.cons false))
      simpa [mkCode, constProg, evalPrim, codeWord, htSq] using h
    rcases hQF with ⟨Tm, Bm, hTmp, hBmp, hBm, hTm⟩
    let prog : OracleProg := .seq mkCode .query
    let TP : Nat → Nat := fun n => 2 * Tm n + Bm n + 10
    have hTPp : PolyBound TP :=
      polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) hTmp) hBmp) (polyBound_const 10)
    refine ⟨prog, TP, hTPp, fun x => ?_⟩
    obtain ⟨sm, hsm, hrm⟩ := hTm (closeParity W) x
    have hclen : (codeWord e x (polyVal cw dw x.length) (tP x.length)).length ≤ Bm x.length := hBm x
    have hq := runProg_query (closeParity W) (codeWord e x (polyVal cw dw x.length) (tP x.length))
      (Bm x.length + 2) (by omega)
    have hseq := runProg_seq hrm hq (fuel := TP x.length) (by simp only [TP]; omega)
    refine ⟨[closeParity W (codeWord e x (polyVal cw dw x.length) (tP x.length))], _, _, hseq, ?_⟩
    simp only [headBit, closeParity_codeWord, e, decodeProg_encodeProg, hpar x]
    unfold parityEval acceptWitnessCount
    congr 3
    apply List.filter_congr
    intro w hw
    have hmono := runProg_fuel_mono (closeParity W) (hcT x.length) p (pairWord x w)
      (htot x w ((mem_allWords _ _).mp hw))
    rw [hmono]

/-- Immediate `UP` collapse for every `closeParity W` oracle: `P^{closeParity W} = UP^{closeParity W}`. -/
theorem closeParity_P_eq_UP (W : Oracle) (L : Lang) :
    InP (closeParity W) L ↔ InUP (closeParity W) L :=
  inP_eq_inParityP_imp_inP_eq_inUP (closeParity W) (closeParity_P_eq_ParityP W) L

/-- Immediate polynomial-time `PromiseUSAT` solver relative to every `closeParity W`. -/
theorem closeParity_solves_promiseUSAT (W : Oracle) :
    ∃ D : Lang, InP (closeParity W) D ∧ SolvesPromiseUSAT (closeParity W) D :=
  inP_eq_inParityP_imp_promiseUSAT_inP (closeParity W) (closeParity_P_eq_ParityP W)

/-- Patches a witness oracle `W` on a finite family of distinct non-code slots `slot : Fin M → Word`
according to Boolean assignment `x : Fin M → Bool`. -/
noncomputable def patchOracle {M : Nat} (W : Oracle) (slot : Fin M → Word) (x : Fin M → Bool) : Oracle :=
  fun q => if h : ∃ j : Fin M, slot j = q then x (Classical.choose h) else W q

/-- `patchOracle` reads `x j` on slot `slot j` whenever `slot` is injective. -/
theorem patchOracle_slot {M : Nat} (W : Oracle) {slot : Fin M → Word} (hinj : Function.Injective slot)
    (x : Fin M → Bool) (j : Fin M) :
    patchOracle W slot x (slot j) = x j := by
  have hex : ∃ i : Fin M, slot i = slot j := ⟨j, rfl⟩
  simp only [patchOracle, hex, ↓reduceDIte]
  rw [hinj (Classical.choose_spec hex)]

/-- `patchOracle` leaves `W q` unchanged outside the image of `slot`. -/
theorem patchOracle_not_mem {M : Nat} (W : Oracle) (slot : Fin M → Word) (x : Fin M → Bool)
    {q : Word} (hq : ∀ j : Fin M, slot j ≠ q) :
    patchOracle W slot x q = W q := by
  have hne : ¬ ∃ j : Fin M, slot j = q := fun ⟨j, hj⟩ => hq j hj
  simp [patchOracle, hne]

/-- Patching with `zeroVec` recovers `W` whenever `W` is already `false` on every `slot j`. -/
theorem patchOracle_zero {M : Nat} (W : Oracle) (slot : Fin M → Word)
    (hzero : ∀ j : Fin M, W (slot j) = false) :
    patchOracle W slot zeroVec = W := by
  funext q
  by_cases hex : ∃ j : Fin M, slot j = q
  · rcases hex with ⟨j, rfl⟩
    simp only [patchOracle, show ∃ i : Fin M, slot i = slot j from ⟨j, rfl⟩, ↓reduceDIte, zeroVec]
    exact (hzero j).symm
  · simp [patchOracle, hex]

/-- **Exact `GF(2)` Degree Bound for `closeParity` (`deg ≤ |q|`).**
For any base witness oracle `W` and any injective family of non-empty non-code slots `slot : Fin M → Word`,
every bit `closeParity (patchOracle W slot x) q` is represented by a multilinear `GF(2)` polynomial
over `x : Fin M → Bool` of total degree at most `q.length`. -/
theorem closeParity_gf2_degree_le_len {M : Nat} (W : Oracle) (slot : Fin M → Word)
    (hinj : Function.Injective slot)
    (hlen : ∀ j : Fin M, 1 ≤ (slot j).length) :
    ∀ q : Word, ∃ P : GF2Poly M, degPoly P ≤ q.length ∧
      ∀ x : Fin M → Bool, evalPoly P x = closeParity (patchOracle W slot x) q := by
  intro q
  induction hn : q.length using Nat.strong_induction_on generalizing q with
  | h n ih =>
      cases hd : decodeCodeWord q with
      | none =>
          by_cases hex : ∃ j : Fin M, slot j = q
          · rcases hex with ⟨j, rfl⟩
            refine ⟨polyVar j, by rw [degPoly_polyVar, ← hn]; exact hlen j, fun x => ?_⟩
            rw [evalPoly_polyVar, closeParity_nonCode _ hd, patchOracle_slot W hinj x j]
          · refine ⟨polyConst (W q), by rw [degPoly_polyConst]; exact Nat.zero_le _, fun x => ?_⟩
            rw [evalPoly_polyConst, closeParity_nonCode _ hd,
              patchOracle_not_mem W slot x (fun j hj => hex ⟨j, hj⟩)]
      | some p =>
          rcases p with ⟨e, inp, m, t⟩
          have hq := eq_codeWord_of_decodeCodeWord hd
          obtain ⟨ht_lt, ht_sq⟩ := decodeCodeWord_bounds hd
          have hquery : ∀ u : Word, u.length < t →
              ∃ P : GF2Poly M, degPoly P ≤ t ∧
                ∀ x : Fin M → Bool, evalPoly P x = closeParity (patchOracle W slot x) u := by
            intro u hu
            obtain ⟨Pu, hPud, hPue⟩ := ih u.length (by rw [← hn]; exact lt_trans hu ht_lt) u rfl
            exact ⟨Pu, le_trans hPud (le_of_lt hu), hPue⟩
          obtain ⟨P, hPd, hPe⟩ := parityEval_to_gf2Poly
            (fun x => closeParity (patchOracle W slot x)) (decodeProg e) inp m t hquery
          refine ⟨P, by rw [← hn]; exact le_trans hPd ht_sq, fun x => ?_⟩
          rw [hPe x, hq, closeParity_codeWord]

/-! ## Section 4: Universal `EXP^A` Language and Stage-by-Stage Construction of `bbf98Oracle` -/

/-- Input encoding for the universal `EXP^A` language: `pairWord (unary e) (pairWord x (unary k))`. -/
def encodeExpInput (e : Nat) (x : Word) (k : Nat) : Word :=
  pairWord (unary e) (pairWord x (unary k))

/-- Universal `EXP^A` language: on `encodeExpInput e x k`, simulates `decodeProg e` on `x` for
`2 ^ k` steps and returns its acceptance bit. -/
def univEXP (A : Oracle) (z : Word) : Bool :=
  match unpairWord z with
  | some (eu, rest) =>
      if isUnary eu then
        match unpairWord rest with
        | some (x, ku) =>
            if isUnary ku then (runProg A (2 ^ ku.length) (decodeProg eu.length) x).accepts
            else false
        | none => false
      else false
  | none => false

/-- Exact list of oracle queries issued during the evaluation of `univEXP A z`. -/
def univEXPQueries (A : Oracle) (z : Word) : List Word :=
  match unpairWord z with
  | some (eu, rest) =>
      if isUnary eu then
        match unpairWord rest with
        | some (x, ku) =>
            if isUnary ku then (runProg A (2 ^ ku.length) (decodeProg eu.length) x).queries
            else []
        | none => []
      else []
  | none => []

/-- `univEXP A` evaluated on `encodeExpInput e x k`. -/
@[simp] theorem univEXP_encodeExpInput (A : Oracle) (e : Nat) (x : Word) (k : Nat) :
    univEXP A (encodeExpInput e x k) = (runProg A (2 ^ k) (decodeProg e) x).accepts := by
  simp [univEXP, encodeExpInput]

/-- Query count and query length bounds for `univEXPQueries A z`:
at most `2 ^ z.length` queries, each of length strictly less than `2 ^ z.length`. -/
theorem univEXPQueries_bounds (A : Oracle) (z : Word) :
    (univEXPQueries A z).length ≤ 2 ^ z.length ∧
      ∀ q ∈ univEXPQueries A z, q.length < 2 ^ z.length := by
  unfold univEXPQueries
  cases h1 : unpairWord z with
  | none => simp
  | some p1 =>
      rcases p1 with ⟨eu, rest⟩
      by_cases heu : isUnary eu = true
      · simp only [heu, ↓reduceIte]
        cases h2 : unpairWord rest with
        | none => simp
        | some p2 =>
            rcases p2 with ⟨x, ku⟩
            by_cases hku : isUnary ku = true
            · simp only [hku, ↓reduceIte]
              have hz_eq := eq_pairWord_of_unpairWord h1
              have hr_eq := eq_pairWord_of_unpairWord h2
              have hku_le : ku.length ≤ z.length := by
                rw [hz_eq, hr_eq, pairWord_length, pairWord_length]; omega
              have h2le : 2 ^ ku.length ≤ 2 ^ z.length := Nat.pow_le_pow_right (by omega) hku_le
              have hb := runProgGen_bounded (fun _ q => some (A q, ())) () (2 ^ ku.length) (decodeProg eu.length) x
              exact ⟨le_trans (le_trans hb.2.1 hb.1) h2le,
                fun q hq => lt_of_lt_of_le (lt_of_lt_of_le (hb.2.2 q hq) hb.1) h2le⟩
            · simp [hku]
      · simp [heu]

/-- Oracle congruence for `univEXP` and `univEXPQueries`: if `B` agrees with `A` on every query in
`univEXPQueries A z`, then both `univEXP` and `univEXPQueries` are identical under `B`. -/
theorem univEXP_oracle_congr {A B : Oracle} (z : Word)
    (hagree : ∀ q ∈ univEXPQueries A z, B q = A q) :
    univEXP B z = univEXP A z ∧ univEXPQueries B z = univEXPQueries A z := by
  unfold univEXPQueries at hagree ⊢
  unfold univEXP
  cases h1 : unpairWord z with
  | none => exact ⟨rfl, rfl⟩
  | some p1 =>
      rcases p1 with ⟨eu, rest⟩
      by_cases heu : isUnary eu = true
      · simp only [heu, ↓reduceIte] at hagree ⊢
        cases h2 : unpairWord rest with
        | none => exact ⟨rfl, rfl⟩
        | some p2 =>
            rcases p2 with ⟨x, ku⟩
            by_cases hku : isUnary ku = true
            · simp only [h1, heu, h2, hku, ↓reduceIte] at hagree ⊢
              have hrc := (runProg_oracle_congr (2 ^ ku.length) (decodeProg eu.length) x
                (fun q hq => (hagree q hq).symm)).symm
              rw [hrc]; exact ⟨rfl, rfl⟩
            · simp [hku]
      · simp [heu]

/-- **`univEXP A` is `EXP^A`-Complete under `PolyManyOneRed`.** -/
theorem univEXP_complete (A : Oracle) {L : Lang} (hL : InEXP A L) :
    PolyManyOneRed L (univEXP A) := by
  rcases hL with ⟨p, T, ⟨pE, hpEp, hTle⟩, hdec⟩
  obtain ⟨c, d, _, hc⟩ := polyBound_exists_mono hpEp
  let e := encodeProg p
  let redProg : OracleProg :=
    .pair (constProg (unary e)) (.pair (.prim .id) (polyUnaryProg c d))
  have hQF : PolyQueryFree redProg (fun x => encodeExpInput e x (polyVal c d x.length)) := by
    simpa [redProg, constProg, evalPrim, encodeExpInput] using
      polyQueryFree_pair (polyQueryFree_prim (.constWord (unary e)))
        (polyQueryFree_pair (polyQueryFree_prim .id) (polyQueryFree_polyUnaryProg c d))
  refine ⟨fun x => encodeExpInput e x (polyVal c d x.length), redProg, hQF, fun x => ?_⟩
  obtain ⟨y, s, qs, hrun, hy⟩ := hdec x
  have hle : T x.length ≤ 2 ^ polyVal c d x.length :=
    le_trans (hTle x.length) (Nat.pow_le_pow_right (by omega) (hc x.length))
  have hmono : runProg A (2 ^ polyVal c d x.length) p x = ⟨some y, s, qs, ()⟩ := by
    rw [runProg_fuel_mono A hle p x (by simp [hrun]), hrun]
  simp [e, hmono, ExecResult.accepts, hy]

/-- Length-monotone bijection `wordIndex : Word → Nat` mapping `w` of length `n` to
`(2 ^ n - 1) + bitsToNat w`. -/
def wordIndex (w : Word) : Nat := (2 ^ w.length - 1) + bitsToNat w

/-- Inverse enumeration `enumWord : Nat → Word` using `Nat.log2 (r + 1)`. -/
def enumWord (r : Nat) : Word :=
  let len := Nat.log2 (r + 1)
  natToFixedWord len (r + 1 - 2 ^ len)

/-- Exact length of `enumWord r`. -/
@[simp] theorem enumWord_length (r : Nat) : (enumWord r).length = Nat.log2 (r + 1) :=
  natToFixedWord_length _ _

/-- `enumWord r` length is monotone in `r`. -/
theorem enumWord_length_mono {i r : Nat} (h : i ≤ r) :
    (enumWord i).length ≤ (enumWord r).length := by
  simp only [enumWord_length]
  exact (Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le (by omega)) (by omega))

/-- Strict exponential bound on stage index: `r + 1 < 2 ^ ((enumWord r).length + 1)`. -/
theorem lt_two_pow_succ_enumWord_length (r : Nat) :
    r + 1 < 2 ^ ((enumWord r).length + 1) := by
  simp only [enumWord_length]
  exact Nat.lt_log2_self

/-- Lower bound `2 ^ (enumWord r).length ≤ r + 1`. -/
theorem two_pow_enumWord_length_le (r : Nat) :
    2 ^ (enumWord r).length ≤ r + 1 := by
  simp only [enumWord_length]
  exact Nat.log2_self_le (by omega)

/-- `enumWord` is a left inverse to `wordIndex`. -/
@[simp] theorem enumWord_wordIndex (w : Word) : enumWord (wordIndex w) = w := by
  have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by omega)
  have hlt := bitsToNat_lt_pow_two w
  have hsum : wordIndex w + 1 = 2 ^ w.length + bitsToNat w := by unfold wordIndex; omega
  have hlog : Nat.log2 (wordIndex w + 1) = w.length := by
    have hge : w.length ≤ Nat.log2 (wordIndex w + 1) :=
      (Nat.le_log2 (by omega)).mpr (by omega)
    have hlt2 : Nat.log2 (wordIndex w + 1) < w.length + 1 := by
      by_contra hcon
      have hge' : w.length + 1 ≤ Nat.log2 (wordIndex w + 1) := by omega
      have hp := (Nat.le_log2 (by omega)).mp hge'
      have : 2 ^ (w.length + 1) = 2 ^ w.length + 2 ^ w.length := by rw [Nat.pow_succ]; omega
      omega
    omega
  rw [enumWord, hlog, hsum, Nat.add_sub_cancel_left]
  exact natToFixedWord_bitsToNat

/-- `wordIndex` is a left inverse to `enumWord`. -/
@[simp] theorem wordIndex_enumWord (r : Nat) : wordIndex (enumWord r) = r := by
  have hle := two_pow_enumWord_length_le r
  have hlt := lt_two_pow_succ_enumWord_length r
  have h1 : 1 ≤ 2 ^ Nat.log2 (r + 1) := Nat.one_le_pow _ _ (by omega)
  have hpow : 2 ^ (Nat.log2 (r + 1) + 1) = 2 ^ Nat.log2 (r + 1) + 2 ^ Nat.log2 (r + 1) := by
    rw [Nat.pow_succ]; omega
  simp only [wordIndex, enumWord, natToFixedWord_length, bitsToNat_natToFixedWord]
  simp only [enumWord_length] at hle hlt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Injectivity of `enumWord`. -/
theorem enumWord_inj {r₁ r₂ : Nat} (h : enumWord r₁ = enumWord r₂) : r₁ = r₂ := by
  have := congrArg wordIndex h
  simpa using this

/-- Polynomial witness length `witLen n = polyVal 4 1 n = 4 * (n + 1)` for `bbf98Oracle`. -/
def witLen (n : Nat) : Nat := polyVal 4 1 n

/-- Witness block slot map at stage `r`: indexes all `2 ^ witLen |enumWord r|` candidate
witnesses `expWitWord (enumWord r) w`. -/
def witSlot (r : Nat) (j : Fin (2 ^ witLen (enumWord r).length)) : Word :=
  expWitWord (enumWord r) (natToFixedWord (witLen (enumWord r).length) j.val)

/-- `witSlot r` is injective for every stage `r`. -/
theorem witSlot_injective (r : Nat) : Function.Injective (witSlot r) := by
  intro j₁ j₂ h
  have hw := (expWitWord_inj h).2
  have hb := congrArg bitsToNat hw
  simp only [bitsToNat_natToFixedWord, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hb
  exact Fin.ext hb

/-- Distinct stages occupy disjoint `witSlot` blocks. -/
theorem witSlot_disjoint {r₁ r₂ : Nat} (hne : r₁ ≠ r₂)
    (j₁ : Fin (2 ^ witLen (enumWord r₁).length))
    (j₂ : Fin (2 ^ witLen (enumWord r₂).length)) :
    witSlot r₁ j₁ ≠ witSlot r₂ j₂ := by
  intro h
  exact hne (enumWord_inj (expWitWord_inj h).1)

/-- Every `witSlot r j` has length strictly greater than `(enumWord r).length` (and `≥ 7`). -/
theorem witSlot_length_ge (r : Nat) (j : Fin (2 ^ witLen (enumWord r).length)) :
    6 * (enumWord r).length + 7 ≤ (witSlot r j).length := by
  simp only [witSlot, expWitWord_length, natToFixedWord_length, witLen, polyVal, Nat.pow_one]; omega

/-- Single-stage Chevalley–Warning update step: given stage `r` and witness oracle `W`,
if `univEXP (closeParity W) (enumWord r) = true`, returns a non-zero assignment `x*` on `witSlot r`
preserving `closeParity` on all queries of `univEXP (closeParity W) (enumWord i)` for `i ≤ r`. -/
theorem stageStep_exists (r : Nat) (W : Oracle) (hzero : ∀ j, W (witSlot r j) = false) :
    ∃ x : Fin (2 ^ witLen (enumWord r).length) → Bool,
      x ≠ zeroVec ∧
      ∀ i ≤ r, ∀ q ∈ univEXPQueries (closeParity W) (enumWord i),
        closeParity (patchOracle W (witSlot r) x) q = closeParity W q := by
  let n := (enumWord r).length
  let M := 2 ^ witLen n
  let Qlist : List Word := (List.range (r + 1)).flatMap (fun i => univEXPQueries (closeParity W) (enumWord i))
  have hpoly : ∀ q : Word, ∃ P : GF2Poly M, degPoly P ≤ q.length ∧
      ∀ x : Fin M → Bool, evalPoly P x = closeParity (patchOracle W (witSlot r) x) q :=
    closeParity_gf2_degree_le_len W (witSlot r) (witSlot_injective r)
      (fun j => by have := witSlot_length_ge r j; omega)
  let polyOf : Word → GF2Poly M := fun q => Classical.choose (hpoly q)
  let ps : List (GF2Poly M) := Qlist.map polyOf
  have hQlen : Qlist.length ≤ (r + 1) * 2 ^ n := by
    have hflat : ∀ (l : List Nat), (∀ i ∈ l, i ≤ r) →
        (l.flatMap (fun i => univEXPQueries (closeParity W) (enumWord i))).length ≤ l.length * 2 ^ n := by
      intro l hl
      induction l with
      | nil => simp
      | cons i rest ih =>
          have hi : i ≤ r := hl i (by simp)
          have hq1 := (univEXPQueries_bounds (closeParity W) (enumWord i)).1
          have hmono : 2 ^ (enumWord i).length ≤ 2 ^ n :=
            Nat.pow_le_pow_right (by omega) (enumWord_length_mono hi)
          have hih := ih (fun k hk => hl k (by simp [hk]))
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have : (rest.length + 1) * 2 ^ n = rest.length * 2 ^ n + 2 ^ n := by ring
          omega
    have := hflat (List.range (r + 1)) (fun i hi => by have := List.mem_range.mp hi; omega)
    simpa [Qlist] using this
  have hQdeg : ∀ P ∈ ps, degPoly P ≤ 2 ^ n := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨q, hq, rfl⟩
    rcases List.mem_flatMap.mp hq with ⟨i, hi, hqi⟩
    have hir : i ≤ r := by have := List.mem_range.mp hi; omega
    have hqlt := (univEXPQueries_bounds (closeParity W) (enumWord i)).2 q hqi
    have hmono : 2 ^ (enumWord i).length ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by omega) (enumWord_length_mono hir)
    exact le_trans (Classical.choose_spec (hpoly q)).1 (by omega)
  have hsum_le : (ps.map degPoly).sum ≤ Qlist.length * 2 ^ n := by
    have hgen : ∀ (l : List (GF2Poly M)), (∀ P ∈ l, degPoly P ≤ 2 ^ n) →
        (l.map degPoly).sum ≤ l.length * 2 ^ n := by
      intro l hl
      induction l with
      | nil => simp
      | cons P rest ih =>
          have hP := hl P (by simp)
          have hih := ih (fun Q hQ => hl Q (by simp [hQ]))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have : (rest.length + 1) * 2 ^ n = rest.length * 2 ^ n + 2 ^ n := by ring
          omega
    have := hgen ps hQdeg
    simpa [ps] using this
  have hsum_lt : (ps.map degPoly).sum < M := by
    have hr_lt : r + 1 < 2 ^ (n + 1) := lt_two_pow_succ_enumWord_length r
    have h1 : Qlist.length * 2 ^ n ≤ (r + 1) * 2 ^ n * 2 ^ n := by
      exact Nat.mul_le_mul_right (2 ^ n) hQlen
    have h2 : (r + 1) * 2 ^ n * 2 ^ n < 2 ^ (n + 1) * 2 ^ n * 2 ^ n := by
      have hpos : 0 < 2 ^ n * 2 ^ n := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      have := Nat.mul_lt_mul_of_pos_right hr_lt hpos
      simpa [Nat.mul_assoc] using this
    have h3 : 2 ^ (n + 1) * 2 ^ n * 2 ^ n = 2 ^ (3 * n + 1) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h4 : 2 ^ (3 * n + 1) ≤ M := by
      dsimp only [M, witLen, polyVal]
      simp only [Nat.pow_one]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨x, hx_ne, hx_ag⟩ := gf2_chevalley_warning_nonzero_root ps hsum_lt
  refine ⟨x, hx_ne, fun i hi q hq => ?_⟩
  have hq_mem : q ∈ Qlist := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), hq⟩
  have hP_mem : polyOf q ∈ ps := List.mem_map.mpr ⟨q, hq_mem, rfl⟩
  have hag := hx_ag (polyOf q) hP_mem
  have he1 := (Classical.choose_spec (hpoly q)).2 x
  have he0 := (Classical.choose_spec (hpoly q)).2 zeroVec
  rw [patchOracle_zero W (witSlot r) hzero] at he0
  rw [← he1, hag, he0]

/-- Stage-by-stage witness oracle construction `stageW : Nat → Oracle`, bundled with its
disjointness invariant (`stageW r` is `false` on all `witSlot s j` for `s ≥ r`). -/
noncomputable def stageData : (r : Nat) → { W : Oracle // ∀ s ≥ r, ∀ j, W (witSlot s j) = false }
  | 0 => ⟨fun _ => false, fun _ _ _ => rfl⟩
  | r + 1 =>
      let prev := stageData r
      if univEXP (closeParity prev.1) (enumWord r) then
        let hstep := stageStep_exists r prev.1 (prev.2 r le_rfl)
        let x := Classical.choose hstep
        ⟨patchOracle prev.1 (witSlot r) x, fun s hs j => by
          rw [patchOracle_not_mem prev.1 (witSlot r) x (fun j' => witSlot_disjoint (by omega) j' j)]
          exact prev.2 s (by omega) j⟩
      else
        ⟨prev.1, fun s hs j => prev.2 s (by omega) j⟩

/-- Stage-`r` witness oracle in the BBF98 construction. -/
noncomputable def stageW (r : Nat) : Oracle := (stageData r).1

/-- One-step unfolding equation for `stageW (r + 1)`. -/
theorem stageW_succ (r : Nat) :
    stageW (r + 1) =
      if univEXP (closeParity (stageW r)) (enumWord r) then
        patchOracle (stageW r) (witSlot r)
          (Classical.choose (stageStep_exists r (stageData r).1 ((stageData r).2 r le_rfl)))
      else stageW r := by
  by_cases h : univEXP (closeParity (stageW r)) (enumWord r) = true
  · simp only [stageW] at h ⊢; simp [stageData, h]
  · simp only [stageW] at h ⊢; simp [stageData, h]

/-- Every `stageW r` is `false` on all future witness blocks `s ≥ r`. -/
theorem stageW_future_false (r s : Nat) (hs : r ≤ s) (j : Fin (2 ^ witLen (enumWord s).length)) :
    stageW r (witSlot s j) = false :=
  (stageData r).2 s hs j

/-- One-step query preservation: stage `r + 1` preserves `closeParity` on every query of
`univEXP (closeParity (stageW r)) (enumWord i)` for all `i ≤ r`. -/
theorem stageW_step_preserves_queries (r i : Nat) (hi : i ≤ r) :
    ∀ q ∈ univEXPQueries (closeParity (stageW r)) (enumWord i),
      closeParity (stageW (r + 1)) q = closeParity (stageW r) q := by
  intro q hq
  rw [stageW_succ]
  split
  · exact (Classical.choose_spec (stageStep_exists r (stageData r).1 ((stageData r).2 r le_rfl))).2 i hi q hq
  · rfl

/-- Multi-step query preservation: for all `k` and `i ≤ r`, `stageW (r + k)` preserves `univEXP`
and `univEXPQueries` on `enumWord i`. -/
theorem stageW_add_preserves_univEXP (r k i : Nat) (hi : i ≤ r) :
    univEXP (closeParity (stageW (r + k))) (enumWord i) = univEXP (closeParity (stageW r)) (enumWord i) ∧
    univEXPQueries (closeParity (stageW (r + k))) (enumWord i) =
      univEXPQueries (closeParity (stageW r)) (enumWord i) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      have hstep := stageW_step_preserves_queries (r + k) i (by omega)
      have hc := univEXP_oracle_congr (A := closeParity (stageW (r + k)))
        (B := closeParity (stageW (r + k + 1))) (enumWord i) hstep
      exact ⟨hc.1.trans ih.1, hc.2.trans ih.2⟩

/-- One-step point stability: `stageW (r + 1)` only modifies words in `witSlot r`, so every word
`q` with `q.length ≤ (enumWord r).length` is untouched at stage `r + 1`. -/
theorem stageW_step_eq_of_len_le (r : Nat) {q : Word} (hq : q.length ≤ (enumWord r).length) :
    stageW (r + 1) q = stageW r q := by
  rw [stageW_succ]
  split
  · apply patchOracle_not_mem
    intro j heq
    have hge := witSlot_length_ge r j
    rw [heq] at hge; omega
  · rfl

/-- One-step stability on any earlier block `witSlot i j` (`i < r`). -/
theorem stageW_step_eq_witSlot_of_lt {r i : Nat} (hi : i < r) (j : Fin (2 ^ witLen (enumWord i).length)) :
    stageW (r + 1) (witSlot i j) = stageW r (witSlot i j) := by
  rw [stageW_succ]
  split
  · exact patchOracle_not_mem _ _ _ (fun j' => witSlot_disjoint (r₁ := r) (r₂ := i) (by omega) j' j)
  · rfl

/-- Limit witness oracle `bbf98Witness`: reads `stageW` after the stabilization threshold `2 ^ (q.length + 1)`. -/
noncomputable def bbf98Witness (q : Word) : Bool :=
  stageW (2 ^ (q.length + 1)) q

/-- **The Unconditional Beigel–Buhrman–Fortnow (1998) Oracle.**
Defined as the inductive parity closure of the stage-by-stage witness oracle `bbf98Witness`. -/
noncomputable def bbf98Oracle : Oracle :=
  closeParity bbf98Witness

/-- Stabilization of `stageW s` to `bbf98Witness` on all words of length `< L` once `s ≥ 2 ^ L`. -/
theorem stageW_eq_bbf98Witness_of_ge {s : Nat} {q : Word} (hs : 2 ^ (q.length + 1) ≤ s) :
    stageW s q = bbf98Witness q := by
  obtain ⟨k, hk⟩ : ∃ k, s = 2 ^ (q.length + 1) + k := ⟨s - 2 ^ (q.length + 1), by omega⟩
  rw [hk]
  clear hs hk s
  induction k with
  | zero => rfl
  | succ k ih =>
      have hlen : q.length ≤ (enumWord (2 ^ (q.length + 1) + k)).length := by
        simp only [enumWord_length]
        have hpos : 1 ≤ 2 ^ (q.length + 1) := Nat.one_le_pow _ _ (by omega)
        have h1 : q.length + 1 ≤ Nat.log2 (2 ^ (q.length + 1) + k + 1) :=
          (Nat.le_log2 (by omega)).mpr (by omega)
        omega
      rw [← Nat.add_assoc, stageW_step_eq_of_len_le _ hlen, ih]

/-- Every `witSlot r j` freezes permanently after stage `r + 1`. -/
theorem stageW_witSlot_eq_bbf98Witness (r : Nat) (j : Fin (2 ^ witLen (enumWord r).length)) :
    bbf98Witness (witSlot r j) = stageW (r + 1) (witSlot r j) := by
  have hge : r + 1 ≤ 2 ^ ((witSlot r j).length + 1) := by
    have h1 := lt_two_pow_succ_enumWord_length r
    have h2 := witSlot_length_ge r j
    have h3 : 2 ^ ((enumWord r).length + 1) ≤ 2 ^ ((witSlot r j).length + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ ((witSlot r j).length + 1) = (r + 1) + k :=
    ⟨2 ^ ((witSlot r j).length + 1) - (r + 1), by omega⟩
  unfold bbf98Witness
  rw [hk]
  clear hge hk
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← Nat.add_assoc, stageW_step_eq_witSlot_of_lt (by omega) j, ih]

/-- Limit query freezing: for every stage `r`, `univEXP bbf98Oracle (enumWord r)` equals
`univEXP (closeParity (stageW r)) (enumWord r)`. -/
theorem univEXP_bbf98Oracle_eq_stage (r : Nat) :
    univEXP bbf98Oracle (enumWord r) = univEXP (closeParity (stageW r)) (enumWord r) := by
  let L := 2 ^ (enumWord r).length
  let s := max r (2 ^ (L + 1))
  have hs_ge_r : r ≤ s := le_max_left _ _
  have hcongr_lt : ∀ q : Word, q.length < L →
      bbf98Oracle q = closeParity (stageW s) q := by
    intro q hq
    apply closeParity_congr_lt (L := L)
    · intro u hu
      have hge : 2 ^ (u.length + 1) ≤ s :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (le_max_right _ _)
      exact (stageW_eq_bbf98Witness_of_ge hge).symm
    · exact hq
  obtain ⟨k, hk⟩ : ∃ k, s = r + k := ⟨s - r, by omega⟩
  have hpres := stageW_add_preserves_univEXP r k r le_rfl
  rw [← hk] at hpres
  have hagree : ∀ q ∈ univEXPQueries (closeParity (stageW s)) (enumWord r),
      bbf98Oracle q = closeParity (stageW s) q := by
    intro q hq
    exact hcongr_lt q ((univEXPQueries_bounds (closeParity (stageW s)) (enumWord r)).2 q hq)
  exact (univEXP_oracle_congr (enumWord r) hagree).1.trans hpres.1

/-- `closeParity W` reads `W` directly on every witness slot `witSlot r j`. -/
theorem closeParity_witSlot (W : Oracle) (r : Nat) (j : Fin (2 ^ witLen (enumWord r).length)) :
    closeParity W (witSlot r j) = W (witSlot r j) :=
  closeParity_expWitWord W _ _

/-- Exact witness characterization of `univEXP bbf98Oracle`:
`univEXP bbf98Oracle z = true ↔ ∃ w, w.length = polyVal 4 1 z.length ∧ bbf98Oracle (expWitWord z w) = true`. -/
theorem univEXP_bbf98Oracle_iff_exists_witness (z : Word) :
    univEXP bbf98Oracle z = true ↔
      ∃ w : Word, w.length = polyVal 4 1 z.length ∧ bbf98Oracle (expWitWord z w) = true := by
  let r := wordIndex z
  have hz : enumWord r = z := enumWord_wordIndex z
  rw [← hz, univEXP_bbf98Oracle_eq_stage r]
  constructor
  · intro htrue
    have hst : stageW (r + 1) = patchOracle (stageW r) (witSlot r)
        (Classical.choose (stageStep_exists r (stageData r).1 ((stageData r).2 r le_rfl))) := by
      rw [stageW_succ, htrue]; rfl
    have hx_ne : Classical.choose (stageStep_exists r (stageData r).1 ((stageData r).2 r le_rfl)) ≠ zeroVec :=
      (Classical.choose_spec (stageStep_exists r (stageData r).1 ((stageData r).2 r le_rfl))).1
    have hex : ∃ j : Fin (2 ^ witLen (enumWord r).length),
        Classical.choose (stageStep_exists r (stageData r).1 ((stageData r).2 r le_rfl)) j = true := by
      by_contra hall
      push Not at hall
      apply hx_ne; funext j
      exact Bool.eq_false_iff.mpr (hall j)
    rcases hex with ⟨j, hj⟩
    refine ⟨natToFixedWord (witLen (enumWord r).length) j.val, natToFixedWord_length _ _, ?_⟩
    change bbf98Oracle (witSlot r j) = true
    rw [bbf98Oracle, closeParity_witSlot, stageW_witSlot_eq_bbf98Witness, hst,
      patchOracle_slot _ (witSlot_injective r) _ j, hj]
  · rintro ⟨w, hw, hor⟩
    by_contra hfalse
    have hff : univEXP (closeParity (stageW r)) (enumWord r) = false := Bool.eq_false_iff.mpr hfalse
    have hst : stageW (r + 1) = stageW r := by
      rw [stageW_succ, hff]; rfl
    let j : Fin (2 ^ witLen (enumWord r).length) :=
      ⟨bitsToNat w, by simp only [witLen]; rw [← hw]; exact bitsToNat_lt_pow_two w⟩
    have hw_eq : natToFixedWord (witLen (enumWord r).length) j.val = w := by
      simp only [j, witLen, ← hw]; exact natToFixedWord_bitsToNat
    have hslot_eq : witSlot r j = expWitWord (enumWord r) w := by
      simp only [witSlot, hw_eq]
    rw [← hslot_eq, bbf98Oracle, closeParity_witSlot, stageW_witSlot_eq_bbf98Witness, hst,
      stageW_future_false r r le_rfl j] at hor
    cases hor

/-- `univEXP bbf98Oracle` belongs to `InNP bbf98Oracle`. -/
theorem bbf98_univEXP_inNP : InNP bbf98Oracle (univEXP bbf98Oracle) := by
  let ver : OracleProg := .seq (.prim (.cons true)) .query
  let TV : Nat → Nat := fun n => 8 * n + 4 * polyVal 4 1 n + 30
  have hTVp : PolyBound TV :=
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 8) polyBound_id)
      (polyBound_mul (polyBound_const 4) (polyBound_polyVal 4 1))) (polyBound_const 30)
  have hrun : ∀ x w, w.length = polyVal 4 1 x.length →
      runProg bbf98Oracle (TV x.length) ver (pairWord x w) =
        ⟨some [bbf98Oracle (expWitWord x w)],
          primCost (.cons true) (pairWord x w) + ((expWitWord x w).length + 1) + 1,
          [expWitWord x w], ()⟩ := by
    intro x w hw
    have hc := runProg_prim bbf98Oracle (.cons true) (pairWord x w)
      (2 * (pairWord x w).length + 5) (by simp [primCost, evalPrim]; omega)
    have hq := runProg_query bbf98Oracle (expWitWord x w) ((expWitWord x w).length + 2) (by omega)
    have hseq := runProg_seq (by simpa [evalPrim, expWitWord] using hc) hq (fuel := TV x.length) (by
      simp only [primCost, evalPrim, expWitWord_length, pairWord_length, List.length_cons, hw, TV]; omega)
    exact hseq
  refine ⟨ver, 4, 1, TV, hTVp, fun x w hw => by rw [hrun x w hw]; rfl, fun x => ?_⟩
  rw [univEXP_bbf98Oracle_iff_exists_witness]
  unfold acceptWitnessCount
  rw [List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨w, hw, hor⟩
    refine ⟨w, List.mem_filter.mpr ⟨(mem_allWords _ _).mpr hw, ?_⟩⟩
    rw [hrun x w hw]; simp [ExecResult.accepts, headBit, hor]
  · rintro ⟨w, hmem⟩
    rcases List.mem_filter.mp hmem with ⟨hwm, hacc⟩
    have hw : w.length = polyVal 4 1 x.length := (mem_allWords _ _).mp hwm
    rw [hrun x w hw] at hacc
    exact ⟨w, hw, by simpa [ExecResult.accepts, headBit] using hacc⟩

/-- **BBF98 Parity Collapse on `bbf98Oracle` (`P^A = ⊕P^A`).** -/
theorem bbf98_P_eq_ParityP (L : Lang) :
    InP bbf98Oracle L ↔ InParityP bbf98Oracle L :=
  closeParity_P_eq_ParityP bbf98Witness L

/-- **BBF98 Unique-Witness Collapse on `bbf98Oracle` (`P^A = UP^A`).** -/
theorem bbf98_P_eq_UP (L : Lang) :
    InP bbf98Oracle L ↔ InUP bbf98Oracle L :=
  closeParity_P_eq_UP bbf98Witness L

/-- **BBF98 Full Exponential Collapse of `NP` (`NP^A = EXP^A`).** -/
theorem bbf98_NP_eq_EXP (L : Lang) :
    InNP bbf98Oracle L ↔ InEXP bbf98Oracle L := by
  constructor
  · exact inNP_sub_inEXP bbf98Oracle
  · intro hL
    exact inNP_closed_under_polyManyOneRed (univEXP_complete bbf98Oracle hL) bbf98_univEXP_inNP

/-- **BBF98 Separation (`P^A ≠ NP^A`).**
Follows immediately from `NP^A = EXP^A` and the relativized deterministic time hierarchy `P^A ⊊ EXP^A`. -/
theorem bbf98_P_ne_NP : ¬ (∀ L : Lang, InNP bbf98Oracle L → InP bbf98Oracle L) := by
  intro hall
  obtain ⟨hexp, hnotP⟩ := relativized_time_hierarchy_P_ne_EXP bbf98Oracle
  exact hnotP (hall (diagP bbf98Oracle) ((bbf98_NP_eq_EXP _).mpr hexp))

end PNP.BBF98


