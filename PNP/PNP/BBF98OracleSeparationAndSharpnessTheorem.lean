/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBF98ParityClosureAndChevalleyCore

/-!
# Beigel–Buhrman–Fortnow (1998) Oracle Separation, Valiant–Vazirani Non-Derandomizability, and Sharpness

This module completes the formalization of Richard Beigel, Harry Buhrman, and Lance Fortnow,
*"NP might not be as easy as detecting unique solutions"*, *Proceedings of the Thirtieth Annual
ACM Symposium on Theory of Computing (STOC 1998)*, pp. 203–208, `doi:10.1145/276698.276737`,
together with the relativized randomized isolation lemma of Leslie G. Valiant and Vijay V.
Vazirani, *"NP is as easy as detecting unique solutions"*, *Theoretical Computer Science*
**47**(1):85–93 (1986), `doi:10.1016/0304-3975(86)90135-0`.

## Main Results

1. **Relativized Valiant–Vazirani Isolation (`valiant_vazirani_collapse_of_P_eq_ParityP`, Section 1).**
   Using pairwise-independent affine hashing over `GF(2)` and six independent trials per hash
   dimension `k ∈ {0, …, m + 2}`, we prove that whenever `P^A = ⊕P^A`, every language in `NP^A`
   belongs to both `RP^A` and `BPP^A`.
2. **Flagship Oracle Separation Theorems (Section 2).**
   - `bbf98_exists_oracle_P_eq_ParityP_and_NP_eq_EXP`: `∃ A, P^A = ⊕P^A = UP^A ∧ NP^A = EXP^A ∧ P^A ≠ NP^A`.
   - `bbf98_valiant_vazirani_nonderandomizable_rel`: exhibits `A` satisfying the complete sharp
     relativized chain `P^A = UP^A = ⊕P^A ⊊ RP^A = BPP^A = NP^A = EXP^A`, demonstrating that
     Valiant–Vazirani's randomized reduction cannot be derandomized by relativizing techniques.
   - `bbf98_unique_sat_easy_np_hard_rel`: exhibits `A` where `PromiseUSAT^A` is solved in `P^A`
     while `NP^A = EXP^A ≠ P^A`.
3. **Sharpness Theorems and Executable Witnesses (Section 3).**
   - `gf2_chevalley_warning_degree_sharp`: the degree-`M` polynomial `∏_{j < M} (1 ⊕ x_j)` has
     exact root count `1` (odd), showing the degree bound `∑ deg(P_i) < M` is exact.
   - `coding_length_quadratic_vs_linear_sharpness`: contrasts quadratic coding length (`L ≥ t^2`,
     where `deg ≤ |z|` closes inductively) with linear coding length (where `k`-fold nesting
     drives degree up to `t^k`).
   - `bbf98_decide_witnesses`: kernel-checked `decide` witnesses for `M = 3` and `M = 4` `GF(2)`
     Chevalley–Warning systems, the degree-`3` sharpness barrier, and `m = 2` affine-hash
     isolation.
-/

set_option autoImplicit false

namespace PNP.BBF98

/-! ## Section 1: Relativized Valiant–Vazirani Isolation (`NP^A ⊆ RP^{⊕P^A}`) -/

/-- `evalAffHashWordAux n h w` is independent of the fuel `n` whenever `h.length ≤ n`. -/
theorem evalAffHashWordAux_congr :
    ∀ (b n₁ n₂ : Nat) (h w : Word),
      h.length ≤ b → h.length ≤ n₁ → h.length ≤ n₂ →
      evalAffHashWordAux n₁ h w = evalAffHashWordAux n₂ h w := by
  intro b
  induction b with
  | zero =>
      intro n₁ n₂ h w hb _ _
      have hnil : h = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      cases n₁ <;> cases n₂ <;> rfl
  | succ b ih =>
      intro n₁ n₂ h w hb hn₁ hn₂
      cases h with
      | nil =>
          cases n₁ <;> cases n₂ <;> rfl
      | cons c cs =>
          cases n₁ with
          | zero => simp at hn₁
          | succ m₁ =>
              cases n₂ with
              | zero => simp at hn₂
              | succ m₂ =>
                  simp only [evalAffHashWordAux]
                  cases hu : unpairWord (c :: cs) with
                  | none => simp only
                  | some pr =>
                      rcases pr with ⟨rowEntry, rest⟩
                      have heq := eq_pairWord_of_unpairWord hu
                      have hlen : (c :: cs).length = 2 * rowEntry.length + rest.length + 2 := by
                        rw [heq, pairWord_length]
                      cases ur : unpairWord rowEntry with
                      | none => simp only [ur]
                      | some rr =>
                          rcases rr with ⟨row, offsetWord⟩
                          simp only [ur]
                          congr 1
                          exact ih m₁ m₂ rest w (by omega) (by omega) (by omega)

/-- Evaluating `evalAffHashWord` on a paired row entry `(pairWord row [b], rest)` checks the
first affine constraint `gf2Dot row w == b` and recurses on `rest`. -/
theorem evalAffHashWord_pair (row : Word) (b : Bool) (rest w : Word) :
    evalAffHashWord (pairWord (pairWord row [b]) rest) w =
      ((gf2Dot row w == b) && evalAffHashWord rest w) := by
  unfold evalAffHashWord
  have hlen : (pairWord (pairWord row [b]) rest).length =
      (2 * (2 * row.length + 3) + rest.length + 1) + 1 := by
    simp [pairWord_length]
  rw [hlen]
  simp only [evalAffHashWordAux, unpairWord_pairWord, headBit]
  congr 1
  exact evalAffHashWordAux_congr rest.length (2 * (2 * row.length + 3) + rest.length + 1)
    rest.length rest w le_rfl (by omega) le_rfl

/-- Evaluates `k` flat-packed affine hash constraints over `GF(2)` from a bitstring `r`,
where each constraint consumes `m` dot-product bits followed by `1` offset bit. -/
def evalFlatAffHash (m : Nat) : Nat → Word → Word → Bool
  | 0, _, _ => true
  | k + 1, r, w =>
      (gf2Dot (r.take m) w == headBit (r.drop m)) && evalFlatAffHash m k (r.drop (m + 1)) w

/-- Packs `k` flat affine hash rows of width `m + 1` from `r` into the paired format accepted
by `evalAffHashWord`, accumulating onto `acc`. -/
def packAffHashAux (m : Nat) : Nat → Word → Word → Word
  | 0, _, acc => acc
  | k + 1, r, acc =>
      packAffHashAux m k (r.drop (m + 1))
        (pairWord (pairWord (r.take m) [headBit (r.drop m)]) acc)

/-- Evaluating `evalAffHashWord` on `packAffHashAux m k r acc` equals the conjunction of
`evalFlatAffHash m k r w` and `evalAffHashWord acc w`. -/
theorem evalAffHashWord_packAffHashAux (m : Nat) :
    ∀ (k : Nat) (r acc w : Word),
      evalAffHashWord (packAffHashAux m k r acc) w =
        (evalFlatAffHash m k r w && evalAffHashWord acc w) := by
  intro k
  induction k with
  | zero =>
      intro r acc w
      simp [packAffHashAux, evalFlatAffHash]
  | succ k ih =>
      intro r acc w
      simp only [packAffHashAux, evalFlatAffHash, ih, evalAffHashWord_pair]
      cases gf2Dot (r.take m) w == headBit (r.drop m) <;>
        cases evalFlatAffHash m k (r.drop (m + 1)) w <;>
        cases evalAffHashWord acc w <;> rfl

/-- Length upper bound for `packAffHashAux m k r acc`. -/
theorem packAffHashAux_length_le (m : Nat) :
    ∀ (k : Nat) (r acc : Word),
      (packAffHashAux m k r acc).length ≤ acc.length + k * (4 * m + 12) := by
  intro k
  induction k with
  | zero => intro r acc; simp [packAffHashAux]
  | succ k ih =>
      intro r acc
      simp only [packAffHashAux]
      have h1 := ih (r.drop (m + 1)) (pairWord (pairWord (r.take m) [headBit (r.drop m)]) acc)
      have htake : (r.take m).length ≤ m := List.length_take_le m r
      simp only [pairWord_length, List.length_cons, List.length_nil] at h1
      have hmul : (k + 1) * (4 * m + 12) = k * (4 * m + 12) + (4 * m + 12) := by ring
      omega

/-- `evalFlatAffHash m k r w` depends only on the first `k * (m + 1)` bits of `r`. -/
theorem evalFlatAffHash_take (m : Nat) :
    ∀ (k : Nat) (r w : Word),
      evalFlatAffHash m k (r.take (k * (m + 1))) w = evalFlatAffHash m k r w := by
  intro k
  induction k with
  | zero => intro r w; rfl
  | succ k ih =>
      intro r w
      have hkm : (k + 1) * (m + 1) = (m + 1) + k * (m + 1) := by ring
      have ht1 : (r.take ((k + 1) * (m + 1))).take m = r.take m := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have hd1 : headBit ((r.take ((k + 1) * (m + 1))).drop m) = headBit (r.drop m) := by
        rw [List.drop_take]
        have hpos : 0 < (k + 1) * (m + 1) - m := by omega
        cases hd : r.drop m with
        | nil => simp
        | cons b bs =>
            cases hsub : (k + 1) * (m + 1) - m with
            | zero => omega
            | succ d => simp [headBit]
      have hd2 : (r.take ((k + 1) * (m + 1))).drop (m + 1) = (r.drop (m + 1)).take (k * (m + 1)) := by
        rw [List.drop_take]; congr 1; omega
      simp only [evalFlatAffHash, ht1, hd1, hd2, ih]

/-- Flips bit `j` (0-indexed) of a binary word, leaving out-of-range indices unchanged. -/
def flipWordAt : Nat → Word → Word
  | _, [] => []
  | 0, b :: bs => (!b) :: bs
  | j + 1, b :: bs => b :: flipWordAt j bs

/-- `flipWordAt` preserves word length. -/
@[simp] theorem flipWordAt_length (j : Nat) (w : Word) : (flipWordAt j w).length = w.length := by
  induction j generalizing w with
  | zero => cases w <;> simp [flipWordAt]
  | succ j ih => cases w <;> simp [flipWordAt, ih]

/-- `flipWordAt j` is an involution. -/
@[simp] theorem flipWordAt_involutive (j : Nat) (w : Word) : flipWordAt j (flipWordAt j w) = w := by
  induction j generalizing w with
  | zero => cases w <;> simp [flipWordAt]
  | succ j ih => cases w <;> simp [flipWordAt, ih]

/-- Helper: if `l₁` has no duplicates and `l₁ ⊆ l₂`, then `l₁.length ≤ l₂.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : l₁ ⊆ l₂) : l₁.length ≤ l₂.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  exact le_trans (Finset.card_le_card (fun x hx =>
    List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))) (List.toFinset_card_le l₂)

/-- Flipping bit `j` of `row` XORs `w[j]` into `gf2Dot row w`. -/
theorem gf2Dot_flipWordAt :
    ∀ (j : Nat) (row w : Word) (_hj1 : j < row.length) (hj2 : j < w.length),
      gf2Dot (flipWordAt j row) w = Bool.xor (gf2Dot row w) (w[j]'hj2) := by
  intro j
  induction j with
  | zero =>
      intro row w hj1 hj2
      cases row with
      | nil => simp at hj1
      | cons a as =>
          cases w with
          | nil => simp at hj2
          | cons b bs =>
              simp only [flipWordAt, gf2Dot, List.getElem_cons_zero]
              cases a <;> cases b <;> cases gf2Dot as bs <;> rfl
  | succ j ih =>
      intro row w hj1 hj2
      cases row with
      | nil => simp at hj1
      | cons a as =>
          cases w with
          | nil => simp at hj2
          | cons b bs =>
              simp only [flipWordAt, gf2Dot, List.getElem_cons_succ]
              rw [ih as bs (by simp at hj1; omega) (by simp at hj2; omega)]
              cases a && b <;> cases gf2Dot as bs <;> cases bs[j]'(by simp at hj2; omega) <;> rfl

/-- Helper: if an involution `f` on `allWords m` toggles a Boolean predicate `P`, then
`P` holds on exactly half of `allWords m`. -/
theorem count_allWords_half_of_toggle (m : Nat) (P : Word → Bool) (f : Word → Word)
    (hlen : ∀ w, (f w).length = w.length) (hinv : ∀ w, f (f w) = w)
    (htog : ∀ w, w.length = m → P (f w) = !P w) :
    2 * ((allWords m).filter P).length = 2 ^ m := by
  have hbij : ((allWords m).filter P).length = ((allWords m).filter (fun w => !P w)).length := by
    have hsub1 : ((allWords m).filter P).map f ⊆ (allWords m).filter (fun w => !P w) := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rcases List.mem_filter.mp hx with ⟨hxm, hPx⟩
      have hxl : x.length = m := (mem_allWords _ _).mp hxm
      exact List.mem_filter.mpr ⟨(mem_allWords _ _).mpr (by rw [hlen, hxl]), by simp [htog x hxl, hPx]⟩
    have hsub2 : ((allWords m).filter (fun w => !P w)).map f ⊆ (allWords m).filter P := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rcases List.mem_filter.mp hx with ⟨hxm, hPx⟩
      have hxl : x.length = m := (mem_allWords _ _).mp hxm
      exact List.mem_filter.mpr ⟨(mem_allWords _ _).mpr (by rw [hlen, hxl]), by
        have hnp : P x = false := by simpa using hPx
        simp [htog x hxl, hnp]⟩
    have hinj : Function.Injective f := fun x y hxy => by
      have := congrArg f hxy; simpa [hinv] using this
    have hnd1 : (((allWords m).filter P).map f).Nodup :=
      ((allWords_nodup m).filter P).map hinj
    have hnd2 : (((allWords m).filter (fun w => !P w)).map f).Nodup :=
      ((allWords_nodup m).filter (fun w => !P w)).map hinj
    have hle1 : ((allWords m).filter P).length ≤ ((allWords m).filter (fun w => !P w)).length := by
      simpa using nodup_length_le_of_subset hnd1 hsub1
    have hle2 : ((allWords m).filter (fun w => !P w)).length ≤ ((allWords m).filter P).length := by
      simpa using nodup_length_le_of_subset hnd2 hsub2
    omega
  have hpart : ((allWords m).filter P).length + ((allWords m).filter (fun w => !P w)).length =
      (allWords m).length := by
    generalize allWords m = l
    induction l with
    | nil => simp
    | cons a rest ih => cases hP : P a <;> simp [hP] <;> omega
  rw [allWords_length] at hpart
  omega

/-- Single affine constraint uniformity: for every `w`, exactly `2 ^ m` of the `2 ^ (m + 1)`
row-offset strings `(row, b)` satisfy `gf2Dot row w == b`. -/
theorem evalFlatAffHash_one_row_count (m : Nat) (w : Word) :
    ((allWords (m + 1)).filter (fun r => gf2Dot (r.take m) w == headBit (r.drop m))).length = 2 ^ m := by
  have hsplit := count_allWords_append m 1 (fun row b => gf2Dot row w == headBit b)
  have hcongr : (allWords (m + 1)).filter (fun r => gf2Dot (r.take m) w == headBit (r.drop m)) =
      (allWords (m + 1)).filter (fun r => gf2Dot (r.take m) w == headBit (r.drop m)) := rfl
  rw [hsplit]
  have hmap : (allWords m).map (fun row =>
      ((allWords 1).filter (fun b => gf2Dot row w == headBit b)).length) =
      (allWords m).map (fun _ => 1) := by
    apply List.map_congr_left
    intro row _
    cases gf2Dot row w <;> decide
  rw [hmap]
  have hsum1 : ∀ l : List Word, (l.map (fun _ => 1)).sum = l.length := by
    intro l; induction l with | nil => simp | cons _ _ _ => simp; omega
  rw [hsum1, allWords_length]

/-- Single-point uniformity across `k` independent affine hash rows:
`2 ^ k * |{r ∈ {0,1}^{k(m+1)} | H_r(w) = 0}| = 2 ^ (k * (m + 1))`. -/
theorem evalFlatAffHash_single_count (m : Nat) (w : Word) :
    ∀ k : Nat,
      2 ^ k * ((allWords (k * (m + 1))).filter (fun r => evalFlatAffHash m k r w)).length =
        2 ^ (k * (m + 1)) := by
  intro k
  induction k with
  | zero => simp [evalFlatAffHash, allWords]
  | succ k ih =>
      have hlen : (k + 1) * (m + 1) = (m + 1) + k * (m + 1) := by ring
      have hcongr : (allWords ((m + 1) + k * (m + 1))).filter (fun r => evalFlatAffHash m (k + 1) r w) =
          (allWords ((m + 1) + k * (m + 1))).filter (fun r =>
            (gf2Dot ((r.take (m + 1)).take m) w == headBit ((r.take (m + 1)).drop m)) &&
            evalFlatAffHash m k (r.drop (m + 1)) w) := by
        apply List.filter_congr; intro r _
        have ht : (r.take (m + 1)).take m = r.take m := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hd : headBit ((r.take (m + 1)).drop m) = headBit (r.drop m) := by
          rw [List.drop_take]
          cases r.drop m with
          | nil => simp
          | cons b bs => simp [headBit]
        simp only [evalFlatAffHash, ht, hd]
      rw [hlen, hcongr]
      rw [count_allWords_append (m + 1) (k * (m + 1)) (fun r1 r2 =>
        (gf2Dot (r1.take m) w == headBit (r1.drop m)) && evalFlatAffHash m k r2 w)]
      have hmap : (allWords (m + 1)).map (fun r1 =>
            ((allWords (k * (m + 1))).filter (fun r2 =>
              (gf2Dot (r1.take m) w == headBit (r1.drop m)) && evalFlatAffHash m k r2 w)).length) =
          (allWords (m + 1)).map (fun r1 =>
            if gf2Dot (r1.take m) w == headBit (r1.drop m) then
              ((allWords (k * (m + 1))).filter (fun r2 => evalFlatAffHash m k r2 w)).length
            else 0) := by
        apply List.map_congr_left; intro r1 _
        cases h1 : (gf2Dot (r1.take m) w == headBit (r1.drop m)) <;> simp
      rw [hmap]
      have hsum_ite : ∀ (l : List Word) (P : Word → Bool) (c : Nat),
          (l.map (fun u => if P u then c else 0)).sum = (l.filter P).length * c := by
        intro l P c
        induction l with
        | nil => simp
        | cons u us ihu => cases hP : P u <;> simp [hP, ihu]; ring
      rw [hsum_ite, evalFlatAffHash_one_row_count]
      have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hpow2 : 2 ^ ((m + 1) + k * (m + 1)) = 2 * 2 ^ m * 2 ^ (k * (m + 1)) := by
        rw [Nat.pow_add, Nat.pow_succ]; ring
      rw [hpow1, hpow2]
      calc 2 * 2 ^ k * (2 ^ m * ((allWords (k * (m + 1))).filter (fun r2 => evalFlatAffHash m k r2 w)).length)
          = 2 * 2 ^ m * (2 ^ k * ((allWords (k * (m + 1))).filter (fun r2 => evalFlatAffHash m k r2 w)).length) := by
            ring
        _ = 2 * 2 ^ m * 2 ^ (k * (m + 1)) := by rw [ih]

/-- Pairwise collision uniformity for one affine constraint: for distinct `m`-bit words `w₁ ≠ w₂`,
exactly `1/4` of `(row, b) ∈ {0,1}^{m+1}` satisfy both `gf2Dot row w₁ = b` and `gf2Dot row w₂ = b`. -/
theorem evalFlatAffHash_one_row_pair_count (m : Nat) (w₁ w₂ : Word)
    (h1 : w₁.length = m) (h2 : w₂.length = m) (hne : w₁ ≠ w₂) :
    4 * ((allWords (m + 1)).filter (fun r =>
      (gf2Dot (r.take m) w₁ == headBit (r.drop m)) &&
      (gf2Dot (r.take m) w₂ == headBit (r.drop m)))).length = 2 ^ (m + 1) := by
  have hex : ∃ (j : Nat) (hj1 : j < w₁.length) (hj2 : j < w₂.length), w₁[j]'hj1 ≠ w₂[j]'hj2 := by
    by_contra hall
    push Not at hall
    apply hne
    exact List.ext_getElem (by omega) (fun i hi1 hi2 => hall i hi1 hi2)
  rcases hex with ⟨j, hj1, hj2, hdiff⟩
  have hhalf : 2 * ((allWords m).filter (fun row => gf2Dot row w₁ == gf2Dot row w₂)).length = 2 ^ m := by
    apply count_allWords_half_of_toggle m (fun row => gf2Dot row w₁ == gf2Dot row w₂) (flipWordAt j)
      (flipWordAt_length j) (flipWordAt_involutive j)
    intro row hrow
    have hf1 := gf2Dot_flipWordAt j row w₁ (by omega) hj1
    have hf2 := gf2Dot_flipWordAt j row w₂ (by omega) hj2
    rw [hf1, hf2]
    cases hb1 : w₁[j]'hj1 <;> cases hb2 : w₂[j]'hj2
    · exact False.elim (hdiff (by rw [hb1, hb2]))
    · cases gf2Dot row w₁ <;> cases gf2Dot row w₂ <;> rfl
    · cases gf2Dot row w₁ <;> cases gf2Dot row w₂ <;> rfl
    · exact False.elim (hdiff (by rw [hb1, hb2]))
  rw [count_allWords_append m 1 (fun row b =>
    (gf2Dot row w₁ == headBit b) && (gf2Dot row w₂ == headBit b))]
  have hmap : (allWords m).map (fun row =>
      ((allWords 1).filter (fun b =>
        (gf2Dot row w₁ == headBit b) && (gf2Dot row w₂ == headBit b))).length) =
      (allWords m).map (fun row => if gf2Dot row w₁ == gf2Dot row w₂ then 1 else 0) := by
    apply List.map_congr_left; intro row _
    cases gf2Dot row w₁ <;> cases gf2Dot row w₂ <;> decide
  rw [hmap]
  have hsum_ite : ∀ (l : List Word) (P : Word → Bool),
      (l.map (fun u => if P u then 1 else 0)).sum = (l.filter P).length := by
    intro l P
    induction l with
    | nil => simp
    | cons u us ih =>
        cases hP : P u
        · simp [hP, ih]
        · simp [hP, ih]; omega
  rw [hsum_ite, Nat.pow_succ]
  omega

/-- Pairwise independence across `k` affine hash rows: for distinct `m`-bit words `w₁ ≠ w₂`,
`2 ^ (2 * k) * |{r ∈ {0,1}^{k(m+1)} | H_r(w₁) = 0 ∧ H_r(w₂) = 0}| = 2 ^ (k * (m + 1))`. -/
theorem evalFlatAffHash_pair_count (m : Nat) (w₁ w₂ : Word)
    (h1 : w₁.length = m) (h2 : w₂.length = m) (hne : w₁ ≠ w₂) :
    ∀ k : Nat,
      2 ^ (2 * k) * ((allWords (k * (m + 1))).filter (fun r =>
        evalFlatAffHash m k r w₁ && evalFlatAffHash m k r w₂)).length =
        2 ^ (k * (m + 1)) := by
  intro k
  induction k with
  | zero => simp [evalFlatAffHash, allWords]
  | succ k ih =>
      have hlen : (k + 1) * (m + 1) = (m + 1) + k * (m + 1) := by ring
      have hcongr : (allWords ((m + 1) + k * (m + 1))).filter (fun r =>
            evalFlatAffHash m (k + 1) r w₁ && evalFlatAffHash m (k + 1) r w₂) =
          (allWords ((m + 1) + k * (m + 1))).filter (fun r =>
            ((gf2Dot ((r.take (m + 1)).take m) w₁ == headBit ((r.take (m + 1)).drop m)) &&
             (gf2Dot ((r.take (m + 1)).take m) w₂ == headBit ((r.take (m + 1)).drop m))) &&
            (evalFlatAffHash m k (r.drop (m + 1)) w₁ && evalFlatAffHash m k (r.drop (m + 1)) w₂)) := by
        apply List.filter_congr; intro r _
        have ht : (r.take (m + 1)).take m = r.take m := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hd : headBit ((r.take (m + 1)).drop m) = headBit (r.drop m) := by
          rw [List.drop_take]
          cases r.drop m with
          | nil => simp
          | cons b bs => simp [headBit]
        simp only [evalFlatAffHash, ht, hd]
        cases gf2Dot (r.take m) w₁ == headBit (r.drop m) <;>
          cases gf2Dot (r.take m) w₂ == headBit (r.drop m) <;>
          cases evalFlatAffHash m k (r.drop (m + 1)) w₁ <;>
          cases evalFlatAffHash m k (r.drop (m + 1)) w₂ <;> rfl
      rw [hlen, hcongr]
      rw [count_allWords_append (m + 1) (k * (m + 1)) (fun r1 r2 =>
        ((gf2Dot (r1.take m) w₁ == headBit (r1.drop m)) &&
         (gf2Dot (r1.take m) w₂ == headBit (r1.drop m))) &&
        (evalFlatAffHash m k r2 w₁ && evalFlatAffHash m k r2 w₂))]
      have hmap : (allWords (m + 1)).map (fun r1 =>
            ((allWords (k * (m + 1))).filter (fun r2 =>
              ((gf2Dot (r1.take m) w₁ == headBit (r1.drop m)) &&
               (gf2Dot (r1.take m) w₂ == headBit (r1.drop m))) &&
              (evalFlatAffHash m k r2 w₁ && evalFlatAffHash m k r2 w₂))).length) =
          (allWords (m + 1)).map (fun r1 =>
            if (gf2Dot (r1.take m) w₁ == headBit (r1.drop m)) &&
               (gf2Dot (r1.take m) w₂ == headBit (r1.drop m)) then
              ((allWords (k * (m + 1))).filter (fun r2 =>
                evalFlatAffHash m k r2 w₁ && evalFlatAffHash m k r2 w₂)).length
            else 0) := by
        apply List.map_congr_left; intro r1 _
        cases h12 : ((gf2Dot (r1.take m) w₁ == headBit (r1.drop m)) &&
            (gf2Dot (r1.take m) w₂ == headBit (r1.drop m))) <;> simp
      rw [hmap]
      have hsum_ite : ∀ (l : List Word) (P : Word → Bool) (c : Nat),
          (l.map (fun u => if P u then c else 0)).sum = (l.filter P).length * c := by
        intro l P c
        induction l with
        | nil => simp
        | cons u us ihu => cases hP : P u <;> simp [hP, ihu]; ring
      rw [hsum_ite]
      have hone := evalFlatAffHash_one_row_pair_count m w₁ w₂ h1 h2 hne
      have hpow1 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add]; ring
      rw [hpow1, Nat.pow_add]
      calc 4 * 2 ^ (2 * k) * (((allWords (m + 1)).filter (fun r1 =>
              (gf2Dot (r1.take m) w₁ == headBit (r1.drop m)) &&
              (gf2Dot (r1.take m) w₂ == headBit (r1.drop m)))).length *
              ((allWords (k * (m + 1))).filter (fun r2 =>
                evalFlatAffHash m k r2 w₁ && evalFlatAffHash m k r2 w₂)).length)
          = (4 * ((allWords (m + 1)).filter (fun r1 =>
              (gf2Dot (r1.take m) w₁ == headBit (r1.drop m)) &&
              (gf2Dot (r1.take m) w₂ == headBit (r1.drop m)))).length) *
            (2 ^ (2 * k) * ((allWords (k * (m + 1))).filter (fun r2 =>
              evalFlatAffHash m k r2 w₁ && evalFlatAffHash m k r2 w₂)).length) := by ring
        _ = 2 ^ (m + 1) * 2 ^ (k * (m + 1)) := by rw [hone, ih]

/-- Double-sum exchange over two finite lists. -/
theorem list_sum_map_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    (l₁.map (fun a => (l₂.map (fun b => f a b)).sum)).sum =
      (l₂.map (fun b => (l₁.map (fun a => f a b)).sum)).sum := by
  induction l₁ with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction l₂ with
      | nil => simp
      | cons b bs ih =>
          change 0 = 0 + (bs.map (fun _ => 0)).sum
          rw [← ih]; rfl
  | cons a as iha =>
      simp only [List.map_cons, List.sum_cons, iha]
      clear iha
      induction l₂ with
      | nil => simp
      | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega

/-- For any nodup list `S` and predicate `P`, `c * (c - 1)` counts ordered distinct pairs in
`S.filter P`, where `c = (S.filter P).length`. -/
theorem filter_length_mul_pred (S : List Word) (hnd : S.Nodup) (P : Word → Bool) :
    let c := (S.filter P).length
    c * (c - 1) = (S.map (fun w₁ =>
      (S.map (fun w₂ => if decide (w₁ ≠ w₂) && P w₁ && P w₂ then 1 else 0)).sum)).sum := by
  intro c
  have hrow : ∀ w₁ ∈ S,
      (S.map (fun w₂ => if decide (w₁ ≠ w₂) && P w₁ && P w₂ then 1 else 0)).sum =
        if P w₁ then c - 1 else 0 := by
    intro w₁ hw₁
    by_cases hP1 : P w₁ = true
    · simp only [hP1, Bool.and_true, ↓reduceIte]
      have hsum : ∀ (l : List Word), l.Nodup →
          (l.map (fun w₂ => if decide (w₁ ≠ w₂) && P w₂ then 1 else 0)).sum =
            if w₁ ∈ l then (l.filter P).length - 1 else (l.filter P).length := by
        intro l hl
        induction l with
        | nil => simp
        | cons u us ih =>
            rcases List.nodup_cons.mp hl with ⟨hnu, hl'⟩
            simp only [List.map_cons, List.sum_cons, ih hl', List.mem_cons]
            by_cases hu : w₁ = u
            · subst hu
              have hnot : w₁ ∉ us := hnu
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
                ↓reduceIte, Nat.zero_add, hnot, true_or, List.filter_cons, hP1, List.length_cons]
              omega
            · have hne : decide (w₁ ≠ u) = true := decide_eq_true hu
              simp only [hne, Bool.true_and, hu, false_or]
              by_cases hmem : w₁ ∈ us
              · have hpos : 0 < (us.filter P).length := by
                  rw [List.length_pos_iff_exists_mem]
                  exact ⟨w₁, List.mem_filter.mpr ⟨hmem, hP1⟩⟩
                cases hPu : P u
                · simp [hmem, hPu]
                · simp [hmem, hPu]; omega
              · cases hPu : P u
                · simp [hmem, hPu]
                · simp [hmem, hPu]; omega
      rw [hsum S hnd, ite_eq_left_of_eq_true _ _ (eq_true hw₁)]
    · have hPf : P w₁ = false := Bool.eq_false_iff.mpr hP1
      simp only [hPf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      induction S with | nil => simp | cons _ _ _ => simp
  rw [List.map_congr_left hrow]
  have hsum_ite : ∀ (l : List Word) (k : Nat),
      (l.map (fun w => if P w then k else 0)).sum = (l.filter P).length * k := by
    intro l k
    induction l with
    | nil => simp
    | cons u us ih => cases hPu : P u <;> simp [hPu, ih]; ring
  rw [hsum_ite]

/-- **Combinatorial Valiant–Vazirani Isolation Bound (1986, `doi:10.1016/0304-3975(86)90135-0`).**
For any non-empty nodup set `S ⊆ {0, 1}^m`, choosing `k = Nat.log2 S.length + 2` satisfies
`2 ≤ k ≤ m + 2` and isolates `S` to a unique element on at least `3/16` of all affine hashes
`r ∈ {0, 1}^{k * (m + 1)}`. -/
theorem vv_isolation_count_ge (m : Nat) (S : List Word) (hnd : S.Nodup)
    (hmem : ∀ w ∈ S, w.length = m) (hne : 1 ≤ S.length) :
    let k := Nat.log2 S.length + 2
    2 ≤ k ∧ k ≤ m + 2 ∧
      3 * 2 ^ (k * (m + 1)) ≤
        16 * ((allWords (k * (m + 1))).filter (fun r =>
          (S.filter (fun w => evalFlatAffHash m k r w)).length == 1)).length := by
  intro k
  have hS_le : S.length ≤ 2 ^ m := by
    have hsub : S ⊆ allWords m := fun w hw => (mem_allWords m w).mpr (hmem w hw)
    simpa [allWords_length] using nodup_length_le_of_subset hnd hsub
  have hlog_le : Nat.log2 S.length ≤ m := by
    by_cases h1 : S.length = 1
    · rw [h1]; exact Nat.zero_le m
    · have hpos : 0 < S.length := by omega
      by_contra hgt
      have hge : m + 1 ≤ Nat.log2 S.length := by omega
      have hpow1 : 2 ^ (m + 1) ≤ 2 ^ Nat.log2 S.length := Nat.pow_le_pow_right (by omega) hge
      have hpow2 : 2 ^ Nat.log2 S.length ≤ S.length := Nat.log2_self_le (by omega)
      have : 2 ^ m < 2 ^ (m + 1) := by rw [Nat.pow_succ]; have : 0 < 2 ^ m := Nat.pow_pos (by omega); omega
      omega
  refine ⟨by omega, by omega, ?_⟩
  let U := allWords (k * (m + 1))
  let cnt : Word → Nat := fun r => (S.filter (fun w => evalFlatAffHash m k r w)).length
  -- Pointwise Bonferroni bound: `c ≤ [c == 1] + c * (c - 1)` for all `c : Nat`.
  have hbonf_pt : ∀ r : Word, cnt r ≤ (if cnt r == 1 then 1 else 0) + cnt r * (cnt r - 1) := by
    intro r
    cases hc : cnt r with
    | zero => simp
    | succ c' =>
        cases c' with
        | zero => simp
        | succ c'' =>
            have hge1 : 1 ≤ c'' + 1 := by omega
            have hmul : c'' + 2 ≤ (c'' + 2) * (c'' + 1) := by
              have := Nat.mul_le_mul_left (c'' + 2) hge1
              rwa [Nat.mul_one] at this
            change c'' + 2 ≤ (if (c'' + 2 == 1) = true then 1 else 0) + (c'' + 2) * (c'' + 1)
            omega
  have hsum_le : ∀ (l : List Word) (f g : Word → Nat), (∀ r ∈ l, f r ≤ g r) →
      (l.map f).sum ≤ (l.map g).sum := by
    intro l f g hle
    induction l with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hle a (by simp)) (ih (fun r hr => hle r (by simp [hr])))
  have hsum_add : ∀ (l : List Word) (f g : Word → Nat),
      (l.map (fun r => f r + g r)).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hbonf : (U.map cnt).sum ≤
      (U.filter (fun r => cnt r == 1)).length + (U.map (fun r => cnt r * (cnt r - 1))).sum := by
    have h1 := hsum_le U cnt (fun r => (if cnt r == 1 then 1 else 0) + cnt r * (cnt r - 1))
      (fun r _ => hbonf_pt r)
    rw [hsum_add] at h1
    have hfilt : (U.map (fun r => if cnt r == 1 then 1 else 0)).sum =
        (U.filter (fun r => cnt r == 1)).length := by
      generalize U = l
      induction l with
      | nil => simp
      | cons a as ih =>
          cases hP : (cnt a == 1)
          · simp only [List.map_cons, List.sum_cons, List.filter_cons, hP, Bool.false_eq_true,
              ↓reduceIte, Nat.zero_add, ih]
          · simp only [List.map_cons, List.sum_cons, List.filter_cons, hP, ↓reduceIte,
              List.length_cons, ih]; omega
    rwa [hfilt] at h1
  -- First moment: `2 ^ k * ∑_{r ∈ U} cnt r = S.length * 2 ^ (k * (m + 1))`.
  have hmom1 : 2 ^ k * (U.map cnt).sum = S.length * 2 ^ (k * (m + 1)) := by
    have hcnt_sum : ∀ r : Word, cnt r = (S.map (fun w => if evalFlatAffHash m k r w then 1 else 0)).sum := by
      intro r
      simp only [cnt]
      generalize S = l
      induction l with
      | nil => simp
      | cons w ws ih =>
          cases hE : evalFlatAffHash m k r w
          · simp [hE, ih]
          · simp [hE, ih]; omega
    have hswap : (U.map cnt).sum =
        (S.map (fun w => (U.filter (fun r => evalFlatAffHash m k r w)).length)).sum := by
      rw [List.map_congr_left (fun r _ => hcnt_sum r), list_sum_map_swap]
      congr 1; apply List.map_congr_left; intro w _
      generalize U = l
      induction l with
      | nil => simp
      | cons r rs ih =>
          cases hE : evalFlatAffHash m k r w
          · simp [hE, ih]
          · simp [hE, ih]; omega
    rw [hswap]
    have hmul_sum : ∀ (l : List Word) (f : Word → Nat) (c : Nat),
        c * (l.map f).sum = (l.map (fun w => c * f w)).sum := by
      intro l f c
      induction l with
      | nil => simp
      | cons w ws ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
    rw [hmul_sum]
    have hconst : (S.map (fun w => 2 ^ k * (U.filter (fun r => evalFlatAffHash m k r w)).length)).sum =
        (S.map (fun _ => 2 ^ (k * (m + 1)))).sum := by
      congr 1; apply List.map_congr_left; intro w _
      exact evalFlatAffHash_single_count m w k
    rw [hconst]
    have hsc : ∀ (l : List Word) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
      intro l c; induction l with | nil => simp | cons _ _ _ => simp; ring
    exact hsc S _
  -- Second factorial moment:
  -- `2 ^ (2 * k) * ∑_{r ∈ U} cnt r * (cnt r - 1) = S.length * (S.length - 1) * 2 ^ (k * (m + 1))`.
  have hmom2 : 2 ^ (2 * k) * (U.map (fun r => cnt r * (cnt r - 1))).sum =
      S.length * (S.length - 1) * 2 ^ (k * (m + 1)) := by
    have hpt : ∀ r ∈ U, cnt r * (cnt r - 1) =
        (S.map (fun w₁ => (S.map (fun w₂ =>
          if decide (w₁ ≠ w₂) && evalFlatAffHash m k r w₁ && evalFlatAffHash m k r w₂ then 1 else 0)).sum)).sum :=
      fun r _ => filter_length_mul_pred S hnd (fun w => evalFlatAffHash m k r w)
    rw [List.map_congr_left hpt, list_sum_map_swap]
    have hmul_sum : ∀ (l : List Word) (f : Word → Nat) (c : Nat),
        c * (l.map f).sum = (l.map (fun w => c * f w)).sum := by
      intro l f c
      induction l with
      | nil => simp
      | cons w ws ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
    rw [hmul_sum]
    have hinner : ∀ w₁ ∈ S,
        2 ^ (2 * k) * (U.map (fun r => (S.map (fun w₂ =>
          if decide (w₁ ≠ w₂) && evalFlatAffHash m k r w₁ && evalFlatAffHash m k r w₂ then 1 else 0)).sum)).sum =
        (S.length - 1) * 2 ^ (k * (m + 1)) := by
      intro w₁ hw₁
      rw [list_sum_map_swap, hmul_sum]
      have hterm : ∀ w₂ ∈ S,
          2 ^ (2 * k) * (U.map (fun r =>
            if decide (w₁ ≠ w₂) && evalFlatAffHash m k r w₁ && evalFlatAffHash m k r w₂ then 1 else 0)).sum =
          if w₁ = w₂ then 0 else 2 ^ (k * (m + 1)) := by
        intro w₂ hw₂
        by_cases heq : w₁ = w₂
        · subst heq
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hz : ∀ l : List Word, (l.map (fun _ => (0 : Nat))).sum = 0 := by
            intro l; induction l with | nil => rfl | cons _ _ _ => simp
          rw [hz, Nat.mul_zero]
        · have hne' : decide (w₁ ≠ w₂) = true := decide_eq_true heq
          simp only [hne', Bool.true_and, heq, ↓reduceIte]
          have hfilt : (U.map (fun r =>
              if evalFlatAffHash m k r w₁ && evalFlatAffHash m k r w₂ then 1 else 0)).sum =
              (U.filter (fun r => evalFlatAffHash m k r w₁ && evalFlatAffHash m k r w₂)).length := by
            generalize U = l
            induction l with
            | nil => simp
            | cons r rs ih =>
                cases hP : (evalFlatAffHash m k r w₁ && evalFlatAffHash m k r w₂)
                · simp only [List.map_cons, List.sum_cons, List.filter_cons, hP, Bool.false_eq_true,
                    ↓reduceIte, Nat.zero_add, ih]
                · simp only [List.map_cons, List.sum_cons, List.filter_cons, hP, ↓reduceIte,
                    List.length_cons, ih]; omega
          rw [hfilt]
          exact evalFlatAffHash_pair_count m w₁ w₂ (hmem w₁ hw₁) (hmem w₂ hw₂) heq k
      rw [List.map_congr_left hterm]
      have hcount_ne : ∀ (l : List Word) (c : Nat), l.Nodup → w₁ ∈ l →
          (l.map (fun w₂ => if w₁ = w₂ then 0 else c)).sum = (l.length - 1) * c := by
        intro l c hl hwl
        induction l with
        | nil => simp at hwl
        | cons u us ih =>
            rcases List.nodup_cons.mp hl with ⟨hnu, hl'⟩
            rcases List.mem_cons.mp hwl with rfl | hus
            · have hrest : (us.map (fun w₂ => if w₁ = w₂ then 0 else c)).sum = us.length * c := by
                have hcg : us.map (fun w₂ => if w₁ = w₂ then 0 else c) = us.map (fun _ => c) := by
                  apply List.map_congr_left; intro z hz
                  have hne' : w₁ ≠ z := fun h => hnu (h ▸ hz)
                  simp [hne']
                rw [hcg]
                clear hcg hnu hl' ih
                induction us with | nil => simp | cons _ _ _ => simp; ring
              simp only [List.map_cons, List.sum_cons, ↓reduceIte, Nat.zero_add, hrest, List.length_cons]
              simp
            · have hne' : w₁ ≠ u := fun h => hnu (h ▸ hus)
              have hpos : 1 ≤ us.length := List.length_pos_iff_exists_mem.mpr ⟨w₁, hus⟩
              simp only [List.map_cons, List.sum_cons, hne', ↓reduceIte, ih hl' hus, List.length_cons]
              have hsub : us.length + 1 - 1 = (us.length - 1) + 1 := by omega
              rw [hsub]; ring
      exact hcount_ne S _ hnd hw₁
    rw [List.map_congr_left hinner]
    have hsc : ∀ (l : List Word) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
      intro l c; induction l with | nil => simp | cons _ _ _ => simp; ring
    rw [hsc]; ring
  -- Combine via the exact `k = log2 |S| + 2` window `2 * |S| ≤ 2 ^ k ≤ 4 * |S|`.
  have h2k_lo : 2 * S.length ≤ 2 ^ k := by
    have hlt : S.length < 2 ^ (Nat.log2 S.length + 1) := by
      by_contra hge
      have hle : 2 ^ (Nat.log2 S.length + 1) ≤ S.length := by omega
      have hlog : Nat.log2 S.length + 1 ≤ Nat.log2 S.length := (Nat.le_log2 (by omega)).mpr hle
      omega
    have hpow : 2 ^ k = 2 * 2 ^ (Nat.log2 S.length + 1) := by
      simp only [k, show Nat.log2 S.length + 2 = (Nat.log2 S.length + 1) + 1 by omega, Nat.pow_succ]; ring
    omega
  have h2k_hi : 2 ^ k ≤ 4 * S.length := by
    have hle : 2 ^ Nat.log2 S.length ≤ S.length := Nat.log2_self_le (by omega)
    have hpow : 2 ^ k = 4 * 2 ^ Nat.log2 S.length := by
      simp only [k, Nat.pow_add]; ring
    omega
  have hmul_bonf : 16 * 2 ^ (2 * k) * (U.map cnt).sum ≤
      16 * 2 ^ (2 * k) * (U.filter (fun r => cnt r == 1)).length +
      16 * 2 ^ (2 * k) * (U.map (fun r => cnt r * (cnt r - 1))).sum := by
    calc 16 * 2 ^ (2 * k) * (U.map cnt).sum
        ≤ 16 * 2 ^ (2 * k) *
            ((U.filter (fun r => cnt r == 1)).length + (U.map (fun r => cnt r * (cnt r - 1))).sum) :=
          Nat.mul_le_mul_left _ hbonf
      _ = _ := by ring
  have h2k_sq : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [Nat.two_mul, Nat.pow_add]
  have hL : 16 * 2 ^ (2 * k) * (U.map cnt).sum = 16 * 2 ^ k * S.length * 2 ^ (k * (m + 1)) := by
    calc 16 * 2 ^ (2 * k) * (U.map cnt).sum
        = 16 * 2 ^ k * (2 ^ k * (U.map cnt).sum) := by rw [h2k_sq]; ring
      _ = 16 * 2 ^ k * (S.length * 2 ^ (k * (m + 1))) := by rw [hmom1]
      _ = _ := by ring
  have hR : 16 * 2 ^ (2 * k) * (U.map (fun r => cnt r * (cnt r - 1))).sum =
      16 * S.length * (S.length - 1) * 2 ^ (k * (m + 1)) := by
    calc 16 * 2 ^ (2 * k) * (U.map (fun r => cnt r * (cnt r - 1))).sum
        = 16 * (2 ^ (2 * k) * (U.map (fun r => cnt r * (cnt r - 1))).sum) := by ring
      _ = 16 * (S.length * (S.length - 1) * 2 ^ (k * (m + 1))) := by rw [hmom2]
      _ = _ := by ring
  have hquad : 3 * 2 ^ (2 * k) + 16 * S.length * (S.length - 1) ≤ 16 * 2 ^ k * S.length := by
    rw [h2k_sq]
    have hsm : S.length * (S.length - 1) ≤ S.length * S.length := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  have htot : 2 ^ (2 * k) * (3 * 2 ^ (k * (m + 1))) ≤
      2 ^ (2 * k) * (16 * (U.filter (fun r => cnt r == 1)).length) := by
    have hq2 : (3 * 2 ^ (2 * k) + 16 * S.length * (S.length - 1)) * 2 ^ (k * (m + 1)) ≤
        (16 * 2 ^ k * S.length) * 2 ^ (k * (m + 1)) := Nat.mul_le_mul_right _ hquad
    rw [hL, hR] at hmul_bonf
    nlinarith
  exact Nat.le_of_mul_le_mul_left htot (Nat.pow_pos (by omega))

/-- Parity language for relativized Valiant–Vazirani isolation: on `z = pairWord x h`,
decides whether the number of `m`-bit witnesses `w` accepted by `p` on `(x, w)` that also
satisfy `evalAffHashWord h w = true` is odd. -/
def vvParityLang (A : Oracle) (p : OracleProg) (cw dw : Nat) (T : Nat → Nat) : Lang :=
  fun z =>
    let x := fstWord z
    let h := sndWord z
    let m := polyVal cw dw x.length
    ((allWords m).filter (fun w =>
      (runProg A (T x.length) p (pairWord x w)).accepts && evalAffHashWord h w)).length % 2 == 1

/-- `vvParityLang A p cw dw T` belongs to `⊕P^A` whenever `p` is total within `T`. -/
theorem vvParityLang_inParityP (A : Oracle) (p : OracleProg) (cw dw : Nat) (T : Nat → Nat)
    (hTp : PolyBound T)
    (htot : ∀ x w, w.length = polyVal cw dw x.length →
      (runProg A (T x.length) p (pairWord x w)).out.isSome = true) :
    InParityP A (vvParityLang A p cw dw T) := by
  let getZ : OracleProg := .prim .fst
  let getWfull : OracleProg := .prim .snd
  let getX : OracleProg := .seq getZ (.prim .fst)
  let getH : OracleProg := .seq getZ (.prim .snd)
  let getM : OracleProg := .seq getX (polyUnaryProg cw dw)
  let getW : OracleProg := .seq (.pair getM getWfull) (.prim .takeUnary)
  let getRest : OracleProg := .seq (.pair getM getWfull) (.prim .dropUnary)
  let restZero : OracleProg := .seq (.pair getRest (.seq getRest (.prim .zerosOfLen))) (.prim .eqPair)
  let hashOk : OracleProg := .seq (.pair getH getW) (.prim .evalAffHash)
  let pArg : OracleProg := .pair getX getW
  let bothOk : OracleProg := .seq (.pair hashOk restZero) (.prim .andHead)
  let V : OracleProg := .ite (.seq pArg p) bothOk (constProg [false])
  have lb_pArg : PolyQueryFree pArg _ :=
    polyQueryFree_pair (polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_prim .fst))
      (polyQueryFree_seq (polyQueryFree_pair
        (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_prim .fst))
          (polyQueryFree_polyUnaryProg cw dw)) (polyQueryFree_prim .snd)) (polyQueryFree_prim .takeUnary))
  have lb_both : PolyQueryFree bothOk _ :=
    polyQueryFree_seq (polyQueryFree_pair
      (polyQueryFree_seq (polyQueryFree_pair
        (polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_prim .snd))
        (polyQueryFree_seq (polyQueryFree_pair
          (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_prim .fst))
            (polyQueryFree_polyUnaryProg cw dw)) (polyQueryFree_prim .snd)) (polyQueryFree_prim .takeUnary)))
        (polyQueryFree_prim .evalAffHash))
      (polyQueryFree_seq (polyQueryFree_pair
        (polyQueryFree_seq (polyQueryFree_pair
          (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_prim .fst))
            (polyQueryFree_polyUnaryProg cw dw)) (polyQueryFree_prim .snd)) (polyQueryFree_prim .dropUnary))
        (polyQueryFree_seq
          (polyQueryFree_seq (polyQueryFree_pair
            (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_prim .fst))
              (polyQueryFree_polyUnaryProg cw dw)) (polyQueryFree_prim .snd)) (polyQueryFree_prim .dropUnary))
          (polyQueryFree_prim .zerosOfLen))) (polyQueryFree_prim .eqPair))) (polyQueryFree_prim .andHead)
  rcases lb_pArg with ⟨T1, _, hT1p, _, _, hR1⟩
  rcases lb_both with ⟨T2, _, hT2p, _, _, hR2⟩
  obtain ⟨cT, dT, _, hcT⟩ := polyBound_exists_mono hTp
  let Qraw : Nat → Nat := fun s => T1 s + T2 s + polyVal cT dT s + 4 * s + 50
  have hQrawP : PolyBound Qraw :=
    polyBound_add (polyBound_add (polyBound_add (polyBound_add hT1p hT2p)
      (polyBound_polyVal cT dT)) (polyBound_mul (polyBound_const 4) polyBound_id)) (polyBound_const 50)
  obtain ⟨cQ, dQ, _, hcQ⟩ := polyBound_exists_mono hQrawP
  let S : Nat → Nat := fun n => 2 * n + polyVal cw dw n + 10
  have hSP : PolyBound S :=
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) polyBound_id)
      (polyBound_polyVal cw dw)) (polyBound_const 10)
  let TV : Nat → Nat := fun n => 6 * polyVal cQ dQ (S n) + 20
  have hTVp : PolyBound TV :=
    polyBound_add (polyBound_mul (polyBound_const 6)
      (polyBound_comp (polyBound_polyVal cQ dQ) hSP)) (polyBound_const 20)
  have hV_eval : ∀ z W, W.length = polyVal cw dw z.length →
      let x := fstWord z
      let h := sndWord z
      let m := polyVal cw dw x.length
      (runProg A (TV z.length) V (pairWord z W)).out.isSome = true ∧
      (runProg A (TV z.length) V (pairWord z W)).accepts =
        ((runProg A (T x.length) p (pairWord x (W.take m))).accepts &&
          evalAffHashWord h (W.take m) &&
          ((W.drop m) == List.replicate (W.drop m).length false)) := by
    intro z W hW
    let x := fstWord z
    let h := sndWord z
    let m := polyVal cw dw x.length
    have hx_le : x.length ≤ z.length := fstWord_length_le z
    have hm_le : m ≤ W.length := by rw [hW]; exact polyVal_mono cw dw hx_le
    have hw_len : (W.take m).length = m := by rw [List.length_take, Nat.min_eq_left hm_le]
    let inp := pairWord z W
    have hinp_le : inp.length ≤ S z.length := by
      simp only [inp, pairWord_length, hW, S]; omega
    let F := polyVal cQ dQ (S z.length)
    have hT1_le : T1 inp.length ≤ F :=
      le_trans (by simp only [Qraw]; omega) (le_trans (hcQ inp.length) (polyVal_mono cQ dQ hinp_le))
    have hT2_le : T2 inp.length ≤ F :=
      le_trans (by simp only [Qraw]; omega) (le_trans (hcQ inp.length) (polyVal_mono cQ dQ hinp_le))
    have hT_le : T x.length ≤ F := by
      have hxS : x.length ≤ S z.length := by simp only [S]; omega
      have h1 : T x.length ≤ polyVal cT dT x.length := hcT x.length
      have h2 : polyVal cT dT x.length ≤ polyVal cT dT (S z.length) := polyVal_mono cT dT hxS
      have h3 : polyVal cT dT (S z.length) ≤ Qraw (S z.length) := by simp only [Qraw]; omega
      exact le_trans h1 (le_trans h2 (le_trans h3 (hcQ (S z.length))))
    obtain ⟨s1, hs1, hr1⟩ := hR1 A inp
    obtain ⟨s2, hs2, hr2⟩ := hR2 A inp
    have hr1F : runProg A F pArg inp = ⟨some (pairWord x (W.take m)), s1, [], ()⟩ := by
      have hm := runProg_fuel_mono A hT1_le pArg inp (by rw [hr1]; rfl)
      simpa [evalPrim, inp, x, m, unary_length] using hm.trans hr1
    have hr2F : runProg A F bothOk inp =
        ⟨some [evalAffHashWord h (W.take m) && ((W.drop m) == List.replicate (W.drop m).length false)],
          s2, [], ()⟩ := by
      have hm := runProg_fuel_mono A hT2_le bothOk inp (by rw [hr2]; rfl)
      have hhb1 : ∀ b : Bool, headBit [b] = b := fun _ => rfl
      simpa only [evalPrim, fstWord_pairWord, sndWord_pairWord, inp, x, h, m, unary_length, hhb1]
        using hm.trans hr2
    have hC0_le : inp.length + 3 ≤ F :=
      le_trans (by simp only [Qraw]; omega) (le_trans (hcQ inp.length) (polyVal_mono cQ dQ hinp_le))
    have hC0F : runProg A F (constProg [false]) inp = ⟨some [false], inp.length + 2, [], ()⟩ := by
      have hc := runProg_prim A (.constWord [false]) inp (inp.length + 3) (by simp [primCost, evalPrim])
      have hm := runProg_fuel_mono A hC0_le (constProg [false]) inp (by simp [constProg, hc])
      simpa [constProg, evalPrim, primCost] using hm.trans hc
    have hp_ok := htot x (W.take m) hw_len
    cases hp : runProg A (T x.length) p (pairWord x (W.take m)) with
    | mk op sp qp up =>
        cases op with
        | none => simp [hp] at hp_ok
        | some yp =>
            have hsp : sp ≤ F := le_trans (by
              have hb := (runProgGen_bounded (fun _ u => some (A u, ())) () (T x.length) p
                (pairWord x (W.take m))).1
              rw [show runProgGen (fun _ u => some (A u, ())) () (T x.length) p (pairWord x (W.take m)) =
                runProg A (T x.length) p (pairWord x (W.take m)) from rfl, hp] at hb; exact hb) hT_le
            have hpF : runProg A F p (pairWord x (W.take m)) = ⟨some yp, sp, qp, ()⟩ := by
              rw [runProg_fuel_mono A hT_le p (pairWord x (W.take m)) (by simp [hp]), hp]
            have hseq := runProg_seq hr1F hpF (fuel := 2 * F + 2) (by omega)
            by_cases hy : headBit yp = true
            · have hi := runProg_ite (pt := bothOk) (pe := constProg [false]) hseq
                (by simp only [hy, ↓reduceIte]; exact hr2F) (fuel := TV z.length)
                (by simp only [TV, F]; omega)
              have hacc_p : (runProg A (T x.length) p (pairWord x (W.take m))).accepts = true := by
                rw [hp]; exact hy
              constructor
              · rw [show V = _ from rfl, hi]; rfl
              · rw [show V = _ from rfl, hi, hacc_p]
                simp [ExecResult.accepts, headBit, x, h, m]
            · have hyf : headBit yp = false := Bool.eq_false_iff.mpr hy
              have hi := runProg_ite (pt := bothOk) (pe := constProg [false]) hseq
                (by simp only [hyf, Bool.false_eq_true, ↓reduceIte]; exact hC0F) (fuel := TV z.length)
                (by simp only [TV, F]; omega)
              have hacc_p : (runProg A (T x.length) p (pairWord x (W.take m))).accepts = false := by
                rw [hp]; exact hyf
              constructor
              · rw [show V = _ from rfl, hi]; rfl
              · rw [show V = _ from rfl, hi, hacc_p]
                simp [ExecResult.accepts, headBit]
  refine ⟨V, cw, dw, TV, hTVp, fun z W hW => (hV_eval z W hW).1, fun z => ?_⟩
  unfold vvParityLang parityEval acceptWitnessCount
  let x := fstWord z
  let h := sndWord z
  let m := polyVal cw dw x.length
  have hm_le : m ≤ polyVal cw dw z.length := polyVal_mono cw dw (fstWord_length_le z)
  have hcongr : (allWords (polyVal cw dw z.length)).filter
      (fun W => (runProg A (TV z.length) V (pairWord z W)).accepts) =
      (allWords (polyVal cw dw z.length)).filter (fun W =>
        ((runProg A (T x.length) p (pairWord x (W.take m))).accepts && evalAffHashWord h (W.take m)) &&
        ((W.drop m) == List.replicate (W.drop m).length false)) := by
    apply List.filter_congr; intro W hWm
    exact (hV_eval z W ((mem_allWords _ _).mp hWm)).2
  rw [hcongr]
  obtain ⟨r, hr⟩ : ∃ r, polyVal cw dw z.length = m + r := ⟨polyVal cw dw z.length - m, by omega⟩
  rw [hr, count_allWords_append m r (fun w rest =>
    ((runProg A (T x.length) p (pairWord x w)).accepts && evalAffHashWord h w) &&
    (rest == List.replicate rest.length false))]
  have hmap : (allWords m).map (fun w =>
      ((allWords r).filter (fun rest =>
        ((runProg A (T x.length) p (pairWord x w)).accepts && evalAffHashWord h w) &&
        (rest == List.replicate rest.length false))).length) =
      (allWords m).map (fun w =>
        if (runProg A (T x.length) p (pairWord x w)).accepts && evalAffHashWord h w then 1 else 0) := by
    apply List.map_congr_left; intro w _
    cases hc : ((runProg A (T x.length) p (pairWord x w)).accepts && evalAffHashWord h w)
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      have hcg : (allWords r).filter (fun rest => rest == List.replicate rest.length false) =
          (allWords r).filter (fun rest => rest == List.replicate r false) := by
        apply List.filter_congr; intro rest hrm; rw [(mem_allWords _ _).mp hrm]
      rw [hcg, count_allWords_zeros]
  rw [hmap]
  have hsum_ite : ∀ (l : List Word) (P : Word → Bool),
      (l.map (fun w => if P w then 1 else 0)).sum = (l.filter P).length := by
    intro l P
    induction l with
    | nil => simp
    | cons a as ih =>
        cases hP : P a
        · simp [hP, ih]
        · simp [hP, ih]; omega
  rw [hsum_ite]

/-- Loop body for packing `k` flat affine hash rows into paired `evalAffHashWord` format.
State layout: `pairWord (unary m) (pairWord (unary k) (pairWord r acc))`. -/
def packAffHashBody : OracleProg :=
  let getM : OracleProg := .prim .fst
  let r1 : OracleProg := .prim .snd
  let getK : OracleProg := .seq r1 (.prim .fst)
  let r2 : OracleProg := .seq r1 (.prim .snd)
  let getR : OracleProg := .seq r2 (.prim .fst)
  let getAcc : OracleProg := .seq r2 (.prim .snd)
  let isEmptyK : OracleProg := .seq (.pair getK (constProg [])) (.prim .eqPair)
  let doneOut : OracleProg := .pair (constProg [true]) getAcc
  let getRow : OracleProg := .seq (.pair getM getR) (.prim .takeUnary)
  let afterRow : OracleProg := .seq (.pair getM getR) (.prim .dropUnary)
  let getOff : OracleProg := .seq afterRow (.prim .head)
  let getRNext : OracleProg := .seq afterRow (.prim .tail)
  let getKNext : OracleProg := .seq getK (.prim .tail)
  let nextAcc : OracleProg := .pair (.pair getRow getOff) getAcc
  let stepOut : OracleProg :=
    .pair (constProg [false]) (.pair getM (.pair getKNext (.pair getRNext nextAcc)))
  .ite isEmptyK doneOut stepOut

/-- Query-free `OracleProg` computing `packAffHashAux m k r []` from
`pairWord (unary m) (pairWord (unary k) r)`. -/
def packAffHashProg : OracleProg :=
  let getM : OracleProg := .prim .fst
  let r1 : OracleProg := .prim .snd
  let getK : OracleProg := .seq r1 (.prim .fst)
  let getR : OracleProg := .seq r1 (.prim .snd)
  .seq (.pair getM (.pair getK (.pair getR (constProg [])))) (.loop packAffHashBody)

/-- Polynomial-time query-free execution specification for `.loop packAffHashBody`. -/
theorem packAffHashLoop_eval (A : Oracle) :
    ∃ (cP dP : Nat), 1 ≤ cP ∧
      ∀ (m k S : Nat) (r acc : Word),
        acc.length + k * (4 * m + 12) + 4 * m + 4 * k + 2 * r.length + 40 ≤ S →
        let stepB := polyVal cP dP S
        let st := pairWord (unary m) (pairWord (unary k) (pairWord r acc))
        ∃ s ≤ (k + 1) * (stepB + 1),
          runProg A ((k + 1) * (stepB + 1)) (.loop packAffHashBody) st =
            ⟨some (packAffHashAux m k r acc), s, [], ()⟩ := by
  have lb_empty : PolyQueryFree (.seq (.pair (.seq (.prim .snd) (.prim .fst)) (constProg [])) (.prim .eqPair)) _ :=
    polyQueryFree_seq (polyQueryFree_pair (polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .fst))
      (polyQueryFree_prim (.constWord []))) (polyQueryFree_prim .eqPair)
  have lb_done : PolyQueryFree (.pair (constProg [true])
      (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd))) _ :=
    polyQueryFree_pair (polyQueryFree_prim (.constWord [true]))
      (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .snd))
        (polyQueryFree_prim .snd))
  have lb_step : PolyQueryFree
      (.pair (constProg [false]) (.pair (.prim .fst) (.pair (.seq (.seq (.prim .snd) (.prim .fst)) (.prim .tail))
        (.pair (.seq (.seq (.pair (.prim .fst) (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .fst)))
            (.prim .dropUnary)) (.prim .tail))
          (.pair (.pair (.seq (.pair (.prim .fst) (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .fst)))
              (.prim .takeUnary))
            (.seq (.seq (.pair (.prim .fst) (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .fst)))
              (.prim .dropUnary)) (.prim .head)))
            (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd))))))) _ :=
    polyQueryFree_pair (polyQueryFree_prim (.constWord [false]))
      (polyQueryFree_pair (polyQueryFree_prim .fst)
        (polyQueryFree_pair (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .fst))
            (polyQueryFree_prim .tail))
          (polyQueryFree_pair
            (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_pair (polyQueryFree_prim .fst)
              (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .snd))
                (polyQueryFree_prim .fst))) (polyQueryFree_prim .dropUnary)) (polyQueryFree_prim .tail))
            (polyQueryFree_pair
              (polyQueryFree_pair
                (polyQueryFree_seq (polyQueryFree_pair (polyQueryFree_prim .fst)
                  (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .snd))
                    (polyQueryFree_prim .fst))) (polyQueryFree_prim .takeUnary))
                (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_pair (polyQueryFree_prim .fst)
                  (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .snd))
                    (polyQueryFree_prim .fst))) (polyQueryFree_prim .dropUnary)) (polyQueryFree_prim .head)))
              (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .snd))
                (polyQueryFree_prim .snd))))))
  rcases lb_empty with ⟨T1, _, hT1p, _, _, hR1⟩
  rcases lb_done with ⟨T2, _, hT2p, _, _, hR2⟩
  rcases lb_step with ⟨T3, _, hT3p, _, _, hR3⟩
  let Qraw : Nat → Nat := fun s => 4 * (T1 s + T2 s + T3 s) + 40
  have hQrawP : PolyBound Qraw :=
    polyBound_add (polyBound_mul (polyBound_const 4) (polyBound_add (polyBound_add hT1p hT2p) hT3p))
      (polyBound_const 40)
  obtain ⟨cP, dP, hcP, hQle⟩ := polyBound_exists_mono hQrawP
  refine ⟨cP, dP, hcP, fun m k S => ?_⟩
  let stepB := polyVal cP dP S
  induction k with
  | zero =>
      intro r acc hS
      let st := pairWord (unary m) (pairWord (unary 0) (pairWord r acc))
      have hst : st.length ≤ S := by
        simp only [st, pairWord_length, unary_length]; omega
      obtain ⟨s1, hs1, hr1⟩ := hR1 A st
      obtain ⟨s2, hs2, hr2⟩ := hR2 A st
      have h1le : T1 st.length ≤ stepB := le_trans (by simp only [Qraw]; omega)
        (le_trans (hQle st.length) (polyVal_mono cP dP hst))
      have h2le : T2 st.length ≤ stepB := le_trans (by simp only [Qraw]; omega)
        (le_trans (hQle st.length) (polyVal_mono cP dP hst))
      have hr1' : runProg A (T1 st.length)
          (.seq (.pair (.seq (.prim .snd) (.prim .fst)) (constProg [])) (.prim .eqPair)) st =
          ⟨some [true], s1, [], ()⟩ := by
        simpa [evalPrim, st, unary, constProg] using hr1
      let pDone : OracleProg :=
        .pair (constProg [true]) (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd))
      let pStep : OracleProg :=
        .pair (constProg [false]) (.pair (.prim .fst) (.pair (.seq (.seq (.prim .snd) (.prim .fst)) (.prim .tail))
          (.pair (.seq (.seq (.pair (.prim .fst) (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .fst)))
              (.prim .dropUnary)) (.prim .tail))
            (.pair (.pair (.seq (.pair (.prim .fst) (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .fst)))
                (.prim .takeUnary))
              (.seq (.seq (.pair (.prim .fst) (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .fst)))
                (.prim .dropUnary)) (.prim .head)))
              (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd))))))
      have hr2' : runProg A (T2 st.length) pDone st =
          ⟨some (pairWord [true] acc), s2, [], ()⟩ := by
        simpa [pDone, evalPrim, st, constProg] using hr2
      have hsum12 : T1 st.length + T2 st.length + 1 ≤ stepB :=
        le_trans (by simp only [Qraw]; omega) (le_trans (hQle st.length) (polyVal_mono cP dP hst))
      have hbody := runProg_ite (pt := pDone) (pe := pStep) hr1' (by simpa [headBit] using hr2')
        (fuel := stepB) (by omega)
      refine ⟨s1 + s2 + 2, by simp only [Nat.zero_add, Nat.one_mul]; omega, ?_⟩
      have hf : (0 + 1) * (stepB + 1) = stepB + 1 := by simp
      rw [hf, runProg, runProgGen]
      have hbody' : runProgGen (fun _ u => some (A u, ())) () stepB packAffHashBody st =
          ⟨some (pairWord [true] acc), s1 + s2 + 1, [], ()⟩ := hbody
      rw [hbody']
      simp [headBit, packAffHashAux]
  | succ k ih =>
      intro r acc hS
      let st := pairWord (unary m) (pairWord (unary (k + 1)) (pairWord r acc))
      have hst : st.length ≤ S := by
        simp only [st, pairWord_length, unary_length]; omega
      obtain ⟨s1, hs1, hr1⟩ := hR1 A st
      obtain ⟨s3, hs3, hr3⟩ := hR3 A st
      have hne : unary (k + 1) ≠ [] := by simp [unary]
      let pDone : OracleProg :=
        .pair (constProg [true]) (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd))
      let pStep : OracleProg :=
        .pair (constProg [false]) (.pair (.prim .fst) (.pair (.seq (.seq (.prim .snd) (.prim .fst)) (.prim .tail))
          (.pair (.seq (.seq (.pair (.prim .fst) (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .fst)))
              (.prim .dropUnary)) (.prim .tail))
            (.pair (.pair (.seq (.pair (.prim .fst) (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .fst)))
                (.prim .takeUnary))
              (.seq (.seq (.pair (.prim .fst) (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .fst)))
                (.prim .dropUnary)) (.prim .head)))
              (.seq (.seq (.prim .snd) (.prim .snd)) (.prim .snd))))))
      have hr1' : runProg A (T1 st.length)
          (.seq (.pair (.seq (.prim .snd) (.prim .fst)) (constProg [])) (.prim .eqPair)) st =
          ⟨some [false], s1, [], ()⟩ := by
        simpa [evalPrim, st, constProg, beq_false_of_ne hne] using hr1
      let nextAcc := pairWord (pairWord (r.take m) [headBit (r.drop m)]) acc
      have hdrop_tail : (r.drop m).tail = r.drop (m + 1) := by
        induction m generalizing r with
        | zero => simp
        | succ m _ => cases r <;> simp
      have hunary_tail : (unary (k + 1)).tail = unary k := by simp [unary]
      have hr3' : runProg A (T3 st.length) pStep st =
          ⟨some (pairWord [false]
            (pairWord (unary m) (pairWord (unary k) (pairWord (r.drop (m + 1)) nextAcc)))),
            s3, [], ()⟩ := by
        simpa [pStep, evalPrim, st, constProg, unary_length, hdrop_tail, hunary_tail, nextAcc] using hr3
      have hsum_le : T1 st.length + T3 st.length + 1 ≤ stepB :=
        le_trans (by simp only [Qraw]; omega) (le_trans (hQle st.length) (polyVal_mono cP dP hst))
      have hbody : runProg A stepB packAffHashBody st =
          ⟨some (pairWord [false]
            (pairWord (unary m) (pairWord (unary k) (pairWord (r.drop (m + 1)) nextAcc)))),
            s1 + s3 + 1, [], ()⟩ :=
        runProg_ite (pt := pDone) (pe := pStep) hr1' (by simpa [headBit] using hr3')
          (fuel := stepB) (by omega)
      have hS' : nextAcc.length + k * (4 * m + 12) + 4 * m + 4 * k + 2 * (r.drop (m + 1)).length + 40 ≤ S := by
        have ht : (r.take m).length ≤ m := List.length_take_le m r
        have hd : (r.drop (m + 1)).length ≤ r.length := by simp
        have hmul : (k + 1) * (4 * m + 12) = k * (4 * m + 12) + (4 * m + 12) := by ring
        simp only [nextAcc, pairWord_length, List.length_cons, List.length_nil]
        omega
      obtain ⟨srec, hsrec, hrec⟩ := ih (r.drop (m + 1)) nextAcc hS'
      have hfuel : (k + 1 + 1) * (stepB + 1) = ((k + 1) * (stepB + 1) + stepB) + 1 := by ring
      have hsrec' : srec ≤ (k + 1) * (stepB + 1) := hsrec
      refine ⟨s1 + s3 + 1 + srec + 1, by rw [hfuel]; omega, ?_⟩
      rw [hfuel, runProg, runProgGen]
      have hb_mono := runProg_fuel_mono A (show stepB ≤ (k + 1) * (stepB + 1) + stepB by omega)
        packAffHashBody st (by rw [hbody]; rfl)
      rw [hbody] at hb_mono
      change runProgGen (fun _ u => some (A u, ())) () ((k + 1) * (stepB + 1) + stepB)
        packAffHashBody st = _ at hb_mono
      rw [hb_mono]
      simp only [fstWord_pairWord, headBit, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
      have hrem : (k + 1) * (stepB + 1) ≤ (k + 1) * (stepB + 1) + stepB - (s1 + s3 + 1) := by omega
      have hrec_mono := runProg_fuel_mono A hrem (.loop packAffHashBody) _ (by rw [hrec]; rfl)
      rw [hrec] at hrec_mono
      change runProgGen (fun _ u => some (A u, ())) ()
        ((k + 1) * (stepB + 1) + stepB - (s1 + s3 + 1)) (.loop packAffHashBody) _ = _ at hrec_mono
      rw [hrec_mono]
      simp only [packAffHashAux, nextAcc, List.nil_append]

/-- Pure recursive evaluation matching the Valiant–Vazirani trial loop:
runs `6` independent `B`-bit blocks for every hash dimension `k ∈ {0, …, kRem - 1}`. -/
def vvTrialEval (D : Lang) (x : Word) (m B : Nat) : Nat → Nat → Word → Bool → Bool
  | 0, _, _, found => found
  | kRem + 1, 0, remρ, found => vvTrialEval D x m B kRem 6 remρ found
  | kRem + 1, tRem + 1, remρ, found =>
      vvTrialEval D x m B (kRem + 1) tRem (remρ.drop B)
        (found || D (pairWord x (packAffHashAux m kRem (remρ.take B) [])))

/-- Once `found = true`, `vvTrialEval` always returns `true`. -/
theorem vvTrialEval_true (D : Lang) (x : Word) (m B : Nat) :
    ∀ (kRem tRem : Nat) (remρ : Word), vvTrialEval D x m B kRem tRem remρ true = true := by
  intro kRem
  induction kRem with
  | zero => intro tRem remρ; simp [vvTrialEval]
  | succ k ihk =>
      intro tRem
      induction tRem with
      | zero => intro remρ; simp only [vvTrialEval]; exact ihk 6 remρ
      | succ t iht =>
          intro remρ
          simp only [vvTrialEval, Bool.true_or]
          exact iht (remρ.drop B)

/-- If `D (pairWord x h) = false` for all hashes `h`, `vvTrialEval` returns `false`. -/
theorem vvTrialEval_false_of_all_false (D : Lang) (x : Word) (m B : Nat)
    (hD : ∀ h : Word, D (pairWord x h) = false) :
    ∀ (kRem tRem : Nat) (remρ : Word), vvTrialEval D x m B kRem tRem remρ false = false := by
  intro kRem
  induction kRem with
  | zero => intro tRem remρ; simp [vvTrialEval]
  | succ k ihk =>
      intro tRem
      induction tRem with
      | zero => intro remρ; simp only [vvTrialEval]; exact ihk 6 remρ
      | succ t iht =>
          intro remρ
          simp only [vvTrialEval, hD, Bool.false_or]
          exact iht (remρ.drop B)

/-- Counts the number of `6 * kRem * B`-bit tapes on which `vvTrialEval` returns `false`,
assuming `D` fails on at most `failCnt` of the `B`-bit blocks at one target dimension `kStar < kRem`. -/
theorem vvTrialEval_reject_count_le (D : Lang) (x : Word) (m B : Nat) :
    ∀ (kRem kStar : Nat) (failCnt : Nat),
      kStar < kRem →
      ((allWords B).filter (fun blk => !D (pairWord x (packAffHashAux m kStar blk [])))).length ≤ failCnt →
      ((allWords (6 * kRem * B)).filter (fun ρ => !vvTrialEval D x m B kRem 6 ρ false)).length ≤
        failCnt ^ 6 * 2 ^ (6 * (kRem - 1) * B) := by
  intro kRem
  induction kRem with
  | zero => intro _ _ hk; omega
  | succ k ih =>
      intro kStar failCnt hlt hfail
      -- Helper: for any `t`, `vvTrialEval D x m B (k + 1) t ρ false = false` implies both
      -- all `t` blocks at dimension `k` fail AND the remaining dimensions `< k` fail.
      have hgroup : ∀ (t : Nat) (rem : Word),
          vvTrialEval D x m B (k + 1) t rem false = false →
          (∀ j < t, D (pairWord x (packAffHashAux m k ((rem.drop (j * B)).take B) [])) = false) ∧
          vvTrialEval D x m B k 6 (rem.drop (t * B)) false = false := by
        intro t
        induction t with
        | zero =>
            intro rem h
            exact ⟨fun _ hj => by omega, by simpa [vvTrialEval] using h⟩
        | succ t iht =>
            intro rem h
            simp only [vvTrialEval, Bool.false_or] at h
            have h0 : D (pairWord x (packAffHashAux m k (rem.take B) [])) = false := by
              by_contra hne
              have ht : D (pairWord x (packAffHashAux m k (rem.take B) [])) = true :=
                Bool.eq_true_of_not_eq_false hne
              rw [ht, vvTrialEval_true] at h
              cases h
            rw [h0] at h
            obtain ⟨hrest, htail⟩ := iht (rem.drop B) h
            refine ⟨fun j hj => ?_, ?_⟩
            · cases j with
              | zero => simpa using h0
              | succ j' =>
                  have h' := hrest j' (by omega)
                  have hd : (rem.drop B).drop (j' * B) = rem.drop ((j' + 1) * B) := by
                    rw [List.drop_drop]; congr 1; ring
                  rwa [hd] at h'
            · have hd : (rem.drop B).drop (t * B) = rem.drop ((t + 1) * B) := by
                rw [List.drop_drop]; congr 1; ring
              rwa [hd] at htail
      have hlen_split : 6 * (k + 1) * B = 6 * B + 6 * k * B := by ring
      have hsub_iff : ∀ ρ : Word, (!vvTrialEval D x m B (k + 1) 6 ρ false) = true →
          ((∀ j < 6, (!D (pairWord x (packAffHashAux m k ((ρ.drop (j * B)).take B) []))) = true) ∧
           (!vvTrialEval D x m B k 6 (ρ.drop (6 * B)) false) = true) := by
        intro ρ h
        have hf : vvTrialEval D x m B (k + 1) 6 ρ false = false := by simpa using h
        obtain ⟨h1, h2⟩ := hgroup 6 ρ hf
        exact ⟨fun j hj => by simp [h1 j hj], by simp [h2]⟩
      by_cases hkeq : k = kStar
      · subst hkeq
        -- All 6 blocks in the top group must fail; the lower `6 * k * B` bits are arbitrary.
        have hstep : ∀ (t : Nat) (Q : Word → Bool),
            ((allWords B).filter Q).length ≤ failCnt →
            ((allWords (t * B + 6 * k * B)).filter (fun w =>
              (List.range t).all (fun j => Q ((w.drop (j * B)).take B)))).length ≤
              failCnt ^ t * 2 ^ (6 * k * B) := by
          intro t Q hQ
          induction t with
          | zero => simp [allWords_length]
          | succ t iht =>
              have hl : (t + 1) * B + 6 * k * B = B + (t * B + 6 * k * B) := by ring
              rw [hl]
              have hcg : (allWords (B + (t * B + 6 * k * B))).filter (fun w =>
                    (List.range (t + 1)).all (fun j => Q ((w.drop (j * B)).take B))) =
                  (allWords (B + (t * B + 6 * k * B))).filter (fun w =>
                    Q (w.take B) &&
                    (List.range t).all (fun j => Q (((w.drop B).drop (j * B)).take B))) := by
                apply List.filter_congr; intro w _
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
                constructor
                · intro hall
                  refine ⟨by simpa using hall 0 (by omega), fun j hj => ?_⟩
                  have h' := hall (j + 1) (by omega)
                  have hd : (w.drop B).drop (j * B) = w.drop ((j + 1) * B) := by
                    rw [List.drop_drop]; congr 1; ring
                  rwa [hd]
                · rintro ⟨h0, hrest⟩ j hj
                  cases j with
                  | zero => simpa using h0
                  | succ j' =>
                      have h' := hrest j' (by omega)
                      have hd : (w.drop B).drop (j' * B) = w.drop ((j' + 1) * B) := by
                        rw [List.drop_drop]; congr 1; ring
                      rwa [← hd]
              rw [hcg, count_allWords_append B (t * B + 6 * k * B) (fun u v =>
                Q u && (List.range t).all (fun j => Q ((v.drop (j * B)).take B)))]
              have hmap : (allWords B).map (fun u =>
                    ((allWords (t * B + 6 * k * B)).filter (fun v =>
                      Q u && (List.range t).all (fun j => Q ((v.drop (j * B)).take B)))).length) =
                  (allWords B).map (fun u =>
                    if Q u then ((allWords (t * B + 6 * k * B)).filter (fun v =>
                      (List.range t).all (fun j => Q ((v.drop (j * B)).take B)))).length else 0) := by
                apply List.map_congr_left; intro u _
                cases hQu : Q u <;> simp
              rw [hmap]
              have hsum_ite : ∀ (l : List Word) (P : Word → Bool) (c : Nat),
                  (l.map (fun u => if P u then c else 0)).sum = (l.filter P).length * c := by
                intro l P c
                induction l with
                | nil => simp
                | cons a as iha => cases hP : P a <;> simp [hP, iha]; ring
              rw [hsum_ite]
              calc ((allWords B).filter Q).length *
                    ((allWords (t * B + 6 * k * B)).filter (fun v =>
                      (List.range t).all (fun j => Q ((v.drop (j * B)).take B)))).length
                  ≤ failCnt * (failCnt ^ t * 2 ^ (6 * k * B)) := Nat.mul_le_mul hQ iht
                _ = failCnt ^ (t + 1) * 2 ^ (6 * k * B) := by rw [Nat.pow_succ]; ring
        have hle_sub : ((allWords (6 * (k + 1) * B)).filter (fun ρ =>
              !vvTrialEval D x m B (k + 1) 6 ρ false)).length ≤
            ((allWords (6 * B + 6 * k * B)).filter (fun w =>
              (List.range 6).all (fun j =>
                !D (pairWord x (packAffHashAux m k ((w.drop (j * B)).take B) []))))).length := by
          rw [hlen_split]
          have hsub : (allWords (6 * B + 6 * k * B)).filter (fun ρ => !vvTrialEval D x m B (k + 1) 6 ρ false) ⊆
              (allWords (6 * B + 6 * k * B)).filter (fun w =>
                (List.range 6).all (fun j =>
                  !D (pairWord x (packAffHashAux m k ((w.drop (j * B)).take B) [])))) := by
            intro ρ hρ
            rcases List.mem_filter.mp hρ with ⟨hmem, hpred⟩
            refine List.mem_filter.mpr ⟨hmem, List.all_eq_true.mpr (fun j hj => ?_)⟩
            exact (hsub_iff ρ hpred).1 j (List.mem_range.mp hj)
          exact nodup_length_le_of_subset ((allWords_nodup _).filter _) hsub
        simpa only [Nat.add_sub_cancel] using le_trans hle_sub (hstep 6 _ hfail)
      · -- Target `kStar < k`: ignore top `6 * B` bits and apply IH on the suffix `6 * k * B`.
        have hlt' : kStar < k := by omega
        have hih := ih kStar failCnt hlt' hfail
        have hle_sub : ((allWords (6 * (k + 1) * B)).filter (fun ρ =>
              !vvTrialEval D x m B (k + 1) 6 ρ false)).length ≤
            ((allWords (6 * B + 6 * k * B)).filter (fun ρ =>
              !vvTrialEval D x m B k 6 (ρ.drop (6 * B)) false)).length := by
          rw [hlen_split]
          have hsub : (allWords (6 * B + 6 * k * B)).filter (fun ρ => !vvTrialEval D x m B (k + 1) 6 ρ false) ⊆
              (allWords (6 * B + 6 * k * B)).filter (fun ρ =>
                !vvTrialEval D x m B k 6 (ρ.drop (6 * B)) false) := by
            intro ρ hρ
            rcases List.mem_filter.mp hρ with ⟨hmem, hpred⟩
            exact List.mem_filter.mpr ⟨hmem, (hsub_iff ρ hpred).2⟩
          exact nodup_length_le_of_subset ((allWords_nodup _).filter _) hsub
        rw [count_allWords_append (6 * B) (6 * k * B) (fun _ v => !vvTrialEval D x m B k 6 v false)] at hle_sub
        have hsc : ∀ (l : List Word) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
          intro l c; induction l with | nil => simp | cons _ _ _ => simp; ring
        rw [hsc, allWords_length] at hle_sub
        have hpow : 2 ^ (6 * B) * (failCnt ^ 6 * 2 ^ (6 * (k - 1) * B)) =
            failCnt ^ 6 * 2 ^ (6 * k * B) := by
          have hkpos : 1 ≤ k := by omega
          have hexp : 6 * B + 6 * (k - 1) * B = 6 * k * B := by
            have : (k - 1) + 1 = k := by omega
            calc 6 * B + 6 * (k - 1) * B = 6 * ((k - 1) + 1) * B := by ring
              _ = 6 * k * B := by rw [this]
          calc 2 ^ (6 * B) * (failCnt ^ 6 * 2 ^ (6 * (k - 1) * B))
              = failCnt ^ 6 * (2 ^ (6 * B) * 2 ^ (6 * (k - 1) * B)) := by ring
            _ = failCnt ^ 6 * 2 ^ (6 * B + 6 * (k - 1) * B) := by rw [← Nat.pow_add]
            _ = failCnt ^ 6 * 2 ^ (6 * k * B) := by rw [hexp]
        simpa only [Nat.add_sub_cancel] using le_trans hle_sub (by
          rw [← hpow]; exact Nat.mul_le_mul_left _ hih)

/-- Loop body for the relativized Valiant–Vazirani `RP^A` machine given a `P^A` decider `pD`
for `vvParityLang`. State layout:
`pairWord x (pairWord mU (pairWord bU (pairWord kU (pairWord tU (pairWord remρ [found])))))`. -/
def vvTrialLoopBody (pD : OracleProg) : OracleProg :=
  let getX : OracleProg := .prim .fst
  let r1 : OracleProg := .prim .snd
  let getM : OracleProg := .seq r1 (.prim .fst)
  let r2 : OracleProg := .seq r1 (.prim .snd)
  let getB : OracleProg := .seq r2 (.prim .fst)
  let r3 : OracleProg := .seq r2 (.prim .snd)
  let getK : OracleProg := .seq r3 (.prim .fst)
  let r4 : OracleProg := .seq r3 (.prim .snd)
  let getT : OracleProg := .seq r4 (.prim .fst)
  let r5 : OracleProg := .seq r4 (.prim .snd)
  let getRem : OracleProg := .seq r5 (.prim .fst)
  let getFound : OracleProg := .seq r5 (.prim .snd)
  let isEmptyK : OracleProg := .seq (.pair getK (constProg [])) (.prim .eqPair)
  let isEmptyT : OracleProg := .seq (.pair getT (constProg [])) (.prim .eqPair)
  let doneOut : OracleProg := .pair (constProg [true]) getFound
  let kNext : OracleProg := .seq getK (.prim .tail)
  let tNext : OracleProg := .seq getT (.prim .tail)
  let resetOut : OracleProg :=
    .pair (constProg [false])
      (.pair getX (.pair getM (.pair getB (.pair kNext (.pair (constProg (unary 6)) (.pair getRem getFound))))))
  let getBlk : OracleProg := .seq (.pair getB getRem) (.prim .takeUnary)
  let getRemNext : OracleProg := .seq (.pair getB getRem) (.prim .dropUnary)
  let getHash : OracleProg := .seq (.pair getM (.pair kNext getBlk)) packAffHashProg
  let dBit : OracleProg := .ite (.seq (.pair getX getHash) pD) (constProg [true]) (constProg [false])
  let nextFound : OracleProg := .seq (.pair getFound dBit) (.prim .orHead)
  let trialOut : OracleProg :=
    .pair (constProg [false])
      (.pair getX (.pair getM (.pair getB (.pair getK (.pair tNext (.pair getRemNext nextFound))))))
  .ite isEmptyK doneOut (.ite isEmptyT resetOut trialOut)

/-- Standalone polynomial-time execution specification for `.loop (vvTrialLoopBody pD)`. -/
theorem vvTrialLoop_eval (A : Oracle) (D : Lang) (pD : OracleProg) (TD : Nat → Nat)
    (hTDp : PolyBound TD)
    (hD : ∀ z : Word, (runProg A (TD z.length) pD z).out.isSome = true ∧
      (runProg A (TD z.length) pD z).accepts = D z) :
    ∃ (cL dL : Nat), 1 ≤ cL ∧
      ∀ (x : Word) (m B S : Nat) (kRem tRem : Nat) (remρ : Word) (found : Bool),
        tRem ≤ 6 →
        2 * x.length + 2 * m + 4 * B + 4 * kRem + 2 * remρ.length +
          kRem * (4 * m + 12) + 200 ≤ S →
        let stepB := 20 * polyVal cL dL S + 100
        let st := pairWord x (pairWord (unary m) (pairWord (unary B)
          (pairWord (unary kRem) (pairWord (unary tRem) (pairWord remρ [found])))))
        ∃ s qs, s ≤ (7 * kRem + tRem + 1) * (stepB + 1) ∧
          runProg A ((7 * kRem + tRem + 1) * (stepB + 1)) (.loop (vvTrialLoopBody pD)) st =
            ⟨some [vvTrialEval D x m B kRem tRem remρ found], s, qs, ()⟩ := by
  obtain ⟨cP, dP, _, hPackLoop⟩ := packAffHashLoop_eval A
  obtain ⟨cTD, dTD, _, hcTD⟩ := polyBound_exists_mono hTDp
  have lb_X := polyQueryFree_prim .fst
  have lb_r1 := polyQueryFree_prim .snd
  have lb_M := polyQueryFree_seq lb_r1 (polyQueryFree_prim .fst)
  have lb_r2 := polyQueryFree_seq lb_r1 (polyQueryFree_prim .snd)
  have lb_B := polyQueryFree_seq lb_r2 (polyQueryFree_prim .fst)
  have lb_r3 := polyQueryFree_seq lb_r2 (polyQueryFree_prim .snd)
  have lb_K := polyQueryFree_seq lb_r3 (polyQueryFree_prim .fst)
  have lb_r4 := polyQueryFree_seq lb_r3 (polyQueryFree_prim .snd)
  have lb_T := polyQueryFree_seq lb_r4 (polyQueryFree_prim .fst)
  have lb_r5 := polyQueryFree_seq lb_r4 (polyQueryFree_prim .snd)
  have lb_Rem := polyQueryFree_seq lb_r5 (polyQueryFree_prim .fst)
  have lb_Found := polyQueryFree_seq lb_r5 (polyQueryFree_prim .snd)
  have lb_emptyK := polyQueryFree_seq (polyQueryFree_pair lb_K (polyQueryFree_prim (.constWord [])))
    (polyQueryFree_prim .eqPair)
  have lb_emptyT := polyQueryFree_seq (polyQueryFree_pair lb_T (polyQueryFree_prim (.constWord [])))
    (polyQueryFree_prim .eqPair)
  have lb_done := polyQueryFree_pair (polyQueryFree_prim (.constWord [true])) lb_Found
  have lb_kNext := polyQueryFree_seq lb_K (polyQueryFree_prim .tail)
  have lb_tNext := polyQueryFree_seq lb_T (polyQueryFree_prim .tail)
  have lb_reset := polyQueryFree_pair (polyQueryFree_prim (.constWord [false]))
    (polyQueryFree_pair lb_X (polyQueryFree_pair lb_M (polyQueryFree_pair lb_B
      (polyQueryFree_pair lb_kNext (polyQueryFree_pair (polyQueryFree_prim (.constWord (unary 6)))
        (polyQueryFree_pair lb_Rem lb_Found))))))
  have lb_blk := polyQueryFree_seq (polyQueryFree_pair lb_B lb_Rem) (polyQueryFree_prim .takeUnary)
  have lb_remNext := polyQueryFree_seq (polyQueryFree_pair lb_B lb_Rem) (polyQueryFree_prim .dropUnary)
  have lb_packArg := polyQueryFree_pair lb_M (polyQueryFree_pair lb_kNext lb_blk)
  have lb_packInit := polyQueryFree_pair (polyQueryFree_prim .fst)
    (polyQueryFree_pair (polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .fst))
      (polyQueryFree_pair (polyQueryFree_seq (polyQueryFree_prim .snd) (polyQueryFree_prim .snd))
        (polyQueryFree_prim (.constWord []))))
  rcases lb_emptyK with ⟨T1, _, hT1p, _, _, hR1⟩
  rcases lb_emptyT with ⟨T2, _, hT2p, _, _, hR2⟩
  rcases lb_done with ⟨T3, _, hT3p, _, _, hR3⟩
  rcases lb_reset with ⟨T4, _, hT4p, _, _, hR4⟩
  rcases lb_X with ⟨T5, _, hT5p, _, _, hR5⟩
  rcases lb_M with ⟨T6, _, hT6p, _, _, hR6⟩
  rcases lb_B with ⟨T7, _, hT7p, _, _, hR7⟩
  rcases lb_K with ⟨T8, _, hT8p, _, _, hR8⟩
  rcases lb_tNext with ⟨T9, _, hT9p, _, _, hR9⟩
  rcases lb_remNext with ⟨T10, _, hT10p, _, _, hR10⟩
  rcases lb_Found with ⟨T11, _, hT11p, _, _, hR11⟩
  rcases lb_packArg with ⟨T12, _, hT12p, _, _, hR12⟩
  rcases lb_packInit with ⟨T13, _, hT13p, _, _, hR13⟩
  let Qraw : Nat → Nat := fun s =>
    T1 s + T2 s + T3 s + T4 s + T5 s + T6 s + T7 s + T8 s + T9 s + T10 s + T11 s + T12 s + T13 s +
      (s + 1) * (polyVal cP dP (4 * s + 100) + 1) + polyVal cTD dTD (4 * s + 100) + 4 * s + 100
  have hQrawP : PolyBound Qraw :=
    polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add
      (polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add
        (polyBound_add (polyBound_add (polyBound_add hT1p hT2p) hT3p) hT4p) hT5p) hT6p) hT7p) hT8p)
        hT9p) hT10p) hT11p) hT12p) hT13p)
      (polyBound_mul (polyBound_add polyBound_id (polyBound_const 1))
        (polyBound_add (polyBound_comp (polyBound_polyVal cP dP)
          (polyBound_add (polyBound_mul (polyBound_const 4) polyBound_id) (polyBound_const 100)))
          (polyBound_const 1))))
      (polyBound_comp (polyBound_polyVal cTD dTD)
        (polyBound_add (polyBound_mul (polyBound_const 4) polyBound_id) (polyBound_const 100))))
      (polyBound_mul (polyBound_const 4) polyBound_id)) (polyBound_const 100)
  obtain ⟨cL, dL, hcL, hQle⟩ := polyBound_exists_mono hQrawP
  refine ⟨cL, dL, hcL, fun x m B S kRem => ?_⟩
  let F := polyVal cL dL S
  let stepB := 20 * F + 100
  let pX : OracleProg := .prim .fst
  let pR1 : OracleProg := .prim .snd
  let pM : OracleProg := .seq pR1 (.prim .fst)
  let pR2 : OracleProg := .seq pR1 (.prim .snd)
  let pB : OracleProg := .seq pR2 (.prim .fst)
  let pR3 : OracleProg := .seq pR2 (.prim .snd)
  let pK : OracleProg := .seq pR3 (.prim .fst)
  let pR4 : OracleProg := .seq pR3 (.prim .snd)
  let pT : OracleProg := .seq pR4 (.prim .fst)
  let pR5 : OracleProg := .seq pR4 (.prim .snd)
  let pRem : OracleProg := .seq pR5 (.prim .fst)
  let pFound : OracleProg := .seq pR5 (.prim .snd)
  let pEmptyK : OracleProg := .seq (.pair pK (constProg [])) (.prim .eqPair)
  let pEmptyT : OracleProg := .seq (.pair pT (constProg [])) (.prim .eqPair)
  let pDone : OracleProg := .pair (constProg [true]) pFound
  let pKNext : OracleProg := .seq pK (.prim .tail)
  let pTNext : OracleProg := .seq pT (.prim .tail)
  let pReset : OracleProg :=
    .pair (constProg [false])
      (.pair pX (.pair pM (.pair pB (.pair pKNext (.pair (constProg (unary 6)) (.pair pRem pFound))))))
  let pBlk : OracleProg := .seq (.pair pB pRem) (.prim .takeUnary)
  let pRemNext : OracleProg := .seq (.pair pB pRem) (.prim .dropUnary)
  let pPackArg : OracleProg := .pair pM (.pair pKNext pBlk)
  let pHash : OracleProg := .seq pPackArg packAffHashProg
  let pDBit : OracleProg := .ite (.seq (.pair pX pHash) pD) (constProg [true]) (constProg [false])
  let pNextFound : OracleProg := .seq (.pair pFound pDBit) (.prim .orHead)
  let pTrial : OracleProg :=
    .pair (constProg [false])
      (.pair pX (.pair pM (.pair pB (.pair pK (.pair pTNext (.pair pRemNext pNextFound))))))
  let pPackInit : OracleProg :=
    .pair (.prim .fst) (.pair (.seq (.prim .snd) (.prim .fst))
      (.pair (.seq (.prim .snd) (.prim .snd)) (constProg [])))
  have liftQ : ∀ {prog : OracleProg} {y : Word} {Tq : Nat → Nat} {z : Word},
      z.length ≤ S → (∃ s ≤ Tq z.length, runProg A (Tq z.length) prog z = ⟨some y, s, [], ()⟩) →
      (∀ s, Tq s ≤ Qraw s) →
      ∃ s ≤ F, runProg A F prog z = ⟨some y, s, [], ()⟩ := by
    intro prog y Tq z hz ⟨s, hs, hr⟩ hTq
    have hle : Tq z.length ≤ F := le_trans (hTq z.length) (le_trans (hQle z.length) (polyVal_mono cL dL hz))
    refine ⟨s, le_trans hs hle, ?_⟩
    rw [runProg_fuel_mono A hle prog z (by rw [hr]; rfl), hr]
  induction kRem with
  | zero =>
      intro tRem remρ found htRem hS
      let st := pairWord x (pairWord (unary m) (pairWord (unary B)
        (pairWord (unary 0) (pairWord (unary tRem) (pairWord remρ [found])))))
      have hst : st.length ≤ S := by
        simp only [st, pairWord_length, unary_length, List.length_cons, List.length_nil]; omega
      obtain ⟨s1, hs1, hr1⟩ := liftQ (Tq := T1) hst (hR1 A st) (fun s => by simp only [Qraw]; omega)
      obtain ⟨s3, hs3, hr3⟩ := liftQ (Tq := T3) hst (hR3 A st) (fun s => by simp only [Qraw]; omega)
      have hr1' : runProg A F pEmptyK st = ⟨some [true], s1, [], ()⟩ := by
        simpa [pEmptyK, pK, pR3, pR2, pR1, evalPrim, st, unary, constProg] using hr1
      have hr3' : runProg A F pDone st = ⟨some (pairWord [true] [found]), s3, [], ()⟩ := by
        simpa [pDone, pFound, pR5, pR4, pR3, pR2, pR1, evalPrim, st, constProg] using hr3
      have hbody : runProg A stepB (vvTrialLoopBody pD) st =
          ⟨some (pairWord [true] [found]), s1 + s3 + 1, [], ()⟩ :=
        runProg_ite (pt := pDone) (pe := .ite pEmptyT pReset pTrial) hr1'
          (by simpa [headBit] using hr3') (fuel := stepB) (by simp only [stepB]; omega)
      have hf : (7 * 0 + tRem + 1) * (stepB + 1) = (tRem * (stepB + 1) + stepB) + 1 := by ring
      refine ⟨s1 + s3 + 2, [], by rw [hf]; omega, ?_⟩
      rw [hf, runProg, runProgGen]
      have hb_mono := runProg_fuel_mono A (show stepB ≤ tRem * (stepB + 1) + stepB by omega)
        (vvTrialLoopBody pD) st (by rw [hbody]; rfl)
      rw [hbody] at hb_mono
      change runProgGen (fun _ u => some (A u, ())) () (tRem * (stepB + 1) + stepB)
        (vvTrialLoopBody pD) st = _ at hb_mono
      rw [hb_mono]
      simp [headBit, vvTrialEval]
  | succ k ihk =>
      intro tRem
      induction tRem with
      | zero =>
          intro remρ found _ hS
          let st := pairWord x (pairWord (unary m) (pairWord (unary B)
            (pairWord (unary (k + 1)) (pairWord (unary 0) (pairWord remρ [found])))))
          have hst : st.length ≤ S := by
            simp only [st, pairWord_length, unary_length, List.length_cons, List.length_nil]; omega
          obtain ⟨s1, hs1, hr1⟩ := liftQ (Tq := T1) hst (hR1 A st) (fun s => by simp only [Qraw]; omega)
          obtain ⟨s2, hs2, hr2⟩ := liftQ (Tq := T2) hst (hR2 A st) (fun s => by simp only [Qraw]; omega)
          obtain ⟨s4, hs4, hr4⟩ := liftQ (Tq := T4) hst (hR4 A st) (fun s => by simp only [Qraw]; omega)
          have hneK : unary (k + 1) ≠ [] := by simp [unary]
          have hr1' : runProg A F pEmptyK st = ⟨some [false], s1, [], ()⟩ := by
            simpa [pEmptyK, pK, pR3, pR2, pR1, evalPrim, st, constProg, beq_false_of_ne hneK] using hr1
          have hr2' : runProg A F pEmptyT st = ⟨some [true], s2, [], ()⟩ := by
            simpa [pEmptyT, pT, pR4, pR3, pR2, pR1, evalPrim, st, unary, constProg] using hr2
          have hkt : (unary (k + 1)).tail = unary k := by simp [unary]
          have hr4' : runProg A F pReset st =
              ⟨some (pairWord [false] (pairWord x (pairWord (unary m) (pairWord (unary B)
                (pairWord (unary k) (pairWord (unary 6) (pairWord remρ [found]))))))),
                s4, [], ()⟩ := by
            simpa [pReset, pX, pM, pB, pKNext, pK, pRem, pFound, pR5, pR4, pR3, pR2, pR1,
              evalPrim, st, constProg, hkt] using hr4
          have hinner := runProg_ite (pt := pReset) (pe := pTrial) hr2' (by simpa [headBit] using hr4')
            (fuel := 3 * F + 4) (by omega)
          have hbody : runProg A stepB (vvTrialLoopBody pD) st =
              ⟨some (pairWord [false] (pairWord x (pairWord (unary m) (pairWord (unary B)
                (pairWord (unary k) (pairWord (unary 6) (pairWord remρ [found]))))))),
                s1 + (s2 + s4 + 1) + 1, [], ()⟩ :=
            runProg_ite (pt := pDone) (pe := .ite pEmptyT pReset pTrial) hr1'
              (by simpa [headBit] using hinner) (fuel := stepB) (by simp only [stepB]; omega)
          have hS' : 2 * x.length + 2 * m + 4 * B + 4 * k + 2 * remρ.length +
              k * (4 * m + 12) + 200 ≤ S := by
            have : k * (4 * m + 12) ≤ (k + 1) * (4 * m + 12) := Nat.mul_le_mul_right _ (by omega)
            omega
          obtain ⟨srec, qsrec, hsrec, hrec⟩ := ihk 6 remρ found (by omega) hS'
          have hf : (7 * (k + 1) + 0 + 1) * (stepB + 1) =
              ((7 * k + 6 + 1) * (stepB + 1) + stepB) + 1 := by ring
          have hsrec' : srec ≤ (7 * k + 6 + 1) * (stepB + 1) := hsrec
          refine ⟨(s1 + (s2 + s4 + 1) + 1) + srec + 1, [] ++ qsrec, by rw [hf]; omega, ?_⟩
          rw [hf, runProg, runProgGen]
          have hb_mono := runProg_fuel_mono A
            (show stepB ≤ (7 * k + 6 + 1) * (stepB + 1) + stepB by omega)
            (vvTrialLoopBody pD) st (by rw [hbody]; rfl)
          rw [hbody] at hb_mono
          change runProgGen (fun _ u => some (A u, ())) () ((7 * k + 6 + 1) * (stepB + 1) + stepB)
            (vvTrialLoopBody pD) st = _ at hb_mono
          rw [hb_mono]
          simp only [fstWord_pairWord, headBit, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
          have hrem : (7 * k + 6 + 1) * (stepB + 1) ≤
              (7 * k + 6 + 1) * (stepB + 1) + stepB - (s1 + (s2 + s4 + 1) + 1) := by omega
          have hrec_mono := runProg_fuel_mono A hrem (.loop (vvTrialLoopBody pD)) _ (by rw [hrec]; rfl)
          rw [hrec] at hrec_mono
          change runProgGen (fun _ u => some (A u, ())) ()
            ((7 * k + 6 + 1) * (stepB + 1) + stepB - (s1 + (s2 + s4 + 1) + 1))
            (.loop (vvTrialLoopBody pD)) _ = _ at hrec_mono
          rw [hrec_mono]
          simp only [vvTrialEval]
      | succ t iht =>
          intro remρ found htRem hS
          let st := pairWord x (pairWord (unary m) (pairWord (unary B)
            (pairWord (unary (k + 1)) (pairWord (unary (t + 1)) (pairWord remρ [found])))))
          have hst : st.length ≤ S := by
            simp only [st, pairWord_length, unary_length, List.length_cons, List.length_nil]; omega
          obtain ⟨s1, hs1, hr1⟩ := liftQ (Tq := T1) hst (hR1 A st) (fun s => by simp only [Qraw]; omega)
          obtain ⟨s2, hs2, hr2⟩ := liftQ (Tq := T2) hst (hR2 A st) (fun s => by simp only [Qraw]; omega)
          obtain ⟨s5, hs5, hr5⟩ := liftQ (Tq := T5) hst (hR5 A st) (fun s => by simp only [Qraw]; omega)
          obtain ⟨s6, hs6, hr6⟩ := liftQ (Tq := T6) hst (hR6 A st) (fun s => by simp only [Qraw]; omega)
          obtain ⟨s7, hs7, hr7⟩ := liftQ (Tq := T7) hst (hR7 A st) (fun s => by simp only [Qraw]; omega)
          obtain ⟨s8, hs8, hr8⟩ := liftQ (Tq := T8) hst (hR8 A st) (fun s => by simp only [Qraw]; omega)
          obtain ⟨s9, hs9, hr9⟩ := liftQ (Tq := T9) hst (hR9 A st) (fun s => by simp only [Qraw]; omega)
          obtain ⟨s10, hs10, hr10⟩ := liftQ (Tq := T10) hst (hR10 A st) (fun s => by simp only [Qraw]; omega)
          obtain ⟨s11, hs11, hr11⟩ := liftQ (Tq := T11) hst (hR11 A st) (fun s => by simp only [Qraw]; omega)
          obtain ⟨s12, hs12, hr12⟩ := liftQ (Tq := T12) hst (hR12 A st) (fun s => by simp only [Qraw]; omega)
          let blk := remρ.take B
          let packArgW := pairWord (unary m) (pairWord (unary k) blk)
          have hpa_le : packArgW.length ≤ S := by
            have hbl : blk.length ≤ B := List.length_take_le B remρ
            simp only [packArgW, pairWord_length, unary_length]; omega
          obtain ⟨s13, hs13, hr13⟩ := liftQ (Tq := T13) hpa_le (hR13 A packArgW)
            (fun s => by simp only [Qraw]; omega)
          have hS_pack : ([] : Word).length + k * (4 * m + 12) + 4 * m + 4 * k + 2 * blk.length + 40 ≤
              4 * S + 100 := by
            have hbl : blk.length ≤ B := List.length_take_le B remρ
            have hk1 : k * (4 * m + 12) ≤ (k + 1) * (4 * m + 12) := Nat.mul_le_mul_right _ (by omega)
            simp only [List.length_nil]; omega
          obtain ⟨spack, hspack, hrpack⟩ := hPackLoop m k (4 * S + 100) blk [] hS_pack
          have hpack_fuel_le : (k + 1) * (polyVal cP dP (4 * S + 100) + 1) ≤ F := by
            have h1 : (k + 1) * (polyVal cP dP (4 * S + 100) + 1) ≤
                (S + 1) * (polyVal cP dP (4 * S + 100) + 1) := Nat.mul_le_mul_right _ (by omega)
            exact le_trans h1 (le_trans (by simp only [Qraw]; omega) (hQle S))
          have hrpackF : runProg A F (.loop packAffHashBody)
              (pairWord (unary m) (pairWord (unary k) (pairWord blk []))) =
              ⟨some (packAffHashAux m k blk []), spack, [], ()⟩ := by
            rw [runProg_fuel_mono A hpack_fuel_le (.loop packAffHashBody) _ (by rw [hrpack]; rfl), hrpack]
          have hkt : (unary (k + 1)).tail = unary k := by simp [unary]
          have hr12' : runProg A F pPackArg st = ⟨some packArgW, s12, [], ()⟩ := by
            simpa [pPackArg, pM, pKNext, pK, pBlk, pB, pRem, pR5, pR4, pR3, pR2, pR1,
              evalPrim, st, unary_length, hkt, packArgW, blk] using hr12
          have hr13' : runProg A F pPackInit packArgW =
              ⟨some (pairWord (unary m) (pairWord (unary k) (pairWord blk []))), s13, [], ()⟩ := by
            simpa [pPackInit, evalPrim, packArgW, constProg] using hr13
          have hPackRun := runProg_seq hr13' hrpackF (fuel := 2 * F + 2) (by omega)
          have hHashRun := runProg_seq hr12' hPackRun (fuel := 3 * F + 4) (by omega)
          let hW := packAffHashAux m k blk []
          have hhW_le : hW.length ≤ k * (4 * m + 12) := by
            simpa using packAffHashAux_length_le m k blk []
          let qW := pairWord x hW
          have hqW_le : qW.length ≤ 4 * S + 100 := by
            have hk1 : k * (4 * m + 12) ≤ (k + 1) * (4 * m + 12) := Nat.mul_le_mul_right _ (by omega)
            simp only [qW, pairWord_length]; omega
          have hTD_le : TD qW.length ≤ F :=
            le_trans (hcTD qW.length)
              (le_trans (polyVal_mono cTD dTD hqW_le)
                (le_trans (by simp only [Qraw]; omega) (hQle S)))
          have hDq := hD qW
          cases hpD : runProg A (TD qW.length) pD qW with
          | mk opD spD qpD upD =>
              cases opD with
              | none => simp [hpD] at hDq
              | some ypD =>
                  have hspD : spD ≤ F := le_trans (by
                    have hb := (runProgGen_bounded (fun _ u => some (A u, ())) () (TD qW.length) pD qW).1
                    rw [show runProgGen (fun _ u => some (A u, ())) () (TD qW.length) pD qW =
                      runProg A (TD qW.length) pD qW from rfl, hpD] at hb; exact hb) hTD_le
                  have hpDF : runProg A F pD qW = ⟨some ypD, spD, qpD, ()⟩ := by
                    rw [runProg_fuel_mono A hTD_le pD qW (by simp [hpD]), hpD]
                  have haccD : headBit ypD = D qW := by
                    have := hDq.2; simpa [hpD, ExecResult.accepts] using this
                  have hr5' : runProg A F pX st = ⟨some x, s5, [], ()⟩ := by
                    simpa [pX, evalPrim, st] using hr5
                  have hQArg := runProg_pair hr5' hHashRun (fuel := 4 * F + 6) (by omega)
                  have hDCall := runProg_seq hQArg hpDF (fuel := 5 * F + 8) (by omega)
                  have hC0_le : st.length + 3 ≤ F :=
                    le_trans (by simp only [Qraw]; omega) (le_trans (hQle st.length) (polyVal_mono cL dL hst))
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
                  have hDBit : ∃ sd ≤ 6 * F + 10, ∃ qd,
                      runProg A (6 * F + 10) pDBit st = ⟨some [D qW], sd, qd, ()⟩ := by
                    cases hDv : D qW
                    · have hyt : headBit ypD = false := haccD.trans hDv
                      have hi := runProg_ite (pt := constProg [true]) (pe := constProg [false]) hDCall
                        (by simp only [hyt, Bool.false_eq_true, ↓reduceIte]; exact hC0F)
                        (fuel := 6 * F + 10) (by omega)
                      refine ⟨_, by omega, _, hi⟩
                    · have hyt : headBit ypD = true := haccD.trans hDv
                      have hi := runProg_ite (pt := constProg [true]) (pe := constProg [false]) hDCall
                        (by simp only [hyt, ↓reduceIte]; exact hC1F)
                        (fuel := 6 * F + 10) (by omega)
                      refine ⟨_, by omega, _, hi⟩
                  obtain ⟨sd, hsd, qd, hrd⟩ := hDBit
                  have hr11' : runProg A F pFound st = ⟨some [found], s11, [], ()⟩ := by
                    simpa [pFound, pR5, pR4, pR3, pR2, pR1, evalPrim, st] using hr11
                  have hOrP := runProg_pair hr11' hrd (fuel := 7 * F + 14) (by omega)
                  have hOrOp := runProg_prim A .orHead (pairWord [found] [D qW]) 12
                    (by simp [primCost, evalPrim, pairWord_length])
                  have hNextF := runProg_seq hOrP hOrOp (fuel := 7 * F + 30) (by omega)
                  have hP1 := runProg_pair hr10 (by simpa [evalPrim, headBit] using hNextF)
                    (fuel := 8 * F + 35) (by omega)
                  have hP2 := runProg_pair hr9 hP1 (fuel := 9 * F + 40) (by omega)
                  have hP3 := runProg_pair hr8 hP2 (fuel := 10 * F + 45) (by omega)
                  have hP4 := runProg_pair hr7 hP3 (fuel := 11 * F + 50) (by omega)
                  have hP5 := runProg_pair hr6 hP4 (fuel := 12 * F + 55) (by omega)
                  have hP6 := runProg_pair hr5' hP5 (fuel := 13 * F + 60) (by omega)
                  have hTrial := runProg_pair hC0F hP6 (fuel := 14 * F + 65) (by omega)
                  have hneK : unary (k + 1) ≠ [] := by simp [unary]
                  have hneT : unary (t + 1) ≠ [] := by simp [unary]
                  have hr1' : runProg A F pEmptyK st = ⟨some [false], s1, [], ()⟩ := by
                    simpa [pEmptyK, pK, pR3, pR2, pR1, evalPrim, st, constProg, beq_false_of_ne hneK] using hr1
                  have hr2' : runProg A F pEmptyT st = ⟨some [false], s2, [], ()⟩ := by
                    simpa [pEmptyT, pT, pR4, pR3, pR2, pR1, evalPrim, st, constProg, beq_false_of_ne hneT] using hr2
                  have hinner := runProg_ite (pt := pReset) (pe := pTrial) hr2' (by simpa [headBit] using hTrial)
                    (fuel := 16 * F + 75) (by omega)
                  have hbody := runProg_ite (pt := pDone) (pe := .ite pEmptyT pReset pTrial) hr1'
                    (by simpa [headBit] using hinner) (fuel := stepB) (by simp only [stepB]; omega)
                  set sb := s1 + (s2 + ((st.length + 2) + (s5 + (s6 + (s7 + (s8 + (s9 + (s10 +
                    (s11 + sd + 1 + primCost .orHead (pairWord [found] [D qW]) + 1) + 1) + 1) +
                    1) + 1) + 1) + 1) + 1) + 1) + 1
                  have hsb : sb ≤ stepB := by
                    simp only [sb, primCost, evalPrim, pairWord_length, List.length_cons,
                      List.length_nil, stepB]; omega
                  have htt : (unary (t + 1)).tail = unary t := by simp [unary]
                  have hbody' : runProg A stepB (vvTrialLoopBody pD) st =
                      ⟨some (pairWord [false] (pairWord x (pairWord (unary m) (pairWord (unary B)
                        (pairWord (unary (k + 1)) (pairWord (unary t)
                          (pairWord (remρ.drop B) [found || D qW]))))))),
                        sb, qd, ()⟩ := by
                    simpa [vvTrialLoopBody, evalPrim, st, unary_length, htt, headBit, sb] using hbody
                  have hS' : 2 * x.length + 2 * m + 4 * B + 4 * (k + 1) + 2 * (remρ.drop B).length +
                      (k + 1) * (4 * m + 12) + 200 ≤ S := by
                    have : (remρ.drop B).length ≤ remρ.length := by simp
                    omega
                  obtain ⟨srec, qsrec, hsrec, hrec⟩ := iht (remρ.drop B) (found || D qW) (by omega) hS'
                  have hf : (7 * (k + 1) + (t + 1) + 1) * (stepB + 1) =
                      ((7 * (k + 1) + t + 1) * (stepB + 1) + stepB) + 1 := by ring
                  have hsrec' : srec ≤ (7 * (k + 1) + t + 1) * (stepB + 1) := hsrec
                  refine ⟨sb + srec + 1, qd ++ qsrec, by rw [hf]; omega, ?_⟩
                  rw [hf, runProg, runProgGen]
                  have hb_mono := runProg_fuel_mono A
                    (show stepB ≤ (7 * (k + 1) + t + 1) * (stepB + 1) + stepB by omega)
                    (vvTrialLoopBody pD) st (by rw [hbody']; rfl)
                  rw [hbody'] at hb_mono
                  change runProgGen (fun _ u => some (A u, ())) ()
                    ((7 * (k + 1) + t + 1) * (stepB + 1) + stepB) (vvTrialLoopBody pD) st = _ at hb_mono
                  rw [hb_mono]
                  simp only [fstWord_pairWord, headBit, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
                  have hrem : (7 * (k + 1) + t + 1) * (stepB + 1) ≤
                      (7 * (k + 1) + t + 1) * (stepB + 1) + stepB - sb := by omega
                  have hrec_mono := runProg_fuel_mono A hrem (.loop (vvTrialLoopBody pD)) _ (by rw [hrec]; rfl)
                  rw [hrec] at hrec_mono
                  change runProgGen (fun _ u => some (A u, ())) ()
                    ((7 * (k + 1) + t + 1) * (stepB + 1) + stepB - sb)
                    (.loop (vvTrialLoopBody pD)) _ = _ at hrec_mono
                  rw [hrec_mono]
                  simp only [vvTrialEval, qW, hW, blk]

/-- **Relativized Valiant–Vazirani Collapse under `P^A = ⊕P^A`.**
Whenever `P^A = ⊕P^A`, every language in `NP^A` lies in both `RP^A` and `BPP^A`. -/
theorem valiant_vazirani_collapse_of_P_eq_ParityP (A : Oracle)
    (hEq : ∀ L : Lang, InP A L ↔ InParityP A L) (L : Lang) (hL : InNP A L) :
    InRP A L ∧ InBPP A L := by
  suffices hRP : InRP A L from ⟨hRP, inRP_sub_inBPP A hRP⟩
  rcases hL with ⟨p, cw, dw, T, hTp, htot, hacc⟩
  have hPar : InParityP A (vvParityLang A p cw dw T) := vvParityLang_inParityP A p cw dw T hTp htot
  obtain ⟨pD, TD, hTDp, hD⟩ := (hEq _).mpr hPar
  have hD' : ∀ z : Word, (runProg A (TD z.length) pD z).out.isSome = true ∧
      (runProg A (TD z.length) pD z).accepts = vvParityLang A p cw dw T z := fun z =>
    let ⟨y, _, _, hr, hy⟩ := hD z
    ⟨by rw [hr]; rfl, by rw [hr]; exact hy⟩
  obtain ⟨cL, dL, _, hLoopSpec⟩ := vvTrialLoop_eval A (vvParityLang A p cw dw T) pD TD hTDp hD'
  let mFn : Nat → Nat := polyVal cw dw
  let bFn : Nat → Nat := fun n => (mFn n + 2) * (mFn n + 1)
  let totRFn : Nat → Nat := fun n => 6 * (mFn n + 3) * bFn n
  have hBFnP : PolyBound bFn :=
    polyBound_mul (polyBound_add (polyBound_polyVal cw dw) (polyBound_const 2))
      (polyBound_add (polyBound_polyVal cw dw) (polyBound_const 1))
  have hTotRP : PolyBound totRFn :=
    polyBound_mul (polyBound_mul (polyBound_const 6)
      (polyBound_add (polyBound_polyVal cw dw) (polyBound_const 3))) hBFnP
  obtain ⟨cr, dr, _, hcr⟩ := polyBound_exists_mono hTotRP
  -- Build the `RP^A` program on `pairWord x ρ`:
  let getX : OracleProg := .prim .fst
  let getRho : OracleProg := .prim .snd
  let getM : OracleProg := .seq getX (polyUnaryProg cw dw)
  let getM1 : OracleProg := .seq getM (.prim (.cons true))
  let getM2 : OracleProg := .seq getM1 (.prim (.cons true))
  let getM3 : OracleProg := .seq getM2 (.prim (.cons true))
  let getB : OracleProg := .seq (.pair getM2 getM1) (.prim .mulUnary)
  let initSt : OracleProg :=
    .pair getX (.pair getM (.pair getB (.pair getM3 (.pair (constProg (unary 6))
      (.pair getRho (constProg [false]))))))
  let V : OracleProg := .seq initSt (.loop (vvTrialLoopBody pD))
  have lb_init : PolyQueryFree initSt _ :=
    polyQueryFree_pair (polyQueryFree_prim .fst)
      (polyQueryFree_pair (polyQueryFree_seq (polyQueryFree_prim .fst) (polyQueryFree_polyUnaryProg cw dw))
        (polyQueryFree_pair
          (polyQueryFree_seq (polyQueryFree_pair
            (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .fst)
              (polyQueryFree_polyUnaryProg cw dw)) (polyQueryFree_prim (.cons true)))
              (polyQueryFree_prim (.cons true)))
            (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .fst)
              (polyQueryFree_polyUnaryProg cw dw)) (polyQueryFree_prim (.cons true))))
            (polyQueryFree_prim .mulUnary))
          (polyQueryFree_pair
            (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_seq (polyQueryFree_prim .fst)
              (polyQueryFree_polyUnaryProg cw dw)) (polyQueryFree_prim (.cons true)))
              (polyQueryFree_prim (.cons true))) (polyQueryFree_prim (.cons true)))
            (polyQueryFree_pair (polyQueryFree_prim (.constWord (unary 6)))
              (polyQueryFree_pair (polyQueryFree_prim .snd) (polyQueryFree_prim (.constWord [false])))))))
  rcases lb_init with ⟨Tinit, _, hTinitP, _, _, hRinit⟩
  let S : Nat → Nat := fun n =>
    2 * n + 2 * mFn n + 4 * bFn n + 4 * (mFn n + 3) + 2 * polyVal cr dr n +
      (mFn n + 3) * (4 * mFn n + 12) + 200
  have hSP : PolyBound S :=
    polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add
      (polyBound_mul (polyBound_const 2) polyBound_id)
      (polyBound_mul (polyBound_const 2) (polyBound_polyVal cw dw)))
      (polyBound_mul (polyBound_const 4) hBFnP))
      (polyBound_mul (polyBound_const 4) (polyBound_add (polyBound_polyVal cw dw) (polyBound_const 3))))
      (polyBound_mul (polyBound_const 2) (polyBound_polyVal cr dr)))
      (polyBound_mul (polyBound_add (polyBound_polyVal cw dw) (polyBound_const 3))
        (polyBound_add (polyBound_mul (polyBound_const 4) (polyBound_polyVal cw dw)) (polyBound_const 12))))
      (polyBound_const 200)
  let stepB : Nat → Nat := fun n => 20 * polyVal cL dL (S n) + 100
  obtain ⟨cI, dI, _, hcI⟩ := polyBound_exists_mono hTinitP
  let TV : Nat → Nat := fun n =>
    polyVal cI dI (2 * n + polyVal cr dr n + 10) + (7 * (mFn n + 3) + 7) * (stepB n + 1) + 20
  have hTVp : PolyBound TV :=
    polyBound_add (polyBound_add
      (polyBound_comp (polyBound_polyVal cI dI)
        (polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) polyBound_id)
          (polyBound_polyVal cr dr)) (polyBound_const 10)))
      (polyBound_mul (polyBound_add (polyBound_mul (polyBound_const 7)
        (polyBound_add (polyBound_polyVal cw dw) (polyBound_const 3))) (polyBound_const 7))
        (polyBound_add (polyBound_add (polyBound_mul (polyBound_const 20)
          (polyBound_comp (polyBound_polyVal cL dL) hSP)) (polyBound_const 100)) (polyBound_const 1))))
      (polyBound_const 20)
  have hV_eval : ∀ x ρ, ρ.length = polyVal cr dr x.length →
      (runProg A (TV x.length) V (pairWord x ρ)).out.isSome = true ∧
      (runProg A (TV x.length) V (pairWord x ρ)).accepts =
        vvTrialEval (vvParityLang A p cw dw T) x (mFn x.length) (bFn x.length)
          (mFn x.length + 3) 6 ρ false := by
    intro x ρ hρ
    set n := x.length
    obtain ⟨si, hsi, hri⟩ := hRinit A (pairWord x ρ)
    have hsi_le : Tinit (pairWord x ρ).length ≤ polyVal cI dI (2 * n + polyVal cr dr n + 10) :=
      le_trans (hcI _) (polyVal_mono cI dI (by simp only [pairWord_length, hρ]; omega))
    have hri' : runProg A (Tinit (pairWord x ρ).length) initSt (pairWord x ρ) =
        ⟨some (pairWord x (pairWord (unary (mFn n)) (pairWord (unary (bFn n))
          (pairWord (unary (mFn n + 3)) (pairWord (unary 6) (pairWord ρ [false])))))), si, [], ()⟩ := by
      have hcons : ∀ a : Nat, true :: unary a = unary (a + 1) := fun _ => rfl
      simpa only [initSt, evalPrim, fstWord_pairWord, sndWord_pairWord, constProg,
        hcons, unary_length, mFn, bFn, n] using hri
    have hS_ok : 2 * n + 2 * mFn n + 4 * bFn n + 4 * (mFn n + 3) + 2 * ρ.length +
        (mFn n + 3) * (4 * mFn n + 12) + 200 ≤ S n := by simp only [S, hρ]; omega
    obtain ⟨sl, qsl, hsl, hloop⟩ := hLoopSpec x (mFn n) (bFn n) (S n) (mFn n + 3) 6 ρ false le_rfl hS_ok
    have hseq := runProg_seq hri' hloop (fuel := TV n) (by
      have h7 : (7 * (mFn n + 3) + 6 + 1) * (20 * polyVal cL dL (S n) + 100 + 1) =
          (7 * (mFn n + 3) + 7) * (stepB n + 1) := by simp only [stepB]
      simp only [TV]; omega)
    constructor
    · rw [show V = _ from rfl, hseq]; rfl
    · rw [show V = _ from rfl, hseq]; rfl
  refine ⟨V, cr, dr, TV, hTVp, fun x ρ hρ => (hV_eval x ρ hρ).1, ?_, ?_⟩
  · -- Soundness: `L x = false` implies `0` accepting random tapes.
    intro x hLx
    unfold acceptWitnessCount
    have hnone : ∀ w ∈ allWords (mFn x.length),
        (runProg A (T x.length) p (pairWord x w)).accepts = false := by
      intro w hw
      by_contra hne
      have ht : (runProg A (T x.length) p (pairWord x w)).accepts = true :=
        Bool.eq_true_of_not_eq_false hne
      have hpos : 0 < acceptWitnessCount A p x (mFn x.length) (T x.length) :=
        List.length_pos_iff_exists_mem.mpr ⟨w, List.mem_filter.mpr ⟨hw, ht⟩⟩
      have htrue := (hacc x).mpr hpos
      rw [hLx] at htrue; cases htrue
    have hDfalse : ∀ h : Word, vvParityLang A p cw dw T (pairWord x h) = false := by
      intro h
      simp only [vvParityLang, fstWord_pairWord, sndWord_pairWord]
      have hnil : (allWords (mFn x.length)).filter (fun w =>
          (runProg A (T x.length) p (pairWord x w)).accepts && evalAffHashWord h w) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro w hw; simp [hnone w hw]
      rw [hnil]; rfl
    have hnil : (allWords (polyVal cr dr x.length)).filter
        (fun ρ => (runProg A (TV x.length) V (pairWord x ρ)).accepts) = [] := by
      apply List.filter_eq_nil_iff.mpr; intro ρ hρm
      rw [(hV_eval x ρ ((mem_allWords _ _).mp hρm)).2,
        vvTrialEval_false_of_all_false _ x (mFn x.length) (bFn x.length) hDfalse]
      simp
    rw [hnil]; rfl
  · -- Completeness: `L x = true` implies at least `1/2` of random tapes accept.
    intro x hLx
    set n := x.length
    set m := mFn n
    set B := bFn n
    let Sset := (allWords m).filter (fun w => (runProg A (T n) p (pairWord x w)).accepts)
    have hS_pos : 1 ≤ Sset.length := (hacc x).mp hLx
    have hS_nd : Sset.Nodup := (allWords_nodup m).filter _
    have hS_len : ∀ w ∈ Sset, w.length = m := fun w hw => (mem_allWords m w).mp (List.mem_filter.mp hw).1
    obtain ⟨hk_ge, hk_le, hiso⟩ := vv_isolation_count_ge m Sset hS_nd hS_len hS_pos
    set kStar := Nat.log2 Sset.length + 2
    have hkB : kStar * (m + 1) ≤ B := by
      simp only [B, bFn, m]; exact Nat.mul_le_mul_right _ hk_le
    -- At `kStar`, a single `B`-bit block fails on at most `(13 / 16) * 2 ^ B` strings.
    have hfail_blk : 16 * ((allWords B).filter (fun blk =>
        !vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar blk [])))).length ≤
        13 * 2 ^ B := by
      have hgood_ge : 3 * 2 ^ B ≤ 16 * ((allWords B).filter (fun blk =>
          vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar blk [])))).length := by
        obtain ⟨pad, hpad⟩ : ∃ pad, B = kStar * (m + 1) + pad := ⟨B - kStar * (m + 1), by omega⟩
        have hiso_sub : ∀ r ∈ allWords (kStar * (m + 1)),
            ((Sset.filter (fun w => evalFlatAffHash m kStar r w)).length == 1) = true →
            vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar r [])) = true := by
          intro r _ h1
          have h1' : (Sset.filter (fun w => evalFlatAffHash m kStar r w)).length = 1 :=
            beq_iff_eq.mp h1
          simp only [vvParityLang, fstWord_pairWord, sndWord_pairWord]
          have hcg : (allWords m).filter (fun w =>
                (runProg A (T n) p (pairWord x w)).accepts &&
                  evalAffHashWord (packAffHashAux m kStar r []) w) =
              Sset.filter (fun w => evalFlatAffHash m kStar r w) := by
            simp only [Sset, List.filter_filter]
            apply List.filter_congr; intro w _
            rw [evalAffHashWord_packAffHashAux]
            have hnil : evalAffHashWord [] w = true := rfl
            rw [hnil, Bool.and_true, Bool.and_comm]
          rw [hcg, h1']; rfl
        have hcnt_r : ((allWords (kStar * (m + 1))).filter (fun r =>
              (Sset.filter (fun w => evalFlatAffHash m kStar r w)).length == 1)).length ≤
            ((allWords (kStar * (m + 1))).filter (fun r =>
              vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar r [])))).length := by
          have hsub : (allWords (kStar * (m + 1))).filter (fun r =>
                (Sset.filter (fun w => evalFlatAffHash m kStar r w)).length == 1) ⊆
              (allWords (kStar * (m + 1))).filter (fun r =>
                vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar r []))) := by
            intro r hr
            rcases List.mem_filter.mp hr with ⟨hm, h1⟩
            exact List.mem_filter.mpr ⟨hm, hiso_sub r hm h1⟩
          exact nodup_length_le_of_subset ((allWords_nodup _).filter _) hsub
        have hpad_eq : ((allWords B).filter (fun blk =>
              vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar blk [])))).length =
            ((allWords (kStar * (m + 1))).filter (fun r =>
              vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar r [])))).length * 2 ^ pad := by
          rw [hpad]
          have hcg : (allWords (kStar * (m + 1) + pad)).filter (fun blk =>
                vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar blk []))) =
              (allWords (kStar * (m + 1) + pad)).filter (fun blk =>
                vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar (blk.take (kStar * (m + 1))) []))) := by
            apply List.filter_congr; intro blk _
            simp only [vvParityLang, fstWord_pairWord, sndWord_pairWord]
            congr 3; apply List.filter_congr; intro w _
            rw [evalAffHashWord_packAffHashAux, evalAffHashWord_packAffHashAux, evalFlatAffHash_take]
          rw [hcg, count_allWords_append (kStar * (m + 1)) pad (fun r _ =>
            vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar r [])))]
          have hmap : (allWords (kStar * (m + 1))).map (fun r =>
                ((allWords pad).filter (fun _ =>
                  vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar r [])))).length) =
              (allWords (kStar * (m + 1))).map (fun r =>
                if vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar r [])) then 2 ^ pad else 0) := by
            apply List.map_congr_left; intro r _
            cases hP : vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar r [])) <;>
              simp [allWords_length]
          rw [hmap]
          have hsum_ite : ∀ (l : List Word) (P : Word → Bool) (c : Nat),
              (l.map (fun u => if P u then c else 0)).sum = (l.filter P).length * c := by
            intro l P c
            induction l with
            | nil => simp
            | cons a as iha => cases hP : P a <;> simp [hP, iha]; ring
          exact hsum_ite _ _ _
        rw [hpad_eq, hpad, Nat.pow_add]
        calc 3 * (2 ^ (kStar * (m + 1)) * 2 ^ pad)
            = (3 * 2 ^ (kStar * (m + 1))) * 2 ^ pad := by ring
          _ ≤ (16 * ((allWords (kStar * (m + 1))).filter (fun r =>
                (Sset.filter (fun w => evalFlatAffHash m kStar r w)).length == 1)).length) * 2 ^ pad :=
              Nat.mul_le_mul_right _ hiso
          _ ≤ (16 * ((allWords (kStar * (m + 1))).filter (fun r =>
                vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar r [])))).length) * 2 ^ pad :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcnt_r)
          _ = _ := by ring
      have hpart : ((allWords B).filter (fun blk =>
            vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar blk [])))).length +
          ((allWords B).filter (fun blk =>
            !vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar blk [])))).length = 2 ^ B := by
        rw [← allWords_length B]
        generalize allWords B = l
        induction l with
        | nil => simp
        | cons a as ih =>
            cases hP : vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar a [])) <;>
              simp [hP] <;> omega
      omega
    -- Apply 6-trial failure bound on the prefix of length `totRFn n = 6 * (m + 3) * B`.
    let failCnt := ((allWords B).filter (fun blk =>
      !vvParityLang A p cw dw T (pairWord x (packAffHashAux m kStar blk [])))).length
    have hrej_pref := vvTrialEval_reject_count_le (vvParityLang A p cw dw T) x m B
      (m + 3) kStar failCnt (by omega) le_rfl
    have hpow6 : (16 * failCnt) ^ 6 ≤ (13 * 2 ^ B) ^ 6 := Nat.pow_le_pow_left hfail_blk 6
    have hrej_bound : 2 * ((allWords (6 * (m + 3) * B)).filter (fun ρ =>
        !vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 ρ false)).length ≤
        2 ^ (6 * (m + 3) * B) := by
      have hnum : 2 * 13 ^ 6 ≤ 16 ^ 6 := by decide
      have h16 : 16 ^ 6 * ((allWords (6 * (m + 3) * B)).filter (fun ρ =>
            !vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 ρ false)).length ≤
          13 ^ 6 * 2 ^ (6 * (m + 3) * B) := by
        calc 16 ^ 6 * ((allWords (6 * (m + 3) * B)).filter (fun ρ =>
              !vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 ρ false)).length
            ≤ 16 ^ 6 * (failCnt ^ 6 * 2 ^ (6 * (m + 3 - 1) * B)) := Nat.mul_le_mul_left _ hrej_pref
          _ = (16 * failCnt) ^ 6 * 2 ^ (6 * (m + 2) * B) := by
              have hsub : m + 3 - 1 = m + 2 := by omega
              rw [hsub, Nat.mul_pow]; ring
          _ ≤ (13 * 2 ^ B) ^ 6 * 2 ^ (6 * (m + 2) * B) := Nat.mul_le_mul_right _ hpow6
          _ = 13 ^ 6 * ((2 ^ B) ^ 6 * 2 ^ (6 * (m + 2) * B)) := by rw [Nat.mul_pow]; ring
          _ = 13 ^ 6 * 2 ^ (6 * (m + 3) * B) := by
              rw [← Nat.pow_mul, ← Nat.pow_add]
              congr 2; ring
      have h2 : 16 ^ 6 * (2 * ((allWords (6 * (m + 3) * B)).filter (fun ρ =>
            !vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 ρ false)).length) ≤
          16 ^ 6 * 2 ^ (6 * (m + 3) * B) := by
        calc 16 ^ 6 * (2 * _) = 2 * (16 ^ 6 * _) := by ring
          _ ≤ 2 * (13 ^ 6 * 2 ^ (6 * (m + 3) * B)) := Nat.mul_le_mul_left _ h16
          _ = (2 * 13 ^ 6) * 2 ^ (6 * (m + 3) * B) := by ring
          _ ≤ 16 ^ 6 * 2 ^ (6 * (m + 3) * B) := Nat.mul_le_mul_right _ hnum
      exact Nat.le_of_mul_le_mul_left h2 (by decide)
    -- `vvTrialEval` reads only the first `(6 * (kRem - 1) + tRem) * B` bits of `ρ`.
    have htake_eval : ∀ (kRem tRem : Nat) (ρ : Word) (f : Bool),
        vvTrialEval (vvParityLang A p cw dw T) x m B kRem tRem
          (ρ.take ((6 * (kRem - 1) + tRem) * B)) f =
        vvTrialEval (vvParityLang A p cw dw T) x m B kRem tRem ρ f := by
      intro kRem
      induction kRem with
      | zero => intro tRem ρ f; simp [vvTrialEval]
      | succ k ihk =>
          intro tRem
          induction tRem with
          | zero =>
              intro ρ f
              simp only [vvTrialEval, Nat.add_sub_cancel, Nat.add_zero]
              cases k with
              | zero => simp [vvTrialEval]
              | succ k' =>
                  have hlen : 6 * (k' + 1) * B = (6 * k' + 6) * B := by ring
                  rw [hlen]
                  simpa only [Nat.add_sub_cancel] using ihk 6 ρ f
          | succ t iht =>
              intro ρ f
              simp only [vvTrialEval, Nat.add_sub_cancel]
              have hgeB : B ≤ (6 * k + (t + 1)) * B := by
                have : 1 ≤ 6 * k + (t + 1) := by omega
                simpa using Nat.mul_le_mul_right B this
              have ht1 : (ρ.take ((6 * k + (t + 1)) * B)).take B = ρ.take B := by
                rw [List.take_take, Nat.min_eq_left hgeB]
              have hd1 : (ρ.take ((6 * k + (t + 1)) * B)).drop B =
                  (ρ.drop B).take ((6 * k + t) * B) := by
                rw [List.drop_take]
                have hsub : (6 * k + (t + 1)) * B - B = (6 * k + t) * B := by
                  have hmul : (6 * k + (t + 1)) * B = (6 * k + t) * B + B := by ring
                  omega
                rw [hsub]
              rw [ht1, hd1]
              exact iht (ρ.drop B) _
    have htot_le : 6 * (m + 3) * B ≤ polyVal cr dr n := hcr n
    obtain ⟨extra, hextra⟩ : ∃ extra, polyVal cr dr n = 6 * (m + 3) * B + extra :=
      ⟨polyVal cr dr n - 6 * (m + 3) * B, by omega⟩
    unfold acceptWitnessCount
    have hcongr : (allWords (polyVal cr dr n)).filter (fun ρ => (runProg A (TV n) V (pairWord x ρ)).accepts) =
        (allWords (polyVal cr dr n)).filter (fun ρ =>
          vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 (ρ.take (6 * (m + 3) * B)) false) := by
      apply List.filter_congr; intro ρ hρm
      rw [(hV_eval x ρ ((mem_allWords _ _).mp hρm)).2]
      have h6 : 6 * (m + 3) * B = (6 * (m + 3 - 1) + 6) * B := by
        have hsub : m + 3 - 1 = m + 2 := by omega
        rw [hsub]; ring
      rw [h6]
      exact (htake_eval (m + 3) 6 ρ false).symm
    rw [hcongr, hextra, count_allWords_append (6 * (m + 3) * B) extra (fun u _ =>
      vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 u false)]
    have hmap : (allWords (6 * (m + 3) * B)).map (fun u =>
          ((allWords extra).filter (fun _ =>
            vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 u false)).length) =
        (allWords (6 * (m + 3) * B)).map (fun u =>
          if vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 u false then 2 ^ extra else 0) := by
      apply List.map_congr_left; intro u _
      cases hP : vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 u false <;>
        simp [allWords_length]
    rw [hmap]
    have hsum_ite : ∀ (l : List Word) (P : Word → Bool) (c : Nat),
        (l.map (fun u => if P u then c else 0)).sum = (l.filter P).length * c := by
      intro l P c
      induction l with
      | nil => simp
      | cons a as iha => cases hP : P a <;> simp [hP, iha]; ring
    rw [hsum_ite, Nat.pow_add]
    have hpart : ((allWords (6 * (m + 3) * B)).filter (fun u =>
          vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 u false)).length +
        ((allWords (6 * (m + 3) * B)).filter (fun u =>
          !vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 u false)).length =
        2 ^ (6 * (m + 3) * B) := by
      rw [← allWords_length (6 * (m + 3) * B)]
      generalize allWords (6 * (m + 3) * B) = l
      induction l with
      | nil => simp
      | cons a as ih =>
          cases hP : vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 a false <;>
            simp [hP] <;> omega
    have hacc_ge : 2 ^ (6 * (m + 3) * B) ≤
        2 * ((allWords (6 * (m + 3) * B)).filter (fun u =>
          vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 u false)).length := by omega
    calc 2 ^ (6 * (m + 3) * B) * 2 ^ extra
        ≤ (2 * ((allWords (6 * (m + 3) * B)).filter (fun u =>
            vvTrialEval (vvParityLang A p cw dw T) x m B (m + 3) 6 u false)).length) * 2 ^ extra :=
          Nat.mul_le_mul_right _ hacc_ge
      _ = _ := by ring

/-! ## Section 2: Flagship Beigel–Buhrman–Fortnow (1998) Oracle Theorems -/

/-- **Flagship Theorem 1 (Beigel–Buhrman–Fortnow 1998, Theorem 1, `doi:10.1145/276698.276737`).**
There exists an oracle `A` relative to which `P^A = ⊕P^A = UP^A` while `NP^A = EXP^A` and
`P^A ≠ NP^A`. -/
theorem bbf98_exists_oracle_P_eq_ParityP_and_NP_eq_EXP :
    ∃ A : Oracle,
      (∀ L : Lang, InP A L ↔ InParityP A L) ∧
      (∀ L : Lang, InP A L ↔ InUP A L) ∧
      (∀ L : Lang, InNP A L ↔ InEXP A L) ∧
      ¬ (∀ L : Lang, InNP A L → InP A L) :=
  ⟨bbf98Oracle, bbf98_P_eq_ParityP, bbf98_P_eq_UP, bbf98_NP_eq_EXP, bbf98_P_ne_NP⟩

/-- **Flagship Theorem 2 (Non-Derandomizability of Valiant–Vazirani under Relativization).**
Relative to `bbf98Oracle`, the complete relativized hierarchy collapses into two strictly
separated tiers:
`P^A = UP^A = ⊕P^A ⊊ RP^A = BPP^A = NP^A = EXP^A`.
In particular, collapsing `⊕P` and `UP` to `P` does not relativizably collapse `RP`, `BPP`,
or `NP`, so the randomness in Valiant–Vazirani (`NP ⊆ RP^{⊕P}`) cannot be eliminated by any
relativizing proof. -/
theorem bbf98_valiant_vazirani_nonderandomizable_rel :
    ∃ A : Oracle,
      (∀ L : Lang, InP A L ↔ InUP A L) ∧
      (∀ L : Lang, InP A L ↔ InParityP A L) ∧
      (∀ L : Lang, InRP A L ↔ InBPP A L) ∧
      (∀ L : Lang, InBPP A L ↔ InNP A L) ∧
      (∀ L : Lang, InNP A L ↔ InEXP A L) ∧
      ¬ (∀ L : Lang, InRP A L → InP A L) ∧
      ¬ (∀ L : Lang, InBPP A L → InP A L) := by
  refine ⟨bbf98Oracle, bbf98_P_eq_UP, bbf98_P_eq_ParityP, ?_, ?_, bbf98_NP_eq_EXP, ?_, ?_⟩
  · intro L
    constructor
    · exact inRP_sub_inBPP bbf98Oracle
    · intro hBPP
      have hEXP : InEXP bbf98Oracle L := inBPP_sub_inEXP bbf98Oracle hBPP
      have hNP : InNP bbf98Oracle L := (bbf98_NP_eq_EXP L).mpr hEXP
      exact (valiant_vazirani_collapse_of_P_eq_ParityP bbf98Oracle bbf98_P_eq_ParityP L hNP).1
  · intro L
    constructor
    · intro hBPP
      exact (bbf98_NP_eq_EXP L).mpr (inBPP_sub_inEXP bbf98Oracle hBPP)
    · intro hNP
      exact (valiant_vazirani_collapse_of_P_eq_ParityP bbf98Oracle bbf98_P_eq_ParityP L hNP).2
  · intro hRP_P
    apply bbf98_P_ne_NP
    intro L hNP
    exact hRP_P L (valiant_vazirani_collapse_of_P_eq_ParityP bbf98Oracle bbf98_P_eq_ParityP L hNP).1
  · intro hBPP_P
    apply bbf98_P_ne_NP
    intro L hNP
    exact hBPP_P L (valiant_vazirani_collapse_of_P_eq_ParityP bbf98Oracle bbf98_P_eq_ParityP L hNP).2

/-- **Flagship Theorem 3 (Unique-SAT Easy While `NP = EXP ≠ P`).**
There exists an oracle `A` and a polynomial-time decider `D ∈ P^A` solving `PromiseUSAT^A`
while `NP^A = EXP^A ≠ P^A`. -/
theorem bbf98_unique_sat_easy_np_hard_rel :
    ∃ (A : Oracle) (D : Lang),
      InP A D ∧ SolvesPromiseUSAT A D ∧
      (∀ L : Lang, InNP A L ↔ InEXP A L) ∧
      ¬ (∀ L : Lang, InNP A L → InP A L) := by
  obtain ⟨D, hDP, hDSol⟩ := closeParity_solves_promiseUSAT bbf98Witness
  exact ⟨bbf98Oracle, D, hDP, hDSol, bbf98_NP_eq_EXP, bbf98_P_ne_NP⟩

/-! ## Section 3: Sharpness Theorems and Executable `decide` Witnesses -/

/-- Exact degree-`M` indicator polynomial `∏_{j < M} (1 ⊕ x_j)` over `GF(2)`, which evaluates
to `true` only at `zeroVec`. -/
def zeroIndicatorPoly (M : Nat) : GF2Poly M :=
  (List.finRange M).foldl (fun acc j => polyMul acc (polyAdd polyOne (polyVar j))) polyOne

/-- `zeroIndicatorPoly M` evaluates to `true` iff `x = zeroVec`. -/
theorem evalPoly_zeroIndicatorPoly (M : Nat) (x : Fin M → Bool) :
    evalPoly (zeroIndicatorPoly M) x = decide (x = zeroVec) := by
  have hone : evalPoly (polyOne (M := M)) x = true := by simp [polyOne, evalPoly, evalMono]
  have hfold : ∀ (l : List (Fin M)) (init : GF2Poly M),
      evalPoly (l.foldl (fun acc j => polyMul acc (polyAdd polyOne (polyVar j))) init) x =
        (evalPoly init x && l.all (fun j => !x j)) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons j js ih =>
        intro init
        simp only [List.foldl_cons, ih, evalPoly_polyMul, evalPoly_polyAdd,
          hone, evalPoly_polyVar, List.all_cons]
        cases evalPoly init x <;> cases x j <;> cases js.all (fun i => !x i) <;> rfl
  unfold zeroIndicatorPoly
  rw [hfold, hone, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · intro hall; funext j; exact hall j
  · intro heq j; rw [heq]; rfl

/-- `zeroIndicatorPoly M` has degree at most `M`, and in fact exact degree `M` (since its
root count is odd, contradicting `gf2_poly_sum_even_of_deg_lt` if `deg < M`). -/
theorem degPoly_zeroIndicatorPoly_le (M : Nat) : degPoly (zeroIndicatorPoly M) ≤ M := by
  have hdegOne : degPoly (polyOne (M := M)) = 0 := by simp [polyOne, degPoly]
  have hfold : ∀ (l : List (Fin M)) (init : GF2Poly M),
      degPoly (l.foldl (fun acc j => polyMul acc (polyAdd polyOne (polyVar j))) init) ≤
        degPoly init + l.length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons j js ih =>
        intro init
        simp only [List.foldl_cons, List.length_cons]
        have h1 := ih (polyMul init (polyAdd polyOne (polyVar j)))
        have h2 : degPoly (polyMul init (polyAdd polyOne (polyVar j))) ≤ degPoly init + 1 := by
          have hm := degPoly_polyMul_le init (polyAdd polyOne (polyVar j))
          have ha : degPoly (polyAdd (polyOne (M := M)) (polyVar j)) = 1 := by
            simp [degPoly_polyAdd, hdegOne, degPoly_polyVar]
          omega
        omega
  have h := hfold (List.finRange M) polyOne
  simp only [hdegOne, List.length_finRange, Nat.zero_add] at h
  exact h

/-- **Sharpness of `GF(2)` Chevalley–Warning Degree Bound (`∑ deg < M`).**
At exact degree `M`, `zeroIndicatorPoly M` has `degPoly = M` and unique root `zeroVec`
(odd root count `1`), proving that the strict inequality `∑ deg < M` cannot be relaxed to `≤ M`. -/
theorem gf2_chevalley_warning_degree_sharp (M : Nat) :
    degPoly (zeroIndicatorPoly M) = M ∧
    (∀ x : Fin M → Bool, evalPoly (zeroIndicatorPoly M) x = evalPoly (zeroIndicatorPoly M) zeroVec ↔
      x = zeroVec) ∧
    (Finset.univ.filter (fun x : Fin M → Bool =>
      evalPoly (zeroIndicatorPoly M) x = evalPoly (zeroIndicatorPoly M) zeroVec)).card = 1 := by
  have hiff : ∀ x : Fin M → Bool,
      evalPoly (zeroIndicatorPoly M) x = evalPoly (zeroIndicatorPoly M) zeroVec ↔ x = zeroVec := by
    intro x
    rw [evalPoly_zeroIndicatorPoly, evalPoly_zeroIndicatorPoly]
    simp
  have hcard : (Finset.univ.filter (fun x : Fin M → Bool =>
      evalPoly (zeroIndicatorPoly M) x = evalPoly (zeroIndicatorPoly M) zeroVec)).card = 1 := by
    have hset : Finset.univ.filter (fun x : Fin M → Bool =>
        evalPoly (zeroIndicatorPoly M) x = evalPoly (zeroIndicatorPoly M) zeroVec) = {zeroVec} := by
      ext x; simp [hiff]
    rw [hset, Finset.card_singleton]
  have hdeg_ge : M ≤ degPoly (zeroIndicatorPoly M) := by
    by_contra hlt
    have hev := gf2_poly_sum_even_of_deg_lt (zeroIndicatorPoly M) (by omega)
    have hcard_eq : (Finset.univ.filter (fun x : Fin M → Bool =>
        evalPoly (zeroIndicatorPoly M) x = true)).card = 1 := by
      have hset : Finset.univ.filter (fun x : Fin M → Bool =>
          evalPoly (zeroIndicatorPoly M) x = true) = {zeroVec} := by
        ext x; simp [evalPoly_zeroIndicatorPoly]
      rw [hset, Finset.card_singleton]
    omega
  exact ⟨Nat.le_antisymm (degPoly_zeroIndicatorPoly_le M) hdeg_ge, hiff, hcard⟩

/-- Degree recurrence under quadratic coding length (`L ≥ t^2`): `D_quad(L) = L` closes the
self-referential induction `t * D_quad(t) = t^2 ≤ L`. -/
def quadCodingBound (L : Nat) : Nat := L

/-- Degree recurrence under linear coding length (`L = t + 1`, with `t` queries per level
across `k` nesting levels): degree grows exponentially as `t ^ k`. -/
def linCodingDegree (t : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => t * linCodingDegree t k

/-- **Sharpness of Quadratic vs. Linear Parity Coding Length.**
Under quadratic coding length (`t ^ 2 ≤ L`), the degree invariant `D(L) ≤ L` closes across
arbitrary nesting (`t * D(t) ≤ L`). Under linear coding length (`L = t + 1`), `k`-fold nesting
drives degree to `t ^ k`, which exceeds every polynomial bound once `t ≥ 2`. -/
theorem coding_length_quadratic_vs_linear_sharpness :
    (∀ t L : Nat, t * t ≤ L → t * quadCodingBound t ≤ quadCodingBound L) ∧
    (∀ t k : Nat, linCodingDegree t k = t ^ k) ∧
    (∀ c d : Nat, ∃ k : Nat, polyVal c d k < linCodingDegree 2 k) := by
  refine ⟨fun t L h => h, ?_, ?_⟩
  · intro t k
    induction k with
    | zero => rfl
    | succ k ih => simp [linCodingDegree, ih, Nat.pow_succ, Nat.mul_comm]
  · intro c d
    obtain ⟨k, hk⟩ := exists_two_pow_gt_poly c 1 d
    refine ⟨k, ?_⟩
    have hpow : ∀ m : Nat, linCodingDegree 2 m = 2 ^ m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [linCodingDegree, ih, Nat.pow_succ, Nat.mul_comm]
    rw [hpow k]
    simpa [polyVal, Nat.add_comm] using hk

/-- Concrete `M = 3` degree-`2` `GF(2)` polynomial `x₀·x₁ ⊕ x₂`. -/
def cw3Poly : GF2Poly 3 :=
  polyAdd (polyMul (polyVar (0 : Fin 3)) (polyVar (1 : Fin 3))) (polyVar (2 : Fin 3))

/-- Concrete `M = 4` degree-`2` `GF(2)` polynomial `x₀·x₁ ⊕ x₂`. -/
def cw4Poly1 : GF2Poly 4 :=
  polyAdd (polyMul (polyVar (0 : Fin 4)) (polyVar (1 : Fin 4))) (polyVar (2 : Fin 4))

/-- Concrete `M = 4` degree-`1` `GF(2)` polynomial `x₁ ⊕ x₃`. -/
def cw4Poly2 : GF2Poly 4 :=
  polyAdd (polyVar (1 : Fin 4)) (polyVar (3 : Fin 4))

/-- Explicit non-zero root `(1, 0, 0)` of `cw3Poly`. -/
def cw3Root : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | _ => false

/-- Explicit non-zero simultaneous root `(1, 0, 0, 0)` of `[cw4Poly1, cw4Poly2]`. -/
def cw4Root : Fin 4 → Bool
  | ⟨0, _⟩ => true
  | _ => false

/-- Concrete `m = 2` non-empty witness set `S = {00, 01, 10}` for executable Valiant–Vazirani
affine-hash isolation checking. -/
def vv2Set : List Word := [[false, false], [false, true], [true, false]]

/-- **Executable `decide` Witnesses for BBF98 Core Primitives.**
Verifies by kernel reduction:
1. `cw3Poly` on `M = 3` has degree `2 < 3`, even root count `4`, and explicit non-zero root `cw3Root`.
2. `[cw4Poly1, cw4Poly2]` on `M = 4` has degree sum `2 + 1 = 3 < 4`, even simultaneous root
   count `4`, and explicit non-zero root `cw4Root`.
3. `zeroIndicatorPoly 3` has exact degree `3` and odd root count `1` (sharpness witness).
4. `vv2Set` (`|S| = 3`, `m = 2`, `k = 2`) is isolated to a unique element on `27` of `64`
   affine hashes (`16 * 27 = 432 ≥ 3 * 64 = 192`). -/
theorem bbf98_decide_witnesses :
    (degPoly cw3Poly = 2 ∧ cw3Root ≠ zeroVec ∧
      evalPoly cw3Poly cw3Root = evalPoly cw3Poly zeroVec ∧
      (Finset.univ.filter (fun x : Fin 3 → Bool =>
        evalPoly cw3Poly x = evalPoly cw3Poly zeroVec)).card = 4) ∧
    (degPoly cw4Poly1 + degPoly cw4Poly2 = 3 ∧ cw4Root ≠ zeroVec ∧
      evalPoly cw4Poly1 cw4Root = evalPoly cw4Poly1 zeroVec ∧
      evalPoly cw4Poly2 cw4Root = evalPoly cw4Poly2 zeroVec ∧
      (Finset.univ.filter (fun x : Fin 4 → Bool =>
        evalPoly cw4Poly1 x = evalPoly cw4Poly1 zeroVec ∧
        evalPoly cw4Poly2 x = evalPoly cw4Poly2 zeroVec)).card = 4) ∧
    (degPoly (zeroIndicatorPoly 3) = 3 ∧
      (Finset.univ.filter (fun x : Fin 3 → Bool =>
        evalPoly (zeroIndicatorPoly 3) x = evalPoly (zeroIndicatorPoly 3) zeroVec)).card = 1) ∧
    (((allWords 6).filter (fun r =>
      (vv2Set.filter (fun w => evalFlatAffHash 2 2 r w)).length == 1)).length = 27) := by
  decide

end PNP.BBF98
