/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ALMMRamseyPrivatePACLittlestoneCore

/-!
# Finite Littlestone Dimension → `GlobalStability` → `DP` Private PAC (`BLM '20` / `ABLMM '22`)

This module formalizes the constructive finite-`Ldim` converse direction of the Alon–Livni–
Malliaris–Moran (`STOC '19`) and Bun–Livni–Moran (`FOCS '20`, *J. ACM* '22) characterization:

1. **Computable `Ldim`, Standard Optimal Algorithm (`SOA`), & Mistake Bound (Section 1):**
   - `canShatter`, equivalence `canShatter_iff_hasLdimAtLeast`, `ldimPlus1`, `soaPredict`,
     `consistentHyps`, `soaHypothesis`, and `soa_mistake_bound` showing each mistake shrinks
     `ldimPlus1` by at least `1`.
2. **`BLM '20` Two-Branch Tournament & Global Stability (`blm_ldim_to_global_stability`) (Section 2):**
   - Pure `ℚ` Bernoulli batch concentration `bernoulli_batch_hit_ge`, constructive two-branch
     tournament `tournamentGen` + `blmTournament`, and `blm_ldim_to_global_stability` producing a
     sample-size-`O((2^d) / α)` globally stable learner completely independent of `dom.length` and
     `H.length`.
3. **Capped `(E, δ)`-DP Stable Histogram, Validation, & Two-Way Equivalence (Section 3):**
   - Domain-size-independent `cappedHistMech`, group amplification `groupHistMech`, `ExpMech`
     validation `valExpMech`, `blm_global_stability_to_private_pac`, `blm_ldim_to_private_pac`,
     and the bidirectional `almm_blm_private_pac_iff_finite_ldim`.

## Attribution & Prior Art

- Credits `https://github.com/cslib-community/cslib-frontier` (`Littlestone.lean`) for online
  mistake-tree foundations and complements its standalone Littlestone infrastructure with
  `BLM '20` global-stability tournament and capped `(E, δ)`-DP stable histogram learners.
- References Bun–Livni–Moran (*FOCS '20* `doi:10.1109/focs46700.2020.00044`) and
  Alon–Bun–Livni–Malliaris–Moran (*J. ACM* '22 `doi:10.1145/3526074`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BLMPrivatePACStableHistCore

open PNP
open PNP.TardosBUVDPFingerprintingCore
open PNP.UV11NC0SyntheticDataHardnessCore
open PNP.ALMMRamseyPrivatePACLittlestoneCore

/-! ## Section 1: Computable `Ldim`, `SOA` (`soaPredict`), & Mistake Bound -/

/-- Computable Boolean shattering predicate over domain list `dom` and hypothesis list `H`. -/
def canShatter {X : Type} (dom : List X) (H : List (X → Bool)) : Nat → Bool
  | 0 => !H.isEmpty
  | k + 1 => dom.any fun x =>
      canShatter dom (H.filter fun h => !h x) k &&
      canShatter dom (H.filter fun h => h x) k

private theorem filter_bipartition_len {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter fun a => !p a).length + (l.filter p).length = l.length
  | [] => rfl
  | a :: l => by
      have ih := filter_bipartition_len p l
      simp only [List.filter_cons]
      cases p a <;> simp <;> omega

private theorem shattersTreeBool_two_pow_le {X : Type} :
    ∀ {d : Nat} {H : List (X → Bool)} {T : MistakeTree X d},
      shattersTreeBool H T = true → 2 ^ d ≤ H.length
  | 0, H, .leaf, h => by
      cases H with
      | nil => simp [shattersTreeBool] at h
      | cons _ _ => simp
  | d + 1, H, .node x L R, h => by
      change (shattersTreeBool (H.filter fun h => !h x) L &&
        shattersTreeBool (H.filter fun h => h x) R) = true at h
      rw [Bool.and_eq_true] at h
      have h0 := shattersTreeBool_two_pow_le h.1
      have h1 := shattersTreeBool_two_pow_le h.2
      have hpart := filter_bipartition_len (fun f : X → Bool => f x) H
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      omega

/-- Every `d`-shattered tree witnesses `2 ^ d ≤ H.length`, capping `canShatter` at `H.length`. -/
theorem canShatter_two_pow_le {X : Type} (dom : List X) :
    ∀ {k : Nat} {H : List (X → Bool)}, canShatter dom H k = true → 2 ^ k ≤ H.length
  | 0, H, h => by
      dsimp only [canShatter] at h
      cases H with
      | nil => simp at h
      | cons _ _ => simp
  | k + 1, H, h => by
      dsimp only [canShatter] at h
      rw [List.any_eq_true] at h
      obtain ⟨x, _, hx⟩ := h
      rw [Bool.and_eq_true] at hx
      have h0 := canShatter_two_pow_le dom hx.1
      have h1 := canShatter_two_pow_le dom hx.2
      have hpart := filter_bipartition_len (fun f : X → Bool => f x) H
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega

private theorem two_pow_gt_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := two_pow_gt_self n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      rw [Nat.pow_succ]; omega

/-- Shattering is monotone under increasing hypothesis list inclusion. -/
theorem canShatter_mono_hyps {X : Type} (dom : List X) :
    ∀ {k : Nat} {H₁ H₂ : List (X → Bool)},
      (∀ h, h ∈ H₁ → h ∈ H₂) → canShatter dom H₁ k = true → canShatter dom H₂ k = true
  | 0, H₁, H₂, hsub, h => by
      dsimp only [canShatter] at h ⊢
      cases H₁ with
      | nil => simp at h
      | cons hd _ =>
          have hm := hsub hd List.mem_cons_self
          cases H₂ with
          | nil => cases hm
          | cons _ _ => rfl
  | k + 1, H₁, H₂, hsub, h => by
      dsimp only [canShatter] at h ⊢
      rw [List.any_eq_true] at h ⊢
      obtain ⟨x, hx, h01⟩ := h
      rw [Bool.and_eq_true] at h01
      refine ⟨x, hx, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨canShatter_mono_hyps dom (fun f hf => List.mem_filter.mpr
          ⟨hsub f (List.mem_filter.mp hf).1, (List.mem_filter.mp hf).2⟩) h01.1,
        canShatter_mono_hyps dom (fun f hf => List.mem_filter.mpr
          ⟨hsub f (List.mem_filter.mp hf).1, (List.mem_filter.mp hf).2⟩) h01.2⟩

/-- Shattering depth is downward closed: `(k + 1)`-shattering implies `k`-shattering. -/
theorem canShatter_mono_depth {X : Type} (dom : List X) :
    ∀ {k : Nat} {H : List (X → Bool)}, canShatter dom H (k + 1) = true → canShatter dom H k = true
  | 0, H, h => by
      dsimp only [canShatter] at h ⊢
      rw [List.any_eq_true] at h
      obtain ⟨x, _, h01⟩ := h
      rw [Bool.and_eq_true] at h01
      cases H with
      | nil => simp at h01
      | cons _ _ => rfl
  | k + 1, H, h => by
      change (dom.any fun x =>
        canShatter dom (H.filter fun h => !h x) (k + 1) &&
        canShatter dom (H.filter fun h => h x) (k + 1)) = true at h
      rw [List.any_eq_true] at h
      obtain ⟨x, _, h01⟩ := h
      rw [Bool.and_eq_true] at h01
      exact canShatter_mono_hyps dom (fun f hf => (List.mem_filter.mp hf).1) h01.1

private theorem canShatter_down {X : Type} (dom : List X) (H : List (X → Bool)) :
    ∀ {a b : Nat}, a ≤ b → canShatter dom H b = true → canShatter dom H a = true := by
  intro a b hab hsb
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction r with
  | zero => exact hsb
  | succ r ih =>
      exact ih (Nat.le_add_right a r)
        (canShatter_mono_depth dom (by simpa [Nat.add_assoc] using hsb))

private theorem canShatter_nil {X : Type} (dom : List X) :
    ∀ d : Nat, canShatter dom [] d = false
  | 0 => rfl
  | d + 1 => by
      dsimp only [canShatter]
      simp [canShatter_nil dom d]

/-- Equivalence between computable `canShatter dom H k` and `HasLdimAtLeast H k` whenever
`dom` covers all elements of `X`. -/
theorem canShatter_iff_hasLdimAtLeast {X : Type} (dom : List X) (hdom : ∀ x : X, x ∈ dom) :
    ∀ (k : Nat) (H : List (X → Bool)), canShatter dom H k = true ↔ HasLdimAtLeast H k
  | 0, H => by
      constructor
      · intro h; refine ⟨.leaf, ?_⟩; simpa [ShattersTree, shattersTreeBool, canShatter] using h
      · rintro ⟨T, hT⟩
        cases T with
        | leaf => simpa [ShattersTree, shattersTreeBool, canShatter] using hT
  | k + 1, H => by
      constructor
      · intro h
        dsimp only [canShatter] at h
        rw [List.any_eq_true] at h
        obtain ⟨x, _, h01⟩ := h
        rw [Bool.and_eq_true] at h01
        obtain ⟨L, hL⟩ := (canShatter_iff_hasLdimAtLeast dom hdom k _).mp h01.1
        obtain ⟨R, hR⟩ := (canShatter_iff_hasLdimAtLeast dom hdom k _).mp h01.2
        refine ⟨.node x L R, ?_⟩
        change (shattersTreeBool (H.filter fun h => !h x) L &&
          shattersTreeBool (H.filter fun h => h x) R) = true
        rw [Bool.and_eq_true]
        exact ⟨hL, hR⟩
      · rintro ⟨T, hT⟩
        cases T with
        | node x L R =>
            change (shattersTreeBool (H.filter fun h => !h x) L &&
              shattersTreeBool (H.filter fun h => h x) R) = true at hT
            rw [Bool.and_eq_true] at hT
            dsimp only [canShatter]
            rw [List.any_eq_true]
            refine ⟨x, hdom x, ?_⟩
            rw [Bool.and_eq_true]
            exact ⟨(canShatter_iff_hasLdimAtLeast dom hdom k _).mpr ⟨L, hT.1⟩,
              (canShatter_iff_hasLdimAtLeast dom hdom k _).mpr ⟨R, hT.2⟩⟩

/-- Offset Littlestone dimension `ldimPlus1 dom H`: `0` when `H` is empty, and `Ldim(H) + 1`
when `H` is non-empty. -/
def ldimPlus1 {X : Type} (dom : List X) (H : List (X → Bool)) : Nat :=
  if H.isEmpty then 0
  else ((List.range (H.length + 1)).foldl
    (fun acc k => if canShatter dom H k then k else acc) 0) + 1

private theorem ldimPlus1_empty {X : Type} (dom : List X) :
    ldimPlus1 dom [] = 0 := by
  simp [ldimPlus1]

private theorem ldimPlus1_pos {X : Type} (dom : List X) {H : List (X → Bool)} {h : X → Bool}
    (hmem : h ∈ H) : 1 ≤ ldimPlus1 dom H := by
  dsimp only [ldimPlus1]
  cases H with
  | nil => cases hmem
  | cons _ _ => simp

private theorem foldl_ldim_spec {X : Type} (dom : List X) (H : List (X → Bool))
    (hne : H.isEmpty = false) :
    canShatter dom H ((List.range (H.length + 1)).foldl
      (fun acc k => if canShatter dom H k then k else acc) 0) = true ∧
    ∀ k : Nat, ((List.range (H.length + 1)).foldl
      (fun acc k => if canShatter dom H k then k else acc) 0) < k → canShatter dom H k = false := by
  have hstep : ∀ (n : Nat) (init : Nat),
      init < n → canShatter dom H init = true →
      (∀ j, init < j → j < 0 → canShatter dom H j = false) →
      (List.range n).foldl (fun acc k => if canShatter dom H k then k else acc) init < n ∧
      canShatter dom H
        ((List.range n).foldl (fun acc k => if canShatter dom H k then k else acc) init) = true ∧
      ∀ j, (List.range n).foldl (fun acc k => if canShatter dom H k then k else acc) init < j →
        j < n → canShatter dom H j = false := by
    intro n
    induction n with
    | zero => intro _ hlt; omega
    | succ n ih =>
        intro init hlt h0 hnone
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hsn : canShatter dom H n = true
        · have hite : ∀ acc, (if canShatter dom H n = true then n else acc) = n := fun _ => by
            split_ifs
            rfl
          rw [hite]
          exact ⟨Nat.lt_succ_self n, hsn, fun j hj1 hj2 => by omega⟩
        · have hbf : canShatter dom H n = false := Bool.eq_false_iff.mpr hsn
          have hite : ∀ acc, (if canShatter dom H n = true then n else acc) = acc := fun _ => by
            split_ifs
            rfl
          rw [hite]
          by_cases hinit_eq : init = n
          · subst hinit_eq
            rw [h0] at hsn; exact absurd rfl hsn
          · obtain ⟨hr1_lt, hr1_sh, hr1_none⟩ := ih init (by omega) h0 hnone
            refine ⟨Nat.lt_succ_of_lt hr1_lt, hr1_sh, fun j hj1 hj2 => ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with hlt' | rfl
            · exact hr1_none j hj1 hlt'
            · exact hbf
  have h0 : canShatter dom H 0 = true := by simp [canShatter, hne]
  obtain ⟨_, hsh, hno⟩ := hstep (H.length + 1) 0 (Nat.succ_pos _) h0 (fun _ _ h => by omega)
  refine ⟨hsh, fun k hk => ?_⟩
  by_cases hkl : k < H.length + 1
  · exact hno k hk hkl
  · by_contra htr
    have htr' : canShatter dom H k = true := Bool.eq_true_of_not_eq_false htr
    have hpow := canShatter_two_pow_le dom htr'
    have hpow_mono : 2 ^ (H.length + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hk2 := two_pow_gt_self (H.length + 1)
    omega

/-- Monotonicity of `ldimPlus1` under hypothesis list inclusion. -/
theorem ldimPlus1_mono {X : Type} (dom : List X) {H₁ H₂ : List (X → Bool)}
    (hsub : ∀ h, h ∈ H₁ → h ∈ H₂) : ldimPlus1 dom H₁ ≤ ldimPlus1 dom H₂ := by
  dsimp only [ldimPlus1]
  cases he1 : H₁.isEmpty with
  | true => simp
  | false =>
      have he2 : H₂.isEmpty = false := by
        cases H₁ with
        | nil => simp at he1
        | cons a _ =>
            have hm := hsub a List.mem_cons_self
            cases H₂ with
            | nil => cases hm
            | cons _ _ => rfl
      simp only [he2, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hsh1, _⟩ := foldl_ldim_spec dom H₁ he1
      obtain ⟨_, hno2⟩ := foldl_ldim_spec dom H₂ he2
      have hsh2 := canShatter_mono_hyps dom hsub hsh1
      by_contra hlt
      have hgt : ((List.range (H₂.length + 1)).foldl
          (fun acc k => if canShatter dom H₂ k then k else acc) 0) <
          ((List.range (H₁.length + 1)).foldl
          (fun acc k => if canShatter dom H₁ k then k else acc) 0) := by omega
      have hf := hno2 _ hgt
      rw [hsh2] at hf; cases hf

/-- `ldimPlus1 dom H ≤ d + 1` holds iff `canShatter dom H (d + 1) = false`. -/
theorem ldimPlus1_le_succ_iff {X : Type} (dom : List X) (H : List (X → Bool)) (d : Nat) :
    ldimPlus1 dom H ≤ d + 1 ↔ canShatter dom H (d + 1) = false := by
  dsimp only [ldimPlus1]
  cases he : H.isEmpty with
  | true =>
      have hnil : H = [] := List.isEmpty_iff.mp he
      subst hnil
      simp only [↓reduceIte, Nat.zero_le, true_iff]
      exact canShatter_nil dom (d + 1)
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hsh, hno⟩ := foldl_ldim_spec dom H he
      constructor
      · intro hle
        exact hno (d + 1) (by omega)
      · intro hfalse
        by_contra hgt
        have hgt' : d + 1 ≤ ((List.range (H.length + 1)).foldl
            (fun acc k => if canShatter dom H k then k else acc) 0) := by omega
        have htrue := canShatter_down dom H hgt' hsh
        rw [htrue] at hfalse; cases hfalse

/-- Standard Optimal Algorithm (`SOA`) one-step prediction at `x` from version space `V`. -/
def soaPredict {X : Type} (dom : List X) (V : List (X → Bool)) (x : X) : Bool :=
  decide (ldimPlus1 dom (V.filter fun h => !h x) ≤ ldimPlus1 dom (V.filter fun h => h x))

/-- Filter `H` to hypotheses consistent with all labeled examples in `S`. -/
def consistentHyps {X : Type} (H : List (X → Bool)) (S : List (X × Bool)) : List (X → Bool) :=
  H.filter fun h => S.all fun p => h p.1 == p.2

/-- Full `SOA` hypothesis induced by training sequence `S : List (X × Bool)`. -/
def soaHypothesis {X : Type} (dom : List X) (H : List (X → Bool))
    (S : List (X × Bool)) : X → Bool :=
  fun x => soaPredict dom (consistentHyps H S) x

/-- Single-step `SOA` mistake invariant: whenever `hstar ∈ V` and `soaPredict dom V x ≠ hstar x`,
filtering `V` by `h x == hstar x` strictly reduces `ldimPlus1` by at least `1`. -/
theorem soa_mistake_step {X : Type} (dom : List X) (V : List (X → Bool))
    (hstar : X → Bool) (hmem : hstar ∈ V) (x : X) (hxdom : x ∈ dom)
    (herr : soaPredict dom V x ≠ hstar x) :
    ldimPlus1 dom (V.filter fun h => h x == hstar x) + 1 ≤ ldimPlus1 dom V := by
  let V0 := V.filter fun h => !h x
  let V1 := V.filter fun h => h x
  cases hy : hstar x with
  | false =>
      have hpred : soaPredict dom V x = true := by cases h : soaPredict dom V x <;> simp_all
      have hle : ldimPlus1 dom V0 ≤ ldimPlus1 dom V1 := by
        simpa [soaPredict, V0, V1] using of_decide_eq_true hpred
      have hmem0 : hstar ∈ V0 := List.mem_filter.mpr ⟨hmem, by simp [hy]⟩
      have hpos0 : 1 ≤ ldimPlus1 dom V0 := ldimPlus1_pos dom hmem0
      have hpos1 : 1 ≤ ldimPlus1 dom V1 := le_trans hpos0 hle
      have hne0 : V0.isEmpty = false := by
        cases hV0 : V0 with
        | nil => rw [hV0, ldimPlus1_empty] at hpos0; omega
        | cons _ _ => rfl
      have hne1 : V1.isEmpty = false := by
        cases hV1 : V1 with
        | nil => rw [hV1, ldimPlus1_empty] at hpos1; omega
        | cons _ _ => rfl
      obtain ⟨hsh0, _⟩ := foldl_ldim_spec dom V0 hne0
      have hsh1_r : ldimPlus1 dom V0 - 1 ≤
          ((List.range (V1.length + 1)).foldl
            (fun acc k => if canShatter dom V1 k then k else acc) 0) := by
        dsimp only [ldimPlus1] at hle hpos0 ⊢
        simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte] at hle hpos0 ⊢
        omega
      obtain ⟨hsh1, _⟩ := foldl_ldim_spec dom V1 hne1
      have hsh1' : canShatter dom V1 (ldimPlus1 dom V0 - 1) = true :=
        canShatter_down dom V1 hsh1_r hsh1
      have hsh0' : canShatter dom V0 (ldimPlus1 dom V0 - 1) = true := by
        dsimp only [ldimPlus1]
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        exact hsh0
      have hsh_succ : canShatter dom V ((ldimPlus1 dom V0 - 1) + 1) = true := by
        dsimp only [canShatter]
        refine List.any_eq_true.mpr ⟨x, hxdom, ?_⟩
        rw [Bool.and_eq_true]
        exact ⟨hsh0', hsh1'⟩
      have hlt : ¬ ldimPlus1 dom V ≤ ldimPlus1 dom V0 := by
        intro hleV
        have heq : (ldimPlus1 dom V0 - 1) + 1 = ldimPlus1 dom V0 := by omega
        have hf := (ldimPlus1_le_succ_iff dom V (ldimPlus1 dom V0 - 1)).mp (by omega)
        rw [heq] at hf hsh_succ
        rw [hf] at hsh_succ; cases hsh_succ
      have hfv : (V.filter fun h => h x == false) = V0 := by
        congr 1; funext h; cases h x <;> rfl
      rw [hfv]
      omega
  | true =>
      have hpred : soaPredict dom V x = false := by cases h : soaPredict dom V x <;> simp_all
      have hlt : ldimPlus1 dom V1 < ldimPlus1 dom V0 := by
        have hnot : ¬ (ldimPlus1 dom V0 ≤ ldimPlus1 dom V1) :=
          of_decide_eq_false (by simpa [soaPredict, V0, V1] using hpred)
        omega
      have hmono : ldimPlus1 dom V0 ≤ ldimPlus1 dom V :=
        ldimPlus1_mono dom fun h hh => (List.mem_filter.mp hh).1
      have hfv : (V.filter fun h => h x == true) = V1 := by
        congr 1; funext h; cases h x <;> rfl
      rw [hfv]
      omega

/-- Appending a consistent mistake `(x, hstar x)` to `S` strictly reduces `ldimPlus1` of
`consistentHyps H S`. -/
theorem soa_mistake_bound {X : Type} (dom : List X) (H : List (X → Bool))
    (hstar : X → Bool) (hH : hstar ∈ H) (S : List (X × Bool))
    (hcons : ∀ p ∈ S, hstar p.1 = p.2) (x : X) (hxdom : x ∈ dom)
    (herr : soaHypothesis dom H S x ≠ hstar x) :
    1 ≤ ldimPlus1 dom (consistentHyps H (S ++ [(x, hstar x)])) ∧
    ldimPlus1 dom (consistentHyps H (S ++ [(x, hstar x)])) + 1 ≤
      ldimPlus1 dom (consistentHyps H S) := by
  have hmem_S : hstar ∈ consistentHyps H S := List.mem_filter.mpr ⟨hH, List.all_eq_true.mpr
    fun p hp => beq_iff_eq.mpr (hcons p hp)⟩
  have heq : consistentHyps H (S ++ [(x, hstar x)]) =
      (consistentHyps H S).filter fun h => h x == hstar x := by
    dsimp only [consistentHyps]
    rw [List.filter_filter]
    congr 1; funext h
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
      Bool.and_comm]
  have hmem_S' : hstar ∈ consistentHyps H (S ++ [(x, hstar x)]) :=
    List.mem_filter.mpr ⟨hH, List.all_eq_true.mpr fun p hp => by
      rcases List.mem_append.mp hp with hp' | hp'
      · exact beq_iff_eq.mpr (hcons p hp')
      · simp only [List.mem_singleton] at hp'; subst hp'; simp⟩
  refine ⟨ldimPlus1_pos dom hmem_S', ?_⟩
  rw [heq]
  exact soa_mistake_step dom (consistentHyps H S) hstar hmem_S x hxdom herr

/-! ## Section 2: `BLM '20` Two-Branch Tournament & Global Stability -/

/-- True distribution error probability `Pr_{x ~ P}[h x ≠ c x]`. -/
def trueErr {X : Type} (P : FinDist X) (c h : X → Bool) : ℚ :=
  P.prob fun x => decide (h x ≠ c x)

/-- Product distribution of `m` i.i.d. `(x, c x)` labeled examples drawn from `P`. -/
def sampleBatch {X : Type} (P : FinDist X) (c : X → Bool) : (m : Nat) → FinDist (Fin m → X × Bool)
  | 0 => FinDist.pure Fin.elim0
  | m + 1 =>
      finDistBind (finDistMap (fun x => (x, c x)) P) fun pt =>
        finDistMap (consFin pt) (sampleBatch P c m)

private def mergeVecRight {α : Type} {a b : Nat} (v₁ : Fin a → α) (v₂ : Fin b → α) :
    Fin (b + a) → α := fun i =>
  if h : i.val < a then v₁ ⟨i.val, h⟩
  else v₂ ⟨i.val - a, by have := i.isLt; omega⟩

private theorem finDist_expect_congr {α : Type} (D : FinDist α) {X Y : α → ℚ}
    (h : ∀ a, X a = Y a) : D.expect X = D.expect Y :=
  ratSum_congr fun p _ => by rw [h p.1]

private theorem finDist_expect_nonneg {α : Type} (D : FinDist α) {X : α → ℚ}
    (h : ∀ a, 0 ≤ X a) : 0 ≤ D.expect X :=
  ratSum_nonneg fun p hp => mul_nonneg (D.nonneg p hp) (h p.1)

private theorem finDist_expect_comm {α β : Type} (D₁ : FinDist α) (D₂ : FinDist β) (F : α → β → ℚ) :
    D₁.expect (fun a => D₂.expect (fun b => F a b)) =
      D₂.expect (fun b => D₁.expect (fun a => F a b)) := by
  dsimp only [FinDist.expect]
  have hl : (ratSum D₁.weights fun p => p.2 * ratSum D₂.weights fun q => q.2 * F p.1 q.1) =
      ratSum D₁.weights fun p => ratSum D₂.weights fun q => p.2 * (q.2 * F p.1 q.1) :=
    ratSum_congr fun p _ => ratSum_mul_left D₂.weights p.2 _
  have hr : (ratSum D₂.weights fun q => q.2 * ratSum D₁.weights fun p => p.2 * F p.1 q.1) =
      ratSum D₂.weights fun q => ratSum D₁.weights fun p => q.2 * (p.2 * F p.1 q.1) :=
    ratSum_congr fun q _ => ratSum_mul_left D₁.weights q.2 _
  rw [hl, hr, ratSum_comm D₁.weights D₂.weights]
  refine ratSum_congr fun q _ => ratSum_congr fun p _ => ?_
  ring

private theorem mergeVecRight_consFin {α : Type} {a b : Nat} (pt : α) (v₁ : Fin a → α)
    (v₂ : Fin b → α) :
    consFin pt (mergeVecRight v₁ v₂) = mergeVecRight (consFin pt v₁) v₂ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      change (if h : j.val < a then v₁ ⟨j.val, h⟩ else v₂ ⟨j.val - a, _⟩) =
        if h : j.succ.val < a + 1 then consFin pt v₁ ⟨j.succ.val, h⟩
        else v₂ ⟨j.succ.val - (a + 1), _⟩
      by_cases hj : j.val < a
      · have hj1 : j.succ.val < a + 1 := by simp; omega
        simp only [hj, hj1, ↓reduceDIte]
        have hval : (⟨j.succ.val, hj1⟩ : Fin (a + 1)) = Fin.succ ⟨j.val, hj⟩ := Fin.ext rfl
        rw [hval]
        rfl
      · have hj1 : ¬ j.succ.val < a + 1 := by simp; omega
        simp only [hj, hj1, ↓reduceDIte]
        congr 1; apply Fin.ext; simp

private theorem sampleBatch_add_right {X : Type} (P : FinDist X) (c : X → Bool) :
    ∀ (b a : Nat) (F : (Fin (b + a) → X × Bool) → ℚ),
      (sampleBatch P c (b + a)).expect F =
        (sampleBatch P c a).expect fun v₁ =>
          (sampleBatch P c b).expect fun v₂ => F (mergeVecRight v₁ v₂)
  | b, 0, F => by
      dsimp only [sampleBatch, FinDist.expect, FinDist.pure]
      simp only [ratSum_cons, ratSum_nil, add_zero, one_mul, Nat.add_zero]
      refine finDist_expect_congr (sampleBatch P c b) fun v₂ => ?_
      congr 1
  | b, a + 1, F => by
      change (sampleBatch P c ((b + a) + 1)).expect F = _
      dsimp only [sampleBatch]
      rw [finDistExpect_bind, finDistExpect_bind]
      congr 1; funext pt
      rw [finDistExpect_map, finDistExpect_map, sampleBatch_add_right P c b a]
      congr 1; funext v₁; congr 1; funext v₂
      rw [mergeVecRight_consFin]

private def prefixSlice {α : Type} {m n : Nat} (hle : m ≤ n) (S : Fin n → α) : Fin m → α :=
  fun i => S ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩

private theorem sampleBatch_cast_expect {X : Type} (P : FinDist X) (c : X → Bool) {m n : Nat}
    (heq : m = n) (F : (Fin n → X × Bool) → ℚ) :
    (sampleBatch P c m).expect (fun S => F (fun i => S ⟨i.val, by omega⟩)) =
      (sampleBatch P c n).expect F := by
  subst heq; rfl

private theorem sampleBatch_prefixSlice {X : Type} (P : FinDist X) (c : X → Bool)
    {m n : Nat} (hle : m ≤ n) (F : (Fin m → X × Bool) → ℚ) :
    (finDistMap (prefixSlice hle) (sampleBatch P c n)).expect F =
      (sampleBatch P c m).expect F := by
  rw [finDistExpect_map]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  have hr' : r + m = n := by omega
  rw [← sampleBatch_cast_expect P c hr' (fun S => F (prefixSlice hle S))]
  rw [sampleBatch_add_right P c r m]
  have hconst : ∀ v₁ : Fin m → X × Bool,
      ((sampleBatch P c r).expect fun v₂ =>
        F (prefixSlice hle (fun i => mergeVecRight v₁ v₂ ⟨i.val, by omega⟩))) = F v₁ := fun v₁ => by
    have heqv : ∀ v₂ : Fin r → X × Bool,
        prefixSlice hle (fun i => mergeVecRight v₁ v₂ ⟨i.val, by omega⟩) = v₁ := fun v₂ => by
      funext i
      dsimp only [prefixSlice, mergeVecRight]
      simp [i.isLt]
    simp only [heqv]
    exact (sampleBatch P c r).expect_const (F v₁)
  simp only [hconst]

private theorem bernoulli_mul_le_one {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m : Nat, (1 - p) ^ m * (1 + (m : ℚ) * p) ≤ 1
  | 0 => by simp
  | m + 1 => by
      have ih := bernoulli_mul_le_one hp0 hp1 m
      have h1p : 0 ≤ 1 - p := by linarith
      have hsq : 0 ≤ ((m : ℚ) + 1) * p ^ 2 := by positivity
      have hexp : (1 - p) * (1 + ((m : ℚ) + 1) * p) =
          1 + (m : ℚ) * p - ((m : ℚ) + 1) * p ^ 2 := by ring
      calc (1 - p) ^ (m + 1) * (1 + ((m + 1 : Nat) : ℚ) * p)
          = (1 - p) ^ m * ((1 - p) * (1 + ((m : ℚ) + 1) * p)) := by push_cast; rw [pow_succ']; ring
        _ ≤ (1 - p) ^ m * (1 + (m : ℚ) * p) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1p m)
            linarith
        _ ≤ 1 := ih

/-- Pure `ℚ` batch hit guarantee: if `P.prob E ≥ p` (`0 ≤ p`) and `m ≥ 1`, then `m` i.i.d.
samples from `P` hit `E` with probability at least `1 - 1 / (1 + m * p)`. -/
theorem bernoulli_batch_hit_ge {X : Type} (P : FinDist X) (c : X → Bool) (E : X → Bool)
    {p : ℚ} (hp0 : 0 ≤ p) (hp : p ≤ P.prob E) :
    ∀ m : Nat,
      1 - 1 / (1 + (m : ℚ) * p) ≤
        (sampleBatch P c m).prob (fun B => (List.finRange m).any fun i => E (B i).1)
  | 0 => by
      have h0 : 0 ≤ (sampleBatch P c 0).prob (fun B => (List.finRange 0).any fun i => E (B i).1) :=
        (finDistProb_bounds _ _).1
      simpa using h0
  | m + 1 => by
      have hp1 : p ≤ 1 := le_trans hp (finDistProb_bounds P E).2
      have hmiss : ∀ k : Nat,
          (sampleBatch P c k).prob (fun B => !((List.finRange k).any fun i => E (B i).1)) ≤
            (1 - p) ^ k := fun k => by
        induction k with
        | zero => simp [sampleBatch, FinDist.prob, FinDist.expect, FinDist.pure]
        | succ k ihk =>
            dsimp only [FinDist.prob, sampleBatch]
            rw [finDistExpect_bind]
            have hpt : ∀ pt : X × Bool,
                (finDistMap (consFin pt) (sampleBatch P c k)).expect
                  (fun B => if !((List.finRange (k + 1)).any fun i => E (B i).1) then (1 : ℚ) else 0) =
                (if E pt.1 then 0 else (sampleBatch P c k).prob
                  (fun B => !((List.finRange k).any fun i => E (B i).1))) := fun pt => by
              rw [finDistExpect_map]
              by_cases hE : E pt.1 = true
              · simp only [hE, ↓reduceIte]
                have hz : (sampleBatch P c k).expect (fun B =>
                    if !((List.finRange (k + 1)).any fun i => E (consFin pt B i).1) then (1 : ℚ) else 0) =
                    (sampleBatch P c k).expect (fun _ => 0) :=
                  finDist_expect_congr (sampleBatch P c k) fun B => by
                    rw [List.finRange_succ, List.any_cons]
                    simp [consFin, hE]
                rw [hz, (sampleBatch P c k).expect_const]
              · simp only [hE, Bool.false_eq_true, ↓reduceIte, FinDist.prob]
                refine finDist_expect_congr (sampleBatch P c k) fun B => ?_
                rw [List.finRange_succ, List.any_cons, List.any_map]
                simp [consFin, hE, Function.comp_def]
            rw [show (fun pt => (finDistMap (consFin pt) _).expect _) = _ from funext hpt]
            rw [finDistExpect_map]
            have hE0 : 0 ≤ P.prob (fun x => !E x) := (finDistProb_bounds P _).1
            have hEc : P.prob (fun x => !E x) ≤ 1 - p := by
              have hadd : P.prob E + P.prob (fun x => !E x) = 1 := by
                dsimp only [FinDist.prob]
                rw [← P.expect_add]
                calc P.expect (fun a => (if E a then 1 else 0) + (if !E a then 1 else 0))
                    = P.expect (fun _ => (1 : ℚ)) := by
                      dsimp only [FinDist.expect]
                      exact ratSum_congr fun q _ => by cases E q.1 <;> simp
                  _ = 1 := P.expect_const 1
              linarith
            have heq_ex : P.expect (fun x => if E x then (0 : ℚ) else
                  (sampleBatch P c k).prob (fun B => !((List.finRange k).any fun i => E (B i).1))) =
                P.prob (fun x => !E x) *
                  (sampleBatch P c k).prob (fun B => !((List.finRange k).any fun i => E (B i).1)) := by
              dsimp only [FinDist.prob]
              rw [mul_comm, ← P.expect_smul]
              refine finDist_expect_congr P fun x => ?_
              by_cases hE : E x = true <;> simp [hE]
            rw [heq_ex]
            have h1p : 0 ≤ 1 - p := by linarith
            calc P.prob (fun x => !E x) *
                  (sampleBatch P c k).prob (fun B => !((List.finRange k).any fun i => E (B i).1))
                ≤ (1 - p) * (1 - p) ^ k := mul_le_mul hEc ihk (finDistProb_bounds _ _).1 h1p
              _ = (1 - p) ^ (k + 1) := by rw [pow_succ']
      have hcompl : (sampleBatch P c (m + 1)).prob
            (fun B => (List.finRange (m + 1)).any fun i => E (B i).1) +
          (sampleBatch P c (m + 1)).prob
            (fun B => !((List.finRange (m + 1)).any fun i => E (B i).1)) = 1 := by
        dsimp only [FinDist.prob]
        rw [← (sampleBatch P c (m + 1)).expect_add]
        have h1 : (sampleBatch P c (m + 1)).expect (fun B =>
              (if (List.finRange (m + 1)).any (fun i => E (B i).1) then (1 : ℚ) else 0) +
              (if !((List.finRange (m + 1)).any fun i => E (B i).1) then 1 else 0)) =
            (sampleBatch P c (m + 1)).expect (fun _ => 1) := by
          dsimp only [FinDist.expect]
          exact ratSum_congr fun q _ => by cases (List.finRange (m + 1)).any _ <;> simp
        rw [h1, (sampleBatch P c (m + 1)).expect_const]
      have hden : 0 < 1 + ((m + 1 : Nat) : ℚ) * p := by
        have hm0 : (0 : ℚ) ≤ ((m + 1 : Nat) : ℚ) := Nat.cast_nonneg _
        linarith [mul_nonneg hm0 hp0]
      have hpow_le : (1 - p) ^ (m + 1) ≤ 1 / (1 + ((m + 1 : Nat) : ℚ) * p) :=
        (le_div_iff₀ hden).mpr (bernoulli_mul_le_one hp0 hp1 (m + 1))
      linarith [hmiss (m + 1)]

/-- Fair Bernoulli coin flip distribution on `Bool`. -/
def unifBoolDist : FinDist Bool where
  weights := [(false, 1 / 2), (true, 1 / 2)]
  nonneg := fun p hp => by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  sum_eq_one := by simp; norm_num

/-- Sample budget `treeSamples m₀ k = (2 ^ k - 1) * m₀` used by the `k`-round tournament `G_k`. -/
def treeSamples (m₀ : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (m₀ + treeSamples m₀ k) + treeSamples m₀ k

private theorem treeSamples_mono (m₀ : Nat) :
    ∀ {j k : Nat}, j ≤ k → treeSamples m₀ j ≤ treeSamples m₀ k := by
  intro j k hjk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction r with
  | zero => exact le_refl _
  | succ r ih =>
      have hstep : treeSamples m₀ (j + r) ≤ treeSamples m₀ (j + r + 1) := by
        dsimp only [treeSamples]; omega
      exact le_trans (ih (Nat.le_add_right j r)) hstep

/-- Boolean extensional agreement of two hypotheses on domain list `dom`. -/
def funEqBool {X : Type} (dom : List X) (h₁ h₂ : X → Bool) : Bool :=
  dom.all fun x => h₁ x == h₂ x

private theorem funEqBool_refl {X : Type} (dom : List X) (h : X → Bool) :
    funEqBool dom h h = true :=
  List.all_eq_true.mpr fun x _ => beq_self_eq_true (h x)

private theorem funEqBool_symm {X : Type} (dom : List X) {h₁ h₂ : X → Bool}
    (h : funEqBool dom h₁ h₂ = true) : funEqBool dom h₂ h₁ = true :=
  List.all_eq_true.mpr fun x hx => beq_iff_eq.mpr ((beq_iff_eq.mp (List.all_eq_true.mp h x hx)).symm)

private theorem funEqBool_trans {X : Type} (dom : List X) {h₁ h₂ h₃ : X → Bool}
    (h12 : funEqBool dom h₁ h₂ = true) (h23 : funEqBool dom h₂ h₃ = true) :
    funEqBool dom h₁ h₃ = true :=
  List.all_eq_true.mpr fun x hx =>
    beq_iff_eq.mpr ((beq_iff_eq.mp (List.all_eq_true.mp h12 x hx)).trans
      (beq_iff_eq.mp (List.all_eq_true.mp h23 x hx)))

private theorem funEqBool_false_exists {X : Type} (dom : List X) {h₁ h₂ : X → Bool}
    (hf : funEqBool dom h₁ h₂ = false) :
    ∃ x ∈ dom, h₁ x ≠ h₂ x := by
  by_contra hnone
  push Not at hnone
  have ht : funEqBool dom h₁ h₂ = true :=
    List.all_eq_true.mpr fun x hx => beq_iff_eq.mpr (hnone x hx)
  rw [ht] at hf; cases hf

/-- Constructive `k`-level `BLM '20` two-branch tournament generator producing `SOA` training lists. -/
def tournamentGen {X : Type} (dom : List X) (H : List (X → Bool)) (m₀ : Nat) :
    (k : Nat) → (Fin (treeSamples m₀ k) → X × Bool) → FinDist (List (X × Bool))
  | 0, _ => FinDist.pure []
  | k + 1, S =>
      let a := treeSamples m₀ k
      let S2 : Fin a → X × Bool := fun i => S ⟨i.val, by dsimp only [treeSamples]; omega⟩
      let S1 : Fin a → X × Bool := fun i => S ⟨a + i.val, by dsimp only [treeSamples]; omega⟩
      let B : Fin m₀ → X × Bool := fun i => S ⟨a + a + i.val, by dsimp only [treeSamples]; omega⟩
      finDistBind unifBoolDist fun b0 =>
        if !b0 then
          finDistBind (tournamentGen dom H m₀ k S1) fun L1 =>
            let h1 := soaHypothesis dom H L1
            match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
            | some j => FinDist.pure (L1 ++ [B j])
            | none => FinDist.pure L1
        else
          finDistBind (tournamentGen dom H m₀ k S1) fun L1 =>
            finDistBind (tournamentGen dom H m₀ k S2) fun L2 =>
              let h1 := soaHypothesis dom H L1
              let h2 := soaHypothesis dom H L2
              match dom.find? fun x => h1 x != h2 x with
              | some x =>
                  finDistMap (fun b => if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
                    unifBoolDist
              | none => FinDist.pure L1

/-- Full `BLM '20` tournament mechanism `blmTournament dom H d m₀`: picks level `k < d + 1`
uniformly at random and runs `soaHypothesis` on the output of `tournamentGen dom H m₀ k`. -/
def blmTournament {X : Type} (dom : List X) (H : List (X → Bool)) (d m₀ : Nat)
    (S : Fin (treeSamples m₀ (d + 1)) → X × Bool) : FinDist (X → Bool) :=
  finDistBind (unifFinDist (d + 1) (Nat.succ_pos d)) fun k =>
    finDistMap (soaHypothesis dom H)
      (tournamentGen dom H m₀ k.val (prefixSlice (treeSamples_mono m₀ (by omega)) S))

/-- Inductive global-stability success probability lower bound `stabProb k`. -/
def stabProb : Nat → ℚ
  | 0 => 1
  | k + 1 => (stabProb k) ^ 2 / 32

private theorem stabProb_bounds : ∀ k : Nat, 0 < stabProb k ∧ stabProb k ≤ 1
  | 0 => by simp [stabProb]
  | k + 1 => by
      obtain ⟨hpos, hle⟩ := stabProb_bounds k
      dsimp only [stabProb]
      refine ⟨by positivity, ?_⟩
      have hsq : stabProb k ^ 2 ≤ 1 := by nlinarith
      linarith

private theorem stabProb_antitone : ∀ {j k : Nat}, j ≤ k → stabProb k ≤ stabProb j := by
  intro j k hjk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction r with
  | zero => exact le_refl _
  | succ r ih =>
      obtain ⟨hpos, hle⟩ := stabProb_bounds (j + r)
      have hstep : stabProb (j + r + 1) ≤ stabProb (j + r) := by
        dsimp only [stabProb]
        have hsq : stabProb (j + r) ^ 2 ≤ stabProb (j + r) := by nlinarith
        linarith
      exact le_trans hstep (ih (Nat.le_add_right j r))

private theorem unifBoolDist_expect (F : Bool → ℚ) :
    unifBoolDist.expect F = (1 / 2 : ℚ) * F false + (1 / 2 : ℚ) * F true := by
  dsimp only [FinDist.expect, unifBoolDist]
  simp only [ratSum_cons, ratSum_nil, add_zero]

private theorem sampleBatch_treeSamples_succ {X : Type} (P : FinDist X) (c : X → Bool)
    (m₀ k : Nat) (G : (Fin (treeSamples m₀ (k + 1)) → X × Bool) → ℚ) :
    let a := treeSamples m₀ k
    (sampleBatch P c (treeSamples m₀ (k + 1))).expect G =
      (sampleBatch P c a).expect fun S2 =>
        (sampleBatch P c a).expect fun S1 =>
          (sampleBatch P c m₀).expect fun B =>
            G (fun i => mergeVecRight S2 (mergeVecRight S1 B) ⟨i.val, by dsimp [treeSamples]; omega⟩) := by
  intro a
  have heq : treeSamples m₀ (k + 1) = (m₀ + a) + a := rfl
  rw [← sampleBatch_cast_expect P c heq.symm G]
  rw [sampleBatch_add_right P c (m₀ + a) a]
  refine finDist_expect_congr (sampleBatch P c a) fun S2 => ?_
  rw [sampleBatch_add_right P c m₀ a]

private theorem tournamentGen_succ_expect {X : Type} (dom : List X) (H : List (X → Bool))
    (P : FinDist X) (c : X → Bool) (m₀ k : Nat) (F : List (X × Bool) → ℚ) :
    let Tk := finDistBind (sampleBatch P c (treeSamples m₀ k)) (tournamentGen dom H m₀ k)
    (finDistBind (sampleBatch P c (treeSamples m₀ (k + 1)))
        (tournamentGen dom H m₀ (k + 1))).expect F =
      (1 / 2 : ℚ) * (Tk.expect fun L1 => (sampleBatch P c m₀).expect fun B =>
        let h1 := soaHypothesis dom H L1
        match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
        | some j => F (L1 ++ [B j])
        | none => F L1) +
      (1 / 2 : ℚ) * (Tk.expect fun L1 => Tk.expect fun L2 =>
        let h1 := soaHypothesis dom H L1
        let h2 := soaHypothesis dom H L2
        match dom.find? fun x => h1 x != h2 x with
        | some x => unifBoolDist.expect fun b =>
            F (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
        | none => F L1) := by
  intro Tk
  rw [finDistExpect_bind]
  let a := treeSamples m₀ k
  rw [sampleBatch_treeSamples_succ P c m₀ k]
  have hinner : ∀ (S2 S1 : Fin a → X × Bool) (B : Fin m₀ → X × Bool),
      let S : Fin (treeSamples m₀ (k + 1)) → X × Bool := fun i =>
        mergeVecRight S2 (mergeVecRight S1 B) ⟨i.val, by dsimp [treeSamples]; omega⟩
      (tournamentGen dom H m₀ (k + 1) S).expect F =
      (1 / 2 : ℚ) * ((tournamentGen dom H m₀ k S1).expect fun L1 =>
        let h1 := soaHypothesis dom H L1
        match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
        | some j => F (L1 ++ [B j])
        | none => F L1) +
      (1 / 2 : ℚ) * ((tournamentGen dom H m₀ k S1).expect fun L1 =>
        (tournamentGen dom H m₀ k S2).expect fun L2 =>
          let h1 := soaHypothesis dom H L1
          let h2 := soaHypothesis dom H L2
          match dom.find? fun x => h1 x != h2 x with
          | some x => unifBoolDist.expect fun b =>
              F (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
          | none => F L1) := fun S2 S1 B => by
    intro S
    have hS2 : (fun i : Fin a => S ⟨i.val, by dsimp [a, treeSamples]; omega⟩) = S2 := by
      funext i; dsimp only [S, mergeVecRight]; simp [i.isLt]
    have hS1 : (fun i : Fin a => S ⟨a + i.val, by dsimp [a, treeSamples]; omega⟩) = S1 := by
      funext i; dsimp only [S, mergeVecRight]
      have h1 : ¬ a + i.val < a := by omega
      have h2 : a + i.val - a < a := by have := i.isLt; omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    have hB : (fun i : Fin m₀ => S ⟨a + a + i.val, by dsimp [a, treeSamples]; omega⟩) = B := by
      funext i; dsimp only [S, mergeVecRight]
      have h1 : ¬ a + a + i.val < a := by omega
      have h2 : ¬ a + a + i.val - a < a := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    dsimp only [tournamentGen]
    rw [finDistExpect_bind, unifBoolDist_expect]
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1
    · congr 1
      change (finDistBind (tournamentGen dom H m₀ k (fun i => S ⟨a + i.val, _⟩)) _).expect F = _
      rw [hS1, finDistExpect_bind]
      refine finDist_expect_congr (tournamentGen dom H m₀ k S1) fun L1 => ?_
      change (match (List.finRange m₀).find? fun (j : Fin m₀) => soaHypothesis dom H L1 (S ⟨a + a + j.val, _⟩).1 !=
          (S ⟨a + a + j.val, _⟩).2 with
        | some (j : Fin m₀) => FinDist.pure (L1 ++ [S ⟨a + a + j.val, _⟩])
        | none => FinDist.pure L1).expect F = _
      have hBpt : ∀ (j : Fin m₀) (hlt : a + a + j.val < treeSamples m₀ (k + 1)),
          S ⟨a + a + j.val, hlt⟩ = B j := fun j _ => congrFun hB j
      simp_rw [hBpt]
      cases (List.finRange m₀).find? fun j => soaHypothesis dom H L1 (B j).1 != (B j).2 with
      | some j => simp [FinDist.expect, FinDist.pure]
      | none => simp [FinDist.expect, FinDist.pure]
    · congr 1
      change (finDistBind (tournamentGen dom H m₀ k (fun i => S ⟨a + i.val, _⟩)) fun L1 =>
        finDistBind (tournamentGen dom H m₀ k (fun i => S ⟨i.val, _⟩)) _).expect F = _
      rw [hS1, hS2, finDistExpect_bind]
      refine finDist_expect_congr (tournamentGen dom H m₀ k S1) fun L1 => ?_
      rw [finDistExpect_bind]
      refine finDist_expect_congr (tournamentGen dom H m₀ k S2) fun L2 => ?_
      cases dom.find? fun x => soaHypothesis dom H L1 x != soaHypothesis dom H L2 x with
      | some x => simp [FinDist.expect, finDistMap, ratSum_map]
      | none => simp [FinDist.expect, FinDist.pure]
  have hpt : (fun S2 => (sampleBatch P c a).expect fun S1 => (sampleBatch P c m₀).expect fun B =>
        (tournamentGen dom H m₀ (k + 1) (fun i =>
          mergeVecRight S2 (mergeVecRight S1 B) ⟨i.val, by dsimp [treeSamples]; omega⟩)).expect F) =
      fun S2 => (sampleBatch P c a).expect fun S1 => (sampleBatch P c m₀).expect fun B =>
        (1 / 2 : ℚ) * ((tournamentGen dom H m₀ k S1).expect fun L1 =>
          let h1 := soaHypothesis dom H L1
          match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
          | some j => F (L1 ++ [B j])
          | none => F L1) +
        (1 / 2 : ℚ) * ((tournamentGen dom H m₀ k S1).expect fun L1 =>
          (tournamentGen dom H m₀ k S2).expect fun L2 =>
            let h1 := soaHypothesis dom H L1
            let h2 := soaHypothesis dom H L2
            match dom.find? fun x => h1 x != h2 x with
            | some x => unifBoolDist.expect fun b =>
                F (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
            | none => F L1) :=
    funext fun S2 => finDist_expect_congr (sampleBatch P c a) fun S1 =>
      finDist_expect_congr (sampleBatch P c m₀) fun B => hinner S2 S1 B
  rw [hpt]
  have hsplit : (sampleBatch P c a).expect (fun S2 => (sampleBatch P c a).expect fun S1 =>
        (sampleBatch P c m₀).expect fun B =>
          (1 / 2 : ℚ) * ((tournamentGen dom H m₀ k S1).expect fun L1 =>
            let h1 := soaHypothesis dom H L1
            match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
            | some j => F (L1 ++ [B j])
            | none => F L1) +
          (1 / 2 : ℚ) * ((tournamentGen dom H m₀ k S1).expect fun L1 =>
            (tournamentGen dom H m₀ k S2).expect fun L2 =>
              let h1 := soaHypothesis dom H L1
              let h2 := soaHypothesis dom H L2
              match dom.find? fun x => h1 x != h2 x with
              | some x => unifBoolDist.expect fun b =>
                  F (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
              | none => F L1)) =
      (1 / 2 : ℚ) * ((sampleBatch P c a).expect fun S1 => (sampleBatch P c m₀).expect fun B =>
        (tournamentGen dom H m₀ k S1).expect fun L1 =>
          let h1 := soaHypothesis dom H L1
          match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
          | some j => F (L1 ++ [B j])
          | none => F L1) +
      (1 / 2 : ℚ) * ((sampleBatch P c a).expect fun S2 => (sampleBatch P c a).expect fun S1 =>
        (tournamentGen dom H m₀ k S1).expect fun L1 =>
          (tournamentGen dom H m₀ k S2).expect fun L2 =>
            let h1 := soaHypothesis dom H L1
            let h2 := soaHypothesis dom H L2
            match dom.find? fun x => h1 x != h2 x with
            | some x => unifBoolDist.expect fun b =>
                F (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
            | none => F L1) := by
    have hstep1 : ∀ S2, ((sampleBatch P c a).expect fun S1 => (sampleBatch P c m₀).expect fun B =>
          (1 / 2 : ℚ) * ((tournamentGen dom H m₀ k S1).expect fun L1 =>
            let h1 := soaHypothesis dom H L1
            match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
            | some j => F (L1 ++ [B j])
            | none => F L1) +
          (1 / 2 : ℚ) * ((tournamentGen dom H m₀ k S1).expect fun L1 =>
            (tournamentGen dom H m₀ k S2).expect fun L2 =>
              let h1 := soaHypothesis dom H L1
              let h2 := soaHypothesis dom H L2
              match dom.find? fun x => h1 x != h2 x with
              | some x => unifBoolDist.expect fun b =>
                  F (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
              | none => F L1)) =
        (1 / 2 : ℚ) * ((sampleBatch P c a).expect fun S1 => (sampleBatch P c m₀).expect fun B =>
          (tournamentGen dom H m₀ k S1).expect fun L1 =>
            let h1 := soaHypothesis dom H L1
            match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
            | some j => F (L1 ++ [B j])
            | none => F L1) +
        (1 / 2 : ℚ) * ((sampleBatch P c a).expect fun S1 =>
          (tournamentGen dom H m₀ k S1).expect fun L1 =>
            (tournamentGen dom H m₀ k S2).expect fun L2 =>
              let h1 := soaHypothesis dom H L1
              let h2 := soaHypothesis dom H L2
              match dom.find? fun x => h1 x != h2 x with
              | some x => unifBoolDist.expect fun b =>
                  F (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
              | none => F L1) := fun S2 => by
      have hcon : ∀ S1, ((sampleBatch P c m₀).expect fun B =>
            (1 / 2 : ℚ) * ((tournamentGen dom H m₀ k S1).expect fun L1 =>
              let h1 := soaHypothesis dom H L1
              match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
              | some j => F (L1 ++ [B j])
              | none => F L1) +
            (1 / 2 : ℚ) * ((tournamentGen dom H m₀ k S1).expect fun L1 =>
              (tournamentGen dom H m₀ k S2).expect fun L2 =>
                let h1 := soaHypothesis dom H L1
                let h2 := soaHypothesis dom H L2
                match dom.find? fun x => h1 x != h2 x with
                | some x => unifBoolDist.expect fun b =>
                    F (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
                | none => F L1)) =
          (1 / 2 : ℚ) * ((sampleBatch P c m₀).expect fun B =>
            (tournamentGen dom H m₀ k S1).expect fun L1 =>
              let h1 := soaHypothesis dom H L1
              match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
              | some j => F (L1 ++ [B j])
              | none => F L1) +
          (1 / 2 : ℚ) * ((tournamentGen dom H m₀ k S1).expect fun L1 =>
            (tournamentGen dom H m₀ k S2).expect fun L2 =>
              let h1 := soaHypothesis dom H L1
              let h2 := soaHypothesis dom H L2
              match dom.find? fun x => h1 x != h2 x with
              | some x => unifBoolDist.expect fun b =>
                  F (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
              | none => F L1) := fun S1 => by
        rw [(sampleBatch P c m₀).expect_add, (sampleBatch P c m₀).expect_smul,
          (sampleBatch P c m₀).expect_smul, (sampleBatch P c m₀).expect_const]
      rw [show (fun S1 => (sampleBatch P c m₀).expect _) = _ from funext hcon,
        (sampleBatch P c a).expect_add, (sampleBatch P c a).expect_smul,
        (sampleBatch P c a).expect_smul]
    rw [show (fun S2 => (sampleBatch P c a).expect _) = _ from funext hstep1,
      (sampleBatch P c a).expect_add, (sampleBatch P c a).expect_smul,
      (sampleBatch P c a).expect_const, (sampleBatch P c a).expect_smul]
  rw [hsplit]
  congr 1
  · congr 1
    dsimp only [Tk]
    rw [finDistExpect_bind]
    exact finDist_expect_congr (sampleBatch P c a) fun S1 =>
      finDist_expect_comm (sampleBatch P c m₀) (tournamentGen dom H m₀ k S1) _
  · congr 1
    dsimp only [Tk]
    rw [finDistExpect_bind]
    rw [finDist_expect_comm (sampleBatch P c a) (sampleBatch P c a)]
    refine finDist_expect_congr (sampleBatch P c a) fun S1 => ?_
    rw [finDist_expect_comm (sampleBatch P c a) (tournamentGen dom H m₀ k S1)]
    refine finDist_expect_congr (tournamentGen dom H m₀ k S1) fun L1 => ?_
    exact (finDistExpect_bind (sampleBatch P c a) (tournamentGen dom H m₀ k) _).symm

private theorem sampleBatch_snd_eq_hstar {X : Type} (P : FinDist X) (c : X → Bool) :
    ∀ (m : Nat) (p : (Fin m → X × Bool) × ℚ), p ∈ (sampleBatch P c m).weights →
      ∀ i : Fin m, (p.1 i).2 = c (p.1 i).1
  | 0, _, _, i => Fin.elim0 i
  | m + 1, p, hp, i => by
      dsimp only [sampleBatch, finDistBind, finDistMap] at hp
      obtain ⟨pt, hpt, q, hq, rfl⟩ := by
        simpa only [List.mem_flatMap, List.mem_map] using hp
      obtain ⟨x, _, rfl⟩ := hpt
      obtain ⟨B, hB, hcons⟩ := hq
      have ih := sampleBatch_snd_eq_hstar P c m B hB
      have hpeq : q.1 = consFin (x.1, c x.1) B.1 := by cases hcons; rfl
      rw [hpeq]
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact ih j

private theorem unifFinDist_expect_local (m : Nat) (hm : 1 ≤ m) (F : Fin m → ℚ) :
    (unifFinDist m hm).expect F = (1 / (m : ℚ)) * ratSum (List.finRange m) F := by
  dsimp only [FinDist.expect, unifFinDist]
  rw [ratSum_map, ← ratSum_mul_left]

private theorem ite_one_zero_nonneg (b : Bool) : (0 : ℚ) ≤ if b = true then 1 else 0 := by
  cases b <;> norm_num

/-- **`BLM '20` Tournament Global Stability (`blm_ldim_to_global_stability`):**
When `¬ HasLdimAtLeast H (d + 1)` and `∀ x, x ∈ dom`, the randomized `blmTournament` over
`treeSamples (ratCeil (2 / α)) (d + 1)` samples (independent of `dom.length` and `H.length`)
outputs a hypothesis `h₀` with `trueErr P hstar h₀ ≤ α / 2` with probability at least
`stabProb d / (4 * (d + 1))`. -/
theorem blm_ldim_to_global_stability {X : Type} (dom : List X) (hdom : ∀ x : X, x ∈ dom)
    (H : List (X → Bool)) (d : Nat) (hldim : ¬ HasLdimAtLeast H (d + 1))
    (P : FinDist X) (hstar : X → Bool) (hH : hstar ∈ H) {α : ℚ} (hα : 0 < α) :
    let m₀ := ratCeil (2 / α)
    ∃ h₀ : X → Bool,
      trueErr P hstar h₀ ≤ α / 2 ∧
      stabProb d / (4 * ((d + 1 : Nat) : ℚ)) ≤
        (finDistBind (sampleBatch P hstar (treeSamples m₀ (d + 1)))
          (blmTournament dom H d m₀)).prob (fun h => funEqBool dom h h₀) := by
  intro m₀
  let T : (k : Nat) → FinDist (List (X × Bool)) := fun k =>
    finDistBind (sampleBatch P hstar (treeSamples m₀ k)) (tournamentGen dom H m₀ k)
  let good : Nat → List (X × Bool) → Bool := fun k L =>
    L.all (fun p => hstar p.1 == p.2) &&
      decide (ldimPlus1 dom (consistentHyps H L) ≤ d + 1 - k)
  have hsh_false : canShatter dom H (d + 1) = false := by
    by_contra htr
    exact hldim ((canShatter_iff_hasLdimAtLeast dom hdom (d + 1) H).mp
      (Bool.eq_true_of_not_eq_false htr))
  have hldim_H : ldimPlus1 dom H ≤ d + 1 := (ldimPlus1_le_succ_iff dom H d).mpr hsh_false
  have hstep : ∀ k : Nat, k ≤ d + 1 →
      (∃ j < k, ∃ h₀ : X → Bool, trueErr P hstar h₀ ≤ α / 2 ∧
        stabProb j / 4 ≤ (T j).prob (fun L => funEqBool dom (soaHypothesis dom H L) h₀)) ∨
      stabProb k ≤ (T k).prob (good k) := by
    intro k
    induction k with
    | zero =>
        intro _
        right
        have hch : consistentHyps H [] = H := by
          dsimp only [consistentHyps]; simp
        simp [stabProb, T, tournamentGen, FinDist.prob, sampleBatch, FinDist.expect,
          FinDist.pure, good, treeSamples, finDistBind, hch, hldim_H]
    | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨j, hj, h₀, herr, hst⟩ | hgood
        · left; exact ⟨j, by omega, h₀, herr, hst⟩
        · by_cases hex : ∃ h₀ : X → Bool, trueErr P hstar h₀ ≤ α / 2 ∧
              stabProb k / 4 ≤ (T k).prob (fun L => funEqBool dom (soaHypothesis dom H L) h₀)
          · obtain ⟨h₀, herr, hst⟩ := hex
            left; exact ⟨k, Nat.lt_succ_self k, h₀, herr, hst⟩
          · right
            push Not at hex
            let accG : List (X × Bool) → Bool := fun L =>
              good k L && decide (trueErr P hstar (soaHypothesis dom H L) ≤ α / 2)
            let errG : List (X × Bool) → Bool := fun L =>
              good k L && decide (α / 2 < trueErr P hstar (soaHypothesis dom H L))
            have hpart : (T k).prob (good k) = (T k).prob accG + (T k).prob errG := by
              dsimp only [FinDist.prob]
              rw [← (T k).expect_add]
              dsimp only [FinDist.expect]
              refine ratSum_congr fun p _ => ?_
              dsimp only [accG, errG]
              by_cases hg : good k p.1 = true <;>
                by_cases ha : trueErr P hstar (soaHypothesis dom H p.1) ≤ α / 2 <;>
                simp [hg, ha, not_le.mpr, not_lt.mpr, lt_of_not_ge]
            have hm₀_pos : 1 ≤ m₀ := by
              have hc := (ratCeil_spec (2 / α) (by positivity)).1
              by_contra hle; have h0 : m₀ = 0 := by omega
              dsimp only [m₀] at h0; rw [h0] at hc; norm_num at hc
              have h2 : 0 < 2 / α := by positivity
              linarith
            have hm₀_bd : (1 : ℚ) ≤ (m₀ : ℚ) * (α / 2) := by
              have hc := (ratCeil_spec (2 / α) (by positivity)).1
              have hc' : (2 / α) * (α / 2) = 1 := by field_simp [ne_of_gt hα]
              have hge : 2 / α ≤ (m₀ : ℚ) := hc
              nlinarith
            let br1 : ℚ := (T k).expect fun L1 => (sampleBatch P hstar m₀).expect fun B =>
              let h1 := soaHypothesis dom H L1
              match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
              | some j => if good (k + 1) (L1 ++ [B j]) then (1 : ℚ) else 0
              | none => if good (k + 1) L1 then (1 : ℚ) else 0
            let br2 : ℚ := (T k).expect fun L1 => (T k).expect fun L2 =>
              let h1 := soaHypothesis dom H L1
              let h2 := soaHypothesis dom H L2
              match dom.find? fun x => h1 x != h2 x with
              | some x => unifBoolDist.expect fun b =>
                  if good (k + 1) (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
                  then (1 : ℚ) else 0
              | none => if good (k + 1) L1 then (1 : ℚ) else 0
            have hrec : (T (k + 1)).prob (good (k + 1)) = (1 / 2 : ℚ) * br1 + (1 / 2 : ℚ) * br2 := by
              dsimp only [FinDist.prob, br1, br2]
              exact tournamentGen_succ_expect dom H P hstar m₀ k
                (fun L => if good (k + 1) L then (1 : ℚ) else 0)
            have hbr1_nn : 0 ≤ br1 :=
              finDist_expect_nonneg (T k) fun _ => finDist_expect_nonneg (sampleBatch P hstar m₀) fun B => by
                dsimp only
                cases (List.finRange m₀).find? _ with
                | some _ => exact ite_one_zero_nonneg _
                | none => exact ite_one_zero_nonneg _
            have hbr2_nn : 0 ≤ br2 :=
              finDist_expect_nonneg (T k) fun _ => finDist_expect_nonneg (T k) fun _ => by
                dsimp only
                cases dom.find? _ with
                | some _ => exact finDist_expect_nonneg unifBoolDist fun _ => ite_one_zero_nonneg _
                | none => exact ite_one_zero_nonneg _
            have hB_ge : ∀ L1 : List (X × Bool), errG L1 = true →
                (1 / 2 : ℚ) ≤ (sampleBatch P hstar m₀).expect (fun B =>
                  let h1 := soaHypothesis dom H L1
                  match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
                  | some j => if good (k + 1) (L1 ++ [B j]) then (1 : ℚ) else 0
                  | none => if good (k + 1) L1 then (1 : ℚ) else 0) := by
              intro L1 hL1
              dsimp only [errG] at hL1
              rw [Bool.and_eq_true, decide_eq_true_eq] at hL1
              obtain ⟨hgL1, herr1⟩ := hL1
              dsimp only [good] at hgL1
              rw [Bool.and_eq_true, decide_eq_true_eq] at hgL1
              obtain ⟨hconsL1, hldL1⟩ := hgL1
              have hcons' : ∀ p ∈ L1, hstar p.1 = p.2 := fun p hp =>
                beq_iff_eq.mp (List.all_eq_true.mp hconsL1 p hp)
              let h1 := soaHypothesis dom H L1
              have herr_prob : α / 2 ≤ P.prob (fun x => decide (h1 x ≠ hstar x)) := le_of_lt herr1
              have hhit := bernoulli_batch_hit_ge P hstar (fun x => decide (h1 x ≠ hstar x))
                (by positivity) herr_prob m₀
              have h12 : (1 / 2 : ℚ) ≤ 1 - 1 / (1 + (m₀ : ℚ) * (α / 2)) := by
                have hden : 0 < 1 + (m₀ : ℚ) * (α / 2) := by linarith
                have : 1 / (1 + (m₀ : ℚ) * (α / 2)) ≤ 1 / 2 := by
                  rw [div_le_div_iff₀ hden (by norm_num)]; linarith
                linarith
              have hhit' : (1 / 2 : ℚ) ≤ (sampleBatch P hstar m₀).prob
                  (fun B => (List.finRange m₀).any fun j => decide (h1 (B j).1 ≠ hstar (B j).1)) :=
                le_trans h12 hhit
              refine le_trans hhit' ?_
              dsimp only [FinDist.prob]
              refine (sampleBatch P hstar m₀).expect_le_expect fun pB hpB => ?_
              have hball := sampleBatch_snd_eq_hstar P hstar m₀ pB hpB
              by_cases hany : (List.finRange m₀).any (fun j => decide (h1 (pB.1 j).1 ≠ hstar (pB.1 j).1)) = true
              · simp only [hany, ↓reduceIte]
                have hsome : ((List.finRange m₀).find? fun j => h1 (pB.1 j).1 != (pB.1 j).2).isSome := by
                  rw [List.find?_isSome]
                  obtain ⟨j, hj, hjerr⟩ := List.any_eq_true.mp hany
                  refine ⟨j, hj, ?_⟩
                  rw [hball j]
                  exact bne_iff_ne.mpr (decide_eq_true_eq.mp hjerr)
                obtain ⟨j, hj_find⟩ := Option.isSome_iff_exists.mp hsome
                rw [hj_find]
                have hj_pred := List.find?_some hj_find
                have hj_err : h1 (pB.1 j).1 ≠ hstar (pB.1 j).1 := by
                  rw [← hball j]; exact bne_iff_ne.mp hj_pred
                have hmem_B : good (k + 1) (L1 ++ [pB.1 j]) = true := by
                  dsimp only [good]
                  rw [Bool.and_eq_true, decide_eq_true_eq]
                  have hcons_new : (L1 ++ [pB.1 j]).all (fun p => hstar p.1 == p.2) = true := by
                    rw [List.all_eq_true]
                    intro p hp
                    rcases List.mem_append.mp hp with hp1 | hp2
                    · exact beq_iff_eq.mpr (hcons' p hp1)
                    · simp only [List.mem_singleton] at hp2; subst hp2; exact beq_iff_eq.mpr (hball j).symm
                  have hpt_eq : pB.1 j = ((pB.1 j).1, hstar (pB.1 j).1) :=
                    Prod.ext rfl (hball j)
                  have hstep_ld := (soa_mistake_bound dom H hstar hH L1 hcons'
                    (pB.1 j).1 (hdom _) hj_err).2
                  rw [← hpt_eq] at hstep_ld
                  exact ⟨hcons_new, by omega⟩
                simp [hmem_B]
              · simp only [hany, Bool.false_eq_true, ↓reduceIte]
                split <;> split <;> norm_num
            have hbr1_ge : (1 / 2 : ℚ) * (T k).prob errG ≤ br1 := by
              have hpt1 : ∀ p ∈ (T k).weights,
                  (if errG p.1 then (1 / 2 : ℚ) else 0) ≤ (sampleBatch P hstar m₀).expect fun B =>
                    let h1 := soaHypothesis dom H p.1
                    match (List.finRange m₀).find? fun j => h1 (B j).1 != (B j).2 with
                    | some j => if good (k + 1) (p.1 ++ [B j]) then (1 : ℚ) else 0
                    | none => if good (k + 1) p.1 then (1 : ℚ) else 0 := fun p _ => by
                by_cases he : errG p.1 = true
                · simp only [he, ↓reduceIte]; exact hB_ge p.1 he
                · simp only [he, Bool.false_eq_true, ↓reduceIte]
                  exact finDist_expect_nonneg (sampleBatch P hstar m₀) fun _ => by
                    cases (List.finRange m₀).find? _ with
                    | some _ => exact ite_one_zero_nonneg _
                    | none => exact ite_one_zero_nonneg _
              calc (1 / 2 : ℚ) * (T k).prob errG
                  = (T k).expect fun L1 => if errG L1 then (1 / 2 : ℚ) else 0 := by
                    dsimp only [FinDist.prob]
                    rw [← (T k).expect_smul]
                    congr 1; funext L1; split <;> ring
                _ ≤ br1 := (T k).expect_le_expect hpt1
            obtain ⟨hs_pos, hs_le1⟩ := stabProb_bounds k
            dsimp only [stabProb]
            by_cases herr_big : stabProb k / 2 ≤ (T k).prob errG
            · have hsq_le : (stabProb k) ^ 2 / 32 ≤ (1 / 2 : ℚ) * ((1 / 2 : ℚ) * (T k).prob errG) := by
                have : (stabProb k) ^ 2 ≤ stabProb k := by nlinarith
                linarith
              linarith [hrec, hbr1_ge, hbr2_nn]
            · have hacc_big : stabProb k / 2 ≤ (T k).prob accG := by linarith
              have hPair_ge : ∀ L1 : List (X × Bool), accG L1 = true →
                  (1 / 2 : ℚ) * ((T k).prob accG - stabProb k / 4) ≤
                  (T k).expect fun L2 =>
                    let h1 := soaHypothesis dom H L1
                    let h2 := soaHypothesis dom H L2
                    match dom.find? fun x => h1 x != h2 x with
                    | some x => unifBoolDist.expect fun b =>
                        if good (k + 1) (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
                        then (1 : ℚ) else 0
                    | none => if good (k + 1) L1 then (1 : ℚ) else 0 := by
                intro L1 hL1
                have hL1' := hL1
                dsimp only [accG] at hL1'
                rw [Bool.and_eq_true, decide_eq_true_eq] at hL1'
                obtain ⟨hgL1, herr1⟩ := hL1'
                dsimp only [good] at hgL1
                rw [Bool.and_eq_true, decide_eq_true_eq] at hgL1
                obtain ⟨hconsL1, hldL1⟩ := hgL1
                have hcons1 : ∀ p ∈ L1, hstar p.1 = p.2 := fun p hp =>
                  beq_iff_eq.mp (List.all_eq_true.mp hconsL1 p hp)
                let h1 := soaHypothesis dom H L1
                have hsmall : (T k).prob (fun L2 => funEqBool dom (soaHypothesis dom H L2) h1) <
                    stabProb k / 4 := hex h1 herr1
                have hdiff_prob : (T k).prob accG - stabProb k / 4 ≤
                    (T k).prob (fun L2 => accG L2 && !funEqBool dom (soaHypothesis dom H L2) h1) := by
                  have hsub : (T k).prob accG ≤
                      (T k).prob (fun L2 => accG L2 && !funEqBool dom (soaHypothesis dom H L2) h1) +
                      (T k).prob (fun L2 => funEqBool dom (soaHypothesis dom H L2) h1) := by
                    dsimp only [FinDist.prob]
                    rw [← (T k).expect_add]
                    refine (T k).expect_le_expect fun p _ => ?_
                    by_cases ha : accG p.1 = true <;>
                      by_cases hb : funEqBool dom (soaHypothesis dom H p.1) h1 = true <;>
                      simp [ha, hb]
                  linarith [le_of_lt hsmall]
                have hstep_L2 : ∀ L2 : List (X × Bool),
                    (accG L2 && !funEqBool dom (soaHypothesis dom H L2) h1) = true →
                    (1 / 2 : ℚ) ≤
                    let h2 := soaHypothesis dom H L2
                    match dom.find? fun x => h1 x != h2 x with
                    | some x => unifBoolDist.expect fun b =>
                        if good (k + 1) (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
                        then (1 : ℚ) else 0
                    | none => if good (k + 1) L1 then (1 : ℚ) else 0 := by
                  intro L2 hL2
                  rw [Bool.and_eq_true] at hL2
                  obtain ⟨hacc2, hne_b⟩ := hL2
                  dsimp only [accG] at hacc2
                  rw [Bool.and_eq_true, decide_eq_true_eq] at hacc2
                  obtain ⟨hgL2, _⟩ := hacc2
                  dsimp only [good] at hgL2
                  rw [Bool.and_eq_true, decide_eq_true_eq] at hgL2
                  obtain ⟨hconsL2, hldL2⟩ := hgL2
                  have hcons2 : ∀ p ∈ L2, hstar p.1 = p.2 := fun p hp =>
                    beq_iff_eq.mp (List.all_eq_true.mp hconsL2 p hp)
                  have hne_f : funEqBool dom h1 (soaHypothesis dom H L2) = false := by
                    by_contra htr
                    have htr' := Bool.eq_true_of_not_eq_false htr
                    have hsym := funEqBool_symm dom htr'
                    simp [hsym] at hne_b
                  obtain ⟨xd, hxd_mem, hxd_ne⟩ := funEqBool_false_exists dom hne_f
                  have hsome : (dom.find? fun x => h1 x != soaHypothesis dom H L2 x).isSome :=
                    List.find?_isSome.mpr ⟨xd, hxd_mem, bne_iff_ne.mpr hxd_ne⟩
                  obtain ⟨x₀, hx₀_find⟩ := Option.isSome_iff_exists.mp hsome
                  have hx₀_mem := List.mem_of_find?_eq_some hx₀_find
                  have hx₀_ne : h1 x₀ ≠ soaHypothesis dom H L2 x₀ :=
                    bne_iff_ne.mp (List.find?_some (p := fun x => h1 x != soaHypothesis dom H L2 x) hx₀_find)
                  dsimp only
                  rw [hx₀_find]
                  dsimp only
                  rw [unifBoolDist_expect]
                  have hgood_b : good (k + 1) (if h1 x₀ != hstar x₀ then
                      L1 ++ [(x₀, hstar x₀)] else L2 ++ [(x₀, hstar x₀)]) = true := by
                    by_cases h1e : h1 x₀ = hstar x₀
                    · have hne2 : soaHypothesis dom H L2 x₀ ≠ hstar x₀ := fun h => hx₀_ne (h1e.trans h.symm)
                      have hbf : (h1 x₀ != hstar x₀) = false := by simp [h1e]
                      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                      dsimp only [good]
                      rw [Bool.and_eq_true, decide_eq_true_eq]
                      have hcons_new : (L2 ++ [(x₀, hstar x₀)]).all (fun p => hstar p.1 == p.2) = true := by
                        rw [List.all_eq_true]
                        intro p hp
                        rcases List.mem_append.mp hp with hp1 | hp2
                        · exact beq_iff_eq.mpr (hcons2 p hp1)
                        · simp only [List.mem_singleton] at hp2; subst hp2; simp
                      have hstep_ld := (soa_mistake_bound dom H hstar hH L2 hcons2 x₀ hx₀_mem hne2).2
                      exact ⟨hcons_new, by omega⟩
                    · have hbt : (h1 x₀ != hstar x₀) = true := bne_iff_ne.mpr h1e
                      simp only [hbt, ↓reduceIte]
                      dsimp only [good]
                      rw [Bool.and_eq_true, decide_eq_true_eq]
                      have hcons_new : (L1 ++ [(x₀, hstar x₀)]).all (fun p => hstar p.1 == p.2) = true := by
                        rw [List.all_eq_true]
                        intro p hp
                        rcases List.mem_append.mp hp with hp1 | hp2
                        · exact beq_iff_eq.mpr (hcons1 p hp1)
                        · simp only [List.mem_singleton] at hp2; subst hp2; simp
                      have hstep_ld := (soa_mistake_bound dom H hstar hH L1 hcons1 x₀ hx₀_mem h1e).2
                      exact ⟨hcons_new, by omega⟩
                  have hpos : ∀ b : Bool, (0 : ℚ) ≤ if b = true then 1 else 0 := fun b => by
                    cases b <;> norm_num
                  cases hstx : hstar x₀
                  · simp only [hstx] at hgood_b
                    rw [hgood_b]
                    simp only [↓reduceIte]
                    linarith [hpos (good (k + 1) (if (h1 x₀ != true) = true then
                      L1 ++ [(x₀, true)] else L2 ++ [(x₀, true)]))]
                  · simp only [hstx] at hgood_b
                    rw [hgood_b]
                    simp only [↓reduceIte]
                    linarith [hpos (good (k + 1) (if (h1 x₀ != false) = true then
                      L1 ++ [(x₀, false)] else L2 ++ [(x₀, false)]))]
                calc (1 / 2 : ℚ) * ((T k).prob accG - stabProb k / 4)
                    ≤ (1 / 2 : ℚ) * (T k).prob
                        (fun L2 => accG L2 && !funEqBool dom (soaHypothesis dom H L2) h1) :=
                      mul_le_mul_of_nonneg_left hdiff_prob (by norm_num)
                  _ = (T k).expect fun L2 =>
                        if (accG L2 && !funEqBool dom (soaHypothesis dom H L2) h1) = true
                        then (1 / 2 : ℚ) else 0 := by
                      dsimp only [FinDist.prob]; rw [← (T k).expect_smul]
                      congr 1; funext L2; split <;> ring
                  _ ≤ (T k).expect fun L2 =>
                        let h2 := soaHypothesis dom H L2
                        match dom.find? fun x => h1 x != h2 x with
                        | some x => unifBoolDist.expect fun b =>
                            if good (k + 1) (if h1 x != b then L1 ++ [(x, b)] else L2 ++ [(x, b)])
                            then (1 : ℚ) else 0
                        | none => if good (k + 1) L1 then (1 : ℚ) else 0 := by
                      refine (T k).expect_le_expect fun p _ => ?_
                      by_cases hc : (accG p.1 && !funEqBool dom (soaHypothesis dom H p.1) h1) = true
                      · simp only [hc, ↓reduceIte]; exact hstep_L2 p.1 hc
                      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                        cases dom.find? _ with
                        | some _ => exact finDist_expect_nonneg unifBoolDist fun _ => ite_one_zero_nonneg _
                        | none => exact ite_one_zero_nonneg _
              have hbr2_ge : (1 / 2 : ℚ) * ((T k).prob accG * ((T k).prob accG - stabProb k / 4)) ≤ br2 := by
                have hpos_d : 0 ≤ (T k).prob accG - stabProb k / 4 := by linarith
                calc (1 / 2 : ℚ) * ((T k).prob accG * ((T k).prob accG - stabProb k / 4))
                    = ((1 / 2 : ℚ) * ((T k).prob accG - stabProb k / 4)) * (T k).prob accG := by ring
                  _ = (T k).expect fun L1 =>
                        if accG L1 then (1 / 2 : ℚ) * ((T k).prob accG - stabProb k / 4) else 0 := by
                      dsimp only [FinDist.prob]
                      rw [← (T k).expect_smul]
                      congr 1; funext L1; split <;> ring
                  _ ≤ br2 := by
                      refine (T k).expect_le_expect fun p _ => ?_
                      by_cases ha : accG p.1 = true
                      · simp only [ha, ↓reduceIte]; exact hPair_ge p.1 ha
                      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
                        exact finDist_expect_nonneg (T k) fun _ => by
                          cases dom.find? _ with
                          | some _ => exact finDist_expect_nonneg unifBoolDist fun _ => ite_one_zero_nonneg _
                          | none => exact ite_one_zero_nonneg _
              have hprod : (stabProb k / 2) * (stabProb k / 4) ≤
                  (T k).prob accG * ((T k).prob accG - stabProb k / 4) := by nlinarith
              linarith [hrec, hbr1_nn, hbr2_ge, hprod]
  have hfin := hstep (d + 1) (le_refl _)
  rcases hfin with ⟨j, hj_lt, h₀, herr, hst⟩ | hbad
  · refine ⟨h₀, herr, ?_⟩
    unfold blmTournament
    let E0 : (X → Bool) → Bool := fun h => funEqBool dom h h₀
    have hswap : (finDistBind (sampleBatch P hstar (treeSamples m₀ (d + 1))) fun S =>
          finDistBind (unifFinDist (d + 1) (Nat.succ_pos d)) fun k =>
            finDistMap (soaHypothesis dom H)
              (tournamentGen dom H m₀ k.val
                (prefixSlice (treeSamples_mono m₀ (by omega)) S))).prob E0 =
        (unifFinDist (d + 1) (Nat.succ_pos d)).expect fun k =>
          (sampleBatch P hstar (treeSamples m₀ (d + 1))).expect fun S =>
            (finDistMap (soaHypothesis dom H)
              (tournamentGen dom H m₀ k.val
                (prefixSlice (treeSamples_mono m₀ (Nat.le_of_lt k.isLt)) S))).prob E0 := by
      rw [finDistProb_bind]
      have harg : (sampleBatch P hstar (treeSamples m₀ (d + 1))).expect (fun S =>
            (finDistBind (unifFinDist (d + 1) (Nat.succ_pos d)) fun k =>
              finDistMap (soaHypothesis dom H)
                (tournamentGen dom H m₀ k.val
                  (prefixSlice (treeSamples_mono m₀ (by omega)) S))).prob E0) =
          (sampleBatch P hstar (treeSamples m₀ (d + 1))).expect (fun S =>
            (unifFinDist (d + 1) (Nat.succ_pos d)).expect fun k =>
              (finDistMap (soaHypothesis dom H)
                (tournamentGen dom H m₀ k.val
                  (prefixSlice (treeSamples_mono m₀ (Nat.le_of_lt k.isLt)) S))).prob E0) :=
        finDist_expect_congr (sampleBatch P hstar (treeSamples m₀ (d + 1))) fun S =>
          finDistProb_bind _ _ _
      rw [harg]
      exact finDist_expect_comm (sampleBatch P hstar (treeSamples m₀ (d + 1)))
        (unifFinDist (d + 1) (Nat.succ_pos d)) _
    rw [hswap, unifFinDist_expect_local]
    let kj : Fin (d + 1) := ⟨j, hj_lt⟩
    have hsingle : (sampleBatch P hstar (treeSamples m₀ (d + 1))).expect (fun S =>
          (finDistMap (soaHypothesis dom H)
            (tournamentGen dom H m₀ kj.val
              (prefixSlice (treeSamples_mono m₀ (Nat.le_of_lt kj.isLt)) S))).prob E0) ≤
        ratSum (List.finRange (d + 1)) fun k =>
          (sampleBatch P hstar (treeSamples m₀ (d + 1))).expect fun S =>
            (finDistMap (soaHypothesis dom H)
              (tournamentGen dom H m₀ k.val
                (prefixSlice (treeSamples_mono m₀ (Nat.le_of_lt k.isLt)) S))).prob E0 := by
      refine single_le_ratSum_of_nonneg (fun k _ => ?_) (List.mem_finRange kj)
      exact finDist_expect_nonneg (sampleBatch P hstar (treeSamples m₀ (d + 1))) fun _ =>
        (finDistProb_bounds _ _).1
    have hproj : (sampleBatch P hstar (treeSamples m₀ (d + 1))).expect (fun S =>
          (finDistMap (soaHypothesis dom H)
            (tournamentGen dom H m₀ kj.val
              (prefixSlice (treeSamples_mono m₀ (Nat.le_of_lt kj.isLt)) S))).prob E0) =
        (T j).prob (fun L => E0 (soaHypothesis dom H L)) := by
      dsimp only [T]
      rw [finDistProb_bind]
      have hmp := sampleBatch_prefixSlice P hstar (treeSamples_mono m₀ (Nat.le_of_lt hj_lt))
        (fun S' => (tournamentGen dom H m₀ j S').prob (fun L => E0 (soaHypothesis dom H L)))
      rw [finDistExpect_map] at hmp
      rw [← hmp]
      refine finDist_expect_congr (sampleBatch P hstar (treeSamples m₀ (d + 1))) fun S => ?_
      rw [finDistProb_map]
    have hst_d : stabProb d / 4 ≤ stabProb j / 4 := by
      have := stabProb_antitone (Nat.le_of_lt_succ hj_lt)
      linarith
    have hdn : 0 < ((d + 1 : Nat) : ℚ) := by exact_mod_cast (Nat.succ_pos d)
    have hge_term : stabProb d / 4 ≤ ratSum (List.finRange (d + 1)) fun k =>
        (sampleBatch P hstar (treeSamples m₀ (d + 1))).expect fun S =>
          (finDistMap (soaHypothesis dom H)
            (tournamentGen dom H m₀ k.val
              (prefixSlice (treeSamples_mono m₀ (Nat.le_of_lt k.isLt)) S))).prob E0 :=
      le_trans (le_trans hst_d hst) (le_trans hproj.symm.le hsingle)
    calc stabProb d / (4 * ((d + 1 : Nat) : ℚ))
        = (1 / ((d + 1 : Nat) : ℚ)) * (stabProb d / 4) := by ring
      _ ≤ (1 / ((d + 1 : Nat) : ℚ)) * ratSum (List.finRange (d + 1)) _ := by
          exact mul_le_mul_of_nonneg_left hge_term (by positivity)
  · have hzero : (T (d + 1)).prob (good (d + 1)) = 0 := by
      dsimp only [FinDist.prob, FinDist.expect]
      have hall0 : ∀ L ∈ (T (d + 1)).weights, good (d + 1) L.1 = false := fun L _ => by
        by_contra htr
        have htr' := Bool.eq_true_of_not_eq_false htr
        dsimp only [good] at htr'
        rw [Bool.and_eq_true, decide_eq_true_eq, Nat.sub_self] at htr'
        have hcons : ∀ p ∈ L.1, hstar p.1 = p.2 := fun p hp =>
          beq_iff_eq.mp (List.all_eq_true.mp htr'.1 p hp)
        have hmem_L : hstar ∈ consistentHyps H L.1 := List.mem_filter.mpr
          ⟨hH, List.all_eq_true.mpr fun p hp => beq_iff_eq.mpr (hcons p hp)⟩
        have hpos := ldimPlus1_pos dom hmem_L
        omega
      calc ratSum (T (d + 1)).weights (fun p => p.2 * if good (d + 1) p.1 then 1 else 0)
          = ratSum (T (d + 1)).weights (fun _ => 0) :=
            ratSum_congr fun p hp => by simp [hall0 p hp]
        _ = 0 := by rw [ratSum_const]; ring
    have hs_pos := (stabProb_bounds (d + 1)).1
    linarith

/-! ## Section 3: Capped `(E, δ)`-DP Stable Histogram, Validation, & Two-Way Equivalence -/

/-- Independent product distribution over a vector of `r` finite distributions. -/
def finVecProdDist {α : Type} : (r : Nat) → (Fin r → FinDist α) → FinDist (Fin r → α)
  | 0, _ => FinDist.pure Fin.elim0
  | r + 1, F => finDistBind (F 0) fun a =>
      finDistMap (consFin a) (finVecProdDist r fun i => F i.succ)

private theorem isApproxDPPair_bind_left {α β : Type} (D : FinDist α)
    (f₁ f₂ : α → FinDist β) {E δ : ℚ}
    (hf : ∀ a : α, IsApproxDPPair (f₁ a) (f₂ a) E δ) :
    IsApproxDPPair (finDistBind D f₁) (finDistBind D f₂) E δ := fun P => by
  rw [finDistProb_bind, finDistProb_bind]
  calc D.expect (fun a => (f₁ a).prob P)
      ≤ D.expect (fun a => E * (f₂ a).prob P + δ) := D.expect_le_expect fun p _ => hf p.1 P
    _ = E * D.expect (fun a => (f₂ a).prob P) + δ := by
        rw [D.expect_add, D.expect_smul, D.expect_const]

private theorem isApproxDPPair_const_kernel {α β : Type} (D₁ D₂ : FinDist α)
    (k : α → FinDist β) {E δ : ℚ}
    (hk : ∀ a₁ a₂ : α, IsApproxDPPair (k a₁) (k a₂) E δ) :
    IsApproxDPPair (finDistBind D₁ k) (finDistBind D₂ k) E δ := fun P => by
  rw [finDistProb_bind, finDistProb_bind]
  have h1 : ∀ a₂ : α, D₁.expect (fun a₁ => (k a₁).prob P) ≤ E * (k a₂).prob P + δ := fun a₂ =>
    calc D₁.expect (fun a₁ => (k a₁).prob P)
        ≤ D₁.expect (fun _ => E * (k a₂).prob P + δ) := D₁.expect_le_expect fun p _ => hk p.1 a₂ P
      _ = E * (k a₂).prob P + δ := D₁.expect_const _
  calc D₁.expect (fun a₁ => (k a₁).prob P)
      = D₂.expect (fun _ => D₁.expect (fun a₁ => (k a₁).prob P)) := (D₂.expect_const _).symm
    _ ≤ D₂.expect (fun a₂ => E * (k a₂).prob P + δ) := D₂.expect_le_expect fun q _ => h1 q.1
    _ = E * D₂.expect (fun a₂ => (k a₂).prob P) + δ := by
        rw [D₂.expect_add, D₂.expect_smul, D₂.expect_const]

/-- Changing a single coordinate distribution of `finVecProdDist` preserves `(E, δ)`-DP. -/
theorem finVecProdDist_coord_dp {α : Type} :
    ∀ {r : Nat} (i₀ : Fin r) (F₁ F₂ : Fin r → FinDist α) {E δ : ℚ},
      (∀ i : Fin r, i ≠ i₀ → F₁ i = F₂ i) →
      IsApproxDPPair (F₁ i₀) (F₂ i₀) E δ →
      IsApproxDPPair (finVecProdDist r F₁) (finVecProdDist r F₂) E δ
  | 0, i₀, _, _, _, _, _, _ => Fin.elim0 i₀
  | r + 1, i₀, F₁, F₂, E, δ, hagree, hdp0 => by
      cases i₀ using Fin.cases with
      | zero =>
          have htail : (fun i : Fin r => F₁ i.succ) = (fun i : Fin r => F₂ i.succ) :=
            funext fun i => hagree i.succ (Fin.succ_ne_zero i)
          dsimp only [finVecProdDist]
          rw [htail]
          exact isApproxDPPair_bind hdp0 _
      | succ j =>
          have h0 : F₁ 0 = F₂ 0 := hagree 0 (Fin.succ_ne_zero j).symm
          dsimp only [finVecProdDist]
          rw [h0]
          refine isApproxDPPair_bind_left (F₂ 0) _ _ fun a => isApproxDPPair_map ?_ (consFin a)
          exact finVecProdDist_coord_dp j (fun i => F₁ i.succ) (fun i => F₂ i.succ)
            (fun i hi => hagree i.succ (fun heq => hi (Fin.succ_inj.mp heq))) hdp0

/-- Single-coordinate `(E, δ)`-DP kernel composed over `finVecProdDist` preserves `(E, δ)`-DP. -/
theorem finVecProdDist_coord_kernel_dp {α β : Type} :
    ∀ {r : Nat} (i₀ : Fin r) (F₁ F₂ : Fin r → FinDist α) (K : (Fin r → α) → FinDist β)
      {E δ : ℚ},
      (∀ i : Fin r, i ≠ i₀ → F₁ i = F₂ i) →
      (∀ u v : Fin r → α, (∀ i : Fin r, i ≠ i₀ → u i = v i) → IsApproxDPPair (K u) (K v) E δ) →
      IsApproxDPPair (finDistBind (finVecProdDist r F₁) K)
        (finDistBind (finVecProdDist r F₂) K) E δ
  | 0, i₀, _, _, _, _, _, _, _ => Fin.elim0 i₀
  | r + 1, i₀, F₁, F₂, K, E, δ, hagree, hK => fun P => by
      cases i₀ using Fin.cases with
      | zero =>
          have htail : (fun i : Fin r => F₁ i.succ) = (fun i : Fin r => F₂ i.succ) :=
            funext fun i => hagree i.succ (Fin.succ_ne_zero i)
          let R := finVecProdDist r (fun i => F₂ i.succ)
          have hLHS : (finDistBind (finVecProdDist (r + 1) F₁) K).prob P =
              R.expect fun v => (F₁ 0).expect fun a => (K (consFin a v)).prob P := by
            rw [finDistProb_bind]; dsimp only [finVecProdDist]; rw [finDistExpect_bind]
            rw [finDist_expect_congr (F₁ 0) fun a => by rw [finDistExpect_map, htail]]
            exact finDist_expect_comm (F₁ 0) R _
          have hRHS : (finDistBind (finVecProdDist (r + 1) F₂) K).prob P =
              R.expect fun v => (F₂ 0).expect fun a => (K (consFin a v)).prob P := by
            rw [finDistProb_bind]; dsimp only [finVecProdDist]; rw [finDistExpect_bind]
            rw [finDist_expect_congr (F₂ 0) fun a => by rw [finDistExpect_map]]
            exact finDist_expect_comm (F₂ 0) R _
          rw [hLHS, hRHS]
          have hv : ∀ v : Fin r → α, (F₁ 0).expect (fun a => (K (consFin a v)).prob P) ≤
              E * (F₂ 0).expect (fun a => (K (consFin a v)).prob P) + δ := fun v => by
            have hck := isApproxDPPair_const_kernel (F₁ 0) (F₂ 0) (fun a => K (consFin a v))
              (fun a₁ a₂ => hK (consFin a₁ v) (consFin a₂ v) fun i hi => by
                cases i using Fin.cases with | zero => exact absurd rfl hi | succ k => rfl) P
            simpa only [finDistProb_bind] using hck
          calc R.expect (fun v => (F₁ 0).expect fun a => (K (consFin a v)).prob P)
              ≤ R.expect (fun v => E * (F₂ 0).expect (fun a => (K (consFin a v)).prob P) + δ) :=
                R.expect_le_expect fun p _ => hv p.1
            _ = E * R.expect (fun v => (F₂ 0).expect fun a => (K (consFin a v)).prob P) + δ := by
                rw [R.expect_add, R.expect_smul, R.expect_const]
      | succ j =>
          have h0 : F₁ 0 = F₂ 0 := hagree 0 (Fin.succ_ne_zero j).symm
          have hex : ∀ (F : Fin (r + 1) → FinDist α), (finDistBind (finVecProdDist (r + 1) F) K).prob P =
              (F 0).expect fun a =>
                (finDistBind (finVecProdDist r fun i => F i.succ) (fun v => K (consFin a v))).prob P := fun F => by
            rw [finDistProb_bind]; dsimp only [finVecProdDist]; rw [finDistExpect_bind]
            refine finDist_expect_congr (F 0) fun a => by rw [finDistExpect_map, finDistProb_bind]
          rw [hex F₁, hex F₂, h0]
          have ha : ∀ a : α, IsApproxDPPair
              (finDistBind (finVecProdDist r fun i => F₁ i.succ) (fun v => K (consFin a v)))
              (finDistBind (finVecProdDist r fun i => F₂ i.succ) (fun v => K (consFin a v))) E δ :=
            fun a => finVecProdDist_coord_kernel_dp j (fun i => F₁ i.succ) (fun i => F₂ i.succ)
              (fun v => K (consFin a v))
              (fun i hi => hagree i.succ (fun heq => hi (Fin.succ_inj.mp heq)))
              (fun u v huv => hK (consFin a u) (consFin a v) fun i hi => by
                cases i using Fin.cases with
                | zero => rfl
                | succ k => exact huv k (fun heq => hi (congrArg Fin.succ heq)))
          calc (F₂ 0).expect (fun a =>
                  (finDistBind (finVecProdDist r fun i => F₁ i.succ)
                    (fun v => K (consFin a v))).prob P)
              ≤ (F₂ 0).expect (fun a => E * (finDistBind (finVecProdDist r fun i => F₂ i.succ)
                  (fun v => K (consFin a v))).prob P + δ) :=
                (F₂ 0).expect_le_expect fun p _ => ha p.1 P
            _ = E * (F₂ 0).expect (fun a =>
                  (finDistBind (finVecProdDist r fun i => F₂ i.succ)
                    (fun v => K (consFin a v))).prob P) + δ := by
                rw [(F₂ 0).expect_add, (F₂ 0).expect_smul, (F₂ 0).expect_const]

/-- Split a concatenated batch of `r * m` elements into `r` disjoint `m`-batches. -/
def splitBatch (r m : Nat) {α : Type} (S : Fin (r * m) → α) : Fin r → (Fin m → α) :=
  fun i j => S ⟨i.val * m + j.val, by
    have hi : i.val + 1 ≤ r := i.isLt
    have hmul : (i.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m hi
    rw [Nat.succ_mul] at hmul
    omega⟩

private theorem fin_div_lt {r m : Nat} (hm : 0 < m) (idx : Fin (r * m)) : idx.val / m < r :=
  (Nat.div_lt_iff_lt_mul hm).mpr idx.isLt

private theorem fin_div_mod_eq {k m : Nat} (idx : Fin (k * m)) :
    (idx.val / m) * m + idx.val % m = idx.val := by
  rw [Nat.mul_comm (idx.val / m) m]; exact Nat.div_add_mod idx.val m

private theorem splitBatch_adj {r m : Nat} {α : Type} (hm : 1 ≤ m) (_hr : 1 ≤ r)
    (idx₀ : Fin (r * m)) (S S' : Fin (r * m) → α)
    (hS : ∀ idx : Fin (r * m), idx ≠ idx₀ → S idx = S' idx) :
    let i₀ : Fin r := ⟨idx₀.val / m, fin_div_lt (by omega) idx₀⟩
    ∀ i : Fin r, i ≠ i₀ → splitBatch r m S i = splitBatch r m S' i := by
  intro i₀ i hi
  funext j
  apply hS
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only at hval
  have hq : (i.val * m + j.val) / m = i.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  exact hi (Fin.ext (by rw [← hq, hval]))

private theorem sampleBatch_splitBatch_expect {X : Type} (P : FinDist X) (c : X → Bool) :
    ∀ (r m : Nat) (F : (Fin r → (Fin m → X × Bool)) → ℚ),
      (sampleBatch P c (r * m)).expect (fun S => F (splitBatch r m S)) =
        (finVecProdDist r (fun _ => sampleBatch P c m)).expect F
  | 0, m, F => by
      let G : (Fin (0 * m) → X × Bool) → ℚ := fun S => F (splitBatch 0 m S)
      have hrhs : (finVecProdDist 0 (fun _ => sampleBatch P c m)).expect F = F Fin.elim0 := by
        simp [finVecProdDist, FinDist.expect, FinDist.pure]
      have hcast := sampleBatch_cast_expect P c (Nat.zero_mul m).symm G
      rw [hrhs]; change (sampleBatch P c (0 * m)).expect G = F Fin.elim0; rw [← hcast]
      dsimp only [sampleBatch, FinDist.expect, FinDist.pure, G]
      simp only [ratSum_cons, ratSum_nil, add_zero, one_mul]
      congr 1; funext i; exact Fin.elim0 i
  | r + 1, m, F => by
      have hm : r * m + m = (r + 1) * m := (Nat.succ_mul r m).symm
      rw [← sampleBatch_cast_expect P c hm (fun S => F (splitBatch (r + 1) m S)),
        sampleBatch_add_right P c (r * m) m]
      dsimp only [finVecProdDist]; rw [finDistExpect_bind]
      refine finDist_expect_congr (sampleBatch P c m) fun v₁ => ?_
      rw [finDistExpect_map, ← sampleBatch_splitBatch_expect P c r m (fun rest => F (consFin v₁ rest))]
      refine finDist_expect_congr (sampleBatch P c (r * m)) fun v₂ => ?_
      have hsb : splitBatch (r + 1) m (fun i =>
            mergeVecRight v₁ v₂ ⟨i.val, by omega⟩) = consFin v₁ (splitBatch r m v₂) := by
        funext i j; cases i using Fin.cases with
        | zero => dsimp only [splitBatch, consFin, mergeVecRight]; simp [j.isLt]
        | succ k =>
            dsimp only [splitBatch, consFin, mergeVecRight]
            have hge : ¬ (k.succ.val * m + j.val < m) := by
              have hm1 : m ≤ k.succ.val * m := Nat.le_mul_of_pos_left m (Nat.succ_pos k.val)
              omega
            simp only [hge, ↓reduceDIte]; congr 1; apply Fin.ext; simp [Nat.succ_mul]; omega
      rw [hsb]

private theorem finDistBind_finVecProdDist {α β : Type} :
    ∀ (r : Nat) (G : Fin r → FinDist α) (K : α → FinDist β) (F : (Fin r → β) → ℚ),
      (finDistBind (finVecProdDist r G) (fun v => finVecProdDist r fun i => K (v i))).expect F =
        (finVecProdDist r fun i => finDistBind (G i) K).expect F
  | 0, G, K, F => by dsimp only [finVecProdDist, finDistBind, FinDist.expect, FinDist.pure]; simp
  | r + 1, G, K, F => by
      rw [finDistExpect_bind]; dsimp only [finVecProdDist]; rw [finDistExpect_bind, finDistExpect_bind]
      have hr_arg : (finDistBind (G 0) (K ·)).expect (fun b₀ =>
            (finDistMap (consFin b₀) (finVecProdDist r fun i => finDistBind (G i.succ) K)).expect F) =
          (G 0).expect (fun a₀ => (K a₀).expect (fun b₀ =>
            (finVecProdDist r fun i => finDistBind (G i.succ) K).expect fun u => F (consFin b₀ u))) := by
        rw [finDistExpect_bind]
        exact finDist_expect_congr (G 0) fun a₀ =>
          finDist_expect_congr (K a₀) fun b₀ => finDistExpect_map _ _ _
      rw [hr_arg]
      refine finDist_expect_congr (G 0) fun a₀ => ?_
      rw [finDistExpect_map]
      have harg : (finVecProdDist r fun i => G i.succ).expect (fun v =>
            (finDistBind (consFin a₀ v |> fun u => K (u 0)) fun b₀ =>
              finDistMap (consFin b₀) (finVecProdDist r fun i => K ((consFin a₀ v) i.succ))).expect F) =
          (finVecProdDist r fun i => G i.succ).expect (fun v =>
            (K a₀).expect fun b₀ => (finDistMap (consFin b₀)
              (finVecProdDist r fun i => K (v i))).expect F) :=
        finDist_expect_congr _ fun v => by rw [finDistExpect_bind]; rfl
      rw [harg, finDist_expect_comm (finVecProdDist r fun i => G i.succ) (K a₀)]
      refine finDist_expect_congr (K a₀) fun b₀ => ?_
      have hmap : (finVecProdDist r fun i => G i.succ).expect (fun v =>
            (finDistMap (consFin b₀) (finVecProdDist r fun i => K (v i))).expect F) =
          (finDistBind (finVecProdDist r fun i => G i.succ)
            (fun v => finVecProdDist r fun i => K (v i))).expect (fun u => F (consFin b₀ u)) := by
        rw [finDistExpect_bind]
        exact finDist_expect_congr _ fun v => finDistExpect_map _ _ _
      rw [hmap, finDistBind_finVecProdDist r (fun i => G i.succ) K (fun u => F (consFin b₀ u))]

private theorem iid_any_hit_ge {α : Type} (D : FinDist α) (E : α → Bool)
    {p : ℚ} (hp0 : 0 ≤ p) (hp : p ≤ D.prob E) :
    ∀ m : Nat,
      1 - 1 / (1 + (m : ℚ) * p) ≤
        (finVecProdDist m (fun _ => D)).prob (fun v => (List.finRange m).any fun i => E (v i))
  | 0 => by
      have h0 := (finDistProb_bounds (finVecProdDist 0 fun _ => D)
        (fun v => (List.finRange 0).any fun i => E (v i))).1
      simpa using h0
  | m + 1 => by
      have hp1 : p ≤ 1 := le_trans hp (finDistProb_bounds D E).2
      have hmiss : ∀ k : Nat,
          (finVecProdDist k (fun _ => D)).prob
            (fun v => !((List.finRange k).any fun i => E (v i))) ≤ (1 - p) ^ k := fun k => by
        induction k with
        | zero => simp [finVecProdDist, FinDist.prob, FinDist.expect, FinDist.pure]
        | succ k ihk =>
            dsimp only [FinDist.prob, finVecProdDist]
            rw [finDistExpect_bind]
            have hpt : ∀ a : α, (finDistMap (consFin a) (finVecProdDist k fun _ => D)).expect
                (fun v => if !((List.finRange (k + 1)).any fun i => E (v i)) then (1 : ℚ) else 0) =
                if E a then 0 else (finVecProdDist k fun _ => D).prob
                  (fun v => !((List.finRange k).any fun i => E (v i))) := fun a => by
              rw [finDistExpect_map]
              by_cases ha : E a = true
              · simp only [ha, ↓reduceIte]
                have hz : (finVecProdDist k fun _ => D).expect (fun v =>
                    if !((List.finRange (k + 1)).any fun i => E (consFin a v i)) then (1 : ℚ) else 0) =
                    (finVecProdDist k fun _ => D).expect (fun _ => 0) :=
                  finDist_expect_congr _ fun v => by
                    rw [List.finRange_succ, List.any_cons]; simp [consFin, ha]
                rw [hz, FinDist.expect_const]
              · simp only [ha, Bool.false_eq_true, ↓reduceIte, FinDist.prob]
                refine finDist_expect_congr _ fun v => ?_
                rw [List.finRange_succ, List.any_cons, List.any_map]
                simp [consFin, ha, Function.comp_def]
            rw [show (fun a => (finDistMap (consFin a) _).expect _) = _ from funext hpt]
            have hEc : D.prob (fun x => !E x) ≤ 1 - p := by
              have hadd : D.prob E + D.prob (fun x => !E x) = 1 := by
                dsimp only [FinDist.prob]; rw [← D.expect_add]
                calc D.expect (fun x => (if E x then 1 else 0) + (if !E x then 1 else 0))
                    = D.expect (fun _ => (1 : ℚ)) := by
                      dsimp only [FinDist.expect]; exact ratSum_congr fun q _ => by cases E q.1 <;> simp
                  _ = 1 := D.expect_const 1
              linarith
            have heq_ex : D.expect (fun x => if E x then (0 : ℚ) else
                  (finVecProdDist k fun _ => D).prob
                    (fun v => !((List.finRange k).any fun i => E (v i)))) =
                D.prob (fun x => !E x) * (finVecProdDist k fun _ => D).prob
                  (fun v => !((List.finRange k).any fun i => E (v i))) := by
              dsimp only [FinDist.prob]; rw [mul_comm, ← D.expect_smul]
              exact finDist_expect_congr D fun x => by by_cases hE : E x = true <;> simp [hE]
            rw [heq_ex]
            have h1p : 0 ≤ 1 - p := by linarith
            calc D.prob (fun x => !E x) * _ ≤ (1 - p) * (1 - p) ^ k :=
                  mul_le_mul hEc ihk (finDistProb_bounds _ _).1 h1p
              _ = (1 - p) ^ (k + 1) := by rw [pow_succ']
      have hcompl : (finVecProdDist (m + 1) (fun _ => D)).prob
            (fun v => (List.finRange (m + 1)).any fun i => E (v i)) +
          (finVecProdDist (m + 1) (fun _ => D)).prob
            (fun v => !((List.finRange (m + 1)).any fun i => E (v i))) = 1 := by
        dsimp only [FinDist.prob]; rw [← FinDist.expect_add]
        have h1 : (finVecProdDist (m + 1) (fun _ => D)).expect (fun v =>
              (if (List.finRange (m + 1)).any (fun i => E (v i)) then (1 : ℚ) else 0) +
              (if !((List.finRange (m + 1)).any fun i => E (v i)) then 1 else 0)) =
            (finVecProdDist (m + 1) (fun _ => D)).expect (fun _ => 1) := by
          dsimp only [FinDist.expect]
          exact ratSum_congr fun q _ => by cases (List.finRange (m + 1)).any _ <;> simp
        rw [h1, FinDist.expect_const]
      have hden : 0 < 1 + ((m + 1 : Nat) : ℚ) * p := by
        have hm0 : (0 : ℚ) ≤ ((m + 1 : Nat) : ℚ) := Nat.cast_nonneg _
        linarith [mul_nonneg hm0 hp0]
      have hpow_le : (1 - p) ^ (m + 1) ≤ 1 / (1 + ((m + 1 : Nat) : ℚ) * p) :=
        (le_div_iff₀ hden).mpr (bernoulli_mul_le_one hp0 hp1 (m + 1))
      linarith [hmiss (m + 1)]

private theorem finDist_var_indicator_le {α : Type} (D : FinDist α) (E : α → Bool) :
    D.expect (fun a => ((if E a then (1 : ℚ) else 0) - D.prob E) ^ 2) ≤ 1 / 4 := by
  let p := D.prob E
  have hsq : D.expect (fun a => ((if E a then (1 : ℚ) else 0) - p) ^ 2) = p - p ^ 2 := by
    have hpt : (fun a : α => ((if E a then (1 : ℚ) else 0) - p) ^ 2) =
        fun a => (1 - 2 * p) * (if E a then (1 : ℚ) else 0) + p ^ 2 := funext fun a => by
      cases E a
      · simp
      · simp only [↓reduceIte, mul_one]; ring
    rw [hpt, D.expect_add, D.expect_smul, D.expect_const]
    change (1 - 2 * p) * p + p ^ 2 = p - p ^ 2
    ring
  rw [hsq]
  nlinarith [sq_nonneg (p - 1 / 2)]

private theorem finVecProdDist_sum_var {α : Type} :
    ∀ (r : Nat) (F : Fin r → FinDist α) (f : Fin r → α → ℚ),
      (finVecProdDist r F).expect (fun v =>
        (ratSum (List.finRange r) (fun i => f i (v i) - (F i).expect (f i))) ^ 2) =
      ratSum (List.finRange r) (fun i =>
        (F i).expect (fun a => (f i a - (F i).expect (f i)) ^ 2))
  | 0, _, _ => by
      simp [finVecProdDist, FinDist.expect, FinDist.pure]
  | r + 1, F, f => by
      let g : (i : Fin (r + 1)) → α → ℚ := fun i a => f i a - (F i).expect (f i)
      let R := finVecProdDist r (fun i => F i.succ)
      have hsplit : ∀ v : Fin (r + 1) → α,
          (ratSum (List.finRange (r + 1)) (fun i => g i (v i))) ^ 2 =
            g 0 (v 0) ^ 2 + (2 * g 0 (v 0) * ratSum (List.finRange r) (fun j => g j.succ (v j.succ)) +
            (ratSum (List.finRange r) (fun j => g j.succ (v j.succ))) ^ 2) := fun v => by
        rw [ratSum_finRange_succ]; ring
      dsimp only [finVecProdDist]
      rw [finDistExpect_bind]
      have hzero_mean : (F 0).expect (g 0) = 0 := by
        have hs : (F 0).expect (g 0) = (F 0).expect (fun a => f 0 a + (-(F 0).expect (f 0))) :=
          finDist_expect_congr (F 0) fun a => sub_eq_add_neg _ _
        rw [hs, (F 0).expect_add, (F 0).expect_const]; ring
      have houter : ∀ a : α, (finDistMap (consFin a) R).expect (fun v =>
            (ratSum (List.finRange (r + 1)) (fun i => g i (v i))) ^ 2) =
          g 0 a ^ 2 + 2 * g 0 a * R.expect (fun w => ratSum (List.finRange r) fun j => g j.succ (w j)) +
          R.expect (fun w => (ratSum (List.finRange r) fun j => g j.succ (w j)) ^ 2) := fun a => by
        rw [finDistExpect_map]
        have heq : R.expect (fun w =>
              (ratSum (List.finRange (r + 1)) (fun i => g i (consFin a w i))) ^ 2) =
            R.expect (fun w => g 0 a ^ 2 +
              (2 * g 0 a * ratSum (List.finRange r) (fun j => g j.succ (w j)) +
              (ratSum (List.finRange r) (fun j => g j.succ (w j))) ^ 2)) :=
          finDist_expect_congr R fun w => by simpa [consFin] using hsplit (consFin a w)
        rw [heq, R.expect_add, R.expect_add, R.expect_const, R.expect_smul]
        ring
      have hcon : (F 0).expect (fun a => (finDistMap (consFin a) R).expect fun v =>
            (ratSum (List.finRange (r + 1)) (fun i => g i (v i))) ^ 2) =
          (F 0).expect (fun a => g 0 a ^ 2) +
            (2 * R.expect (fun w => ratSum (List.finRange r) fun j => g j.succ (w j))) *
              (F 0).expect (g 0) +
            R.expect (fun w => (ratSum (List.finRange r) fun j => g j.succ (w j)) ^ 2) := by
        rw [show (fun a => (finDistMap (consFin a) R).expect _) = _ from funext houter]
        rw [(F 0).expect_add, (F 0).expect_add, (F 0).expect_const]
        have hsm : (F 0).expect (fun a => 2 * g 0 a *
              R.expect (fun w => ratSum (List.finRange r) fun j => g j.succ (w j))) =
            (2 * R.expect (fun w => ratSum (List.finRange r) fun j => g j.succ (w j))) *
              (F 0).expect (g 0) := by
          rw [← (F 0).expect_smul]
          exact finDist_expect_congr (F 0) fun a => by ring
        rw [hsm]
      rw [hcon, hzero_mean, mul_zero, add_zero, ratSum_finRange_succ]
      congr 1
      exact finVecProdDist_sum_var r (fun i => F i.succ) (fun i => f i.succ)

/-- Pure `ℚ` Chebyshev concentration for i.i.d. `{0, 1}` indicators under `finVecProdDist`. -/
theorem iid_sum_chebyshev {α : Type} (D : FinDist α) (E : α → Bool) (r : Nat) (t : ℚ) (ht : 0 < t) :
    t ^ 2 * (finVecProdDist r (fun _ => D)).prob (fun v =>
      decide (t ≤ |((List.finRange r).filter fun i => E (v i)).length - (r : ℚ) * D.prob E|)) ≤
      (r : ℚ) / 4 := by
  let S : (Fin r → α) → ℚ := fun v => ratSum (List.finRange r) fun i => if E (v i) then 1 else 0
  have hS_eq : ∀ v : Fin r → α,
      (((List.finRange r).filter fun i => E (v i)).length : ℚ) = S v := fun v => by
    have hs : ∀ (k : Nat) (u : Fin k → α),
        (((List.finRange k).filter fun i => E (u i)).length : ℚ) =
          ratSum (List.finRange k) fun i => if E (u i) then (1 : ℚ) else 0 := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro u
          rw [List.finRange_succ, List.filter_cons, ratSum_cons]
          have ih' := ih (fun j => u j.succ)
          cases hv : E (u 0)
          · simp only [hv, Bool.false_eq_true, ↓reduceIte, List.filter_map, List.length_map,
              ratSum_map, zero_add]
            simpa [Function.comp_def] using ih'
          · simp only [hv, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one,
              List.filter_map, List.length_map, ratSum_map]
            have he := congrArg (1 + ·) ih'
            simpa [Function.comp_def, add_comm] using he
    exact hs r v
  have hmean : ∀ v : Fin r → α,
      S v - (r : ℚ) * D.prob E =
        ratSum (List.finRange r) (fun i => (if E (v i) then (1 : ℚ) else 0) - D.prob E) := fun v => by
    rw [ratSum_sub, ratSum_const, List.length_finRange, mul_comm]
  let V : (Fin r → α) → ℚ := fun v => (S v - (r : ℚ) * D.prob E) ^ 2
  have hmarkov := (finVecProdDist r (fun _ => D)).markov_le V (t ^ 2) (fun _ _ => sq_nonneg _)
  have hprob : (finVecProdDist r (fun _ => D)).prob
        (fun v => decide (t ≤ |((List.finRange r).filter fun i => E (v i)).length - (r : ℚ) * D.prob E|)) ≤
      (finVecProdDist r (fun _ => D)).prob (fun v => decide (t ^ 2 ≤ V v)) := by
    refine (finVecProdDist r (fun _ => D)).expect_le_expect fun p _ => ?_
    by_cases h1 : t ≤ |(((List.finRange r).filter fun i => E (p.1 i)).length : ℚ) - (r : ℚ) * D.prob E|
    · have h1' := h1; rw [hS_eq p.1] at h1'
      have hsq : t ^ 2 ≤ V p.1 := by
        have habs : t ^ 2 ≤ |S p.1 - (r : ℚ) * D.prob E| ^ 2 := by nlinarith [ht]
        rwa [sq_abs] at habs
      simp [h1, hsq]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ite_one_zero_nonneg _
  have hvar : (finVecProdDist r (fun _ => D)).expect V ≤ (r : ℚ) / 4 := by
    have hV_eq : (finVecProdDist r (fun _ => D)).expect V =
        ratSum (List.finRange r) (fun _ =>
          D.expect fun a => ((if E a then (1 : ℚ) else 0) - D.prob E) ^ 2) := by
      have hev := finVecProdDist_sum_var r (fun _ => D) (fun _ a => if E a then 1 else 0)
      calc (finVecProdDist r (fun _ => D)).expect V
          = (finVecProdDist r (fun _ => D)).expect (fun v =>
              (ratSum (List.finRange r) (fun i =>
                (if E (v i) then (1 : ℚ) else 0) - D.prob E)) ^ 2) :=
            finDist_expect_congr _ fun v => by rw [← hmean v]
        _ = _ := hev
    rw [hV_eq]
    calc ratSum (List.finRange r) (fun _ =>
            D.expect fun a => ((if E a then (1 : ℚ) else 0) - D.prob E) ^ 2)
        ≤ ratSum (List.finRange r) (fun _ => (1 / 4 : ℚ)) :=
          ratSum_le_ratSum fun _ _ => finDist_var_indicator_le D E
      _ = (r : ℚ) / 4 := by rw [ratSum_const, List.length_finRange]; ring
  calc t ^ 2 * (finVecProdDist r (fun _ => D)).prob (fun v =>
        decide (t ≤ |((List.finRange r).filter fun i => E (v i)).length - (r : ℚ) * D.prob E|))
      ≤ t ^ 2 * (finVecProdDist r (fun _ => D)).prob (fun v => decide (t ^ 2 ≤ V v)) :=
        mul_le_mul_of_nonneg_left hprob (sq_nonneg t)
    _ ≤ (finVecProdDist r (fun _ => D)).expect V := hmarkov
    _ ≤ (r : ℚ) / 4 := hvar

private theorem iid_hit_count_ge {α : Type} (D : FinDist α) (E : α → Bool)
    {μ₀ : ℚ} (hμ₀ : 0 < μ₀) (hμ : μ₀ ≤ D.prob E) (T_cap r : Nat)
    (hr1 : 1 ≤ r) (hr_ge : 2 * (T_cap : ℚ) / μ₀ + 3 / (μ₀ ^ 2) ≤ (r : ℚ)) :
    (2 / 3 : ℚ) ≤ (finVecProdDist r (fun _ => D)).prob (fun v =>
      decide (T_cap ≤ ((List.finRange r).filter fun i => E (v i)).length)) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr1
  have hμ_pos : 0 < D.prob E := lt_of_lt_of_le hμ₀ hμ
  have h2T : 2 * (T_cap : ℚ) ≤ (r : ℚ) * D.prob E := by
    have h1 : 2 * (T_cap : ℚ) / μ₀ ≤ (r : ℚ) := by linarith [(by positivity : 0 ≤ 3 / (μ₀ ^ 2))]
    have h2 : 2 * (T_cap : ℚ) ≤ (r : ℚ) * μ₀ := (div_le_iff₀ hμ₀).mp h1
    nlinarith
  have h3μ : 3 ≤ (r : ℚ) * (D.prob E) ^ 2 := by
    have h1 : 3 / (μ₀ ^ 2) ≤ (r : ℚ) := by linarith [(by positivity : 0 ≤ 2 * (T_cap : ℚ) / μ₀)]
    have h2 : 3 ≤ (r : ℚ) * μ₀ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hμ₀)).mp h1
    have hsq : μ₀ ^ 2 ≤ (D.prob E) ^ 2 := pow_le_pow_left₀ (le_of_lt hμ₀) hμ 2
    nlinarith
  let t : ℚ := (r : ℚ) * D.prob E / 2
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hcheb := iid_sum_chebyshev D E r t ht_pos
  have hbad_le : (finVecProdDist r (fun _ => D)).prob (fun v =>
        decide (((List.finRange r).filter fun i => E (v i)).length < T_cap)) ≤
      (finVecProdDist r (fun _ => D)).prob (fun v =>
        decide (t ≤ |((List.finRange r).filter fun i => E (v i)).length - (r : ℚ) * D.prob E|)) := by
    refine (finVecProdDist r (fun _ => D)).expect_le_expect fun p _ => ?_
    by_cases hlt : ((List.finRange r).filter fun i => E (p.1 i)).length < T_cap
    · have hltq : (((List.finRange r).filter fun i => E (p.1 i)).length : ℚ) < (T_cap : ℚ) := by
        exact_mod_cast hlt
      have ht_le : t ≤ (r : ℚ) * D.prob E -
          (((List.finRange r).filter fun i => E (p.1 i)).length : ℚ) := by
        dsimp only [t]; linarith
      have habs : t ≤ |(((List.finRange r).filter fun i => E (p.1 i)).length : ℚ) -
          (r : ℚ) * D.prob E| := by
        rw [abs_sub_comm]; exact le_trans ht_le (le_abs_self _)
      simp [hlt, habs]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ite_one_zero_nonneg _
  have ht2_ge : (3 / 4 : ℚ) * (r : ℚ) ≤ t ^ 2 := by
    dsimp only [t]
    calc (3 / 4 : ℚ) * (r : ℚ) = (r : ℚ) / 4 * 3 := by ring
      _ ≤ (r : ℚ) / 4 * ((r : ℚ) * (D.prob E) ^ 2) := by gcongr
      _ = ((r : ℚ) * D.prob E / 2) ^ 2 := by ring
  have hmiss_le : (finVecProdDist r (fun _ => D)).prob (fun v =>
        decide (((List.finRange r).filter fun i => E (v i)).length < T_cap)) ≤ 1 / 3 := by
    have h1 : (3 / 4 : ℚ) * (r : ℚ) * (finVecProdDist r (fun _ => D)).prob (fun v =>
          decide (((List.finRange r).filter fun i => E (v i)).length < T_cap)) ≤ (r : ℚ) / 4 :=
      calc (3 / 4 : ℚ) * (r : ℚ) * _ ≤ t ^ 2 * _ :=
            mul_le_mul_of_nonneg_right ht2_ge (finDistProb_bounds _ _).1
        _ ≤ t ^ 2 * _ := mul_le_mul_of_nonneg_left hbad_le (sq_nonneg t)
        _ ≤ (r : ℚ) / 4 := hcheb
    nlinarith
  have hcompl : (finVecProdDist r (fun _ => D)).prob (fun v =>
        decide (T_cap ≤ ((List.finRange r).filter fun i => E (v i)).length)) +
      (finVecProdDist r (fun _ => D)).prob (fun v =>
        decide (((List.finRange r).filter fun i => E (v i)).length < T_cap)) = 1 := by
    dsimp only [FinDist.prob]; rw [← FinDist.expect_add]
    calc (finVecProdDist r (fun _ => D)).expect (fun v =>
          (if decide (T_cap ≤ ((List.finRange r).filter fun i => E (v i)).length) then 1 else 0) +
          (if decide (((List.finRange r).filter fun i => E (v i)).length < T_cap) then 1 else 0))
        = (finVecProdDist r (fun _ => D)).expect (fun _ => (1 : ℚ)) := by
          dsimp only [FinDist.expect]
          exact ratSum_congr fun q _ => by
            by_cases hle : T_cap ≤ ((List.finRange r).filter fun i => E (q.1 i)).length
            · simp [hle, show ¬ ((List.finRange r).filter fun i => E (q.1 i)).length < T_cap by omega]
            · simp [hle, show ((List.finRange r).filter fun i => E (q.1 i)).length < T_cap by omega]
      _ = 1 := FinDist.expect_const _ 1
  linarith

/-- Step factor `stepEps E = 1 + min ((E - 1) / 4) (1 / 2)` satisfying `1 < stepEps E` and
`stepEps E ^ 2 ≤ E` for every `1 < E`. -/
def stepEps (E : ℚ) : ℚ :=
  1 + min ((E - 1) / 4) (1 / 2)

private theorem stepEps_bounds {E : ℚ} (hE : 1 < E) :
    1 < stepEps E ∧ stepEps E ^ 2 ≤ E := by
  let s := min ((E - 1) / 4) (1 / 2)
  have hs_pos : 0 < s := lt_min (by linarith) (by norm_num)
  have hs_le : s ≤ 1 / 2 := min_le_right _ _
  have hs_E : 4 * s ≤ E - 1 := by linarith [min_le_left ((E - 1) / 4) (1 / 2)]
  have h1 : 1 < stepEps E := by dsimp only [stepEps]; linarith
  have h2 : stepEps E ^ 2 ≤ E := by
    dsimp only [stepEps]
    change (1 + s) ^ 2 ≤ E
    have hs2 : s ^ 2 ≤ (1 / 2 : ℚ) * s := by nlinarith
    nlinarith
  exact ⟨h1, h2⟩

private theorem ratPow_bernoulli {b : ℚ} (hb : 1 ≤ b) :
    ∀ k : Nat, 1 + (k : ℚ) * (b - 1) ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := ratPow_bernoulli hb k
      have hb0 : 0 ≤ b := by linarith
      have hk : 0 ≤ (k : ℚ) * (b - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)
      calc 1 + ((k + 1 : Nat) : ℚ) * (b - 1)
          ≤ b * (1 + (k : ℚ) * (b - 1)) := by push_cast; nlinarith
        _ ≤ b * b ^ k := mul_le_mul_of_nonneg_left ih hb0
        _ = b ^ (k + 1) := by rw [pow_succ']

/-- Deduplicate hypothesis list modulo domain agreement `funEqBool dom`. -/
def dedupDom {X : Type} (dom : List X) : List (X → Bool) → List (X → Bool)
  | [] => []
  | h :: hs =>
      let rest := dedupDom dom hs
      if rest.any (fun h' => funEqBool dom h h') then rest else h :: rest

private theorem dedupDom_length_le {X : Type} (dom : List X) :
    ∀ l : List (X → Bool), (dedupDom dom l).length ≤ l.length
  | [] => le_refl 0
  | h :: hs => by
      dsimp only [dedupDom]
      split
      · exact le_trans (dedupDom_length_le dom hs) (Nat.le_succ _)
      · exact Nat.succ_le_succ (dedupDom_length_le dom hs)

private theorem dedupDom_subset {X : Type} (dom : List X) :
    ∀ {l : List (X → Bool)} {h : X → Bool}, h ∈ dedupDom dom l → h ∈ l
  | [], _, hm => by cases hm
  | a :: hs, h, hm => by
      dsimp only [dedupDom] at hm
      split at hm
      · exact List.mem_cons_of_mem a (dedupDom_subset dom hm)
      · rcases List.mem_cons.mp hm with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (dedupDom_subset dom htl)

private theorem dedupDom_mem_of_mem {X : Type} (dom : List X) (hdom : ∀ x : X, x ∈ dom) :
    ∀ {l : List (X → Bool)} {h : X → Bool}, h ∈ l → h ∈ dedupDom dom l
  | [], _, hm => by cases hm
  | a :: hs, h, hm => by
      dsimp only [dedupDom]
      rcases List.mem_cons.mp hm with rfl | htl
      · by_cases hany : (dedupDom dom hs).any (fun h' => funEqBool dom h h') = true
        · simp only [hany, ↓reduceIte]
          obtain ⟨h', hh'm, hfeq⟩ := List.any_eq_true.mp hany
          have heq : h = h' := funext fun x => beq_iff_eq.mp (List.all_eq_true.mp hfeq x (hdom x))
          rwa [heq]
        · simp only [hany, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_cons_self
      · have ih := dedupDom_mem_of_mem dom hdom htl
        split
        · exact ih
        · exact List.mem_cons_of_mem a ih

private theorem dedupDom_nodup {X : Type} (dom : List X) (hdom : ∀ x : X, x ∈ dom) :
    ∀ l : List (X → Bool), (dedupDom dom l).Nodup
  | [] => List.nodup_nil
  | a :: hs => by
      dsimp only [dedupDom]
      have ih := dedupDom_nodup dom hdom hs
      by_cases hany : (dedupDom dom hs).any (fun h' => funEqBool dom a h') = true
      · simp only [hany, ↓reduceIte]; exact ih
      · simp only [hany, Bool.false_eq_true, ↓reduceIte]
        rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, ih⟩
        have hf : funEqBool dom a a = true := funEqBool_refl dom a
        have ht := List.any_eq_true.mpr ⟨a, hmem, hf⟩
        exact hany ht

/-- Domain-checked multiplicity of `h` in a hypothesis vector `hs : Fin r → (X → Bool)`. -/
def cntDom {X : Type} (dom : List X) {r : Nat} (hs : Fin r → (X → Bool)) (h : X → Bool) : Nat :=
  ((List.finRange r).filter fun i => funEqBool dom (hs i) h).length

private theorem list_filter_nodup_adj_le {α : Type} (i₀ : α) (p p' : α → Bool)
    (hagree : ∀ i : α, i ≠ i₀ → p i = p' i) :
    ∀ {l : List α}, l.Nodup →
      (l.filter p).length ≤ (l.filter p').length + if p i₀ then 1 else 0
  | [], _ => by simp
  | a :: l, hnd => by
      obtain ⟨ha_not, htl⟩ := List.nodup_cons.mp hnd
      by_cases ha : a = i₀
      · subst ha
        have heq : l.filter p = l.filter p' :=
          List.filter_congr fun x hx => hagree x (fun h => ha_not (h ▸ hx))
        simp only [List.filter_cons, heq]
        cases p a <;> cases p' a <;> simp
      · have hpa : p a = p' a := hagree a ha
        have ih := list_filter_nodup_adj_le i₀ p p' hagree htl
        simp only [List.filter_cons, hpa]
        cases p' a
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.length_cons]; omega

private theorem cntDom_adj_le {X : Type} (dom : List X) {r : Nat} (i₀ : Fin r)
    (hs hs' : Fin r → (X → Bool)) (hagree : ∀ i : Fin r, i ≠ i₀ → hs i = hs' i)
    (h : X → Bool) :
    cntDom dom hs h ≤ cntDom dom hs' h + if funEqBool dom (hs i₀) h then 1 else 0 :=
  list_filter_nodup_adj_le i₀ _ _ (fun i hi => by rw [hagree i hi]) (List.nodup_finRange r)

private theorem nodup_split_erase {α : Type} {l : List α} {a : α} (hnd : l.Nodup) (ha : a ∈ l) :
    ∃ (l' : List α) (_f_eq : ∀ f : α → ℚ, ratSum l f = f a + ratSum l' f),
      l'.Nodup ∧ ∀ b, b ∈ l → b ≠ a → b ∈ l' := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
  have h1 := List.nodup_append.mp hnd
  have h2 := List.nodup_cons.mp h1.2.1
  refine ⟨p ++ q, fun f => by rw [ratSum_append, ratSum_cons, ratSum_append]; ring,
    List.nodup_append.mpr ⟨h1.1, h2.2, fun x hx y hy heq => h1.2.2 x hx y (List.mem_cons_of_mem a hy) heq⟩,
    fun b hb hne => ?_⟩
  rcases List.mem_append.mp hb with hp | hq
  · exact List.mem_append.mpr (Or.inl hp)
  · rcases List.mem_cons.mp hq with rfl | hqt
    · exact absurd rfl hne
    · exact List.mem_append.mpr (Or.inr hqt)

private theorem ratSum_nodup_subset_le {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
      ∀ (f₁ f₂ : α → ℚ), (∀ a, 0 ≤ f₁ a) → (∀ a, 0 ≤ f₂ a) →
      (∀ a ∈ l₁, f₁ a ≤ f₂ a ∧ (f₁ a = 0 ∨ a ∈ l₂)) → ratSum l₁ f₁ ≤ ratSum l₂ f₂
  | [], l₂, _, _, _, f₂, _, hf2, _ => by
      simp only [ratSum_nil]; exact ratSum_nonneg fun a _ => hf2 a
  | a :: l₁, l₂, hnd1, hnd2, f₁, f₂, hf1, hf2, hsub => by
      obtain ⟨ha_not, htl1⟩ := List.nodup_cons.mp hnd1
      obtain ⟨hle, hmem⟩ := hsub a List.mem_cons_self
      rw [ratSum_cons]
      rcases hmem with hf0 | ha2
      · rw [hf0, zero_add]
        exact ratSum_nodup_subset_le htl1 hnd2 f₁ f₂ hf1 hf2 fun b hb =>
          hsub b (List.mem_cons_of_mem a hb)
      · obtain ⟨l', heq, hnd', hkeep⟩ := nodup_split_erase hnd2 ha2
        rw [heq f₂]
        have ih := ratSum_nodup_subset_le htl1 hnd' f₁ f₂ hf1 hf2 fun b hb => by
          have hb' := hsub b (List.mem_cons_of_mem a hb)
          exact ⟨hb'.1, hb'.2.elim Or.inl fun hm2 => Or.inr (hkeep b hm2 (fun h => ha_not (h ▸ hb)))⟩
        linarith

private theorem ratSum_nodup_split_one {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
      ∀ (x₀ : α) (f₁ f₂ : α → ℚ), (∀ a, 0 ≤ f₁ a) → (∀ a, 0 ≤ f₂ a) →
      (∀ a ∈ l₁, a ≠ x₀ → f₁ a ≤ f₂ a ∧ (f₁ a = 0 ∨ a ∈ l₂)) →
      (x₀ ∈ l₁ → f₁ x₀ ≤ f₂ x₀ + 1 ∧ (f₁ x₀ ≤ 1 ∨ x₀ ∈ l₂)) →
      ratSum l₁ f₁ ≤ ratSum l₂ f₂ + 1
  | [], l₂, _, _, _, _, f₂, _, hf2, _, _ => by
      simp only [ratSum_nil]; have := ratSum_nonneg (l := l₂) fun a _ => hf2 a; linarith
  | a :: l₁, l₂, hnd1, hnd2, x₀, f₁, f₂, hf1, hf2, hother, hx₀ => by
      obtain ⟨ha_not, htl1⟩ := List.nodup_cons.mp hnd1
      rw [ratSum_cons]
      by_cases hax : a = x₀
      · subst hax
        obtain ⟨hle, hmem⟩ := hx₀ List.mem_cons_self
        have htl_sub : ∀ b ∈ l₁, f₁ b ≤ f₂ b ∧ (f₁ b = 0 ∨ b ∈ l₂) := fun b hb =>
          hother b (List.mem_cons_of_mem a hb) (fun h => ha_not (h ▸ hb))
        rcases hmem with h1 | ha2
        · have htl := ratSum_nodup_subset_le htl1 hnd2 f₁ f₂ hf1 hf2 htl_sub
          have hnn : 0 ≤ ratSum l₂ f₂ := ratSum_nonneg fun b _ => hf2 b
          linarith
        · obtain ⟨l', heq, hnd', hkeep⟩ := nodup_split_erase hnd2 ha2
          rw [heq f₂]
          have htl := ratSum_nodup_subset_le htl1 hnd' f₁ f₂ hf1 hf2 fun b hb => by
            have hb' := htl_sub b hb
            exact ⟨hb'.1, hb'.2.elim Or.inl fun hm2 => Or.inr (hkeep b hm2 (fun h => ha_not (h ▸ hb)))⟩
          linarith
      · obtain ⟨hle, hmem⟩ := hother a List.mem_cons_self hax
        rcases hmem with hf0 | ha2
        · rw [hf0, zero_add]
          exact ratSum_nodup_split_one htl1 hnd2 x₀ f₁ f₂ hf1 hf2
            (fun b hb hne => hother b (List.mem_cons_of_mem a hb) hne)
            (fun hm => hx₀ (List.mem_cons_of_mem a hm))
        · obtain ⟨l', heq, hnd', hkeep⟩ := nodup_split_erase hnd2 ha2
          rw [heq f₂]
          have ih := ratSum_nodup_split_one htl1 hnd' x₀ f₁ f₂ hf1 hf2
            (fun b hb hne => by
              have ho := hother b (List.mem_cons_of_mem a hb) hne
              exact ⟨ho.1, ho.2.elim Or.inl fun hm2 => Or.inr (hkeep b hm2 (fun h => ha_not (h ▸ hb)))⟩)
            (fun hm => by
              obtain ⟨hx1, hx2⟩ := hx₀ (List.mem_cons_of_mem a hm)
              exact ⟨hx1, hx2.elim Or.inl fun hm2 => Or.inr (hkeep x₀ hm2 (Ne.symm hax))⟩)
          linarith

/-- Exponential-mechanism threshold weight `E_step ^ (min cnt T_cap - 2)` with `0` below `2`. -/
def cappedCandW (E_step : ℚ) (T_cap cnt : Nat) : ℚ :=
  if cnt < 2 then 0 else E_step ^ (min cnt T_cap - 2)

/-- Domain-size-independent `(E, δ)`-DP capped stable histogram (`BLM '20` / `KKMN '09`). -/
def cappedHistMech {X : Type} (dom : List X) (E_step : ℚ) (T_cap : Nat) (W_bot : ℚ)
    (hE : 1 < E_step) (hW : 1 ≤ W_bot) {r : Nat} (hs : Fin r → (X → Bool)) :
    FinDist (Option (X → Bool)) :=
  let cands := dedupDom dom ((List.finRange r).map hs)
  let w : (X → Bool) → ℚ := fun h => cappedCandW E_step T_cap (cntDom dom hs h)
  let Z : ℚ := W_bot + ratSum cands w
  { weights := (none, W_bot / Z) :: cands.map fun h => (some h, w h / Z)
    nonneg := fun p hp => by
      have hZ : 0 < Z := by
        have hs0 : 0 ≤ ratSum cands w := ratSum_nonneg fun h _ => by
          dsimp only [w, cappedCandW]; split <;> positivity
        dsimp only [Z]; linarith
      rcases List.mem_cons.mp hp with rfl | hm
      · exact div_nonneg (by linarith) (le_of_lt hZ)
      · obtain ⟨h, _, rfl⟩ := List.mem_map.mp hm
        have hw : 0 ≤ w h := by dsimp only [w, cappedCandW]; split <;> positivity
        exact div_nonneg hw (le_of_lt hZ)
    sum_eq_one := by
      have hZ : Z ≠ 0 := by
        have hs0 : 0 ≤ ratSum cands w := ratSum_nonneg fun h _ => by
          dsimp only [w, cappedCandW]; split <;> positivity
        dsimp only [Z]; linarith
      rw [ratSum_cons, ratSum_map]
      dsimp only
      have hdiv : ratSum cands (fun h => w h / Z) = ratSum cands w / Z := by
        simp only [div_eq_mul_inv]; exact (ratSum_mul_right cands Z⁻¹ w).symm
      rw [hdiv, ← add_div]
      exact div_self hZ }

/-- **`cappedHistMech_dp` (`(E_step^2, δ)`-DP without `|X|` dependence):**
Changing one hypothesis in `hs` preserves `(E_step^2, δ)`-DP whenever `1 / W_bot ≤ δ` and
`W_bot + 1 ≤ E_step * W_bot`. -/
theorem cappedHistMech_dp {X : Type} (dom : List X) (hdom : ∀ x : X, x ∈ dom)
    (E_step : ℚ) (T_cap : Nat) (W_bot δ : ℚ) (hE : 1 < E_step) (hW : 1 ≤ W_bot)
    (hW_δ : 1 / W_bot ≤ δ) (hW_step : W_bot + 1 ≤ E_step * W_bot) (hT : 2 ≤ T_cap)
    {r : Nat} (i₀ : Fin r) (hs hs' : Fin r → (X → Bool))
    (hagree : ∀ i : Fin r, i ≠ i₀ → hs i = hs' i) :
    IsApproxDPPair (cappedHistMech dom E_step T_cap W_bot hE hW hs)
      (cappedHistMech dom E_step T_cap W_bot hE hW hs') (E_step ^ 2) δ := by
  intro P
  let cands := dedupDom dom ((List.finRange r).map hs)
  let cands' := dedupDom dom ((List.finRange r).map hs')
  let w : (X → Bool) → ℚ := fun h => cappedCandW E_step T_cap (cntDom dom hs h)
  let w' : (X → Bool) → ℚ := fun h => cappedCandW E_step T_cap (cntDom dom hs' h)
  let Z : ℚ := W_bot + ratSum cands w
  let Z' : ℚ := W_bot + ratSum cands' w'
  have hE0 : 0 ≤ E_step := by linarith
  have hw_nn : ∀ h, 0 ≤ w h := fun h => by dsimp only [w, cappedCandW]; split <;> positivity
  have hw'_nn : ∀ h, 0 ≤ w' h := fun h => by dsimp only [w', cappedCandW]; split <;> positivity
  have hZ_ge : W_bot ≤ Z := by have := ratSum_nonneg (l := cands) fun h _ => hw_nn h; dsimp only [Z]; linarith
  have hZ'_ge : W_bot ≤ Z' := by have := ratSum_nonneg (l := cands') fun h _ => hw'_nn h; dsimp only [Z']; linarith
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by linarith) hZ_ge
  have hZ'_pos : 0 < Z' := lt_of_lt_of_le (by linarith) hZ'_ge
  have hnd : cands.Nodup := dedupDom_nodup dom hdom _
  have hnd' : cands'.Nodup := dedupDom_nodup dom hdom _
  have hmem_of_ge1 : ∀ (g g' : Fin r → (X → Bool)) (j₀ : Fin r),
      (∀ i, i ≠ j₀ → g i = g' i) → ∀ h : X → Bool,
      2 ≤ cntDom dom g h → h ∈ dedupDom dom ((List.finRange r).map g') := by
    intro g g' j₀ hg h h2
    have hflt : ((List.finRange r).filter fun i => funEqBool dom (g i) h).length ≥ 2 := h2
    have hex : ∃ i ∈ List.finRange r, i ≠ j₀ ∧ funEqBool dom (g i) h = true := by
      by_contra hnone
      push Not at hnone
      have hsub : ∀ i ∈ (List.finRange r).filter (fun i => funEqBool dom (g i) h), i = j₀ := by
        intro i hi
        obtain ⟨hm, hp⟩ := List.mem_filter.mp hi
        by_contra hne
        exact hnone i hm hne hp
      have hle : ((List.finRange r).filter fun i => funEqBool dom (g i) h).length ≤ 1 := by
        have hndf := (List.nodup_finRange r).filter (fun i => funEqBool dom (g i) h)
        cases hf : (List.finRange r).filter (fun i => funEqBool dom (g i) h) with
        | nil => simp
        | cons a tl =>
            cases tl with
            | nil => simp
            | cons b tl' =>
                have ha : a = j₀ := hsub a (by rw [hf]; exact List.mem_cons_self)
                have hb : b = j₀ := hsub b (by rw [hf]; exact List.mem_cons_of_mem a List.mem_cons_self)
                rw [hf] at hndf
                obtain ⟨hnot, _⟩ := List.nodup_cons.mp hndf
                exact absurd (ha.trans hb.symm) (fun heq => hnot (heq ▸ List.mem_cons_self))
      omega
    obtain ⟨i, hi, hij, hfeq⟩ := hex
    have hfeq' : funEqBool dom (g' i) h = true := by rwa [← hg i hij]
    have heq : g' i = h := funext fun x => beq_iff_eq.mp (List.all_eq_true.mp hfeq' x (hdom x))
    rw [← heq]; exact dedupDom_mem_of_mem dom hdom (List.mem_map.mpr ⟨i, hi, rfl⟩)
  have hstep_pt : ∀ (g g' : Fin r → (X → Bool)) (j₀ : Fin r), (∀ i, i ≠ j₀ → g i = g' i) → ∀ h : X → Bool,
      let wg := cappedCandW E_step T_cap (cntDom dom g h)
      let wg' := cappedCandW E_step T_cap (cntDom dom g' h)
      (h ≠ g j₀ → wg ≤ E_step * wg' ∧ (wg = 0 ∨ h ∈ dedupDom dom ((List.finRange r).map g'))) ∧
      (wg ≤ E_step * wg' + 1 ∧ (wg ≤ 1 ∨ h ∈ dedupDom dom ((List.finRange r).map g'))) := by
    intro g g' j₀ hg h wg wg'
    have hcnt := cntDom_adj_le dom j₀ g g' hg h
    have hfeq_iff : ∀ u v : X → Bool, funEqBool dom u v = true ↔ u = v := fun u v =>
      ⟨fun hf => funext fun x => beq_iff_eq.mp (List.all_eq_true.mp hf x (hdom x)),
       fun heq => heq ▸ funEqBool_refl dom u⟩
    have hpow_le : ∀ a b : Nat, 2 ≤ b → a ≤ b + 1 →
        cappedCandW E_step T_cap a ≤ E_step * cappedCandW E_step T_cap b := fun a b hb hab => by
      dsimp only [cappedCandW]
      by_cases ha2 : a < 2
      · have hnb : ¬ b < 2 := by omega
        simp only [ha2, ↓reduceIte, hnb]; positivity
      · have hnb : ¬ b < 2 := by omega
        simp only [ha2, Bool.false_eq_true, ↓reduceIte, hnb]
        have hmin : min a T_cap - 2 ≤ (min b T_cap - 2) + 1 := by omega
        calc E_step ^ (min a T_cap - 2)
            ≤ E_step ^ ((min b T_cap - 2) + 1) := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmin
              rw [hk, pow_add]; exact le_mul_of_one_le_right (pow_nonneg hE0 _) (one_le_pow₀ (le_of_lt hE))
          _ = E_step * E_step ^ (min b T_cap - 2) := by rw [pow_succ']
    constructor
    · intro hne
      have hfb : funEqBool dom (g j₀) h = false := by
        by_contra ht; exact hne ((hfeq_iff (g j₀) h).mp (Bool.eq_true_of_not_eq_false ht)).symm
      rw [hfb] at hcnt; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
      have hwg'_nn : 0 ≤ wg' := by dsimp only [wg', cappedCandW]; split <;> positivity
      by_cases ha2 : cntDom dom g h < 2
      · have hw0 : wg = 0 := by dsimp only [wg, cappedCandW]; simp [ha2]
        rw [hw0]; exact ⟨mul_nonneg hE0 hwg'_nn, Or.inl rfl⟩
      · have h2g : 2 ≤ cntDom dom g h := by omega
        have h2g' : 2 ≤ cntDom dom g' h := by omega
        exact ⟨hpow_le _ _ h2g' (by omega), Or.inr (hmem_of_ge1 g g' j₀ hg h h2g)⟩
    · have hwg'_nn : 0 ≤ wg' := by dsimp only [wg', cappedCandW]; split <;> positivity
      by_cases ha3 : cntDom dom g h ≤ 2
      · by_cases ha2 : cntDom dom g h < 2
        · have hw0 : wg = 0 := by dsimp only [wg, cappedCandW]; simp [ha2]
          rw [hw0]; exact ⟨by linarith [mul_nonneg hE0 hwg'_nn], Or.inl (by norm_num)⟩
        · have heq2 : cntDom dom g h = 2 := by omega
          have hw1 : wg = 1 := by
            simp only [wg, cappedCandW, heq2, Nat.not_lt.mpr (le_refl 2), ↓reduceIte,
              min_eq_left hT, Nat.sub_self, pow_zero]
          rw [hw1]; exact ⟨by linarith [mul_nonneg hE0 hwg'_nn], Or.inl (le_refl 1)⟩
      · have h2g : 2 ≤ cntDom dom g h := by omega
        have hstep1 : cntDom dom g h ≤ cntDom dom g' h + 1 := by
          by_cases hfb : funEqBool dom (g j₀) h = true
          · simp only [hfb, ↓reduceIte] at hcnt; omega
          · simp only [Bool.eq_false_iff.mpr hfb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt; omega
        have h2g' : 2 ≤ cntDom dom g' h := by omega
        exact ⟨by linarith [hpow_le _ _ h2g' hstep1], Or.inr (hmem_of_ge1 g g' j₀ hg h h2g)⟩
  have hsum_step : ∀ ind : (X → Bool) → ℚ, (∀ h, 0 ≤ ind h ∧ ind h ≤ 1) →
      ratSum cands (fun h => w h * ind h) ≤ E_step * ratSum cands' (fun h => w' h * ind h) + 1 :=
    fun ind hind => by
      have hm1 := ratSum_nodup_split_one hnd hnd' (hs i₀)
        (fun h => w h * ind h) (fun h => E_step * (w' h * ind h))
        (fun h => mul_nonneg (hw_nn h) (hind h).1)
        (fun h => mul_nonneg hE0 (mul_nonneg (hw'_nn h) (hind h).1))
        (fun h _ hne => by
          have hs1 := (hstep_pt hs hs' i₀ hagree h).1 hne
          refine ⟨by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs1.1 (hind h).1, ?_⟩
          rcases hs1.2 with h0 | hm
          · left; change cappedCandW E_step T_cap (cntDom dom hs h) * ind h = 0; rw [h0, zero_mul]
          · exact Or.inr hm)
        (fun _ => by
          have hs2 := (hstep_pt hs hs' i₀ hagree (hs i₀)).2
          refine ⟨?_, ?_⟩
          · have h1 := mul_le_mul_of_nonneg_right hs2.1 (hind (hs i₀)).1
            have h2 : (E_step * w' (hs i₀) + 1) * ind (hs i₀) ≤
                E_step * (w' (hs i₀) * ind (hs i₀)) + 1 := by nlinarith [(hind (hs i₀)).2]
            exact le_trans h1 h2
          · rcases hs2.2 with h1 | hm
            · exact Or.inl (by nlinarith [(hind (hs i₀)).1, (hind (hs i₀)).2])
            · exact Or.inr hm)
      rwa [← ratSum_mul_left cands' E_step] at hm1
  have hZ_sym : Z' ≤ E_step * Z := by
    have hs'_agree : ∀ i, i ≠ i₀ → hs' i = hs i := fun i hi => (hagree i hi).symm
    have hm_rev : ratSum cands' w' ≤ E_step * ratSum cands w + 1 := by
      have h1 := ratSum_nodup_split_one hnd' hnd (hs' i₀)
        w' (fun h => E_step * w h) hw'_nn (fun h => mul_nonneg hE0 (hw_nn h))
        (fun h _ hne => (hstep_pt hs' hs i₀ hs'_agree h).1 hne)
        (fun _ => (hstep_pt hs' hs i₀ hs'_agree (hs' i₀)).2)
      rwa [← ratSum_mul_left cands E_step] at h1
    dsimp only [Z, Z']
    linarith
  have hinv_le : 1 / Z ≤ E_step / Z' := by
    rw [div_le_div_iff₀ hZ_pos hZ'_pos, one_mul]
    exact hZ_sym
  let ind : (X → Bool) → ℚ := fun h => if P (some h) then 1 else 0
  have hind : ∀ h, 0 ≤ ind h ∧ ind h ≤ 1 := fun h => by
    dsimp only [ind]; cases P (some h) <;> simp
  have hprob1 : (cappedHistMech dom E_step T_cap W_bot hE hW hs).prob P =
      ((if P none then W_bot else 0) + ratSum cands (fun h => w h * ind h)) / Z := by
    dsimp only [FinDist.prob, FinDist.expect, cappedHistMech]
    rw [ratSum_cons, ratSum_map]
    dsimp only [ind]
    have hbot : W_bot / Z * (if P none = true then (1 : ℚ) else 0) =
        (if P none then W_bot else 0) / Z := by cases P none <;> simp
    have hsum_eq : ratSum cands (fun h => w h / Z * if P (some h) = true then 1 else 0) =
        ratSum cands (fun h => w h * (if P (some h) = true then 1 else 0)) / Z := by
      rw [div_eq_mul_inv, ratSum_mul_right _ Z⁻¹ _]
      exact ratSum_congr fun h _ => by ring
    rw [hbot, hsum_eq, add_div]
  have hprob2 : (cappedHistMech dom E_step T_cap W_bot hE hW hs').prob P =
      ((if P none then W_bot else 0) + ratSum cands' (fun h => w' h * ind h)) / Z' := by
    dsimp only [FinDist.prob, FinDist.expect, cappedHistMech]
    rw [ratSum_cons, ratSum_map]
    dsimp only [ind]
    have hbot : W_bot / Z' * (if P none = true then (1 : ℚ) else 0) =
        (if P none then W_bot else 0) / Z' := by cases P none <;> simp
    have hsum_eq : ratSum cands' (fun h => w' h / Z' * if P (some h) = true then 1 else 0) =
        ratSum cands' (fun h => w' h * (if P (some h) = true then 1 else 0)) / Z' := by
      rw [div_eq_mul_inv, ratSum_mul_right _ Z'⁻¹ _]
      exact ratSum_congr fun h _ => by ring
    rw [hbot, hsum_eq, add_div]
  have hbot_nn : 0 ≤ (if P none = true then W_bot else 0) := by
    cases P none
    · simp
    · simp; linarith
  have hsum'_nn : 0 ≤ ratSum cands' (fun h => w' h * ind h) :=
    ratSum_nonneg fun h _ => mul_nonneg (hw'_nn h) (hind h).1
  have hnum : (if P none = true then W_bot else 0) + ratSum cands (fun h => w h * ind h) ≤
      E_step * ((if P none = true then W_bot else 0) +
        ratSum cands' (fun h => w' h * ind h)) + 1 := by
    have hs_bd := hsum_step ind hind
    nlinarith [hbot_nn, hE]
  have hinv_Z : 1 / Z ≤ 1 / W_bot := by
    rw [one_div, one_div]; exact inv_anti₀ (by linarith) hZ_ge
  rw [hprob1, hprob2]
  calc ((if P none then W_bot else 0) + ratSum cands (fun h => w h * ind h)) / Z
      = ((if P none then W_bot else 0) + ratSum cands (fun h => w h * ind h)) * (1 / Z) := by ring
    _ ≤ (E_step * ((if P none then W_bot else 0) + ratSum cands' (fun h => w' h * ind h)) + 1) *
          (1 / Z) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = E_step * (((if P none then W_bot else 0) + ratSum cands' (fun h => w' h * ind h)) * (1 / Z)) +
          1 / Z := by ring
    _ ≤ E_step * (((if P none then W_bot else 0) + ratSum cands' (fun h => w' h * ind h)) *
          (E_step / Z')) + 1 / W_bot := by
        have hnon : 0 ≤ (if P none then W_bot else 0) + ratSum cands' (fun h => w' h * ind h) :=
          add_nonneg hbot_nn hsum'_nn
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le hnon) hE0
        linarith
    _ ≤ E_step ^ 2 * (((if P none then W_bot else 0) + ratSum cands' (fun h => w' h * ind h)) / Z') +
          δ := by
        have heq : E_step * (((if P none then W_bot else 0) + ratSum cands' (fun h => w' h * ind h)) *
              (E_step / Z')) =
            E_step ^ 2 * (((if P none then W_bot else 0) + ratSum cands' (fun h => w' h * ind h)) / Z') := by
          ring
        linarith

/-- Group-amplified `BLM '20` stable histogram running `A` on `r` disjoint `m_G`-batches and
aggregating with `cappedHistMech`. -/
def groupHistMech {X : Type} {m_G : Nat} (dom : List X)
    (A : (Fin m_G → X × Bool) → FinDist (X → Bool))
    (r : Nat) (E_step : ℚ) (T_cap : Nat) (W_bot : ℚ) (hE : 1 < E_step) (hW : 1 ≤ W_bot)
    (S : Fin (r * m_G) → X × Bool) : FinDist (Option (X → Bool)) :=
  finDistBind (finVecProdDist r fun i => A (splitBatch r m_G S i))
    (cappedHistMech dom E_step T_cap W_bot hE hW)

/-- `groupHistMech` is `(E_step^2, δ)`-DP wrt single-row changes across `S : Fin (r * m_G) → X × Bool`. -/
theorem groupHistMech_dp {X : Type} {m_G : Nat} (dom : List X) (hdom : ∀ x : X, x ∈ dom)
    (A : (Fin m_G → X × Bool) → FinDist (X → Bool)) (r : Nat) (hr : 1 ≤ r) (hm : 1 ≤ m_G)
    (E_step : ℚ) (T_cap : Nat) (W_bot δ : ℚ) (hE : 1 < E_step) (hW : 1 ≤ W_bot)
    (hW_δ : 1 / W_bot ≤ δ) (hW_step : W_bot + 1 ≤ E_step * W_bot) (hT : 2 ≤ T_cap) :
    IsDatasetDP (groupHistMech dom A r E_step T_cap W_bot hE hW) (E_step ^ 2) δ := by
  intro i₀ S S' hS
  let idx₀ : Fin r := ⟨i₀.val / m_G, fin_div_lt (by omega) i₀⟩
  have hagree := splitBatch_adj hm hr i₀ S S' hS
  refine finVecProdDist_coord_kernel_dp idx₀ _ _ (cappedHistMech dom E_step T_cap W_bot hE hW)
    (fun i hi => by rw [hagree i hi])
    (fun u v huv => cappedHistMech_dp dom hdom E_step T_cap W_bot δ hE hW hW_δ hW_step hT idx₀ u v huv)

private theorem cappedHistMech_hit_term {X : Type} (dom : List X) {r : Nat}
    (E_step : ℚ) (T_cap : Nat) (W_bot : ℚ) (hE : 1 < E_step) (hW : 1 ≤ W_bot)
    (hs : Fin r → (X → Bool)) (h₀ : X → Bool) (evO : Option (X → Bool) → Bool)
    (hmem : h₀ ∈ dedupDom dom ((List.finRange r).map hs)) (hev : evO (some h₀) = true)
    (hZ_le : W_bot + ratSum (dedupDom dom ((List.finRange r).map hs))
        (fun h => cappedCandW E_step T_cap (cntDom dom hs h)) ≤
      ((r : ℚ) + 1) * cappedCandW E_step T_cap (cntDom dom hs h₀)) :
    1 / ((r : ℚ) + 1) ≤ (cappedHistMech dom E_step T_cap W_bot hE hW hs).prob evO := by
  let cands := dedupDom dom ((List.finRange r).map hs)
  let w : (X → Bool) → ℚ := fun h => cappedCandW E_step T_cap (cntDom dom hs h)
  let Z : ℚ := W_bot + ratSum cands w
  have hw_nn : ∀ h, 0 ≤ w h := fun h => by dsimp only [w, cappedCandW]; split <;> positivity
  have hZ_pos : 0 < Z := by
    have := ratSum_nonneg (l := cands) fun h _ => hw_nn h
    dsimp only [Z]; linarith
  have hdiv_ge : 1 / ((r : ℚ) + 1) ≤ w h₀ / Z := by
    rw [div_le_div_iff₀ (by positivity) hZ_pos, one_mul, mul_comm]; exact hZ_le
  refine le_trans hdiv_ge ?_
  dsimp only [FinDist.prob, FinDist.expect, cappedHistMech]
  rw [ratSum_cons, ratSum_map]
  change w h₀ / Z ≤ W_bot / Z * (if evO none = true then (1 : ℚ) else 0) +
    ratSum cands (fun h => w h / Z * if evO (some h) = true then 1 else 0)
  have hg_nn : ∀ h ∈ cands, 0 ≤ w h / Z * if evO (some h) = true then (1 : ℚ) else 0 :=
    fun h _ => mul_nonneg (div_nonneg (hw_nn h) (le_of_lt hZ_pos)) (ite_one_zero_nonneg _)
  have hge_s := single_le_ratSum_of_nonneg hg_nn hmem
  simp only [hev, ↓reduceIte, mul_one] at hge_s
  have hbot_nn : 0 ≤ W_bot / Z * (if evO none = true then (1 : ℚ) else 0) :=
    mul_nonneg (div_nonneg (by linarith) (le_of_lt hZ_pos)) (ite_one_zero_nonneg _)
  exact le_add_of_nonneg_of_le hbot_nn hge_s

private theorem cappedHistMech_point_ge {X : Type} (dom : List X) (hdom : ∀ x : X, x ∈ dom)
    (h₀ : X → Bool) (E_step : ℚ) (T_cap r : Nat) (W_bot : ℚ) (hE : 1 < E_step) (hW : 1 ≤ W_bot)
    (hT : 2 ≤ T_cap) (hW_pow : W_bot ≤ E_step ^ (T_cap - 2)) (hs : Fin r → (X → Bool)) :
    (if decide (T_cap ≤ ((List.finRange r).filter fun i => funEqBool dom (hs i) h₀).length)
      then (1 / ((r : ℚ) + 1) : ℚ) else 0) ≤
    (cappedHistMech dom E_step T_cap W_bot hE hW hs).prob
      (fun o => o.elim false (fun h => funEqBool dom h h₀)) := by
  let ev : (X → Bool) → Bool := fun h => funEqBool dom h h₀
  let evO : Option (X → Bool) → Bool := fun o => o.elim false ev
  by_cases hc : T_cap ≤ ((List.finRange r).filter fun i => ev (hs i)).length
  · simp only [show decide (T_cap ≤ ((List.finRange r).filter fun i =>
        funEqBool dom (hs i) h₀).length) = true from decide_eq_true hc, ↓reduceIte]
    have hcnt : T_cap ≤ cntDom dom hs h₀ := hc
    have hw0 : cappedCandW E_step T_cap (cntDom dom hs h₀) = E_step ^ (T_cap - 2) := by
      simp only [cappedCandW, Nat.not_lt.mpr (by omega : 2 ≤ cntDom dom hs h₀), ↓reduceIte,
        min_eq_right hcnt]
    have hmem0 : ∃ i : Fin r, ev (hs i) = true := by
      have hpos : 0 < ((List.finRange r).filter fun i => ev (hs i)).length := by omega
      obtain ⟨i, hi⟩ := List.length_pos_iff_exists_mem.mp hpos
      exact ⟨i, (List.mem_filter.mp hi).2⟩
    obtain ⟨i₀, hi₀⟩ := hmem0
    have hfeq_id : hs i₀ = h₀ := funext fun x => beq_iff_eq.mp (List.all_eq_true.mp hi₀ x (hdom x))
    have hcands_mem : h₀ ∈ dedupDom dom ((List.finRange r).map hs) := by
      rw [← hfeq_id]
      exact dedupDom_mem_of_mem dom hdom (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩)
    let cands := dedupDom dom ((List.finRange r).map hs)
    let w : (X → Bool) → ℚ := fun h => cappedCandW E_step T_cap (cntDom dom hs h)
    have hw_nn : ∀ h, 0 ≤ w h := fun h => by dsimp only [w, cappedCandW]; split <;> positivity
    have hw_le : ∀ h : X → Bool, w h ≤ w h₀ := fun h => by
      dsimp only [w]; rw [hw0]; dsimp only [cappedCandW]
      by_cases h2 : cntDom dom hs h < 2
      · simp only [h2, ↓reduceIte]; positivity
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : min (cntDom dom hs h) T_cap - 2 ≤ T_cap - 2)
        rw [hk, pow_add]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) (one_le_pow₀ (by linarith))
    have hZ_le : W_bot + ratSum cands w ≤ ((r : ℚ) + 1) * w h₀ := by
      have hs_le : ratSum cands w ≤ (cands.length : ℚ) * w h₀ :=
        le_trans (ratSum_le_ratSum fun h _ => hw_le h) (le_of_eq (ratSum_const _ _))
      have hlen : (cands.length : ℚ) ≤ (r : ℚ) := by
        have := dedupDom_length_le dom ((List.finRange r).map hs)
        simp only [List.length_map, List.length_finRange] at this; exact_mod_cast this
      have hW_le : W_bot ≤ w h₀ := by dsimp only [w]; rw [hw0]; exact hW_pow
      have hs_le2 : ratSum cands w ≤ (r : ℚ) * w h₀ := le_trans hs_le (mul_le_mul_of_nonneg_right hlen (hw_nn h₀))
      linarith
    have hev0 : evO (some h₀) = true := by dsimp only [evO, ev]; exact funEqBool_refl dom h₀
    exact cappedHistMech_hit_term dom E_step T_cap W_bot hE hW hs h₀ evO hcands_mem hev0 hZ_le
  · simp only [show decide (T_cap ≤ ((List.finRange r).filter fun i =>
        funEqBool dom (hs i) h₀).length) = false from decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    exact (finDistProb_bounds _ _).1

private theorem cappedHistMech_hit_ge {X : Type} (dom : List X) (hdom : ∀ x : X, x ∈ dom)
    (D_batch : FinDist (X → Bool)) (h₀ : X → Bool) {η : ℚ} (hη : 0 < η)
    (hD : η ≤ D_batch.prob (fun h => funEqBool dom h h₀))
    (E_step : ℚ) (T_cap r : Nat) (W_bot : ℚ) (hE : 1 < E_step) (hW : 1 ≤ W_bot)
    (hT : 2 ≤ T_cap) (hW_pow : W_bot ≤ E_step ^ (T_cap - 2))
    (hr1 : 1 ≤ r) (hr_ge : 2 * (T_cap : ℚ) / η + 3 / (η ^ 2) ≤ (r : ℚ)) :
    2 / (3 * ((r : ℚ) + 1)) ≤
      (finDistBind (finVecProdDist r fun _ => D_batch)
        (cappedHistMech dom E_step T_cap W_bot hE hW)).prob
          (fun o => o.elim false (fun h => funEqBool dom h h₀)) := by
  rw [finDistProb_bind]
  have hhit := iid_hit_count_ge D_batch (fun h => funEqBool dom h h₀) hη hD T_cap r hr1 hr_ge
  have hmul : (1 / ((r : ℚ) + 1)) * (2 / 3 : ℚ) ≤
      (finVecProdDist r fun _ => D_batch).expect (fun hs =>
        if decide (T_cap ≤ ((List.finRange r).filter fun i => funEqBool dom (hs i) h₀).length)
        then (1 / ((r : ℚ) + 1) : ℚ) else 0) := by
    have h1 := mul_le_mul_of_nonneg_left hhit (by positivity : (0 : ℚ) ≤ 1 / ((r : ℚ) + 1))
    dsimp only [FinDist.prob] at h1
    rw [← FinDist.expect_smul] at h1
    have heq : (finVecProdDist r fun _ => D_batch).expect (fun a => (1 / ((r : ℚ) + 1)) *
          (if decide (T_cap ≤ ((List.finRange r).filter fun i =>
            funEqBool dom (a i) h₀).length) = true then (1 : ℚ) else 0)) =
        (finVecProdDist r fun _ => D_batch).expect (fun hs =>
          if decide (T_cap ≤ ((List.finRange r).filter fun i =>
            funEqBool dom (hs i) h₀).length) then (1 / ((r : ℚ) + 1) : ℚ) else 0) :=
      finDist_expect_congr _ fun hs => by
        by_cases hc : T_cap ≤ ((List.finRange r).filter fun i => funEqBool dom (hs i) h₀).length
        · simp [hc]
        · simp [hc]
    rwa [heq] at h1
  have hres : (finVecProdDist r fun _ => D_batch).expect (fun hs =>
        if decide (T_cap ≤ ((List.finRange r).filter fun i => funEqBool dom (hs i) h₀).length)
        then (1 / ((r : ℚ) + 1) : ℚ) else 0) ≤
      (finVecProdDist r fun _ => D_batch).expect (fun hs =>
        (cappedHistMech dom E_step T_cap W_bot hE hW hs).prob
          (fun o => o.elim false (fun h => funEqBool dom h h₀))) :=
    (finVecProdDist r fun _ => D_batch).expect_le_expect fun p _ =>
      cappedHistMech_point_ge dom hdom h₀ E_step T_cap r W_bot hE hW hT hW_pow p.1
  have h23 : 2 / (3 * ((r : ℚ) + 1)) = (1 / ((r : ℚ) + 1)) * (2 / 3) := by
    have hr0 : ((r : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hr0]
  rw [h23]; exact le_trans hmul hres

/-- Group hit guarantee: if `A` outputs `h₀` on `dom` with probability `≥ η > 0` under
`sampleBatch P hstar m_G`, then for any `r ≥ 1` above `2 * T_cap / η + 3 / η^2`,
`groupHistMech` outputs `some h₀` with probability `≥ 2 / (3 * (r + 1))`. -/
theorem groupHistMech_hit_ge {X : Type} {m_G : Nat} (dom : List X) (hdom : ∀ x : X, x ∈ dom)
    (A : (Fin m_G → X × Bool) → FinDist (X → Bool)) (P : FinDist X) (hstar h₀ : X → Bool)
    {η : ℚ} (hη : 0 < η)
    (hA : η ≤ (finDistBind (sampleBatch P hstar m_G) A).prob (fun h => funEqBool dom h h₀))
    (E_step : ℚ) (T_cap r : Nat) (W_bot : ℚ) (hE : 1 < E_step) (hW : 1 ≤ W_bot)
    (hT : 2 ≤ T_cap) (hW_pow : W_bot ≤ E_step ^ (T_cap - 2))
    (hr1 : 1 ≤ r) (hr_ge : 2 * (T_cap : ℚ) / η + 3 / (η ^ 2) ≤ (r : ℚ)) :
    2 / (3 * ((r : ℚ) + 1)) ≤
      (finDistBind (sampleBatch P hstar (r * m_G))
        (groupHistMech dom A r E_step T_cap W_bot hE hW)).prob
          (fun o => o.elim false (fun h => funEqBool dom h h₀)) := by
  let evO : Option (X → Bool) → Bool := fun o => o.elim false (fun h => funEqBool dom h h₀)
  have heq_dist : (finDistBind (sampleBatch P hstar (r * m_G))
        (groupHistMech dom A r E_step T_cap W_bot hE hW)).prob evO =
      (finDistBind (finVecProdDist r fun _ => finDistBind (sampleBatch P hstar m_G) A)
        (cappedHistMech dom E_step T_cap W_bot hE hW)).prob evO := by
    rw [finDistProb_bind, finDistProb_bind]
    have hs1 : (sampleBatch P hstar (r * m_G)).expect (fun S =>
          (groupHistMech dom A r E_step T_cap W_bot hE hW S).prob evO) =
        (finVecProdDist r fun _ => sampleBatch P hstar m_G).expect (fun B =>
          (finDistBind (finVecProdDist r fun i => A (B i))
            (cappedHistMech dom E_step T_cap W_bot hE hW)).prob evO) :=
      sampleBatch_splitBatch_expect P hstar r m_G fun B =>
        (finDistBind (finVecProdDist r fun i => A (B i))
          (cappedHistMech dom E_step T_cap W_bot hE hW)).prob evO
    rw [hs1]
    have hs2 : (finVecProdDist r fun _ => sampleBatch P hstar m_G).expect (fun B =>
          (finDistBind (finVecProdDist r fun i => A (B i))
            (cappedHistMech dom E_step T_cap W_bot hE hW)).prob evO) =
        (finDistBind (finVecProdDist r fun _ => sampleBatch P hstar m_G)
          (fun B => finVecProdDist r fun i => A (B i))).expect
          (fun hs => (cappedHistMech dom E_step T_cap W_bot hE hW hs).prob evO) := by
      rw [finDistExpect_bind]; exact finDist_expect_congr _ fun B => finDistProb_bind _ _ _
    rw [hs2, finDistBind_finVecProdDist]
  rw [heq_dist]
  exact cappedHistMech_hit_ge dom hdom _ h₀ hη hA E_step T_cap r W_bot hE hW hT hW_pow hr1 hr_ge

/-- Agreement count on validation batch `B_val` (`m_val - errors`, `0` for `none`). -/
def valNatScore {X : Type} {m_val : Nat} (B_val : Fin m_val → X × Bool) : Option (X → Bool) → Nat
  | none => 0
  | some h => ((List.finRange m_val).filter fun i => h (B_val i).1 == (B_val i).2).length

private theorem valNatScore_adj_diff_le {X : Type} {m_val : Nat} (i₀ : Fin m_val)
    (B B' : Fin m_val → X × Bool) (hB : ∀ i : Fin m_val, i ≠ i₀ → B i = B' i)
    (o : Option (X → Bool)) :
    valNatScore B o ≤ valNatScore B' o + 1 := by
  cases o with
  | none => simp [valNatScore]
  | some h =>
      have hle := list_filter_nodup_adj_le i₀ (fun i => h (B i).1 == (B i).2)
        (fun i => h (B' i).1 == (B' i).2) (fun i hi => by rw [hB i hi]) (List.nodup_finRange m_val)
      have hif : (if (h (B i₀).1 == (B i₀).2) = true then 1 else 0) ≤ 1 := by split <;> omega
      exact le_trans hle (Nat.add_le_add_left hif _)

/-- Differentially private exponential-mechanism validation selector over `k_rep` candidates. -/
def valExpMech {X : Type} (E_step : ℚ) (hE : 1 < E_step) {m_val k_rep : Nat}
    (B_val : Fin m_val → X × Bool) (cands : Fin k_rep → Option (X → Bool)) : FinDist (X → Bool) :=
  let sc : Option (X → Bool) → ℚ := fun o => E_step ^ (valNatScore B_val o)
  let Z : ℚ := 1 + ratSum (List.finRange k_rep) fun g => sc (cands g)
  { weights := (fun _ => false, 1 / Z) :: (List.finRange k_rep).map fun g =>
      ((cands g).getD (fun _ => false), sc (cands g) / Z)
    nonneg := fun p hp => by
      have hZ : 0 < Z := by
        have hs0 : 0 ≤ ratSum (List.finRange k_rep) fun g => sc (cands g) :=
          ratSum_nonneg fun g _ => pow_nonneg (by linarith) _
        dsimp only [Z]; linarith
      rcases List.mem_cons.mp hp with rfl | hm
      · exact div_nonneg zero_le_one (le_of_lt hZ)
      · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hm
        exact div_nonneg (pow_nonneg (by linarith) _) (le_of_lt hZ)
    sum_eq_one := by
      have hZ : Z ≠ 0 := by
        have hs0 : 0 ≤ ratSum (List.finRange k_rep) fun g => sc (cands g) :=
          ratSum_nonneg fun g _ => pow_nonneg (by linarith) _
        dsimp only [Z]; linarith
      rw [ratSum_cons, ratSum_map]
      dsimp only
      have hdiv : ratSum (List.finRange k_rep) (fun g => sc (cands g) / Z) =
          (ratSum (List.finRange k_rep) fun g => sc (cands g)) / Z := by
        simp only [div_eq_mul_inv]; exact (ratSum_mul_right _ Z⁻¹ _).symm
      rw [hdiv, ← add_div]
      exact div_self hZ }

/-- **`valExpMech_dp`:** Validation via `valExpMech` is `(E_step^2, 0)`-DP wrt `B_val`. -/
theorem valExpMech_dp {X : Type} (E_step : ℚ) (hE : 1 < E_step) {m_val k_rep : Nat}
    (i₀ : Fin m_val) (B B' : Fin m_val → X × Bool)
    (hB : ∀ i : Fin m_val, i ≠ i₀ → B i = B' i)
    (cands : Fin k_rep → Option (X → Bool)) :
    IsApproxDPPair (valExpMech E_step hE B cands) (valExpMech E_step hE B' cands) (E_step ^ 2) 0 := by
  intro P
  let sc : Option (X → Bool) → ℚ := fun o => E_step ^ (valNatScore B o)
  let sc' : Option (X → Bool) → ℚ := fun o => E_step ^ (valNatScore B' o)
  let Z : ℚ := 1 + ratSum (List.finRange k_rep) fun g => sc (cands g)
  let Z' : ℚ := 1 + ratSum (List.finRange k_rep) fun g => sc' (cands g)
  have hE0 : 0 ≤ E_step := by linarith
  have hZ_pos : 0 < Z := by
    have := ratSum_nonneg (l := List.finRange k_rep) fun g _ => pow_nonneg hE0 (valNatScore B (cands g))
    dsimp only [Z]; linarith
  have hZ'_pos : 0 < Z' := by
    have := ratSum_nonneg (l := List.finRange k_rep) fun g _ => pow_nonneg hE0 (valNatScore B' (cands g))
    dsimp only [Z']; linarith
  have hsc_ratio : ∀ o : Option (X → Bool), sc o ≤ E_step * sc' o ∧ sc' o ≤ E_step * sc o := fun o => by
    have h1 := valNatScore_adj_diff_le i₀ B B' hB o
    have h2 := valNatScore_adj_diff_le i₀ B' B (fun i hi => (hB i hi).symm) o
    have hpow : ∀ a b : Nat, a ≤ b + 1 → E_step ^ a ≤ E_step * E_step ^ b := fun a b hab => by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
      calc E_step ^ a ≤ E_step ^ (b + 1) := by
            rw [hk, pow_add]
            exact le_mul_of_one_le_right (pow_nonneg hE0 _) (one_le_pow₀ (le_of_lt hE))
        _ = E_step * E_step ^ b := by rw [pow_succ']
    exact ⟨hpow _ _ h1, hpow _ _ h2⟩
  have hZ_le : Z' ≤ E_step * Z := by
    have hs : ratSum (List.finRange k_rep) (fun g => sc' (cands g)) ≤
        E_step * ratSum (List.finRange k_rep) (fun g => sc (cands g)) := by
      rw [ratSum_mul_left]
      exact ratSum_le_ratSum fun g _ => (hsc_ratio (cands g)).2
    dsimp only [Z, Z']; linarith
  have hinv : 1 / Z ≤ E_step / Z' := by
    rw [div_le_div_iff₀ hZ_pos hZ'_pos, one_mul]; exact hZ_le
  have hpt : (valExpMech E_step hE B cands).prob P ≤
      E_step * ((if P (fun _ => false) then (1 : ℚ) else 0) +
        ratSum (List.finRange k_rep) fun g =>
          sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0) / Z := by
    dsimp only [FinDist.prob, FinDist.expect, valExpMech]
    rw [ratSum_cons, ratSum_map]
    dsimp only
    have hsum : ratSum (List.finRange k_rep)
          (fun g => sc (cands g) / Z * if P ((cands g).getD (fun _ => false)) then 1 else 0) ≤
        E_step * ratSum (List.finRange k_rep)
          (fun g => sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0) / Z := by
      rw [div_eq_mul_inv, ratSum_mul_left (List.finRange k_rep) E_step _,
        ratSum_mul_right (List.finRange k_rep) Z⁻¹ _]
      refine ratSum_le_ratSum fun g _ => ?_
      rw [div_eq_mul_inv, mul_assoc]
      have hl := mul_le_mul_of_nonneg_right (hsc_ratio (cands g)).1
        (mul_nonneg (inv_nonneg.mpr (le_of_lt hZ_pos))
          (ite_one_zero_nonneg (P ((cands g).getD (fun _ => false)))))
      calc sc (cands g) * (Z⁻¹ * if P ((cands g).getD (fun _ => false)) then 1 else 0)
          ≤ E_step * sc' (cands g) * (Z⁻¹ * if P ((cands g).getD (fun _ => false)) then 1 else 0) := hl
        _ = (E_step * (sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0)) * Z⁻¹ := by ring
    have hbot : 1 / Z * (if P (fun _ => false) = true then (1 : ℚ) else 0) ≤
        E_step * (if P (fun _ => false) = true then (1 : ℚ) else 0) / Z := by
      cases P (fun _ => false) <;> simp
      rw [← one_div]
      exact div_le_div_of_nonneg_right (le_of_lt hE) (le_of_lt hZ_pos)
    calc (1 / Z * if P (fun _ => false) = true then 1 else 0) +
          ratSum (List.finRange k_rep) (fun g =>
            sc (cands g) / Z * if P ((cands g).getD (fun _ => false)) then 1 else 0)
        ≤ E_step * (if P (fun _ => false) = true then (1 : ℚ) else 0) / Z +
            E_step * ratSum (List.finRange k_rep) (fun g =>
              sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0) / Z :=
          add_le_add hbot hsum
      _ = _ := by ring
  have hprob2 : (valExpMech E_step hE B' cands).prob P =
      ((if P (fun _ => false) then (1 : ℚ) else 0) +
        ratSum (List.finRange k_rep) fun g =>
          sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0) / Z' := by
    dsimp only [FinDist.prob, FinDist.expect, valExpMech]
    rw [ratSum_cons, ratSum_map]
    dsimp only
    have hsum2 : ratSum (List.finRange k_rep) (fun g =>
          sc' (cands g) / Z' * if P ((cands g).getD (fun _ => false)) then 1 else 0) =
        ratSum (List.finRange k_rep) (fun g =>
          sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0) / Z' := by
      rw [div_eq_mul_inv, ratSum_mul_right _ Z'⁻¹ _]
      exact ratSum_congr fun g _ => by ring
    rw [hsum2]; ring
  have hnum_nn : 0 ≤ (if P (fun _ => false) = true then (1 : ℚ) else 0) +
      ratSum (List.finRange k_rep) fun g =>
        sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0 := by
    refine add_nonneg (ite_one_zero_nonneg _) (ratSum_nonneg fun g _ => ?_)
    exact mul_nonneg (pow_nonneg hE0 _) (ite_one_zero_nonneg _)
  rw [hprob2, add_zero]
  calc (valExpMech E_step hE B cands).prob P
      ≤ E_step * (((if P (fun _ => false) = true then (1 : ℚ) else 0) +
          ratSum (List.finRange k_rep) fun g =>
            sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0) * (1 / Z)) := by
          linarith [show E_step * ((if P (fun _ => false) then (1 : ℚ) else 0) +
            ratSum (List.finRange k_rep) fun g =>
              sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0) / Z =
            E_step * (((if P (fun _ => false) = true then (1 : ℚ) else 0) +
              ratSum (List.finRange k_rep) fun g =>
                sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0) * (1 / Z)) by ring]
    _ ≤ E_step * (((if P (fun _ => false) = true then (1 : ℚ) else 0) +
          ratSum (List.finRange k_rep) fun g =>
            sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0) * (E_step / Z')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hnum_nn) hE0
    _ = E_step ^ 2 * (((if P (fun _ => false) = true then (1 : ℚ) else 0) +
          ratSum (List.finRange k_rep) fun g =>
            sc' (cands g) * if P ((cands g).getD (fun _ => false)) then 1 else 0) / Z') := by ring

/-- Concrete sample-size parameter bundle for converting any globally stable learner into an
`(E, δ)`-DP `(|X|, |H|)`-independent private PAC learner. -/
structure BLMPrivParams where
  -- Group repetition count for `cappedHistMech`.
  r : Nat
  -- Independent stable-group count feeding `valExpMech`.
  k_rep : Nat
  -- Held-out validation batch size.
  m_val : Nat
  -- Bottom weight `W_bot` ensuring additive `1 / W_bot ≤ δ` and multiplicative headroom.
  W_bot : ℚ
  -- Saturation count cap `T_cap ≥ 2`.
  T_cap : Nat

/-- Constructive parameter bundle depending strictly on `(E, δ, α, β, η, m_G)`, completely
independent of domain size `|X|` and concept-class cardinality `|H|`. -/
def mkBLMPrivParams (E δ α β η : ℚ) : BLMPrivParams :=
  let E_step := stepEps E
  let W_bot : ℚ := (max 1 (max (ratCeil (1 / δ)) (ratCeil (1 / (E_step - 1)))) : Nat)
  let T_cap := 2 + ratCeil ((W_bot - 1) / (E_step - 1))
  let r := max 1 (ratCeil (2 * (T_cap : ℚ) / η + 3 / (η ^ 2)))
  let p_group := 2 / (3 * ((r : ℚ) + 1))
  let k_rep := max 1 (ratCeil (3 / (β * p_group)))
  let α_eff := min α (1 / 2)
  let t_gap := ratCeil (3 * ((k_rep + 1 : Nat) : ℚ) / (β * (E_step - 1)))
  let m_val := max 1 (max (ratCeil (48 * (k_rep : ℚ) / (β * α_eff ^ 2)))
    (ratCeil (4 * (t_gap : ℚ) / α_eff)))
  { r := r, k_rep := k_rep, m_val := m_val, W_bot := W_bot, T_cap := T_cap }

/-- Explicit total sample count `k_rep * (r * m_G) + m_val`, independent of `|X|` and `|H|`. -/
def blmTotalSamples (ps : BLMPrivParams) (m_G : Nat) : Nat :=
  ps.k_rep * (ps.r * m_G) + ps.m_val

/-- Composite `(E, δ)`-DP private PAC learner built from a globally stable base learner `A`:
splits `N = k_rep * (r * m_G) + m_val` samples into `k_rep` independent `groupHistMech` runs
followed by `valExpMech` on the held-out `m_val`-sample suffix. -/
def blmPrivateLearner {X : Type} {m_G : Nat} (dom : List X)
    (A : (Fin m_G → X × Bool) → FinDist (X → Bool))
    (E : ℚ) (hE : 1 < E) (ps : BLMPrivParams) (hW : 1 ≤ ps.W_bot)
    (S : Fin (blmTotalSamples ps m_G) → X × Bool) : FinDist (X → Bool) :=
  let E_step := stepEps E
  let hEs : 1 < E_step := (stepEps_bounds hE).1
  let S_pref : Fin (ps.k_rep * (ps.r * m_G)) → X × Bool :=
    fun i => S ⟨i.val, by dsimp only [blmTotalSamples]; omega⟩
  let B_val : Fin ps.m_val → X × Bool :=
    fun j => S ⟨ps.k_rep * (ps.r * m_G) + j.val, by dsimp only [blmTotalSamples]; omega⟩
  let groups := splitBatch ps.k_rep (ps.r * m_G) S_pref
  finDistBind (finVecProdDist ps.k_rep fun g =>
      groupHistMech dom A ps.r E_step ps.T_cap ps.W_bot hEs hW (groups g))
    (valExpMech E_step hEs B_val)

private theorem isApproxDPPair_weaken {α : Type} {D₁ D₂ : FinDist α} {E₁ E₂ δ₁ δ₂ : ℚ}
    (hdp : IsApproxDPPair D₁ D₂ E₁ δ₁) (hE : E₁ ≤ E₂) (hδ : δ₁ ≤ δ₂) :
    IsApproxDPPair D₁ D₂ E₂ δ₂ := fun P => by
  have h1 := hdp P; have hp0 := (finDistProb_bounds D₂ P).1; nlinarith

/-- **`BLM '20` Parallel Composition DP Proof (`blmPrivateLearner_dp`):**
`blmPrivateLearner` is `(E, δ)`-DP regardless of `dom.length`, `H.length`, or internal `A`. -/
theorem blmPrivateLearner_dp {X : Type} {m_G : Nat} (dom : List X) (hdom : ∀ x : X, x ∈ dom)
    (A : (Fin m_G → X × Bool) → FinDist (X → Bool)) (E δ α β η : ℚ)
    (hE : 1 < E) (hδ : 0 < δ) (hm : 1 ≤ m_G) :
    let ps := mkBLMPrivParams E δ α β η
    have hW : 1 ≤ ps.W_bot := by dsimp only [ps, mkBLMPrivParams]; exact_mod_cast le_max_left 1 _
    IsDatasetDP (blmPrivateLearner dom A E hE ps hW) E δ := by
  intro ps hW i₀ S S' hS
  let E_step := stepEps E
  obtain ⟨hEs, hE2⟩ := stepEps_bounds hE
  have hW_δ : 1 / ps.W_bot ≤ δ := by
    have hc := (ratCeil_spec (1 / δ) (by positivity)).1
    have hle : ratCeil (1 / δ) ≤ max 1 (max (ratCeil (1 / δ)) (ratCeil (1 / (E_step - 1)))) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hW_ge : 1 / δ ≤ ps.W_bot := by
      dsimp only [ps, mkBLMPrivParams]; exact le_trans hc (by exact_mod_cast hle)
    have hW_pos : 0 < ps.W_bot := by linarith
    exact (div_le_iff₀ hW_pos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hW_ge)
  have hW_step : ps.W_bot + 1 ≤ E_step * ps.W_bot := by
    have he0 : 0 < E_step - 1 := by linarith
    have hc := (ratCeil_spec (1 / (E_step - 1)) (by positivity)).1
    have hle : ratCeil (1 / (E_step - 1)) ≤
        max 1 (max (ratCeil (1 / δ)) (ratCeil (1 / (E_step - 1)))) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hW_ge : 1 / (E_step - 1) ≤ ps.W_bot := by
      dsimp only [ps, mkBLMPrivParams]; exact le_trans hc (by exact_mod_cast hle)
    have hmul : 1 ≤ (E_step - 1) * ps.W_bot := (div_le_iff₀ he0).mp hW_ge |>.trans_eq (mul_comm _ _)
    linarith
  have hT : 2 ≤ ps.T_cap := by dsimp only [ps, mkBLMPrivParams]; omega
  have hr1 : 1 ≤ ps.r := by dsimp only [ps, mkBLMPrivParams]; exact le_max_left _ _
  have hk1 : 1 ≤ ps.k_rep := by dsimp only [ps, mkBLMPrivParams]; exact le_max_left _ _
  let S_pref : Fin (ps.k_rep * (ps.r * m_G)) → X × Bool :=
    fun i => S ⟨i.val, by dsimp only [blmTotalSamples]; omega⟩
  let S'_pref : Fin (ps.k_rep * (ps.r * m_G)) → X × Bool :=
    fun i => S' ⟨i.val, by dsimp only [blmTotalSamples]; omega⟩
  let B_val : Fin ps.m_val → X × Bool :=
    fun j => S ⟨ps.k_rep * (ps.r * m_G) + j.val, by dsimp only [blmTotalSamples]; omega⟩
  let B'_val : Fin ps.m_val → X × Bool :=
    fun j => S' ⟨ps.k_rep * (ps.r * m_G) + j.val, by dsimp only [blmTotalSamples]; omega⟩
  by_cases hlt : i₀.val < ps.k_rep * (ps.r * m_G)
  · have hB_eq : B_val = B'_val := funext fun j => hS _ (fun heq => by
      have hv := congrArg Fin.val heq; dsimp only at hv; omega)
    let idx_p : Fin (ps.k_rep * (ps.r * m_G)) := ⟨i₀.val, hlt⟩
    have hSp : ∀ i : Fin (ps.k_rep * (ps.r * m_G)), i ≠ idx_p → S_pref i = S'_pref i := fun i hi =>
      hS ⟨i.val, by dsimp only [blmTotalSamples]; omega⟩
        (fun heq => hi (Fin.ext (congrArg (Fin.val : Fin (blmTotalSamples ps m_G) → Nat) heq)))
    let g₀ : Fin ps.k_rep := ⟨idx_p.val / (ps.r * m_G), fin_div_lt (by nlinarith) idx_p⟩
    have hadj := splitBatch_adj (by nlinarith : 1 ≤ ps.r * m_G) hk1 idx_p S_pref S'_pref hSp
    have hdp_g₀ : IsApproxDPPair
        (groupHistMech dom A ps.r E_step ps.T_cap ps.W_bot hEs hW
          (splitBatch ps.k_rep (ps.r * m_G) S_pref g₀))
        (groupHistMech dom A ps.r E_step ps.T_cap ps.W_bot hEs hW
          (splitBatch ps.k_rep (ps.r * m_G) S'_pref g₀)) (E_step ^ 2) δ := by
      refine groupHistMech_dp dom hdom A ps.r hr1 hm E_step ps.T_cap ps.W_bot δ
        hEs hW hW_δ hW_step hT ⟨idx_p.val % (ps.r * m_G), Nat.mod_lt _ (by nlinarith)⟩ _ _ ?_
      intro j hj
      exact hSp _ fun heq => hj (Fin.ext (by
        have hv := congrArg Fin.val heq; dsimp only at hv
        have hdm := fin_div_mod_eq idx_p (m := ps.r * m_G)
        have hg0 : g₀.val = idx_p.val / (ps.r * m_G) := rfl
        rw [← hg0] at hdm; change j.val = idx_p.val % (ps.r * m_G); omega))
    have hprod_dp := finVecProdDist_coord_dp g₀
      (fun g => groupHistMech dom A ps.r E_step ps.T_cap ps.W_bot hEs hW
        (splitBatch ps.k_rep (ps.r * m_G) S_pref g))
      (fun g => groupHistMech dom A ps.r E_step ps.T_cap ps.W_bot hEs hW
        (splitBatch ps.k_rep (ps.r * m_G) S'_pref g))
      (fun g hg => by rw [hadj g hg]) hdp_g₀
    have hbind_dp := isApproxDPPair_bind hprod_dp (valExpMech E_step hEs B_val)
    have hval_eq : (@valExpMech X E_step hEs ps.m_val ps.k_rep B_val) = valExpMech E_step hEs B'_val :=
      congrArg (@valExpMech X E_step hEs ps.m_val ps.k_rep) hB_eq
    dsimp only [blmPrivateLearner]
    change IsApproxDPPair
      (finDistBind (finVecProdDist ps.k_rep fun g =>
          groupHistMech dom A ps.r E_step ps.T_cap ps.W_bot hEs hW
            (splitBatch ps.k_rep (ps.r * m_G) S_pref g)) (valExpMech E_step hEs B_val))
      (finDistBind (finVecProdDist ps.k_rep fun g =>
          groupHistMech dom A ps.r E_step ps.T_cap ps.W_bot hEs hW
            (splitBatch ps.k_rep (ps.r * m_G) S'_pref g)) (valExpMech E_step hEs B'_val)) E δ
    rw [← hval_eq]
    exact isApproxDPPair_weaken hbind_dp hE2 (le_refl δ)
  · have hSp_eq : S_pref = S'_pref := funext fun i => hS _ fun heq => by
      have hv := congrArg Fin.val heq; dsimp only at hv; omega
    have hB_adj : ∀ j : Fin ps.m_val, j ≠ ⟨i₀.val - ps.k_rep * (ps.r * m_G), by
          have hi := i₀.isLt; dsimp only [blmTotalSamples] at hi; omega⟩ →
        B_val j = B'_val j := fun j hj => hS _ fun heq => by
      have hv := congrArg Fin.val heq
      change ps.k_rep * (ps.r * m_G) + j.val = i₀.val at hv
      exact hj (Fin.ext (by change j.val = i₀.val - ps.k_rep * (ps.r * m_G); omega))
    dsimp only [blmPrivateLearner]
    rw [show (fun g => groupHistMech dom A ps.r E_step ps.T_cap ps.W_bot hEs hW
        (splitBatch ps.k_rep (ps.r * m_G) S_pref g)) =
      (fun g => groupHistMech dom A ps.r E_step ps.T_cap ps.W_bot hEs hW
        (splitBatch ps.k_rep (ps.r * m_G) S'_pref g)) from by rw [hSp_eq]]
    refine isApproxDPPair_bind_left _ _ _ fun cands => isApproxDPPair_weaken
      (valExpMech_dp E_step hEs ⟨i₀.val - ps.k_rep * (ps.r * m_G), by
        have hi := i₀.isLt; dsimp only [blmTotalSamples] at hi; omega⟩ B_val B'_val hB_adj cands)
      hE2 (le_of_lt hδ)

private theorem sampleBatch_eq_prod {X : Type} (P : FinDist X) (hstar : X → Bool) :
    ∀ (m : Nat) (F : (Fin m → X × Bool) → ℚ),
      (sampleBatch P hstar m).expect F =
        (finVecProdDist m fun _ => P).expect (fun xs => F (fun i => (xs i, hstar (xs i))))
  | 0, F => by
      simp only [sampleBatch, finVecProdDist, FinDist.expect, FinDist.pure, ratSum_cons,
        ratSum_nil, add_zero, one_mul]
      congr 1; funext i; exact Fin.elim0 i
  | k + 1, F => by
      dsimp only [sampleBatch, finVecProdDist]
      rw [finDistExpect_bind, finDistExpect_map, finDistExpect_bind]
      refine finDist_expect_congr P fun x => ?_
      rw [finDistExpect_map, finDistExpect_map]
      have hcons : ∀ xs : Fin k → X,
          consFin (x, hstar x) (fun i => (xs i, hstar (xs i))) =
            (fun i => (consFin x xs i, hstar (consFin x xs i))) := fun xs => by
        funext i; cases i using Fin.cases <;> rfl
      simpa only [hcons] using sampleBatch_eq_prod P hstar k (fun B => F (consFin (x, hstar x) B))

private theorem blm_single_conc {X : Type} (P : FinDist X) (hstar : X → Bool)
    (m_val k_rep : Nat) (α_eff β : ℚ) (hm1 : 1 ≤ m_val) (hk1 : 1 ≤ k_rep) (hβ : 0 < β)
    (hα_eff_pos : 0 < α_eff) (hm_cheb : 48 * (k_rep : ℚ) / (β * α_eff ^ 2) ≤ (m_val : ℚ))
    (h : X → Bool) :
    let empErr : (Fin m_val → X × Bool) → (X → Bool) → ℚ := fun B h =>
      (((List.finRange m_val).filter fun i => h (B i).1 != (B i).2).length : ℚ) / (m_val : ℚ)
    (sampleBatch P hstar m_val).prob
      (fun B => !decide (|empErr B h - trueErr P hstar h| ≤ α_eff / 8)) ≤ (β / 3) / (k_rep : ℚ) := by
  intro empErr
  let errE : X → Bool := fun x => h x != hstar x
  have hm_val_pos : (0 : ℚ) < (m_val : ℚ) := by exact_mod_cast hm1
  have herr_prob : P.prob errE = trueErr P hstar h := by
    dsimp only [FinDist.prob, FinDist.expect, trueErr, errE]
    refine ratSum_congr fun q _ => by by_cases h1 : h q.1 = hstar q.1 <;> simp [h1]
  let t : ℚ := (m_val : ℚ) * (α_eff / 8)
  have ht_pos : 0 < t := mul_pos hm_val_pos (by positivity)
  have hcheb := iid_sum_chebyshev P errE m_val t ht_pos
  have hbd_prob : (sampleBatch P hstar m_val).prob
        (fun B => !decide (|empErr B h - trueErr P hstar h| ≤ α_eff / 8)) ≤
      (finVecProdDist m_val fun _ => P).prob (fun xs =>
        decide (t ≤ |((List.finRange m_val).filter fun i => errE (xs i)).length -
          (m_val : ℚ) * P.prob errE|)) := by
    change (sampleBatch P hstar m_val).expect
        (fun B => if (!decide (|empErr B h - trueErr P hstar h| ≤ α_eff / 8)) = true then (1 : ℚ) else 0) ≤
      (finVecProdDist m_val fun _ => P).expect
        (fun xs => if decide (t ≤ |(((List.finRange m_val).filter fun i => errE (xs i)).length : ℚ) -
          (m_val : ℚ) * P.prob errE|) = true then (1 : ℚ) else 0)
    rw [sampleBatch_eq_prod P hstar m_val]
    refine (finVecProdDist m_val fun _ => P).expect_le_expect fun p _ => ?_
    by_cases hn : |empErr (fun i => (p.1 i, hstar (p.1 i))) h - trueErr P hstar h| ≤ α_eff / 8
    · simp only [hn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ite_one_zero_nonneg _
    · have hgt : α_eff / 8 < |empErr (fun i => (p.1 i, hstar (p.1 i))) h - trueErr P hstar h| :=
        lt_of_not_ge hn
      have hm_ne : (m_val : ℚ) ≠ 0 := ne_of_gt hm_val_pos
      have hmul : t ≤ |(((List.finRange m_val).filter fun i => errE (p.1 i)).length : ℚ) -
          (m_val : ℚ) * P.prob errE| := by
        rw [herr_prob]
        dsimp only [t, empErr] at hgt ⊢
        calc (m_val : ℚ) * (α_eff / 8)
            ≤ (m_val : ℚ) * |(((List.finRange m_val).filter fun i =>
                h (p.1 i) != hstar (p.1 i)).length : ℚ) / (m_val : ℚ) - trueErr P hstar h| :=
              mul_le_mul_of_nonneg_left (le_of_lt hgt) (le_of_lt hm_val_pos)
          _ = |(m_val : ℚ)| * |(((List.finRange m_val).filter fun i =>
                h (p.1 i) != hstar (p.1 i)).length : ℚ) / (m_val : ℚ) - trueErr P hstar h| := by
              rw [abs_of_pos hm_val_pos]
          _ = |(m_val : ℚ) * ((((List.finRange m_val).filter fun i =>
                h (p.1 i) != hstar (p.1 i)).length : ℚ) / (m_val : ℚ) - trueErr P hstar h)| :=
              (abs_mul _ _).symm
          _ = _ := by congr 1; field_simp [hm_ne]; rfl
      have hdec : decide (t ≤ |(((List.finRange m_val).filter fun i => errE (p.1 i)).length : ℚ) -
          (m_val : ℚ) * P.prob errE|) = true := decide_eq_true hmul
      simp only [hn, decide_false, Bool.not_false, ↓reduceIte, hdec]
      exact le_refl 1
  have hk_pos : (0 : ℚ) < (k_rep : ℚ) := by exact_mod_cast hk1
  have hrat_bd : (m_val : ℚ) / 4 ≤ t ^ 2 * ((β / 3) / (k_rep : ℚ)) := by
    have h1 : 48 * (k_rep : ℚ) ≤ (m_val : ℚ) * (β * α_eff ^ 2) := (div_le_iff₀ (by positivity)).mp hm_cheb
    have h2 : (m_val : ℚ) / 4 * (k_rep : ℚ) ≤ (m_val : ℚ) * (m_val : ℚ) * (α_eff / 8) ^ 2 * (β / 3) := by
      nlinarith
    rw [← mul_div_assoc, le_div_iff₀ hk_pos]
    calc (m_val : ℚ) / 4 * (k_rep : ℚ) ≤ _ := h2
      _ = t ^ 2 * (β / 3) := by dsimp only [t]; ring
  have htot : t ^ 2 * (sampleBatch P hstar m_val).prob
        (fun B => !decide (|empErr B h - trueErr P hstar h| ≤ α_eff / 8)) ≤
      t ^ 2 * ((β / 3) / (k_rep : ℚ)) :=
    le_trans (mul_le_mul_of_nonneg_left hbd_prob (sq_nonneg t)) (le_trans hcheb hrat_bd)
  exact le_of_mul_le_mul_left htot (sq_pos_of_pos ht_pos)

private theorem blm_val_cond {X : Type} (P : FinDist X) (hstar : X → Bool)
    (E_step : ℚ) (hEs : 1 < E_step) (m_val k_rep t_gap : Nat) (α α_eff β : ℚ)
    (hm1 : 1 ≤ m_val) (hβ : 0 < β) (hα_eff_pos : 0 < α_eff)
    (hα_eff_le : α_eff ≤ α) (hα_eff_half : α_eff ≤ 1 / 2)
    (hm_gap : 4 * (t_gap : ℚ) / α_eff ≤ (m_val : ℚ))
    (ht_gap : 3 * ((k_rep + 1 : Nat) : ℚ) / (β * (E_step - 1)) ≤ (t_gap : ℚ))
    (cands : Fin k_rep → Option (X → Bool)) (B : Fin m_val → X × Bool)
    (hgc : ((List.finRange k_rep).any fun g => match cands g with
      | none => false | some h => decide (trueErr P hstar h ≤ α_eff / 2)) = true)
    (hcb : ((List.finRange k_rep).all fun g => match cands g with
      | none => true | some h => decide (|(((List.finRange m_val).filter fun i =>
          h (B i).1 != (B i).2).length : ℚ) / (m_val : ℚ) - trueErr P hstar h| ≤ α_eff / 8)) = true) :
    (valExpMech E_step hEs B cands).prob (fun h => !decide (trueErr P hstar h ≤ α)) ≤ β / 3 := by
  let empErrLen : (X → Bool) → Nat := fun h =>
    ((List.finRange m_val).filter fun i => h (B i).1 != (B i).2).length
  let empErr : (X → Bool) → ℚ := fun h => (empErrLen h : ℚ) / (m_val : ℚ)
  have hm_val_pos : (0 : ℚ) < (m_val : ℚ) := by exact_mod_cast hm1
  obtain ⟨g₀, hg₀_mem, hg₀⟩ := List.any_eq_true.mp hgc
  cases hc0 : cands g₀ with
  | none => simp [hc0] at hg₀
  | some hgood =>
      simp only [hc0, decide_eq_true_eq] at hg₀
      have hconc_g₀ := List.all_eq_true.mp hcb g₀ hg₀_mem
      rw [hc0] at hconc_g₀
      have hconc_0 := decide_eq_true_eq.mp hconc_g₀
      have hsum_err : ∀ h : X → Bool, valNatScore B (some h) + empErrLen h = m_val := fun h => by
        dsimp only [valNatScore, empErrLen]
        have hpred : (fun i : Fin m_val => h (B i).1 != (B i).2) = fun i => !(h (B i).1 == (B i).2) :=
          funext fun i => by cases h (B i).1 <;> cases (B i).2 <;> decide
        rw [hpred]
        have hbp := filter_bipartition_len (fun i => h (B i).1 == (B i).2) (List.finRange m_val)
        rw [List.length_finRange] at hbp; omega
      have hscore_good : (1 - 5 * α_eff / 8) * (m_val : ℚ) ≤ (valNatScore B (some hgood) : ℚ) := by
        have herr_le : empErr hgood ≤ 5 * α_eff / 8 := by linarith [(abs_le.mp hconc_0).2]
        have he_q : (empErrLen hgood : ℚ) ≤ (5 * α_eff / 8) * (m_val : ℚ) := (div_le_iff₀ hm_val_pos).mp herr_le
        have hsum_q : (valNatScore B (some hgood) : ℚ) + (empErrLen hgood : ℚ) = (m_val : ℚ) := by
          exact_mod_cast hsum_err hgood
        linarith
      have hmgap_q : (t_gap : ℚ) ≤ (m_val : ℚ) * (α_eff / 4) := by
        nlinarith [(div_le_iff₀ hα_eff_pos).mp hm_gap]
      have hE_gap : 3 * ((k_rep + 1 : Nat) : ℚ) / β ≤ E_step ^ t_gap := by
        have ht_le : 3 * ((k_rep + 1 : Nat) : ℚ) / β ≤ (t_gap : ℚ) * (E_step - 1) := by
          have h1 := (div_le_iff₀ (by positivity : 0 < β * (E_step - 1))).mp ht_gap
          rw [div_le_iff₀ hβ]
          calc 3 * ((k_rep + 1 : Nat) : ℚ) ≤ (t_gap : ℚ) * (β * (E_step - 1)) := h1
            _ = (t_gap : ℚ) * (E_step - 1) * β := by ring
        linarith [ratPow_bernoulli (le_of_lt hEs) t_gap]
      have hbad_score : ∀ (o : Option (X → Bool)),
          (!decide (trueErr P hstar (o.getD (fun _ => false)) ≤ α)) = true →
          (match o with | none => True | some h => decide (|empErr h - trueErr P hstar h| ≤ α_eff / 8) = true) →
          valNatScore B o + t_gap ≤ valNatScore B (some hgood) := by
        intro o hbad hco
        have hgt_eff : α_eff < trueErr P hstar (o.getD (fun _ => false)) := by
          have h1 : α < trueErr P hstar (o.getD (fun _ => false)) := by simpa using hbad
          linarith
        cases o with
        | none =>
            have h14 : α_eff / 4 ≤ 1 - 5 * α_eff / 8 := by linarith
            have hmgap_q' : (t_gap : ℚ) ≤ (α_eff / 4) * (m_val : ℚ) := by linarith
            have hle_q : (t_gap : ℚ) ≤ (valNatScore B (some hgood) : ℚ) :=
              le_trans hmgap_q' (le_trans (mul_le_mul_of_nonneg_right h14 (le_of_lt hm_val_pos)) hscore_good)
            have hn_le : t_gap ≤ valNatScore B (some hgood) := by exact_mod_cast hle_q
            change 0 + t_gap ≤ valNatScore B (some hgood); omega
        | some h =>
            have hch := decide_eq_true_eq.mp hco
            dsimp only [Option.getD] at hgt_eff
            have herr_ge : 7 * α_eff / 8 < empErr h := by linarith [(abs_le.mp hch).1, hgt_eff]
            have he_q : (7 * α_eff / 8) * (m_val : ℚ) < (empErrLen h : ℚ) := (lt_div_iff₀ hm_val_pos).mp herr_ge
            have hsum_q : (valNatScore B (some h) : ℚ) + (empErrLen h : ℚ) = (m_val : ℚ) := by
              exact_mod_cast hsum_err h
            have hle_q : (valNatScore B (some h) : ℚ) + (t_gap : ℚ) ≤ (valNatScore B (some hgood) : ℚ) := by
              linarith
            exact_mod_cast hle_q
      let sc : Option (X → Bool) → ℚ := fun o => E_step ^ (valNatScore B o)
      let Z : ℚ := 1 + ratSum (List.finRange k_rep) fun g => sc (cands g)
      have hZ_ge : sc (some hgood) ≤ Z := by
        have h1 : sc (cands g₀) ≤ ratSum (List.finRange k_rep) fun g => sc (cands g) :=
          single_le_ratSum_of_nonneg (fun g _ => pow_nonneg (by linarith) _) hg₀_mem
        rw [hc0] at h1; dsimp only [Z]; linarith
      have hZ_pos : 0 < Z := lt_of_lt_of_le (pow_pos (by linarith : 0 < E_step) _) hZ_ge
      have hratio_bd : ∀ o : Option (X → Bool),
          valNatScore B o + t_gap ≤ valNatScore B (some hgood) →
          sc o / Z ≤ (β / 3) / ((k_rep + 1 : Nat) : ℚ) := fun o hgap => by
        have hpow_mul : sc o * E_step ^ t_gap ≤ sc (some hgood) := by
          obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hgap
          have h1 : sc o * E_step ^ t_gap = E_step ^ (valNatScore B o + t_gap) :=
            (pow_add E_step (valNatScore B o) t_gap).symm
          have h2 : sc (some hgood) = E_step ^ (valNatScore B o + t_gap) * E_step ^ r := by
            dsimp only [sc]; rw [hr, pow_add]
          rw [h1, h2]
          exact le_mul_of_one_le_right (pow_nonneg (by linarith : 0 ≤ E_step) _)
            (one_le_pow₀ (le_of_lt hEs))
        have h1 : sc o * (3 * ((k_rep + 1 : Nat) : ℚ) / β) ≤ Z :=
          le_trans (mul_le_mul_of_nonneg_left hE_gap (pow_nonneg (by linarith) _)) (le_trans hpow_mul hZ_ge)
        have hkp : (0 : ℚ) < ((k_rep + 1 : Nat) : ℚ) := by exact_mod_cast Nat.succ_pos k_rep
        rw [div_le_div_iff₀ hZ_pos hkp]
        calc sc o * ((k_rep + 1 : Nat) : ℚ)
            = (β / 3) * (sc o * (3 * ((k_rep + 1 : Nat) : ℚ) / β)) := by
              have hb : β ≠ 0 := ne_of_gt hβ; field_simp [hb]
          _ ≤ (β / 3) * Z := mul_le_mul_of_nonneg_left h1 (by positivity)
      dsimp only [FinDist.prob, FinDist.expect, valExpMech]; rw [ratSum_cons, ratSum_map]; dsimp only
      have hbot_le : (1 / Z * if (!decide (trueErr P hstar (fun _ => false) ≤ α)) = true then 1 else 0) ≤
          (β / 3) / ((k_rep + 1 : Nat) : ℚ) := by
        by_cases hbad : (!decide (trueErr P hstar (fun _ => false) ≤ α)) = true
        · simp only [hbad, ↓reduceIte, mul_one]
          simpa [sc, valNatScore] using hratio_bd none (hbad_score none hbad trivial)
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte, mul_zero]; positivity
      have hsum_le : ratSum (List.finRange k_rep) (fun g =>
            sc (cands g) / Z * if (!decide (trueErr P hstar ((cands g).getD (fun _ => false)) ≤ α)) = true
            then 1 else 0) ≤ (k_rep : ℚ) * ((β / 3) / ((k_rep + 1 : Nat) : ℚ)) := by
        calc ratSum (List.finRange k_rep) _
            ≤ ratSum (List.finRange k_rep) (fun _ => (β / 3) / ((k_rep + 1 : Nat) : ℚ)) := by
              refine ratSum_le_ratSum fun g hg_mem => ?_
              by_cases hbad : (!decide (trueErr P hstar ((cands g).getD (fun _ => false)) ≤ α)) = true
              · simp only [hbad, ↓reduceIte, mul_one]
                have hcg : match cands g with
                    | none => True | some h => decide (|empErr h - trueErr P hstar h| ≤ α_eff / 8) = true := by
                  have ha := List.all_eq_true.mp hcb g hg_mem
                  cases hcg_eq : cands g
                  · trivial
                  · simp only [hcg_eq] at ha; exact ha
                exact hratio_bd (cands g) (hbad_score (cands g) hbad hcg)
              · simp only [hbad, Bool.false_eq_true, ↓reduceIte, mul_zero]; positivity
          _ = _ := by rw [ratSum_const, List.length_finRange]
      have htot : (β / 3) / ((k_rep + 1 : Nat) : ℚ) +
          (k_rep : ℚ) * ((β / 3) / ((k_rep + 1 : Nat) : ℚ)) = β / 3 := by
        have hk_ne : ((k_rep + 1 : Nat) : ℚ) ≠ 0 := by positivity
        push_cast; field_simp [hk_ne]; ring
      linarith

/-- **`BLM '20` Global Stability → Private PAC Compiler (`blm_global_stability_to_private_pac`):**
Any randomized learner `A` achieving `trueErr ≤ α_eff / 2` with probability `≥ η > 0` on
`m_G ≥ 1` samples compiles via `blmPrivateLearner` into an `(E, δ)`-DP `(α, β)`-PAC learner
over `blmTotalSamples (mkBLMPrivParams E δ α β η) m_G` samples (independent of `|X|` and `|H|`). -/
private theorem blm_global_stability_to_private_pac_aux {X : Type} (dom : List X)
    (hdom : ∀ x : X, x ∈ dom) (P : FinDist X) (hstar : X → Bool) {m_G : Nat}
    (A : (Fin m_G → X × Bool) → FinDist (X → Bool))
    (E α β η : ℚ) (hE : 1 < E) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (ps : BLMPrivParams) (t_gap : Nat) (hW : 1 ≤ ps.W_bot) (hT : 2 ≤ ps.T_cap)
    (hW_pow : ps.W_bot ≤ stepEps E ^ (ps.T_cap - 2)) (hr1 : 1 ≤ ps.r)
    (hr_ge : 2 * (ps.T_cap : ℚ) / η + 3 / (η ^ 2) ≤ (ps.r : ℚ))
    (hk1 : 1 ≤ ps.k_rep) (hk_ge : 3 / (β * (2 / (3 * ((ps.r : ℚ) + 1)))) ≤ (ps.k_rep : ℚ))
    (hm1 : 1 ≤ ps.m_val)
    (hm_cheb : 48 * (ps.k_rep : ℚ) / (β * (min α (1 / 2)) ^ 2) ≤ (ps.m_val : ℚ))
    (hm_gap : 4 * (t_gap : ℚ) / min α (1 / 2) ≤ (ps.m_val : ℚ))
    (ht_gap : 3 * ((ps.k_rep + 1 : Nat) : ℚ) / (β * (stepEps E - 1)) ≤ (t_gap : ℚ))
    (hstable : ∃ h₀ : X → Bool,
      trueErr P hstar h₀ ≤ min α (1 / 2) / 2 ∧
      η ≤ (finDistBind (sampleBatch P hstar m_G) A).prob (fun h => funEqBool dom h h₀)) :
    (finDistBind (sampleBatch P hstar (blmTotalSamples ps m_G))
      (blmPrivateLearner dom A E hE ps hW)).prob
        (fun h => decide (trueErr P hstar h ≤ α)) ≥ 1 - β := by
  obtain ⟨h₀, hh₀_err, hh₀_hit⟩ := hstable
  let α_eff := min α (1 / 2)
  have hα_eff_pos : 0 < α_eff := lt_min hα (by norm_num)
  have hα_eff_le : α_eff ≤ α := min_le_left _ _
  have hα_eff_half : α_eff ≤ 1 / 2 := min_le_right _ _
  let E_step := stepEps E
  obtain ⟨hEs, _⟩ := stepEps_bounds hE
  let G_mech := groupHistMech dom A ps.r E_step ps.T_cap ps.W_bot hEs hW
  let D_group := finDistBind (sampleBatch P hstar (ps.r * m_G)) G_mech
  have hgroup_hit : 2 / (3 * ((ps.r : ℚ) + 1)) ≤
      D_group.prob (fun o => o.elim false (fun h => funEqBool dom h h₀)) :=
    groupHistMech_hit_ge dom hdom A P hstar h₀ hη hh₀_hit
      E_step ps.T_cap ps.r ps.W_bot hEs hW hT hW_pow hr1 hr_ge
  let goodO : Option (X → Bool) → Bool := fun o =>
    match o with | none => false | some h => decide (trueErr P hstar h ≤ α_eff / 2)
  have hgood_mono : D_group.prob (fun o => o.elim false (fun h => funEqBool dom h h₀)) ≤
      D_group.prob goodO := by
    refine D_group.expect_le_expect fun q _ => ?_
    cases q.1 with
    | none => simp [goodO]
    | some h =>
        by_cases heq : funEqBool dom h h₀ = true
        · have hfn : h = h₀ := funext fun x => beq_iff_eq.mp (List.all_eq_true.mp heq x (hdom x))
          have hdec : decide (trueErr P hstar h₀ ≤ α_eff / 2) = true := decide_eq_true hh₀_err
          rw [hfn]; simp only [Option.elim, funEqBool_refl, goodO, hdec, ↓reduceIte, le_refl]
        · simp [heq]; exact ite_one_zero_nonneg _
  let p_group := 2 / (3 * ((ps.r : ℚ) + 1))
  have hp_group_pos : 0 < p_group := by dsimp only [p_group]; positivity
  let D_cands := finVecProdDist ps.k_rep (fun _ => D_group)
  let goodCands : (Fin ps.k_rep → Option (X → Bool)) → Bool := fun cands =>
    (List.finRange ps.k_rep).any fun g => goodO (cands g)
  have hmiss_cands : D_cands.prob (fun c => !goodCands c) ≤ β / 3 := by
    have hhit := iid_any_hit_ge D_group goodO (le_of_lt hp_group_pos) (le_trans hgroup_hit hgood_mono) ps.k_rep
    have hc_ge : 3 / (β * p_group) ≤ (ps.k_rep : ℚ) := hk_ge
    have hk_den : 3 / β ≤ (ps.k_rep : ℚ) * p_group := (div_le_iff₀ hp_group_pos).mp (by rwa [← div_div] at hc_ge)
    have h1 : 1 / (1 + (ps.k_rep : ℚ) * p_group) ≤ β / 3 := by
      have hden_pos : 0 < 1 + (ps.k_rep : ℚ) * p_group := by
        have hk0 : (0 : ℚ) ≤ (ps.k_rep : ℚ) := Nat.cast_nonneg _
        linarith [mul_nonneg hk0 (le_of_lt hp_group_pos)]
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 3), one_mul]
      have h3 : 3 ≤ β * ((ps.k_rep : ℚ) * p_group) := (div_le_iff₀ hβ).mp hk_den |>.trans_eq (mul_comm _ _)
      nlinarith
    have hcompl : D_cands.prob goodCands + D_cands.prob (fun c => !goodCands c) = 1 := by
      dsimp only [FinDist.prob]; rw [← D_cands.expect_add]
      calc D_cands.expect (fun c => (if goodCands c then 1 else 0) + (if !goodCands c then 1 else 0))
          = D_cands.expect (fun _ => (1 : ℚ)) := by
            dsimp only [FinDist.expect]; exact ratSum_congr fun q _ => by cases goodCands q.1 <;> simp
        _ = 1 := D_cands.expect_const 1
    linarith
  let empErr : (Fin ps.m_val → X × Bool) → (X → Bool) → ℚ := fun B h =>
    (((List.finRange ps.m_val).filter fun i => h (B i).1 != (B i).2).length : ℚ) / (ps.m_val : ℚ)
  let concB : (Fin ps.m_val → X × Bool) → (Fin ps.k_rep → Option (X → Bool)) → Bool := fun B cands =>
    (List.finRange ps.k_rep).all fun g => match cands g with
      | none => true | some h => decide (|empErr B h - trueErr P hstar h| ≤ α_eff / 8)
  have hall_conc : ∀ cands : Fin ps.k_rep → Option (X → Bool),
      (sampleBatch P hstar ps.m_val).prob (fun B => !concB B cands) ≤ β / 3 := fun cands => by
    let badG : Fin ps.k_rep → (Fin ps.m_val → X × Bool) → Bool := fun g B =>
      match cands g with | none => false | some h => !decide (|empErr B h - trueErr P hstar h| ≤ α_eff / 8)
    have hnot : ∀ B : Fin ps.m_val → X × Bool,
        (!concB B cands) = (List.finRange ps.k_rep).any (fun g => badG g B) := fun B => by
      dsimp only [concB, badG]
      by_cases hct : ((List.finRange ps.k_rep).all fun g => match cands g with
          | none => true | some h => decide (|empErr B h - trueErr P hstar h| ≤ α_eff / 8)) = true
      · rw [hct, Bool.not_true]; symm; by_contra htr
        obtain ⟨g, _, hg⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false htr)
        have ha := List.all_eq_true.mp hct g (List.mem_finRange g)
        cases hc : cands g <;> simp [hc] at ha hg; linarith
      · have hcf : ((List.finRange ps.k_rep).all fun g => match cands g with
            | none => true | some h => decide (|empErr B h - trueErr P hstar h| ≤ α_eff / 8)) = false :=
          Bool.eq_false_iff.mpr hct
        rw [hcf, Bool.not_false]; symm; rw [List.any_eq_true]
        obtain ⟨g, hm, hgf⟩ := List.all_eq_false.mp hcf
        refine ⟨g, hm, ?_⟩
        cases hc : cands g <;> simp [hc] at hgf ⊢; simpa using hgf
    have hu := finDistProb_any_le (sampleBatch P hstar ps.m_val) (List.finRange ps.k_rep) badG
    have hprob_eq : (sampleBatch P hstar ps.m_val).prob (fun B => !concB B cands) =
        (sampleBatch P hstar ps.m_val).prob (fun B => (List.finRange ps.k_rep).any fun g => badG g B) := by
      dsimp only [FinDist.prob]; exact finDist_expect_congr _ fun B => by simp only [hnot B]
    rw [hprob_eq]
    refine le_trans hu ?_
    have hterm : ∀ g ∈ List.finRange ps.k_rep,
        (sampleBatch P hstar ps.m_val).prob (badG g) ≤ (β / 3) / (ps.k_rep : ℚ) := fun g _ => by
      dsimp only [badG]; cases hc : cands g
      · simp only [FinDist.prob, FinDist.expect, Bool.false_eq_true, ↓reduceIte, mul_zero, ratSum_const]
        exact div_nonneg (by positivity) (Nat.cast_nonneg _)
      · exact blm_single_conc P hstar ps.m_val ps.k_rep α_eff β hm1 hk1 hβ hα_eff_pos hm_cheb _
    calc ratSum (List.finRange ps.k_rep) (fun g => (sampleBatch P hstar ps.m_val).prob (badG g))
        ≤ ratSum (List.finRange ps.k_rep) (fun _ => (β / 3) / (ps.k_rep : ℚ)) := ratSum_le_ratSum hterm
      _ = (ps.k_rep : ℚ) * ((β / 3) / (ps.k_rep : ℚ)) := by rw [ratSum_const, List.length_finRange]
      _ = β / 3 := by
          have hkne : (ps.k_rep : ℚ) ≠ 0 := by exact_mod_cast (by omega : ps.k_rep ≠ 0)
          field_simp [hkne]
  have hval_cond : ∀ (cands : Fin ps.k_rep → Option (X → Bool)) (B : Fin ps.m_val → X × Bool),
      goodCands cands = true → concB B cands = true →
      (valExpMech E_step hEs B cands).prob (fun h => !decide (trueErr P hstar h ≤ α)) ≤ β / 3 :=
    fun cands B hgc hcb => blm_val_cond P hstar E_step hEs ps.m_val ps.k_rep t_gap α α_eff β
      hm1 hβ hα_eff_pos hα_eff_le hα_eff_half hm_gap ht_gap cands B hgc hcb
  have hjoint : (finDistBind (sampleBatch P hstar (blmTotalSamples ps m_G))
        (blmPrivateLearner dom A E hE ps hW)).prob
      (fun h => !decide (trueErr P hstar h ≤ α)) ≤ β := by
    let errB : (X → Bool) → Bool := fun h => !decide (trueErr P hstar h ≤ α)
    have hm_split : blmTotalSamples ps m_G = ps.m_val + ps.k_rep * (ps.r * m_G) := by
      dsimp only [blmTotalSamples]; omega
    rw [finDistProb_bind]
    have hs1 : (sampleBatch P hstar (blmTotalSamples ps m_G)).expect (fun S =>
          (blmPrivateLearner dom A E hE ps hW S).prob errB) =
        (sampleBatch P hstar (ps.m_val + ps.k_rep * (ps.r * m_G))).expect (fun S =>
          (blmPrivateLearner dom A E hE ps hW (fun i => S ⟨i.val, by omega⟩)).prob errB) :=
      (sampleBatch_cast_expect P hstar hm_split.symm
        (fun S => (blmPrivateLearner dom A E hE ps hW S).prob errB)).symm
    rw [hs1, sampleBatch_add_right P hstar ps.m_val (ps.k_rep * (ps.r * m_G))]
    have hs2 : (sampleBatch P hstar (ps.k_rep * (ps.r * m_G))).expect (fun S_pref =>
          (sampleBatch P hstar ps.m_val).expect fun B_val =>
            (blmPrivateLearner dom A E hE ps hW (fun i =>
              mergeVecRight S_pref B_val ⟨i.val, by omega⟩)).prob errB) =
        D_cands.expect (fun cands => (sampleBatch P hstar ps.m_val).expect fun B_val =>
          (valExpMech E_step hEs B_val cands).prob errB) := by
      have harg : (sampleBatch P hstar (ps.k_rep * (ps.r * m_G))).expect (fun S_pref =>
            (sampleBatch P hstar ps.m_val).expect fun B_val =>
              (blmPrivateLearner dom A E hE ps hW (fun i =>
                mergeVecRight S_pref B_val ⟨i.val, by omega⟩)).prob errB) =
          (sampleBatch P hstar (ps.k_rep * (ps.r * m_G))).expect (fun S_pref =>
            (finVecProdDist ps.k_rep fun g => G_mech (splitBatch ps.k_rep (ps.r * m_G) S_pref g)).expect
              fun cands => (sampleBatch P hstar ps.m_val).expect fun B_val =>
                (valExpMech E_step hEs B_val cands).prob errB) := by
        have hstep1 : ∀ S_pref : Fin (ps.k_rep * (ps.r * m_G)) → X × Bool,
            ∀ B_val : Fin ps.m_val → X × Bool,
            (blmPrivateLearner dom A E hE ps hW
              (fun i => mergeVecRight S_pref B_val ⟨i.val, by omega⟩)).prob errB =
            (finVecProdDist ps.k_rep fun g => G_mech (splitBatch ps.k_rep (ps.r * m_G) S_pref g)).expect
              fun cands => (valExpMech E_step hEs B_val cands).prob errB := fun S_pref B_val => by
          dsimp only [blmPrivateLearner]; rw [finDistProb_bind]
          have hpref : (fun i : Fin (ps.k_rep * (ps.r * m_G)) =>
                mergeVecRight S_pref B_val ⟨i.val, by omega⟩) = S_pref := by
            funext i; dsimp only [mergeVecRight]; simp [i.isLt]
          have hbval : (fun j : Fin ps.m_val => mergeVecRight S_pref B_val
                ⟨ps.k_rep * (ps.r * m_G) + j.val, by omega⟩) = B_val := by
            funext j; dsimp only [mergeVecRight]
            simp [show ¬ (ps.k_rep * (ps.r * m_G) + j.val < ps.k_rep * (ps.r * m_G)) by omega]
          simp only [hpref, hbval]; rfl
        refine finDist_expect_congr _ fun S_pref => ?_
        rw [show (fun B_val => (blmPrivateLearner dom A E hE ps hW _).prob errB) = _ from
          funext (hstep1 S_pref)]
        exact finDist_expect_comm (sampleBatch P hstar ps.m_val) _ _
      rw [harg]
      let K_outer : (Fin ps.k_rep → Option (X → Bool)) → ℚ := fun cands =>
        (sampleBatch P hstar ps.m_val).expect fun B_val => (valExpMech E_step hEs B_val cands).prob errB
      rw [sampleBatch_splitBatch_expect P hstar ps.k_rep (ps.r * m_G)
        (fun gs => (finVecProdDist ps.k_rep fun g => G_mech (gs g)).expect K_outer)]
      rw [(finDistExpect_bind (finVecProdDist ps.k_rep fun _ => sampleBatch P hstar (ps.r * m_G))
        (fun gs => finVecProdDist ps.k_rep fun g => G_mech (gs g)) K_outer).symm, finDistBind_finVecProdDist]
    rw [hs2]
    have hpt_bd : ∀ cands : Fin ps.k_rep → Option (X → Bool),
        (sampleBatch P hstar ps.m_val).expect (fun B_val => (valExpMech E_step hEs B_val cands).prob errB) ≤
        (if !goodCands cands then (1 : ℚ) else 0) +
        (sampleBatch P hstar ps.m_val).prob (fun B_val => !concB B_val cands) + (β / 3) := fun cands => by
      by_cases hgc : goodCands cands = true
      · simp only [hgc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
        dsimp only [FinDist.prob]
        rw [← (sampleBatch P hstar ps.m_val).expect_const (β / 3), ← (sampleBatch P hstar ps.m_val).expect_add]
        refine (sampleBatch P hstar ps.m_val).expect_le_expect fun p _ => ?_
        by_cases hcb : concB p.1 cands = true
        · simp only [hcb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
          exact hval_cond cands p.1 hgc hcb
        · have hcbf : concB p.1 cands = false := Bool.eq_false_iff.mpr hcb
          simp only [hcbf, Bool.not_false, ↓reduceIte]
          have hle1 : (valExpMech E_step hEs p.1 cands).expect
              (fun a => if errB a = true then (1 : ℚ) else 0) ≤ 1 :=
            (finDistProb_bounds (valExpMech E_step hEs p.1 cands) errB).2
          linarith
      · have hngc : (!goodCands cands) = true := by simp [hgc]
        simp only [hngc, ↓reduceIte]
        have hle1 : (sampleBatch P hstar ps.m_val).expect (fun B_val =>
            (valExpMech E_step hEs B_val cands).prob errB) ≤ 1 := by
          calc (sampleBatch P hstar ps.m_val).expect _ ≤
              (sampleBatch P hstar ps.m_val).expect (fun _ => (1 : ℚ)) :=
                (sampleBatch P hstar ps.m_val).expect_le_expect fun p _ => (finDistProb_bounds _ _).2
            _ = 1 := (sampleBatch P hstar ps.m_val).expect_const 1
        linarith [(finDistProb_bounds (sampleBatch P hstar ps.m_val) (fun B_val => !concB B_val cands)).1]
    have hconc_exp : D_cands.expect (fun cands =>
          (sampleBatch P hstar ps.m_val).prob (fun B_val => !concB B_val cands)) ≤ β / 3 :=
      calc D_cands.expect _ ≤ D_cands.expect (fun _ => β / 3) := D_cands.expect_le_expect fun p _ => hall_conc p.1
        _ = β / 3 := D_cands.expect_const _
    calc D_cands.expect (fun cands =>
            (sampleBatch P hstar ps.m_val).expect fun B_val => (valExpMech E_step hEs B_val cands).prob errB)
        ≤ D_cands.expect (fun cands => (if !goodCands cands then (1 : ℚ) else 0) +
            ((sampleBatch P hstar ps.m_val).prob (fun B_val => !concB B_val cands) + β / 3)) :=
          D_cands.expect_le_expect fun p _ => by linarith [hpt_bd p.1]
      _ = D_cands.prob (fun c => !goodCands c) +
            D_cands.expect (fun cands => (sampleBatch P hstar ps.m_val).prob (fun B_val => !concB B_val cands)) +
            β / 3 := by
          dsimp only [FinDist.prob]; rw [D_cands.expect_add, D_cands.expect_add, D_cands.expect_const]; ring
      _ ≤ β / 3 + β / 3 + β / 3 := add_le_add (add_le_add hmiss_cands hconc_exp) (le_refl _)
      _ = β := by ring
  have hcompl : (finDistBind (sampleBatch P hstar (blmTotalSamples ps m_G))
        (blmPrivateLearner dom A E hE ps hW)).prob (fun h => decide (trueErr P hstar h ≤ α)) +
      (finDistBind (sampleBatch P hstar (blmTotalSamples ps m_G))
        (blmPrivateLearner dom A E hE ps hW)).prob (fun h => !decide (trueErr P hstar h ≤ α)) = 1 := by
    let D_out := finDistBind (sampleBatch P hstar (blmTotalSamples ps m_G)) (blmPrivateLearner dom A E hE ps hW)
    dsimp only [FinDist.prob]; rw [← D_out.expect_add]
    calc D_out.expect (fun h => (if decide (trueErr P hstar h ≤ α) then 1 else 0) +
          (if !decide (trueErr P hstar h ≤ α) then 1 else 0))
        = D_out.expect (fun _ => (1 : ℚ)) := by
          dsimp only [FinDist.expect]
          exact ratSum_congr fun q _ => by cases decide (trueErr P hstar q.1 ≤ α) <;> simp
      _ = 1 := D_out.expect_const 1
  linarith

/-- **`BLM '20` Global Stability → Private PAC Compiler (`blm_global_stability_to_private_pac`):**
Any randomized learner `A` achieving `trueErr ≤ α_eff / 2` with probability `≥ η > 0` on
`m_G ≥ 1` samples compiles via `blmPrivateLearner` into an `(E, δ)`-DP `(α, β)`-PAC learner
over `blmTotalSamples (mkBLMPrivParams E δ α β η) m_G` samples (independent of `|X|` and `|H|`). -/
theorem blm_global_stability_to_private_pac {X : Type} (dom : List X) (hdom : ∀ x : X, x ∈ dom)
    (P : FinDist X) (hstar : X → Bool) {m_G : Nat} (hm : 1 ≤ m_G)
    (A : (Fin m_G → X × Bool) → FinDist (X → Bool))
    (E δ α β η : ℚ) (hE : 1 < E) (hδ : 0 < δ) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (hstable : ∃ h₀ : X → Bool,
      trueErr P hstar h₀ ≤ min α (1 / 2) / 2 ∧
      η ≤ (finDistBind (sampleBatch P hstar m_G) A).prob (fun h => funEqBool dom h h₀)) :
    let ps := mkBLMPrivParams E δ α β η
    have hW : 1 ≤ ps.W_bot := by dsimp only [ps, mkBLMPrivParams]; exact_mod_cast le_max_left 1 _
    IsDatasetDP (blmPrivateLearner dom A E hE ps hW) E δ ∧
    (finDistBind (sampleBatch P hstar (blmTotalSamples ps m_G))
      (blmPrivateLearner dom A E hE ps hW)).prob
        (fun h => decide (trueErr P hstar h ≤ α)) ≥ 1 - β := by
  intro ps hW
  refine ⟨blmPrivateLearner_dp dom hdom A E δ α β η hE hδ hm, ?_⟩
  let α_eff := min α (1 / 2)
  have hα_eff_pos : 0 < α_eff := lt_min hα (by norm_num)
  let E_step := stepEps E
  obtain ⟨hEs, _⟩ := stepEps_bounds hE
  have he0 : 0 < E_step - 1 := by linarith
  let t_gap := ratCeil (3 * ((ps.k_rep + 1 : Nat) : ℚ) / (β * (E_step - 1)))
  have hT : 2 ≤ ps.T_cap := by dsimp only [ps, mkBLMPrivParams]; omega
  have hW_pow : ps.W_bot ≤ E_step ^ (ps.T_cap - 2) := by
    have ht_diff : ps.T_cap - 2 = ratCeil ((ps.W_bot - 1) / (E_step - 1)) := by
      dsimp only [ps, mkBLMPrivParams, E_step]; omega
    rw [ht_diff]
    have hc := (ratCeil_spec ((ps.W_bot - 1) / (E_step - 1)) (div_nonneg (by linarith) (le_of_lt he0))).1
    have hmul := (div_le_iff₀ he0).mp hc
    linarith [ratPow_bernoulli (le_of_lt hEs) (ratCeil ((ps.W_bot - 1) / (E_step - 1)))]
  have hr1 : 1 ≤ ps.r := by dsimp only [ps, mkBLMPrivParams]; exact le_max_left _ _
  have hr_ge : 2 * (ps.T_cap : ℚ) / η + 3 / (η ^ 2) ≤ (ps.r : ℚ) := by
    have hc := (ratCeil_spec (2 * (ps.T_cap : ℚ) / η + 3 / (η ^ 2)) (by positivity)).1
    have hle : ratCeil (2 * (ps.T_cap : ℚ) / η + 3 / (η ^ 2)) ≤ ps.r := by
      dsimp only [ps, mkBLMPrivParams]; exact le_max_right _ _
    exact le_trans hc (by exact_mod_cast hle)
  have hk1 : 1 ≤ ps.k_rep := by dsimp only [ps, mkBLMPrivParams]; exact le_max_left _ _
  have hk_ge : 3 / (β * (2 / (3 * ((ps.r : ℚ) + 1)))) ≤ (ps.k_rep : ℚ) := by
    have hc := (ratCeil_spec (3 / (β * (2 / (3 * ((ps.r : ℚ) + 1))))) (by positivity)).1
    have hle : ratCeil (3 / (β * (2 / (3 * ((ps.r : ℚ) + 1))))) ≤ ps.k_rep := by
      dsimp only [ps, mkBLMPrivParams]; exact le_max_right _ _
    exact le_trans hc (by exact_mod_cast hle)
  have hm1 : 1 ≤ ps.m_val := by dsimp only [ps, mkBLMPrivParams]; exact le_max_left _ _
  have hm_cheb : 48 * (ps.k_rep : ℚ) / (β * α_eff ^ 2) ≤ (ps.m_val : ℚ) := by
    have hc := (ratCeil_spec (48 * (ps.k_rep : ℚ) / (β * α_eff ^ 2)) (by positivity)).1
    have hle : ratCeil (48 * (ps.k_rep : ℚ) / (β * α_eff ^ 2)) ≤ ps.m_val := by
      dsimp only [ps, mkBLMPrivParams]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans hc (by exact_mod_cast hle)
  have hm_gap : 4 * (t_gap : ℚ) / α_eff ≤ (ps.m_val : ℚ) := by
    have hc := (ratCeil_spec (4 * (t_gap : ℚ) / α_eff) (by positivity)).1
    have hle : ratCeil (4 * (t_gap : ℚ) / α_eff) ≤ ps.m_val := by
      dsimp only [ps, mkBLMPrivParams, t_gap, E_step, α_eff]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact le_trans hc (by exact_mod_cast hle)
  have ht_gap : 3 * ((ps.k_rep + 1 : Nat) : ℚ) / (β * (E_step - 1)) ≤ (t_gap : ℚ) :=
    (ratCeil_spec _ (by positivity)).1
  exact blm_global_stability_to_private_pac_aux dom hdom P hstar A E α β η hE hα hβ hη
    ps t_gap hW hT hW_pow hr1 hr_ge hk1 hk_ge hm1 hm_cheb hm_gap ht_gap hstable

private theorem treeSamples_succ_pos (m₀ k : Nat) (hm₀ : 1 ≤ m₀) : 1 ≤ treeSamples m₀ (k + 1) := by
  dsimp only [treeSamples]; omega

/-- Explicit domain-independent sample complexity `blmSampleBudget d E δ α β` for
finite-Littlestone `(E, δ)`-DP private PAC learning (`BLM '20`). -/
def blmSampleBudget (d : Nat) (E δ α β : ℚ) : Nat :=
  let α_eff := min α (1 / 2)
  let m₀ := ratCeil (2 / α_eff)
  let m_G := treeSamples m₀ (d + 1)
  let η := stabProb d / (4 * ((d + 1 : Nat) : ℚ))
  blmTotalSamples (mkBLMPrivParams E δ α β η) m_G

/-- **`BLM '20` Main Theorem (`blm_ldim_to_private_pac`):**
Every hypothesis class `H` of Littlestone dimension `≤ d` (`¬ HasLdimAtLeast H (d + 1)`) over a
finite domain `dom` is `(α, β)`-PAC learnable with `(E, δ)`-differential privacy using
`blmSampleBudget d E δ α β` samples — depending **only** on `(d, E, δ, α, β)` and completely
independent of `dom.length` and `H.length`. -/
theorem blm_ldim_to_private_pac {X : Type} (dom : List X) (hdom : ∀ x : X, x ∈ dom)
    (H : List (X → Bool)) (d : Nat) (hldim : ¬ HasLdimAtLeast H (d + 1))
    (P : FinDist X) (hstar : X → Bool) (hH : hstar ∈ H)
    {E δ α β : ℚ} (hE : 1 < E) (hδ : 0 < δ) (hα : 0 < α) (hβ : 0 < β) :
    let α_eff := min α (1 / 2)
    let m₀ := ratCeil (2 / α_eff)
    let η := stabProb d / (4 * ((d + 1 : Nat) : ℚ))
    let ps := mkBLMPrivParams E δ α β η
    have hW : 1 ≤ ps.W_bot := by dsimp only [ps, mkBLMPrivParams]; exact_mod_cast le_max_left 1 _
    IsDatasetDP (blmPrivateLearner dom (blmTournament dom H d m₀) E hE ps hW) E δ ∧
    (finDistBind (sampleBatch P hstar (blmSampleBudget d E δ α β))
      (blmPrivateLearner dom (blmTournament dom H d m₀) E hE ps hW)).prob
        (fun h => decide (trueErr P hstar h ≤ α)) ≥ 1 - β := by
  intro α_eff m₀ η ps hW
  have hα_eff_pos : 0 < α_eff := lt_min hα (by norm_num)
  have hm₀_pos : 1 ≤ m₀ := by
    have hc := (ratCeil_spec (2 / α_eff) (by positivity)).1
    by_contra hlt; have h0 : m₀ = 0 := by omega
    dsimp only [m₀] at h0; rw [h0] at hc; norm_num at hc; linarith [(by positivity : 0 < 2 / α_eff)]
  have hm_G : 1 ≤ treeSamples m₀ (d + 1) := treeSamples_succ_pos m₀ d hm₀_pos
  have hη_pos : 0 < η := by have := (stabProb_bounds d).1; dsimp only [η]; positivity
  exact blm_global_stability_to_private_pac dom hdom P hstar hm_G (blmTournament dom H d m₀)
    E δ α β η hE hδ hα hβ hη_pos (blm_ldim_to_global_stability dom hdom H d hldim P hstar hH hα_eff_pos)

private theorem one_le_ratCeil_here {q : ℚ} (hq : 1 ≤ q) : 1 ≤ ratCeil q := by
  have hc := (ratCeil_spec q (by linarith)).1
  by_contra hlt; have h0 : ratCeil q = 0 := by omega
  rw [h0] at hc; norm_num at hc; linarith

/-- **Bidirectional `ALMM '19` + `BLM '20` Equivalence (`almm_blm_private_pac_iff_finite_ldim`):**
Synthesizes both directions of the Fundamental Theorem of Private PAC Learning:
1. **Finite-`Ldim` Positive Direction (`BLM '20`):** Any `H` with `Ldim(H) ≤ d` admits an
   `(E, δ)`-DP `(α, β)`-PAC learner (`blmPrivateLearner` of `blmTournament`) with sample size
   `blmSampleBudget d E δ α β`, completely independent of domain cardinality `|X|` and `|H|`.
2. **Unbounded-`Ldim` Negative Direction (`ALMM '19`):** Any `H` satisfying `HasLdimAtLeast H (almmDepth (K + 1))`
   contains an embedded `ThresholdSeq X H (K + 1)`, triggering `(E, δ)`-DP impossibility
   (`almm_threshold_to_dp_impossible_proper`) once `K` exceeds the Ramsey / packing bounds. -/
theorem almm_blm_private_pac_iff_finite_ldim :
    (∀ {X : Type} (dom : List X), (∀ x : X, x ∈ dom) →
        ∀ (H : List (X → Bool)) (d : Nat), ¬ HasLdimAtLeast H (d + 1) →
        ∀ (P : FinDist X) (hstar : X → Bool), hstar ∈ H →
        ∀ {E δ α β : ℚ} (hE : 1 < E), 0 < δ → 0 < α → 0 < β →
        let m₀ := ratCeil (2 / min α (1 / 2))
        let η := stabProb d / (4 * ((d + 1 : Nat) : ℚ))
        let ps := mkBLMPrivParams E δ α β η
        have hW : 1 ≤ ps.W_bot := by dsimp only [ps, mkBLMPrivParams]; exact_mod_cast le_max_left 1 _
        IsDatasetDP (blmPrivateLearner dom (blmTournament dom H d m₀) E hE ps hW) E δ ∧
        (finDistBind (sampleBatch P hstar (blmSampleBudget d E δ α β))
          (blmPrivateLearner dom (blmTournament dom H d m₀) E hE ps hW)).prob
            (fun h => decide (trueErr P hstar h ≤ α)) ≥ 1 - β) ∧
    (∀ {X : Type} {H : List (X → Bool)} {K : Nat},
      HasLdimAtLeast H (almmDepth (K + 1)) →
      ∃ ts : ThresholdSeq X H (K + 1),
        (∀ {n : Nat} (hn : 1 ≤ n) {E δ : ℚ} (hE : 1 ≤ E), 0 ≤ δ → 256 * (n : ℚ) * δ ≤ 1 →
          (let m := 256 * ratCeil E * n ^ 2
           hyperRamsey m (m - 1) (m + 2 * (ratCeil (2 * (5 / 4 : ℚ) ^ 2 * (m : ℚ)) + 1)) ≤ K) →
          ∀ (L : (Fin n → X × Bool) → FinDist (X → Bool)),
            IsDatasetDP L E δ →
            (∀ S p, p ∈ (L S).weights → ∃ i : Fin (K + 2), p.1 = ts.hs i) →
            (∀ (D : Fin (256 * ratCeil E * n ^ 2) → X × Bool),
              (∃ u : Fin (K + 2), ∀ r, ts.hs u (D r).1 = (D r).2) →
              (subsampleMech (by
                have hc := one_le_ratCeil_here hE
                have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
                exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 256) hc) hn2
                : 1 ≤ 256 * ratCeil E * n ^ 2) L D).prob
                  (fun h => decide (datasetErr (by
                    have hc := one_le_ratCeil_here hE
                    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
                    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 256) hc) hn2
                    : 1 ≤ 256 * ratCeil E * n ^ 2) D h ≤ 1 / 16)) ≥ 15 / 16) →
            False)) := by
  refine ⟨fun dom hdom H d hldim P hstar hH E δ α β hE hδ hα hβ =>
      blm_ldim_to_private_pac dom hdom H d hldim P hstar hH hE hδ hα hβ,
    fun {X H K} hld => let ⟨ts⟩ := almm_ldim_to_threshold (K + 1) H hld
      ⟨ts, fun hn E δ hE hδ0 hδ hK L hdp hpr hpac =>
        almm_threshold_to_dp_impossible_proper hn ts hE hδ0 hδ hK L hdp hpr hpac⟩⟩

end PNP.BLMPrivatePACStableHistCore

