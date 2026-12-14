/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import PNP.KM15ChainDecreaseAndConnector

/-!
# General Upper Bound (`Theorem 2`), Exact Post/Łukasiewicz Inversion Complexity (`Theorem 3`),
Markov's Boolean Theorem, and Exact Shannon Functions (`Theorem 4`)

This module completes the formalization of V. V. Kochergin and A. V. Mikhailovich,
*Inversion Complexity of Functions of Multi-Valued Logic* (*Discrete Mathematics and Applications*
27(3):163–168, 2017, `doi:10.1515/dma-2017-0030`; *Diskretnaya Matematika* 28(4):69–76, 2016,
`doi:10.4213/dm1394`; `arXiv:1510.05942`), including:

1. **General Upper Bound (`Theorem 2`) and Unconditional `Theorem 1`:**
   - Constructive layer-partition synthesis proving `I_B(F) ≤ Nat.clog (u(B)) (d(F) + 1)` over
     every non-monotone basis `B = M_k ∪ {ω_1, ..., ω_p}`.
   - Uses downward-closed prefix sets `U_t` (`α ∈ U_t ∧ β ≤ α → β ∈ U_t`), the weakened
     chain-gluing invariant `α̃_i ∉ U_{i-1}` with endpoint deduplication for the final layer `T_s`,
     and threshold indicators `λ_j` defined for every `j ∈ E_k` including `λ_0 ≡ 1`.
   - Also formally records the `NAND_2` witness refuting the stricter claim that `β < α ∈ T_i`
     forces `β ∈ U_{i-1}`.
2. **Exact Post and Łukasiewicz Characterization (`Theorem 3`) and Markov's Boolean Theorem:**
   - Proves `d(B_P) = 1, u(B_P) = 2` and `d(B_L) = k - 1, u(B_L) = k`, yielding exact equalities
     `I_{B_P}(F) = Nat.clog 2 (d(F) + 1)` and `I_{B_L}(F) = Nat.clog k (d(F) + 1)` for all
     `k ≥ 2` and all multi-output systems `F`.
   - Explicitly refutes the printed `log_{k-1}` base erratum on `k = 3`, `F = {2 - x}`.
   - Specializes `k = 2` to A. A. Markov's 1957/1963 exact Boolean inversion complexity theorem
     for both multi-output systems and `PNP.Raz92SubmodularMeasureCore.BoolDAG`, plus exact
     complexity `Nat.clog 2 (n / 2 + 1)` for `PNP.Raz92SubmodularMeasureCore.parityFn n`.
3. **Inline Proof of Exact Shannon Functions (`Theorem 4`):**
   - Proves `shannonT k n = (k - 1) * n - (k - 1) * n / k + 1 = (k - 2) * n + ⌈n / k⌉ + 1`,
     the telescoping single-function bound `d(f) + 1 ≤ shannonT k n`, matching extremal witnesses
     for single functions and `m ≥ 2` systems, and all four exact Shannon equalities for `B_P`
     and `B_L`.
4. **Explicit `k = 3, 4` and General `k ≥ 3` Post-vs-Łukasiewicz Separations:**
   - Demonstrates concrete functions and Shannon functions where `I_{B_L} < I_{B_P}` (including
     a 2x gate reduction at `k = 4, n = 5`).
-/

namespace PNP.KM15PostLukasiewiczInversionTheorem

open scoped BigOperators
open PNP.Raz92SubmodularMeasureCore
open PNP.KM15MultiValuedCircuitCore
open PNP.KM15ChainDecreaseAndConnector

/-! ## Section 1: Layer Partition and General Upper Bound (`Theorem 2`) -/

-- Cumulative downward-closed prefix sets `U_t` for threshold `M = s ^ R`.
private def prefixLayerSet {k n m : Nat} (F : KValSys k n m) (M : Nat) :
    Nat → Set (KValTuple k n)
  | 0 => ∅
  | t + 1 =>
      { α | α ∈ prefixLayerSet F M t ∨
          ∀ c : List (KValTuple k n),
            IsStrictChain c → (∀ x ∈ c, x ∉ prefixLayerSet F M t) →
            c.getLast? = some α → decreaseOnChain F c < M }

private theorem prefixLayerSet_mono_step {k n m : Nat} (F : KValSys k n m) (M t : Nat) :
    prefixLayerSet F M t ⊆ prefixLayerSet F M (t + 1) :=
  fun _ h => Or.inl h

private theorem prefixLayerSet_mono {k n m : Nat} (F : KValSys k n m) (M : Nat) :
    ∀ {t₁ t₂ : Nat}, t₁ ≤ t₂ → prefixLayerSet F M t₁ ⊆ prefixLayerSet F M t₂ := by
  intro t₁ t₂ hle
  induction hle with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact Set.Subset.trans ih (prefixLayerSet_mono_step F M _)

-- Prefix downward-closure: `α ∈ U_t ∧ β ≤ α → β ∈ U_t`.
private theorem prefixLayerSet_downward_closed {k n m : Nat} (F : KValSys k n m) (M : Nat) :
    ∀ (t : Nat) {α β : KValTuple k n},
      α ∈ prefixLayerSet F M t → β ≤ α → β ∈ prefixLayerSet F M t
  | 0, _, _, hα, _ => False.elim hα
  | t + 1, α, β, hα, hβα => by
      rcases hα with hαt | hαbound
      · exact Or.inl (prefixLayerSet_downward_closed F M t hαt hβα)
      · by_cases hβt : β ∈ prefixLayerSet F M t
        · exact Or.inl hβt
        · by_cases heq : β = α
          · subst heq; exact Or.inr hαbound
          · right
            intro c hc hcout hlast
            have hαnot : α ∉ prefixLayerSet F M t := fun hαt =>
              hβt (prefixLayerSet_downward_closed F M t hαt hβα)
            have hlt : β < α := lt_of_le_of_ne hβα heq
            have hc' : IsStrictChain (c ++ [α]) := IsStrictChain.append_singleton hc hlast hlt
            have hcout' : ∀ x ∈ c ++ [α], x ∉ prefixLayerSet F M t := by
              intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hxc | rfl
              · exact hcout x hxc
              · exact hαnot
            have hlast' : (c ++ [α]).getLast? = some α := by simp
            exact lt_of_le_of_lt (decreaseOnChain_le_append_singleton F hlast)
              (hαbound (c ++ [α]) hc' hcout' hlast')

-- Weakened chain-gluing invariant (`α̃_i ∉ U_{i-1}` with endpoint deduplication):
-- every `α ∉ U_t` is the terminal tuple of a strict chain with `≥ t * M` jumps of `F`.
private theorem exists_chain_ge_mul_of_not_mem {k n m : Nat} (F : KValSys k n m) (M : Nat) :
    ∀ (t : Nat) (α : KValTuple k n), α ∉ prefixLayerSet F M t →
      ∃ c : List (KValTuple k n),
        IsStrictChain c ∧ c.getLast? = some α ∧ t * M ≤ decreaseOnChain F c
  | 0, α, _ => ⟨[α], trivial, rfl, by simp [decreaseOnChain]⟩
  | t + 1, α, hnot => by
      have hnot_bound : ¬ (∀ c : List (KValTuple k n),
          IsStrictChain c → (∀ x ∈ c, x ∉ prefixLayerSet F M t) →
          c.getLast? = some α → decreaseOnChain F c < M) := fun hb => hnot (Or.inr hb)
      push Not at hnot_bound
      rcases hnot_bound with ⟨c₂, hc₂, hcout₂, hlast₂, hge₂⟩
      cases c₂ with
      | nil => simp at hlast₂
      | cons α' tl₂ =>
          have hα'_not : α' ∉ prefixLayerSet F M t := hcout₂ α' (by simp)
          rcases exists_chain_ge_mul_of_not_mem F M t α' hα'_not with
            ⟨c₁, hc₁, hlast₁, hge₁⟩
          refine ⟨c₁ ++ tl₂, IsStrictChain.glue hc₁ hlast₁ hc₂, ?_, ?_⟩
          · cases tl₂ with
            | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast₂
                subst hlast₂
                simpa using hlast₁
            | cons y ys =>
                have hne : (y :: ys) ≠ [] := List.cons_ne_nil y ys
                rw [List.getLast?_append_of_ne_nil _ hne]
                simpa using hlast₂
          · rw [decreaseOnChain_glue F hlast₁]
            rw [Nat.add_mul, Nat.one_mul]
            omega

-- Layer assignment `layerIdx F M s hs α : Fin s` via least `t` with `t = s - 1 ∨ α ∈ U (t + 1)`.
private noncomputable def layerIdx {k n m : Nat} (F : KValSys k n m) (M s : Nat) (hs : 1 ≤ s)
    (α : KValTuple k n) : Fin s := by
  classical
  have hex : ∃ t : Nat, t = s - 1 ∨ α ∈ prefixLayerSet F M (t + 1) := ⟨s - 1, Or.inl rfl⟩
  refine ⟨Nat.find hex, ?_⟩
  have hle : Nat.find hex ≤ s - 1 := Nat.find_min' hex (Or.inl rfl)
  omega

private theorem layerIdx_mono {k n m : Nat} (F : KValSys k n m) (M s : Nat) (hs : 1 ≤ s) :
    Monotone (layerIdx F M s hs) := by
  classical
  intro α β hαβ
  unfold layerIdx
  apply Fin.mk_le_mk.mpr
  apply Nat.find_min'
  have hspec := Nat.find_spec (⟨s - 1, Or.inl rfl⟩ :
    ∃ t : Nat, t = s - 1 ∨ β ∈ prefixLayerSet F M (t + 1))
  rcases hspec with heq | hmem
  · exact Or.inl heq
  · exact Or.inr (prefixLayerSet_downward_closed F M _ hmem hαβ)

private theorem not_mem_prefixLayerSet_of_layerIdx {k n m : Nat} (F : KValSys k n m)
    (M s : Nat) (hs : 1 ≤ s) (α : KValTuple k n) :
    α ∉ prefixLayerSet F M (layerIdx F M s hs α).val := by
  classical
  cases h : (layerIdx F M s hs α).val with
  | zero => exact fun h0 => h0
  | succ r =>
      have hlt : r < (layerIdx F M s hs α).val := by omega
      have hmin := Nat.find_min (⟨s - 1, Or.inl rfl⟩ :
        ∃ t : Nat, t = s - 1 ∨ α ∈ prefixLayerSet F M (t + 1)) hlt
      exact fun hmem => hmin (Or.inr hmem)

private theorem mem_prefixLayerSet_succ_of_layerIdx_lt {k n m : Nat} (F : KValSys k n m)
    (M s : Nat) (hs : 1 ≤ s) (α : KValTuple k n)
    (hlt : (layerIdx F M s hs α).val < s - 1) :
    α ∈ prefixLayerSet F M ((layerIdx F M s hs α).val + 1) := by
  classical
  have hspec := Nat.find_spec (⟨s - 1, Or.inl rfl⟩ :
    ∃ t : Nat, t = s - 1 ∨ α ∈ prefixLayerSet F M (t + 1))
  rcases hspec with heq | hmem
  · unfold layerIdx at hlt
    dsimp only at hlt
    omega
  · exact hmem

-- Every strict chain lying entirely in layer `i` has `< M` jumps of `F` when `d(F) + 1 ≤ s * M`.
private theorem layer_chain_decrease_lt {k n m : Nat} (F : KValSys k n m)
    {M s : Nat} (hs : 1 ≤ s) (hM : 1 ≤ M) (hF : decrease F + 1 ≤ s * M)
    (i : Fin s) {c : List (KValTuple k n)} (hc : IsStrictChain c)
    (hlayer : ∀ x ∈ c, layerIdx F M s hs x = i) :
    decreaseOnChain F c < M := by
  cases c with
  | nil => simp only [decreaseOnChain]; omega
  | cons a rest =>
      have hlast_ex : ∃ z, (a :: rest).getLast? = some z :=
        ⟨(a :: rest).getLast (List.cons_ne_nil a rest), List.getLast?_eq_some_getLast _⟩
      rcases hlast_ex with ⟨z, hlast⟩
      have hz_mem : z ∈ a :: rest := List.mem_of_getLast? hlast
      have hzi : layerIdx F M s hs z = i := hlayer z hz_mem
      have hnot_all : ∀ x ∈ a :: rest, x ∉ prefixLayerSet F M i.val := by
        intro x hx
        have hxi := hlayer x hx
        rw [← hxi]
        exact not_mem_prefixLayerSet_of_layerIdx F M s hs x
      by_cases hi : i.val < s - 1
      · have hz_in : z ∈ prefixLayerSet F M (i.val + 1) := by
          rw [← hzi]
          exact mem_prefixLayerSet_succ_of_layerIdx_lt F M s hs z (by omega)
        rcases hz_in with hzt | hbound
        · exact absurd hzt (hnot_all z hz_mem)
        · exact hbound (a :: rest) hc hnot_all hlast
      · have his : i.val = s - 1 := by omega
        by_contra hge
        push Not at hge
        have ha_not : a ∉ prefixLayerSet F M (s - 1) := his ▸ hnot_all a (by simp)
        rcases exists_chain_ge_mul_of_not_mem F M (s - 1) a ha_not with
          ⟨c_pre, hc_pre, hlast_pre, hge_pre⟩
        have hglued : IsStrictChain (c_pre ++ rest) := IsStrictChain.glue hc_pre hlast_pre hc
        have hdec := decreaseOnChain_le_decrease F hglued
        rw [decreaseOnChain_glue F hlast_pre] at hdec
        have hsM : (s - 1) * M + M = s * M := by
          cases s with
          | zero => omega
          | succ s' => simp [Nat.add_mul]
        omega

-- Clipped system `F_i` agreeing with `F` on layer `i`, `0` below, `k - 1` above.
private noncomputable def clipSys {k n m : Nat} (hk : 1 ≤ k) (F : KValSys k n m)
    (M s : Nat) (hs : 1 ≤ s) (i : Fin s) : KValSys k n m :=
  fun j x =>
    if layerIdx F M s hs x < i then ⟨0, by omega⟩
    else if layerIdx F M s hs x = i then F j x
    else ⟨k - 1, by omega⟩

-- Every jump of `clipSys` occurs inside layer `i`, so `decrease (clipSys i) < M`.
private theorem decrease_clipSys_lt {k n m : Nat} (hk : 1 ≤ k) (F : KValSys k n m)
    {M s : Nat} (hs : 1 ≤ s) (hM : 1 ≤ M) (hF : decrease F + 1 ≤ s * M) (i : Fin s) :
    decrease (clipSys hk F M s hs i) < M := by
  classical
  have hle_filter : ∀ c : List (KValTuple k n), IsStrictChain c →
      decreaseOnChain (clipSys hk F M s hs i) c ≤
        decreaseOnChain F (c.filter (fun x => decide (layerIdx F M s hs x = i))) := by
    intro c
    induction c with
    | nil => intro _; simp [decreaseOnChain]
    | cons a rest ih =>
        intro hc
        cases rest with
        | nil => simp [decreaseOnChain]
        | cons b tl =>
            have hmono_ab : layerIdx F M s hs a ≤ layerIdx F M s hs b :=
              layerIdx_mono F M s hs (le_of_lt hc.1)
            by_cases ha : layerIdx F M s hs a = i
            · by_cases hb : layerIdx F M s hs b = i
              · simp only [List.filter_cons, ha, hb, decide_true, ↓reduceIte, decreaseOnChain]
                have hj : IsJump (clipSys hk F M s hs i) a b ↔ IsJump F a b := by
                  constructor
                  · rintro ⟨hab, j, hlt⟩
                    refine ⟨hab, j, ?_⟩
                    simp only [clipSys, ha, hb, lt_irrefl, ↓reduceIte] at hlt
                    exact hlt
                  · rintro ⟨hab, j, hlt⟩
                    refine ⟨hab, j, ?_⟩
                    simp only [clipSys, ha, hb, lt_irrefl, ↓reduceIte]
                    exact hlt
                have hrec := ih hc.2
                simp only [List.filter_cons, hb, decide_true, ↓reduceIte] at hrec
                by_cases hja : IsJump F a b
                · simp [hja, hj.mpr hja]; omega
                · simp [hja, mt hj.mp hja]; omega
              · -- `i < layerIdx b`, so every tuple in `b :: tl` lies strictly above layer `i`.
                have hgt : i < layerIdx F M s hs b := lt_of_le_of_ne (ha ▸ hmono_ab) (Ne.symm hb)
                have hzero_all : ∀ l : List (KValTuple k n),
                    (∀ x ∈ l, i < layerIdx F M s hs x) →
                    decreaseOnChain (clipSys hk F M s hs i) l = 0 := by
                  intro l
                  induction l with
                  | nil => intro _; rfl
                  | cons u vs ihv =>
                      intro hgtl
                      cases vs with
                      | nil => rfl
                      | cons v ws =>
                          have hvgt := hgtl v (by simp)
                          have hno : ¬ IsJump (clipSys hk F M s hs i) u v := by
                            rintro ⟨_, j, hlt⟩
                            have h1 : ¬ layerIdx F M s hs v < i := not_lt_of_ge (le_of_lt hvgt)
                            have h2 : layerIdx F M s hs v ≠ i := ne_of_gt hvgt
                            simp only [clipSys, h1, h2, ↓reduceIte] at hlt
                            exact not_lt_of_ge (fin_le_maxVal hk _) hlt
                          simp only [decreaseOnChain, hno, ↓reduceIte, Nat.zero_add]
                          exact ihv (fun x hx => hgtl x (List.mem_cons_of_mem u hx))
                have hno_ab : ¬ IsJump (clipSys hk F M s hs i) a b := by
                  rintro ⟨_, j, hlt⟩
                  have h1 : ¬ layerIdx F M s hs b < i := not_lt_of_ge (le_of_lt hgt)
                  simp only [clipSys, h1, hb, ↓reduceIte] at hlt
                  exact not_lt_of_ge (fin_le_maxVal hk _) hlt
                have hall_gt : ∀ x ∈ b :: tl, i < layerIdx F M s hs x := by
                  intro x hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx'
                  · exact hgt
                  · exact lt_of_lt_of_le hgt
                      (layerIdx_mono F M s hs (le_of_lt (IsStrictChain.head_lt_mem hc.2 x hx')))
                simp only [decreaseOnChain, hno_ab, ↓reduceIte, Nat.zero_add,
                  hzero_all (b :: tl) hall_gt]
                exact Nat.zero_le _
            · -- `layerIdx a ≠ i`, so `(a, b)` is not a jump of `clipSys i`.
              have hno_ab : ¬ IsJump (clipSys hk F M s hs i) a b := by
                rintro ⟨_, j, hlt⟩
                rcases lt_or_gt_of_ne ha with hlt_a | hgt_a
                · simp only [clipSys, hlt_a, ↓reduceIte] at hlt
                  exact Nat.not_lt_zero _ hlt
                · have hgt_b : i < layerIdx F M s hs b := lt_of_lt_of_le hgt_a hmono_ab
                  have h1 : ¬ layerIdx F M s hs b < i := not_lt_of_ge (le_of_lt hgt_b)
                  have h2 : layerIdx F M s hs b ≠ i := ne_of_gt hgt_b
                  simp only [clipSys, h1, h2, ↓reduceIte] at hlt
                  exact not_lt_of_ge (fin_le_maxVal hk _) hlt
              rw [List.filter_cons_of_neg (by simp [ha])]
              simp only [decreaseOnChain, hno_ab, ↓reduceIte, Nat.zero_add]
              exact ih hc.2
  rcases exists_chain_decrease (clipSys hk F M s hs i) with ⟨c, hc, hdc⟩
  rw [← hdc]
  have hsub : IsStrictChain (c.filter (fun x => decide (layerIdx F M s hs x = i))) :=
    IsStrictChain.sublist (List.filter_sublist) hc
  have hmem : ∀ x ∈ c.filter (fun x => decide (layerIdx F M s hs x = i)),
      layerIdx F M s hs x = i := by
    intro x hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  exact lt_of_le_of_lt (hle_filter c hc) (layer_chain_decrease_lt F hs hM hF i hsub hmem)

/-- **Theorem 2 (Constructive Circuit Form, Kochergin–Mikhailovich 2016/2017):** Every system `F`
of `k`-valued functions is realized over any non-monotone basis `B` by a circuit using at most
`Nat.clog (u(B)) (d(F) + 1)` non-monotone gates. -/
theorem km15_theorem2_circuit {k n m : Nat} (B : NMBasis k) (F : KValSys k n m) :
    ∃ C : KValCircuit k n m B,
      C.Computes F ∧ C.nmCost ≤ Nat.clog (basisInvPower B) (decrease F + 1) := by
  have hk : 2 ≤ k := B.two_le
  have hs2 : 2 ≤ basisInvPower B := two_le_basisInvPower B
  rcases exists_gate_basisInvPower B with ⟨g, hg, hgu⟩
  rcases List.mem_iff_getElem.mp hg with ⟨idxVal, hidxLt, hgeq⟩
  let B' : NMBasis k := singleGateBasis g.fn (B.all_nonmonotone g hg)
  have hsingle : B'.gates.length = 1 := rfl
  let s := basisInvPower B
  have hs1 : 1 ≤ s := by omega
  rcases exists_strictDecFamily g.fn with ⟨β₀, hβ₀_mono, hβ₀_anti⟩
  let β : Fin s → KValTuple k g.arity := fun i => β₀ (Fin.cast hgu.symm i)
  have hβ_mono : StrictMono β := fun i j hij => hβ₀_mono hij
  have hβ_anti : StrictAnti (fun i => g.fn (β i)) := fun i j hij => hβ₀_anti hij
  -- Induct on `R` with bound `decrease F + 1 ≤ s ^ R`.
  suffices hind : ∀ (R : Nat) (F : KValSys k n m), decrease F + 1 ≤ s ^ R →
      ∃ C : KValCircuit k n m B', C.Computes F ∧ C.nmCost ≤ R by
    have hpow : decrease F + 1 ≤ s ^ Nat.clog s (decrease F + 1) :=
      Nat.le_pow_clog (by omega) (decrease F + 1)
    rcases hind (Nat.clog s (decrease F + 1)) F hpow with ⟨C', hC', hcost'⟩
    let emb : Fin B'.gates.length → Fin B.gates.length := fun _ => ⟨idxVal, hidxLt⟩
    have hemb : ∀ i : Fin B'.gates.length, B.gates[emb i] = B'.gates[i] := by
      intro i
      have hi0 : i = ⟨0, by simp [B', singleGateBasis]⟩ := by
        ext; have := i.isLt; simp [B', singleGateBasis] at this ⊢; omega
      subst hi0
      simpa [emb, B', singleGateBasis] using hgeq
    refine ⟨C'.embedSubbasis emb hemb, ?_, ?_⟩
    · intro j x
      rw [(C'.embedSubbasis_spec emb hemb).2 x j]
      exact hC' j x
    · rw [(C'.embedSubbasis_spec emb hemb).1]
      exact hcost'
  intro R
  induction R with
  | zero =>
      intro F hle
      have hd0 : decrease F = 0 := by simp at hle; omega
      have hmon : IsMonotoneSys F := (decrease_eq_zero_iff_monotone F).mp hd0
      exact ⟨KValCircuit.ofMonotoneSys B' F hmon,
        KValCircuit.computes_ofMonotoneSys B' F hmon, by simp⟩
  | succ R ih =>
      intro F hle
      let M := s ^ R
      have hM : 1 ≤ M := Nat.one_le_pow R s (by omega)
      have hFM : decrease F + 1 ≤ s * M := by
        simpa [M, Nat.pow_succ'] using hle
      let Fs : Fin s → KValSys k n m := fun i => clipSys (by omega) F M s hs1 i
      have hFs_circ : ∀ i : Fin s,
          ∃ C : KValCircuit k n m B', C.Computes (Fs i) ∧ C.nmCost ≤ R := by
        intro i
        have hlt := decrease_clipSys_lt (by omega) F hs1 hM hFM i
        exact ih (Fs i) (by change decrease (clipSys (by omega) F M s hs1 i) + 1 ≤ M; omega)
      rcases km15_lemma2_sConnector hsingle hk Fs hFs_circ with
        ⟨G, CG, hconn, hCG, hCG_cost⟩
      -- Build monotone selectors `ξ_a`, `μ_i`, and `Z_i(x, w) = min(λ_{b_i}(w), μ_i(x))`.
      let idx0 : Fin B'.gates.length := ⟨0, by simp [B', singleGateBasis]⟩
      let ξ : Fin (B'.gates[idx0]).arity → KValFn k n :=
        fun a x => β (layerIdx F M s hs1 x) a
      have hξ : ∀ a, IsMonotoneKVal (ξ a) := by
        intro a x y hxy
        exact hβ_mono.monotone (layerIdx_mono F M s hs1 hxy) a
      let μ : Fin s → KValFn k n :=
        fun i x => if i ≤ layerIdx F M s hs1 x then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hμ : ∀ i, IsMonotoneKVal (μ i) := by
        intro i x y hxy
        dsimp only [μ]
        have hidx := layerIdx_mono F M s hs1 hxy
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (le_trans h1 hidx) h2
        · exact Fin.mk_le_mk.mpr (by omega)
        · exact le_rfl
      let b : Fin s → Fin k := fun i => g.fn (β i)
      let Zpost : KValSys k (n + 1) (s + n) := fun p v =>
        Fin.addCases
          (fun i => min (stepFn k hk (b i) (v (Fin.last n))) (μ i (Fin.init v)))
          (fun l => v l.castSucc) p
      have hZpost : IsMonotoneSys Zpost := by
        intro p v₁ v₂ hv
        refine Fin.addCases (fun i => ?_) (fun l => ?_) p
        · simp only [Zpost, Fin.addCases_left]
          exact min_le_min (monotone_stepFn k hk (b i) (hv (Fin.last n)))
            (hμ i (init_mono hv))
        · simp only [Zpost, Fin.addCases_right]
          exact hv l.castSucc
      let CZ : KValCircuit k n (s + n) B' :=
        KValCircuit.ofSingleNMGate B' idx0 ξ hξ Zpost hZpost
      let Cfull : KValCircuit k n m B' := CG.comp CZ
      refine ⟨Cfull, ?_, ?_⟩
      · intro j x
        simp only [Cfull, KValCircuit.eval_comp, CZ, KValCircuit.eval_ofSingleNMGate]
        rw [hCG j]
        let i₀ := layerIdx F M s hs1 x
        have hvec : (fun p : Fin (s + n) =>
            Zpost p (snocTuple x ((B'.gates[idx0]).fn (fun a => ξ a x)))) =
            appendTuple (unitTuple k hk i₀) x := by
          funext p
          refine Fin.addCases (fun i => ?_) (fun l => ?_) p
          · simp only [Zpost, Fin.addCases_left, appendTuple_left, snocTuple,
              Fin.snoc_last, Fin.init_snoc]
            have hgate : (B'.gates[idx0]).fn (fun a => ξ a x) = b i₀ := rfl
            rw [hgate]
            by_cases heq : i = i₀
            · rw [heq, unitTuple_self]
              have hstep : stepFn k hk (b i₀) (b i₀) = ⟨1, by omega⟩ := by
                simp [stepFn]
              have hmu : μ i₀ x = ⟨1, by omega⟩ := by simp [μ, i₀]
              rw [hstep, hmu, min_self]
            · rw [unitTuple_ne k hk heq]
              rcases lt_or_gt_of_ne heq with hlt | hgt
              · have hanti : b i₀ < b i := hβ_anti hlt
                have hstep : stepFn k hk (b i) (b i₀) = ⟨0, by omega⟩ := by
                  simp [stepFn, not_le_of_gt hanti]
                rw [hstep, min_eq_left (Fin.mk_le_mk.mpr (Nat.zero_le _))]
              · have hmu : μ i x = ⟨0, by omega⟩ := by
                  simp [μ, i₀, not_le_of_gt hgt]
                rw [hmu, min_eq_right (Fin.mk_le_mk.mpr (Nat.zero_le _))]
          · simp only [Zpost, Fin.addCases_right, appendTuple_right, snocTuple, Fin.snoc_castSucc]
        rw [hvec, hconn i₀ j x]
        simp [Fs, clipSys, i₀]
      · simp only [Cfull, KValCircuit.nmCost_comp, CZ, KValCircuit.nmCost_ofSingleNMGate]
        omega

/-- Every `k`-valued function system is realizable over every non-monotone basis `B`. -/
theorem km15_realizable {k n m : Nat} (B : NMBasis k) (F : KValSys k n m) :
    Realizable B F := by
  rcases km15_theorem2_circuit B F with ⟨C, hC, _⟩
  exact ⟨C, hC⟩

/-- **Theorem 1 (Unconditional):** For every non-monotone basis `B` and every system `F`,
`Nat.clog (d(B) + 1) (d(F) + 1) ≤ I_B(F)`. -/
theorem km15_theorem1 {k n m : Nat} (B : NMBasis k) (F : KValSys k n m) :
    Nat.clog (basisDecrease B + 1) (decrease F + 1) ≤ invComplexity B F :=
  km15_theorem1_of_realizable (km15_realizable B F)

/-- **Theorem 2 (Inversion Complexity Form):** For every non-monotone basis `B` and every system
`F`, `I_B(F) ≤ Nat.clog (u(B)) (d(F) + 1)`. -/
theorem km15_theorem2 {k n m : Nat} (B : NMBasis k) (F : KValSys k n m) :
    invComplexity B F ≤ Nat.clog (basisInvPower B) (decrease F + 1) := by
  rcases km15_theorem2_circuit B F with ⟨C, hC, hcost⟩
  exact le_trans (invComplexity_le_of_circuit C hC) hcost

/-- Exact-basis characterization: whenever `u(B) = d(B) + 1`, `Theorem 1` and `Theorem 2`
coincide, yielding `I_B(F) = Nat.clog (u(B)) (d(F) + 1)` for every system `F`. -/
theorem km15_exact_basis_eq {k n m : Nat} (B : NMBasis k)
    (hexact : basisInvPower B = basisDecrease B + 1) (F : KValSys k n m) :
    invComplexity B F = Nat.clog (basisInvPower B) (decrease F + 1) := by
  apply le_antisymm
  · exact km15_theorem2 B F
  · rw [hexact]
    exact km15_theorem1 B F

/-- Concrete counterexample on `NAND_2` demonstrating why downward-closure of prefix sets `U_i`
(rather than strict membership in `U_{i-1}`) is required in the proof of `Theorem 2`:
both `(0, 0)` and `(1, 0)` lie in the first layer `T_1 = U_1` while `(0, 0) < (1, 0)`. -/
theorem km15_e4_nand2_prefix_closure_witness :
    let nand2 : KValSys 2 2 1 := fun _ x =>
      if (x 0).val = 1 ∧ (x 1).val = 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩
    let a : KValTuple 2 2 := fun _ => ⟨0, by decide⟩
    let b : KValTuple 2 2 := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    a < b ∧ a ∈ prefixLayerSet nand2 1 1 ∧ b ∈ prefixLayerSet nand2 1 1 ∧
      a ∉ prefixLayerSet nand2 1 0 := by
  intro nand2 a b
  have hab : a < b := by decide
  have hb_in : b ∈ prefixLayerSet nand2 1 1 := by
    right
    intro c hc _ hlast
    have hzero : ∀ l : List (KValTuple 2 2), IsStrictChain l →
        (∀ x ∈ l, x ≤ b) → decreaseOnChain nand2 l = 0 := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons u rest ih =>
          intro hcl hle
          cases rest with
          | nil => rfl
          | cons v tl =>
              have hvb : v ≤ b := hle v (by simp)
              have hv1 : (v 1).val = 0 := by
                have := hvb ⟨1, by decide⟩
                simp only [b] at this
                exact Nat.eq_zero_of_le_zero this
              have hval : nand2 0 v = ⟨1, by decide⟩ := by
                simp [nand2, hv1]
              have hno : ¬ IsJump nand2 u v := by
                rintro ⟨_, j, hlt⟩
                have hj0 : j = 0 := by ext; have := j.isLt; omega
                subst hj0
                rw [hval] at hlt
                have := (nand2 0 u).isLt
                have : (1 : Nat) < (nand2 0 u).val := hlt
                omega
              simp only [decreaseOnChain, hno, ↓reduceIte, Nat.zero_add]
              exact ih hcl.2 (fun x hx => hle x (List.mem_cons_of_mem u hx))
    have hall_le : ∀ x ∈ c, x ≤ b := by
      intro x hx
      cases hc_eq : c with
      | nil => subst hc_eq; simp at hx
      | cons hd tl =>
          subst hc_eq
          have hmem_last : b ∈ hd :: tl := List.mem_of_getLast? hlast
          have hchain_le : ∀ l : List (KValTuple 2 2), IsStrictChain l →
              l.getLast? = some b → ∀ y ∈ l, y ≤ b := by
            intro l
            induction l with
            | nil => intro _ hl; simp at hl
            | cons u rs ihr =>
                intro hcl hl y hy
                cases rs with
                | nil =>
                    simp only [List.getLast?_singleton, Option.some.injEq] at hl
                    simp only [List.mem_singleton] at hy
                    rw [hy, hl]
                | cons v ws =>
                    rcases List.mem_cons.mp hy with rfl | hy'
                    · exact le_trans (le_of_lt hcl.1) (ihr hcl.2 (by simpa using hl) v (by simp))
                    · exact ihr hcl.2 (by simpa using hl) y hy'
          exact hchain_le (hd :: tl) hc hlast x hx
    rw [hzero c hc hall_le]
    omega
  exact ⟨hab, prefixLayerSet_downward_closed nand2 1 1 hb_in (le_of_lt hab), hb_in, id⟩

/-! ## Section 2: Exact Post and Łukasiewicz Theorems (`Theorem 3`) & Markov's Boolean Theorem -/

/-- Post negation `x ↦ (x + 1) mod k` has exact decrease `d(postNeg) = 1`. -/
theorem decrease_postNeg (k : Nat) (hk : 2 ≤ k) :
    decrease (singleSys (postNeg k hk)) = 1 := by
  apply le_antisymm
  · rw [decrease_le_iff]
    intro c hc
    have haux : ∀ l : List (KValTuple k 1), IsStrictChain l →
        decreaseOnChain (singleSys (postNeg k hk)) l ≤ 1 := by
      intro l
      induction l with
      | nil => intro _; simp [decreaseOnChain]
      | cons a rest ih =>
          intro hcl
          cases rest with
          | nil => simp [decreaseOnChain]
          | cons b tl =>
              by_cases hj : IsJump (singleSys (postNeg k hk)) a b
              · -- Any jump of `postNeg` forces `(b 0).val = k - 1`, leaving `tl = []`.
                rcases hj with ⟨_, _, hlt⟩
                have hab : (a 0).val < (b 0).val := by
                  have hle : (a 0).val ≤ (b 0).val := (le_of_lt hcl.1) 0
                  by_contra hge
                  apply ne_of_lt hcl.1
                  funext i
                  have hi0 : i = 0 := by ext; have := i.isLt; omega
                  subst hi0; exact Fin.ext (by omega)
                have hb_max : (b 0).val = k - 1 := by
                  by_contra hne
                  have ha_lt : (a 0).val + 1 < k := by omega
                  have hb_lt : (b 0).val + 1 < k := by have := (b 0).isLt; omega
                  have hlt' : ((b 0).val + 1) % k < ((a 0).val + 1) % k := hlt
                  rw [Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt ha_lt] at hlt'
                  omega
                cases tl with
                | nil =>
                    simp only [decreaseOnChain]
                    split_ifs <;> omega
                | cons c' _ =>
                    have hbc : (b 0).val < (c' 0).val := by
                      have hle : (b 0).val ≤ (c' 0).val := (le_of_lt hcl.2.1) 0
                      by_contra hge
                      apply ne_of_lt hcl.2.1
                      funext i
                      have hi0 : i = 0 := by ext; have := i.isLt; omega
                      subst hi0; exact Fin.ext (by omega)
                    have hc_lt := (c' 0).isLt
                    omega
              · simp only [decreaseOnChain, hj, ↓reduceIte, Nat.zero_add]
                exact ih hcl.2
    exact haux c hc
  · let x₀ : KValTuple k 1 := fun _ => ⟨0, by omega⟩
    let x₁ : KValTuple k 1 := fun _ => ⟨k - 1, by omega⟩
    have hlt : x₀ < x₁ := by
      refine lt_of_le_of_ne (fun _ => Fin.mk_le_mk.mpr (by omega)) ?_
      intro heq
      have h0 := congrArg (fun v : KValTuple k 1 => (v 0).val) heq
      simp only [x₀, x₁] at h0
      omega
    have hj : IsJump (singleSys (postNeg k hk)) x₀ x₁ := by
      refine ⟨le_of_lt hlt, ⟨0, by decide⟩, ?_⟩
      change ((k - 1) + 1) % k < (0 + 1) % k
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    have hle := decreaseOnChain_le_decrease (singleSys (postNeg k hk)) (c := [x₀, x₁]) ⟨hlt, trivial⟩
    simp only [decreaseOnChain, hj, ↓reduceIte, Nat.add_zero] at hle
    exact hle

/-- Post negation has exact inversion power `u(postNeg) = 2`. -/
theorem inversionPower_postNeg (k : Nat) (hk : 2 ≤ k) :
    inversionPower (postNeg k hk) = 2 := by
  apply le_antisymm
  · have h1 := inversionPower_le_decrease_add_one (postNeg k hk)
    rw [decrease_postNeg k hk] at h1
    exact h1
  · exact two_le_inversionPower_of_not_monotone (not_monotone_postNeg k hk)

/-- The Post basis satisfies `d(B_P) = 1` and `u(B_P) = 2`. -/
theorem basisPost_invariants (k : Nat) (hk : 2 ≤ k) :
    basisDecrease (basisPost k hk) = 1 ∧ basisInvPower (basisPost k hk) = 2 := by
  constructor
  · simp [basisDecrease, basisPost, singleGateBasis, decrease_postNeg k hk]
  · simp [basisInvPower, basisPost, singleGateBasis, inversionPower_postNeg k hk]

-- Auxiliary chain `[0, 1, ..., r - 1]` in `E_k^1` (with `r ≤ k`) for Łukasiewicz negation.
private def unaryChain (k : Nat) : ∀ (r : Nat), r ≤ k → List (KValTuple k 1)
  | 0, _ => []
  | r + 1, hr => unaryChain k r (by omega) ++ [fun _ => ⟨r, by omega⟩]

private theorem unaryChain_length (k : Nat) :
    ∀ (r : Nat) (hr : r ≤ k), (unaryChain k r hr).length = r
  | 0, _ => rfl
  | r + 1, hr => by simp [unaryChain, unaryChain_length k r (by omega)]

private theorem unaryChain_last (k : Nat) (r : Nat) (hr : r + 1 ≤ k) :
    (unaryChain k (r + 1) hr).getLast? = some (fun _ => ⟨r, by omega⟩) := by
  simp [unaryChain]

private theorem isStrictDecChain_append_singleton {k n : Nat} {f : KValFn k n} :
    ∀ {c : List (KValTuple k n)} {a b : KValTuple k n},
      IsStrictDecChain f c → c.getLast? = some a → a < b → f b < f a →
      IsStrictDecChain f (c ++ [b])
  | [], _, _, _, hlast, _, _ => by simp at hlast
  | [x], a, b, _, hlast, hab, hfab => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨hab, hfab, trivial⟩
  | x :: y :: rest, a, b, hc, hlast, hab, hfab => by
      simp only [List.cons_append]
      exact ⟨hc.1, hc.2.1,
        isStrictDecChain_append_singleton hc.2.2 (by simpa using hlast) hab hfab⟩

private theorem unaryChain_isStrictDec_luk (k : Nat) (hk : 2 ≤ k) :
    ∀ (r : Nat) (hr : r ≤ k), IsStrictDecChain (lukNeg k hk) (unaryChain k r hr)
  | 0, _ => trivial
  | 1, _ => trivial
  | r + 2, hr => by
      have ih := unaryChain_isStrictDec_luk k hk (r + 1) (by omega)
      have hlast := unaryChain_last k r (by omega)
      have hlt : (fun _ : Fin 1 => (⟨r, by omega⟩ : Fin k)) <
          (fun _ : Fin 1 => (⟨r + 1, by omega⟩ : Fin k)) := by
        refine lt_of_le_of_ne (fun _ => Fin.mk_le_mk.mpr (by omega)) ?_
        intro heq
        have h0 := congrArg (fun v : KValTuple k 1 => (v 0).val) heq
        simp at h0
      have hflt : lukNeg k hk (fun _ => ⟨r + 1, by omega⟩) <
          lukNeg k hk (fun _ => ⟨r, by omega⟩) := by
        change k - 1 - (r + 1) < k - 1 - r
        omega
      exact isStrictDecChain_append_singleton ih hlast hlt hflt

/-- Łukasiewicz negation `x ↦ k - 1 - x` has exact inversion power `u(lukNeg) = k`. -/
theorem inversionPower_lukNeg (k : Nat) (hk : 2 ≤ k) :
    inversionPower (lukNeg k hk) = k := by
  apply le_antisymm
  · exact inversionPower_le_k (lukNeg k hk)
  · have hle := length_le_inversionPower (lukNeg k hk)
      (unaryChain_isStrictDec_luk k hk k (Nat.le_refl k))
    rwa [unaryChain_length] at hle

/-- Łukasiewicz negation `x ↦ k - 1 - x` has exact decrease `d(lukNeg) = k - 1`. -/
theorem decrease_lukNeg (k : Nat) (hk : 2 ≤ k) :
    decrease (singleSys (lukNeg k hk)) = k - 1 := by
  apply le_antisymm
  · simpa using decrease_le_mul_pred (singleSys (lukNeg k hk))
  · have h1 := inversionPower_le_decrease_add_one (lukNeg k hk)
    rw [inversionPower_lukNeg k hk] at h1
    omega

/-- The Łukasiewicz basis satisfies `d(B_L) = k - 1` and `u(B_L) = k`. -/
theorem basisLuk_invariants (k : Nat) (hk : 2 ≤ k) :
    basisDecrease (basisLuk k hk) = k - 1 ∧ basisInvPower (basisLuk k hk) = k := by
  constructor
  · simp [basisDecrease, basisLuk, singleGateBasis, decrease_lukNeg k hk]
  · simp [basisInvPower, basisLuk, singleGateBasis, inversionPower_lukNeg k hk]

/-- **Theorem 3 (Post Basis, Kochergin–Mikhailovich 2016/2017):** For every `k ≥ 2` and every
system `F` of `k`-valued functions, `I_{B_P}(F) = Nat.clog 2 (d(F) + 1)`. -/
theorem km15_theorem3_post {k n m : Nat} (hk : 2 ≤ k) (F : KValSys k n m) :
    invComplexity (basisPost k hk) F = Nat.clog 2 (decrease F + 1) := by
  have hinv := basisPost_invariants k hk
  have heq := km15_exact_basis_eq (basisPost k hk) (by rw [hinv.1, hinv.2]) F
  rwa [hinv.2] at heq

/-- **Theorem 3 (Łukasiewicz Basis, repaired `log_k` base):** For every `k ≥ 2` and every
system `F` of `k`-valued functions, `I_{B_L}(F) = Nat.clog k (d(F) + 1)`. -/
theorem km15_theorem3_luk {k n m : Nat} (hk : 2 ≤ k) (F : KValSys k n m) :
    invComplexity (basisLuk k hk) F = Nat.clog k (decrease F + 1) := by
  have hinv := basisLuk_invariants k hk
  have heq := km15_exact_basis_eq (basisLuk k hk) (by rw [hinv.1, hinv.2]; omega) F
  rwa [hinv.2] at heq

/-- Refutation of the printed `log_{k-1}` base erratum in `Theorem 3`: at `k = 3`,
`F = {2 - x}` has `I_{B_L}(F) = 1` while `Nat.clog (3 - 1) (d(F) + 1) = Nat.clog 2 3 = 2`. -/
theorem km15_e1_log_base_refutation :
    invComplexity (basisLuk 3 (by decide)) (singleSys (lukNeg 3 (by decide))) = 1 ∧
      Nat.clog (3 - 1) (decrease (singleSys (lukNeg 3 (by decide))) + 1) = 2 := by
  rw [km15_theorem3_luk, decrease_lukNeg]
  decide

/-- **Markov's Theorem (1957/1963) for Systems of Boolean Functions (`k = 2`):**
For every system `F : Fin m → BoolFn n`, the inversion complexity over `M_2 ∪ {¬}` equals
`Nat.clog 2 (d(F) + 1)`. -/
theorem markov57_63_bool_system {n m : Nat} (F : Fin m → BoolFn n) :
    invComplexity (basisPost 2 (by decide)) (boolSysToKVal F) =
      Nat.clog 2 (decrease (boolSysToKVal F) + 1) :=
  km15_theorem3_post (by decide) (boolSysToKVal F)

/-- **Markov's Theorem (1957) directly on `PNP.Raz92SubmodularMeasureCore.BoolDAG`:**
The minimum number of non-monotone binary `B_2` gates in a well-formed `BoolDAG n` computing
`f : BoolFn n` equals `Nat.clog 2 (d(f) + 1)`. -/
theorem markov57_boolDAG {n : Nat} (f : BoolFn n) :
    boolDAGInvComplexity f = Nat.clog 2 (decrease (singleSys (boolFnToKVal f)) + 1) := by
  rw [boolDAGInvComplexity_eq_invComplexity f (km15_realizable _ _)]
  exact km15_theorem3_post (by decide) (singleSys (boolFnToKVal f))

-- Helper: `parityFn n x` equals `decide (tupleSum (boolVecToTuple x) % 2 = 1)`.
private theorem parityFn_eq_tupleSum_mod2 :
    ∀ (n : Nat) (x : Fin n → Bool),
      parityFn n x = decide (tupleSum (boolVecToTuple x) % 2 = 1) := by
  intro n
  induction n with
  | zero =>
      intro x
      simp [parityFn, tupleSum]
  | succ m ih =>
      intro x
      unfold parityFn
      have hrange : List.finRange (m + 1) =
          (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_finRange] at h1
          by_cases him : i < m
          · rw [List.getElem_append_left (by simp [him]), List.getElem_map,
              List.getElem_finRange, List.getElem_finRange]
            ext; rfl
          · have hieq : i = m := by omega
            subst i
            rw [List.getElem_append_right (by simp)]
            simp [List.getElem_finRange]
            rfl
      rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      have hinit : (List.finRange m).foldl (fun acc i => xor acc (x i.castSucc)) false =
          parityFn m (fun i => x i.castSucc) := rfl
      rw [hinit, ih (fun i => x i.castSucc)]
      have hsum : tupleSum (boolVecToTuple x) =
          tupleSum (boolVecToTuple (fun i : Fin m => x i.castSucc)) +
            (boolToFin2 (x (Fin.last m))).val := by
        unfold tupleSum
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hsum]
      set s := tupleSum (boolVecToTuple (fun i : Fin m => x i.castSucc))
      cases x (Fin.last m) with
      | false =>
          simp only [boolToFin2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk, Nat.add_zero,
            Bool.xor_false]
      | true =>
          simp only [boolToFin2, ↓reduceIte, Fin.val_mk, Bool.xor_true]
          by_cases h1 : s % 2 = 1
          · have h2 : (s + 1) % 2 ≠ 1 := by omega
            simp [h1, h2]
          · have h2 : (s + 1) % 2 = 1 := by omega
            simp [h1, h2]

-- Helper: `boolFnToKVal (parityFn n) x` equals `⟨tupleSum x % 2, ...⟩`.
private theorem boolFnToKVal_parityFn {n : Nat} (x : KValTuple 2 n) :
    (boolFnToKVal (parityFn n) x).val = tupleSum x % 2 := by
  simp only [boolFnToKVal, parityFn_eq_tupleSum_mod2, boolVecToTuple_tupleToBoolVec]
  by_cases h : tupleSum x % 2 = 1
  · simp [h, boolToFin2]
  · have h0 : tupleSum x % 2 = 0 := by omega
    simp [h0, boolToFin2]

/-! ## Section 3: Inline `0`-BB Proof of Exact Shannon Functions (`Theorem 4`) -/

/-- Exact single-function Shannon decrease parameter
`T(k, n) = (k - 1) * n - ⌊(k - 1) * n / k⌋ + 1`. -/
def shannonT (k n : Nat) : Nat :=
  (k - 1) * n - (k - 1) * n / k + 1

/-- Algebraic equivalence `T(k, n) = (k - 2) * n + ⌈n / k⌉ + 1` (with `⌈n / k⌉ = (n + k - 1) / k`)
for all `k ≥ 2` and all `n : Nat`. -/
theorem shannonT_eq (k n : Nat) (hk : 2 ≤ k) :
    shannonT k n = (k - 2) * n + (n + k - 1) / k + 1 := by
  unfold shannonT
  have hkpos : 0 < k := by omega
  set q := n / k
  set r := n % k
  have hqr : n = k * q + r := (Nat.div_add_mod n k).symm
  have hrlt : r < k := Nat.mod_lt n hkpos
  have hmul : (k - 1) * n = k * ((k - 1) * q) + (k - 1) * r := by
    rw [hqr, Nat.mul_add]
    have : (k - 1) * (k * q) = k * ((k - 1) * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (k - 1) k, Nat.mul_assoc]
    omega
  have hdiv1 : (k - 1) * n / k = (k - 1) * q + (k - 1) * r / k := by
    rw [hmul, Nat.mul_add_div hkpos]
  cases hr_eq : r with
  | zero =>
      rw [hr_eq] at hqr hrlt hdiv1
      have hceil : (n + k - 1) / k = q := by
        have heq : n + k - 1 = k * q + (k - 1) := by omega
        rw [heq, Nat.mul_add_div hkpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [hdiv1, hceil]
      simp only [Nat.mul_zero, Nat.zero_div, Nat.add_zero]
      have h1 : (k - 1) * n = (k - 2) * n + n := by
        have : k - 1 = (k - 2) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have h2 : (k - 1) * q + q = k * q := by
        have : k - 1 + 1 = k := by omega
        rw [← Nat.add_one_mul, this]
      have hle : (k - 1) * q ≤ (k - 1) * n :=
        Nat.mul_le_mul_left (k - 1) (Nat.div_le_self n k)
      omega
  | succ r' =>
      rw [hr_eq] at hqr hrlt hdiv1
      have hrem : (k - 1) * (r' + 1) = k * r' + (k - 1 - r') := by
        have h1 : (k - 1) * (r' + 1) = (k - 1) * r' + (k - 1) := Nat.mul_succ (k - 1) r'
        have h2 : (k - 1) * r' + r' = k * r' := by
          have : k - 1 + 1 = k := by omega
          rw [← Nat.add_one_mul, this]
        omega
      have hdiv_r : (k - 1) * (r' + 1) / k = r' := by
        rw [hrem, Nat.mul_add_div hkpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hceil : (n + k - 1) / k = q + 1 := by
        have heq : n + k - 1 = k * (q + 1) + r' := by
          rw [Nat.mul_succ]; omega
        rw [heq, Nat.mul_add_div hkpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [hdiv1, hdiv_r, hceil]
      have h1 : (k - 1) * n = (k - 2) * n + n := by
        have : k - 1 = (k - 2) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have h2 : (k - 1) * q + q = k * q := by
        have : k - 1 + 1 = k := by omega
        rw [← Nat.add_one_mul, this]
      have hle : (k - 1) * q + r' ≤ (k - 1) * n := by
        have hdiv_self : (k - 1) * n / k ≤ (k - 1) * n := Nat.div_le_self _ _
        omega
      omega

-- Telescoping potential inequality for single-function chains:
-- `(f last).val + k * J ≤ (f head).val + (k - 1) * (c.length - 1)`.
private theorem single_telescoping_potential {k n : Nat} (f : KValFn k n) :
    ∀ (a : KValTuple k n) (rest : List (KValTuple k n)),
      ((a :: rest).getLast (List.cons_ne_nil a rest) |> f).val +
        k * decreaseOnChain (singleSys f) (a :: rest) ≤
      (f a).val + (k - 1) * rest.length
  | a, [] => by simp [decreaseOnChain]
  | a, b :: tl => by
      have ih := single_telescoping_potential f b tl
      have hlast : (a :: b :: tl).getLast (List.cons_ne_nil a _) =
          (b :: tl).getLast (List.cons_ne_nil b tl) := rfl
      rw [hlast]
      simp only [decreaseOnChain, List.length_cons, Nat.mul_succ]
      have ha_lt := (f a).isLt
      have hb_lt := (f b).isLt
      by_cases hj : IsJump (singleSys f) a b
      · have ⟨_, _, hlt⟩ := hj
        have hlt' : (f b).val < (f a).val := hlt
        simp only [hj, ↓reduceIte]
        have hmul : k * (1 + decreaseOnChain (singleSys f) (b :: tl)) =
            k + k * decreaseOnChain (singleSys f) (b :: tl) := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
      · simp only [hj, ↓reduceIte, Nat.zero_add]
        omega

-- Arithmetic equivalence: `k * J ≤ (k - 1) * (L + 1) → J ≤ L - L / k` for `k ≥ 2`.
private theorem mul_le_pred_mul_succ_imp_le_sub_div {k L J : Nat} (hk : 2 ≤ k)
    (h : k * J ≤ (k - 1) * (L + 1)) : J ≤ L - L / k := by
  have hkpos : 0 < k := by omega
  let q := L / k
  let r := L % k
  have hqr : L = k * q + r := (Nat.div_add_mod L k).symm
  have hrlt : r < k := Nat.mod_lt L hkpos
  have hsub : L - L / k = (k - 1) * q + r := by
    have hq : (k - 1) * q + q = k * q := by
      have : k - 1 + 1 = k := by omega
      rw [← Nat.add_one_mul, this]
    omega
  rw [hsub]
  have hrhs : (k - 1) * (L + 1) = k * ((k - 1) * q + r) + (k - 1 - r) := by
    have h1 : (k - 1) * (k * q + r + 1) =
        k * ((k - 1) * q) + (k - 1) * (r + 1) := by
      rw [Nat.add_assoc, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (k - 1) k, Nat.mul_assoc]
    have h2 : (k - 1) * (r + 1) = k * r + (k - 1 - r) := by
      have h3 : (k - 1) * (r + 1) = (k - 1) * r + (k - 1) := Nat.mul_succ (k - 1) r
      have h4 : (k - 1) * r + r = k * r := by
        have : k - 1 + 1 = k := by omega
        rw [← Nat.add_one_mul, this]
      omega
    rw [hqr, h1, h2, Nat.mul_add, Nat.add_assoc]
  rw [hrhs] at h
  have hdiv : (k * ((k - 1) * q + r) + (k - 1 - r)) / k = (k - 1) * q + r := by
    rw [Nat.mul_add_div hkpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  calc
    J = k * J / k := (Nat.mul_div_cancel_left J hkpos).symm
    _ ≤ (k * ((k - 1) * q + r) + (k - 1 - r)) / k := Nat.div_le_div_right h
    _ = (k - 1) * q + r := hdiv

/-- **Single-Function Decrease Upper Bound:** Every `k`-valued function `f : KValFn k n`
(`k ≥ 2`) satisfies `d(f) + 1 ≤ T(k, n)`. -/
theorem single_decrease_add_one_le_shannonT {k n : Nat} (hk : 2 ≤ k) (f : KValFn k n) :
    decrease (singleSys f) + 1 ≤ shannonT k n := by
  unfold shannonT
  have hsub : decrease (singleSys f) ≤ (k - 1) * n - (k - 1) * n / k := by
    rw [decrease_le_iff]
    intro c hc
    cases c with
    | nil => simp [decreaseOnChain]
    | cons a rest =>
        have hpot := single_telescoping_potential f a rest
        have ha_le : (f a).val ≤ k - 1 := by have := (f a).isLt; omega
        have hlen : rest.length ≤ (k - 1) * n := by
          have h1 := isStrictChain_length_le (a :: rest) hc
          simp only [List.length_cons] at h1
          rw [Nat.mul_comm] at h1
          omega
        have hkJ : k * decreaseOnChain (singleSys f) (a :: rest) ≤
            (k - 1) * ((k - 1) * n + 1) := by
          have hstep : (k - 1) * rest.length ≤ (k - 1) * ((k - 1) * n) :=
            Nat.mul_le_mul_left (k - 1) hlen
          rw [Nat.mul_succ]
          omega
        exact mul_le_pred_mul_succ_imp_le_sub_div hk hkJ
  omega

/-- Canonical maximal-length chain element `t ∈ {0, ..., (k - 1) * n}` in `E_k^n` obtained by
incrementing coordinates `0, 1, ..., n - 1` one by one from `0` to `k - 1`. -/
def canonChainElem (k n : Nat) (hk : 2 ≤ k) (t : Nat) : KValTuple k n :=
  fun i =>
    if _h1 : t ≤ i.val * (k - 1) then ⟨0, by omega⟩
    else if h2 : (i.val + 1) * (k - 1) ≤ t then ⟨k - 1, by omega⟩
    else ⟨t - i.val * (k - 1), by
      have hmul : (i.val + 1) * (k - 1) = i.val * (k - 1) + (k - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega⟩

/-- `canonChainElem` strictly increases at every step `t < (k - 1) * n`. -/
theorem canonChainElem_lt_succ (k n : Nat) (hk : 2 ≤ k) {t : Nat} (ht : t < (k - 1) * n) :
    canonChainElem k n hk t < canonChainElem k n hk (t + 1) := by
  refine lt_of_le_of_ne ?_ ?_
  · intro i
    unfold canonChainElem
    have hmul : (i.val + 1) * (k - 1) = i.val * (k - 1) + (k - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    split_ifs <;> apply Fin.mk_le_mk.mpr <;> omega
  · intro heq
    have hk1 : 0 < k - 1 := by omega
    let q := t / (k - 1)
    have hq_lt : q < n := by
      rw [Nat.div_lt_iff_lt_mul hk1, Nat.mul_comm]
      exact ht
    have hq_le : q * (k - 1) ≤ t := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le t (k - 1)
    have hq_gt : t < (q + 1) * (k - 1) := by
      have hmod := Nat.mod_lt t hk1
      have hdm : (k - 1) * q + t % (k - 1) = t := Nat.div_add_mod t (k - 1)
      have hmul : (q + 1) * (k - 1) = (k - 1) * q + (k - 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have hmul_q : (q + 1) * (k - 1) = q * (k - 1) + (k - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hi := congrArg (fun v : KValTuple k n => (v ⟨q, hq_lt⟩).val) heq
    simp only [canonChainElem] at hi
    split_ifs at hi <;> simp only at hi <;> omega

/-- Coordinate sum of `canonChainElem k n hk t` equals `t` for every `t ≤ (k - 1) * n`. -/
theorem tupleSum_canonChainElem (k n : Nat) (hk : 2 ≤ k) :
    ∀ t : Nat, t ≤ (k - 1) * n → tupleSum (canonChainElem k n hk t) = t := by
  intro t
  induction t with
  | zero =>
      intro _
      unfold tupleSum canonChainElem
      apply Finset.sum_eq_zero
      intro i _
      simp
  | succ t ih =>
      intro htle
      have hprev := ih (by omega)
      have hk1 : 0 < k - 1 := by omega
      let q := t / (k - 1)
      have hq_lt : q < n := by
        rw [Nat.div_lt_iff_lt_mul hk1, Nat.mul_comm]
        omega
      have hq_le : q * (k - 1) ≤ t := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le t (k - 1)
      have hq_gt : t < (q + 1) * (k - 1) := by
        have hmod := Nat.mod_lt t hk1
        have hdm : (k - 1) * q + t % (k - 1) = t := Nat.div_add_mod t (k - 1)
        have hmul : (q + 1) * (k - 1) = (k - 1) * q + (k - 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have hmul_q : (q + 1) * (k - 1) = q * (k - 1) + (k - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hstep : ∀ i : Fin n,
          (canonChainElem k n hk (t + 1) i).val =
            (canonChainElem k n hk t i).val + if i = ⟨q, hq_lt⟩ then 1 else 0 := by
        intro i
        have hmul_i : (i.val + 1) * (k - 1) = i.val * (k - 1) + (k - 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        by_cases hi : i = ⟨q, hq_lt⟩
        · subst hi
          simp only [canonChainElem, ↓reduceIte]
          split_ifs <;> dsimp only at * <;> omega
        · have hne : i.val ≠ q := fun h => hi (Fin.ext h)
          simp only [canonChainElem, hi, ↓reduceIte, Nat.add_zero]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (i.val + 1) * (k - 1) ≤ q * (k - 1) :=
              Nat.mul_le_mul_right (k - 1) (by omega)
            split_ifs <;> omega
          · have h1 : (q + 1) * (k - 1) ≤ i.val * (k - 1) :=
              Nat.mul_le_mul_right (k - 1) (by omega)
            split_ifs <;> omega
      unfold tupleSum
      have hsum : ∑ i : Fin n, (canonChainElem k n hk (t + 1) i).val =
          ∑ i : Fin n, ((canonChainElem k n hk t i).val + if i = ⟨q, hq_lt⟩ then 1 else 0) :=
        Finset.sum_congr rfl (fun i _ => hstep i)
      rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      exact congrArg (· + 1) hprev

/-- Canonical chain `[canonChainElem 0, ..., canonChainElem L]` of length `L + 1`. -/
def canonChainPrefix (k n : Nat) (hk : 2 ≤ k) : Nat → List (KValTuple k n)
  | 0 => [canonChainElem k n hk 0]
  | L + 1 => canonChainPrefix k n hk L ++ [canonChainElem k n hk (L + 1)]

private theorem canonChainPrefix_last (k n : Nat) (hk : 2 ≤ k) :
    ∀ L : Nat, (canonChainPrefix k n hk L).getLast? = some (canonChainElem k n hk L)
  | 0 => rfl
  | L + 1 => by simp [canonChainPrefix]

/-- `canonChainPrefix k n hk L` is a strict chain for every `L ≤ (k - 1) * n`. -/
theorem isStrictChain_canonChainPrefix (k n : Nat) (hk : 2 ≤ k) :
    ∀ L : Nat, L ≤ (k - 1) * n → IsStrictChain (canonChainPrefix k n hk L)
  | 0, _ => trivial
  | L + 1, hL =>
      IsStrictChain.append_singleton
        (isStrictChain_canonChainPrefix k n hk L (by omega))
        (canonChainPrefix_last k n hk L)
        (canonChainElem_lt_succ k n hk (by omega))

/-- Exact decrease of `PNP.Raz92SubmodularMeasureCore.parityFn n`: `d(parityFn n) = n / 2`. -/
theorem decrease_parityFn (n : Nat) :
    decrease (singleSys (boolFnToKVal (parityFn n))) = n / 2 := by
  apply le_antisymm
  · -- Along any strict chain `c`, `parityFn` starts at `≥ 0` and flips parity;
    -- telescoping potential with `f(a) = 0` or `f(a) = 1` gives `2 * J ≤ n`.
    rw [decrease_le_iff]
    intro c hc
    cases c with
    | nil => simp [decreaseOnChain]
    | cons a rest =>
        have hpot := single_telescoping_potential (boolFnToKVal (parityFn n)) a rest
        have hsum_len := isStrictChain_sum_add_len_le hc
        have hfa : (boolFnToKVal (parityFn n) a).val = tupleSum a % 2 := boolFnToKVal_parityFn a
        have hfa_le : (boolFnToKVal (parityFn n) a).val ≤ tupleSum a := by
          rw [hfa]; exact Nat.mod_le _ _
        simp only [Nat.reduceSub, Nat.one_mul] at hpot
        have : 2 * decreaseOnChain (singleSys (boolFnToKVal (parityFn n))) (a :: rest) ≤ n := by
          have : n * (2 - 1) = n := by omega
          omega
        omega
  · -- Lower bound along `canonChainPrefix 2 n`: jumps occur at every odd `t < n` (`n / 2` times).
    have hcount : ∀ L : Nat, L ≤ n →
        decreaseOnChain (singleSys (boolFnToKVal (parityFn n)))
          (canonChainPrefix 2 n (by decide) L) = L / 2 := by
      intro L
      induction L with
      | zero => intro _; rfl
      | succ L ih =>
          intro hL
          simp only [canonChainPrefix]
          rw [decreaseOnChain_glue _ (canonChainPrefix_last 2 n (by decide) L), ih (by omega)]
          have hlt := canonChainElem_lt_succ 2 n (by decide) (t := L) (by omega)
          have hsumL := tupleSum_canonChainElem 2 n (by decide) L (by omega)
          have hsumS := tupleSum_canonChainElem 2 n (by decide) (L + 1) (by omega)
          have hvalL : (boolFnToKVal (parityFn n) (canonChainElem 2 n (by decide) L)).val = L % 2 := by
            rw [boolFnToKVal_parityFn, hsumL]
          have hvalS : (boolFnToKVal (parityFn n) (canonChainElem 2 n (by decide) (L + 1))).val =
              (L + 1) % 2 := by
            rw [boolFnToKVal_parityFn, hsumS]
          simp only [decreaseOnChain, Nat.add_zero]
          by_cases hodd : L % 2 = 1
          · have hj : IsJump (singleSys (boolFnToKVal (parityFn n)))
                (canonChainElem 2 n (by decide) L) (canonChainElem 2 n (by decide) (L + 1)) := by
              refine ⟨le_of_lt hlt, ⟨0, by decide⟩, ?_⟩
              change (boolFnToKVal (parityFn n) _).val < (boolFnToKVal (parityFn n) _).val
              rw [hvalL, hvalS]; omega
            simp only [hj, ↓reduceIte]; omega
          · have hno : ¬ IsJump (singleSys (boolFnToKVal (parityFn n)))
                (canonChainElem 2 n (by decide) L) (canonChainElem 2 n (by decide) (L + 1)) := by
              rintro ⟨_, _, hlt'⟩
              have hlt'' : (boolFnToKVal (parityFn n) _).val < (boolFnToKVal (parityFn n) _).val := hlt'
              rw [hvalL, hvalS] at hlt''; omega
            simp only [hno, ↓reduceIte]; omega
    have hle := decreaseOnChain_le_decrease (singleSys (boolFnToKVal (parityFn n)))
      (isStrictChain_canonChainPrefix 2 n (by decide) n (by simp))
    rw [hcount n (Nat.le_refl n)] at hle
    exact hle

/-- Exact Boolean inversion complexity of `PNP.Raz92SubmodularMeasureCore.parityFn n`:
`I_{NOT}(parityFn n) = Nat.clog 2 (n / 2 + 1)`. -/
theorem markov57_parityFn (n : Nat) :
    boolDAGInvComplexity (parityFn n) = Nat.clog 2 (n / 2 + 1) := by
  rw [markov57_boolDAG, decrease_parityFn]

/-- Extremal single `k`-valued function `f(x) = (k - 1) - (tupleSum x mod k)` attaining
`d(f) + 1 = T(k, n)`. -/
def extremalSingleFn (k n : Nat) (hk : 2 ≤ k) : KValFn k n :=
  fun x => ⟨k - 1 - tupleSum x % k, by omega⟩

/-- `extremalSingleFn k n hk` attains exact decrease `T(k, n) - 1`. -/
theorem decrease_extremalSingleFn (k n : Nat) (hk : 2 ≤ k) :
    decrease (singleSys (extremalSingleFn k n hk)) + 1 = shannonT k n := by
  apply le_antisymm
  · exact single_decrease_add_one_le_shannonT hk (extremalSingleFn k n hk)
  · have hcount : ∀ L : Nat, L ≤ (k - 1) * n →
        decreaseOnChain (singleSys (extremalSingleFn k n hk)) (canonChainPrefix k n hk L) =
          L - L / k := by
      intro L
      induction L with
      | zero => intro _; simp [canonChainPrefix, decreaseOnChain]
      | succ L ih =>
          intro hL
          simp only [canonChainPrefix]
          rw [decreaseOnChain_glue _ (canonChainPrefix_last k n hk L), ih (by omega)]
          have hlt := canonChainElem_lt_succ k n hk (t := L) (by omega)
          have hsumL := tupleSum_canonChainElem k n hk L (by omega)
          have hsumS := tupleSum_canonChainElem k n hk (L + 1) (by omega)
          have hdiv_step : (L + 1) / k = L / k + if (L + 1) % k = 0 then 1 else 0 := by
            have hkpos : 0 < k := by omega
            have h1 := Nat.div_add_mod L k
            have h2 := Nat.div_add_mod (L + 1) k
            have hm1 := Nat.mod_lt L hkpos
            have hm2 := Nat.mod_lt (L + 1) hkpos
            by_cases h0 : (L + 1) % k = 0
            · simp only [h0, ↓reduceIte]
              have hlt1 : L / k < (L + 1) / k := by
                by_contra hge
                have heq : (L + 1) / k = L / k :=
                  le_antisymm (not_lt.mp hge) (Nat.div_le_div_right (Nat.le_succ L))
                rw [heq] at h2; omega
              have hle1 : (L + 1) / k ≤ L / k + 1 := by
                by_contra hgt
                have : k * (L / k + 2) ≤ k * ((L + 1) / k) := Nat.mul_le_mul_left k (by omega)
                rw [Nat.mul_add] at this; omega
              omega
            · simp only [h0, ↓reduceIte, Nat.add_zero]
              by_contra hne
              have hlt1 : L / k < (L + 1) / k :=
                lt_of_le_of_ne (Nat.div_le_div_right (Nat.le_succ L)) (Ne.symm hne)
              have : k * (L / k + 1) ≤ k * ((L + 1) / k) := Nat.mul_le_mul_left k hlt1
              rw [Nat.mul_add, Nat.mul_one] at this
              omega
          simp only [decreaseOnChain, Nat.add_zero]
          have hdiv_le : L / k ≤ L := Nat.div_le_self L k
          by_cases h0 : (L + 1) % k = 0
          · have hno : ¬ IsJump (singleSys (extremalSingleFn k n hk))
                (canonChainElem k n hk L) (canonChainElem k n hk (L + 1)) := by
              rintro ⟨_, _, hlt'⟩
              have hlt'' : k - 1 - tupleSum (canonChainElem k n hk (L + 1)) % k <
                  k - 1 - tupleSum (canonChainElem k n hk L) % k := hlt'
              rw [hsumL, hsumS, h0] at hlt''
              omega
            simp only [hno, ↓reduceIte, hdiv_step, h0]
            omega
          · have hmod_step : (L + 1) % k = L % k + 1 := by
              have h1 := Nat.div_add_mod L k
              have h2 := Nat.div_add_mod (L + 1) k
              rw [hdiv_step] at h2
              simp only [h0, ↓reduceIte, Nat.add_zero] at h2
              omega
            have hj : IsJump (singleSys (extremalSingleFn k n hk))
                (canonChainElem k n hk L) (canonChainElem k n hk (L + 1)) := by
              refine ⟨le_of_lt hlt, ⟨0, by decide⟩, ?_⟩
              change k - 1 - tupleSum (canonChainElem k n hk (L + 1)) % k <
                k - 1 - tupleSum (canonChainElem k n hk L) % k
              rw [hsumL, hsumS, hmod_step]
              have := Nat.mod_lt (L + 1) (by omega : 0 < k)
              omega
            simp only [hj, ↓reduceIte, hdiv_step, h0, Nat.add_zero]
            omega
    have hle := decreaseOnChain_le_decrease (singleSys (extremalSingleFn k n hk))
      (isStrictChain_canonChainPrefix k n hk ((k - 1) * n) (Nat.le_refl _))
    rw [hcount ((k - 1) * n) (Nat.le_refl _)] at hle
    unfold shannonT
    omega

/-- Extremal `m`-output system (`m ≥ 2`) attaining maximum decrease `(k - 1) * n` along every
step of the canonical maximal chain. -/
def extremalMultiSys (k n m : Nat) (hk : 2 ≤ k) : KValSys k n m :=
  fun j x =>
    if j.val = 0 then ⟨1 - tupleSum x % 2, by omega⟩
    else if j.val = 1 then ⟨tupleSum x % 2, by omega⟩
    else ⟨0, by omega⟩

/-- For every `m ≥ 2`, `extremalMultiSys k n m hk` attains exact decrease `(k - 1) * n`. -/
theorem decrease_extremalMultiSys (k n m : Nat) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    decrease (extremalMultiSys k n m hk) = (k - 1) * n := by
  apply le_antisymm
  · rw [Nat.mul_comm]
    exact decrease_le_mul_pred (extremalMultiSys k n m hk)
  · have hcount : ∀ L : Nat, L ≤ (k - 1) * n →
        decreaseOnChain (extremalMultiSys k n m hk) (canonChainPrefix k n hk L) = L := by
      intro L
      induction L with
      | zero => intro _; rfl
      | succ L ih =>
          intro hL
          simp only [canonChainPrefix]
          rw [decreaseOnChain_glue _ (canonChainPrefix_last k n hk L), ih (by omega)]
          have hlt := canonChainElem_lt_succ k n hk (t := L) (by omega)
          have hsumL := tupleSum_canonChainElem k n hk L (by omega)
          have hsumS := tupleSum_canonChainElem k n hk (L + 1) (by omega)
          have hj : IsJump (extremalMultiSys k n m hk)
              (canonChainElem k n hk L) (canonChainElem k n hk (L + 1)) := by
            refine ⟨le_of_lt hlt, ?_⟩
            by_cases heven : L % 2 = 0
            · refine ⟨⟨0, by omega⟩, ?_⟩
              change 1 - tupleSum (canonChainElem k n hk (L + 1)) % 2 <
                1 - tupleSum (canonChainElem k n hk L) % 2
              rw [hsumL, hsumS]; omega
            · refine ⟨⟨1, by omega⟩, ?_⟩
              change tupleSum (canonChainElem k n hk (L + 1)) % 2 <
                tupleSum (canonChainElem k n hk L) % 2
              rw [hsumL, hsumS]; omega
          simp only [decreaseOnChain, hj, ↓reduceIte, Nat.add_zero]
    have hle := decreaseOnChain_le_decrease (extremalMultiSys k n m hk)
      (isStrictChain_canonChainPrefix k n hk ((k - 1) * n) (Nat.le_refl _))
    rwa [hcount ((k - 1) * n) (Nat.le_refl _)] at hle

/-- Shannon function `I_B(n) = max_{f ∈ P_k(n)} I_B(f)` for single `n`-variable functions. -/
noncomputable def shannonSingle {k : Nat} (B : NMBasis k) (n : Nat) : Nat :=
  Finset.univ.sup (fun f : KValFn k n => invComplexity B (singleSys f))

/-- Shannon function `I_B(n, m) = max_{F ∈ P_k(n)^m} I_B(F)` for `m`-output systems. -/
noncomputable def shannonSys {k : Nat} (B : NMBasis k) (n m : Nat) : Nat :=
  Finset.univ.sup (fun F : KValSys k n m => invComplexity B F)

/-- **Theorem 4 (Part 1 — Post Single-Function Shannon Function):**
`I_{B_P}(n) = Nat.clog 2 (T(k, n))` for all `k ≥ 2` and all `n`. -/
theorem km15_theorem4_post_single (k n : Nat) (hk : 2 ≤ k) :
    shannonSingle (basisPost k hk) n = Nat.clog 2 (shannonT k n) := by
  unfold shannonSingle
  apply le_antisymm
  · refine Finset.sup_le (fun f _ => ?_)
    rw [km15_theorem3_post hk (singleSys f)]
    exact Nat.clog_mono_right 2 (single_decrease_add_one_le_shannonT hk f)
  · have hle := Finset.le_sup
      (f := fun f : KValFn k n => invComplexity (basisPost k hk) (singleSys f))
      (Finset.mem_univ (extremalSingleFn k n hk))
    rw [km15_theorem3_post hk, decrease_extremalSingleFn k n hk] at hle
    exact hle

/-- **Theorem 4 (Part 2 — Łukasiewicz Single-Function Shannon Function, repaired `log_k`):**
`I_{B_L}(n) = Nat.clog k (T(k, n))` for all `k ≥ 2` and all `n`. -/
theorem km15_theorem4_luk_single (k n : Nat) (hk : 2 ≤ k) :
    shannonSingle (basisLuk k hk) n = Nat.clog k (shannonT k n) := by
  unfold shannonSingle
  apply le_antisymm
  · refine Finset.sup_le (fun f _ => ?_)
    rw [km15_theorem3_luk hk (singleSys f)]
    exact Nat.clog_mono_right k (single_decrease_add_one_le_shannonT hk f)
  · have hle := Finset.le_sup
      (f := fun f : KValFn k n => invComplexity (basisLuk k hk) (singleSys f))
      (Finset.mem_univ (extremalSingleFn k n hk))
    rw [km15_theorem3_luk hk, decrease_extremalSingleFn k n hk] at hle
    exact hle

/-- **Theorem 4 (Part 3 — Post System Shannon Function):**
`I_{B_P}(n, m) = Nat.clog 2 ((k - 1) * n + 1)` for all `k ≥ 2`, `n`, and `m ≥ 2`. -/
theorem km15_theorem4_post_sys (k n m : Nat) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    shannonSys (basisPost k hk) n m = Nat.clog 2 ((k - 1) * n + 1) := by
  unfold shannonSys
  apply le_antisymm
  · refine Finset.sup_le (fun F _ => ?_)
    rw [km15_theorem3_post hk F]
    have hle : decrease F + 1 ≤ (k - 1) * n + 1 := by
      have := decrease_le_mul_pred F
      rw [Nat.mul_comm] at this
      omega
    exact Nat.clog_mono_right 2 hle
  · have hle := Finset.le_sup
      (f := fun F : KValSys k n m => invComplexity (basisPost k hk) F)
      (Finset.mem_univ (extremalMultiSys k n m hk))
    rw [km15_theorem3_post hk, decrease_extremalMultiSys k n m hk hm] at hle
    exact hle

/-- **Theorem 4 (Part 4 — Łukasiewicz System Shannon Function, repaired `log_k`):**
`I_{B_L}(n, m) = Nat.clog k ((k - 1) * n + 1)` for all `k ≥ 2`, `n`, and `m ≥ 2`. -/
theorem km15_theorem4_luk_sys (k n m : Nat) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    shannonSys (basisLuk k hk) n m = Nat.clog k ((k - 1) * n + 1) := by
  unfold shannonSys
  apply le_antisymm
  · refine Finset.sup_le (fun F _ => ?_)
    rw [km15_theorem3_luk hk F]
    have hle : decrease F + 1 ≤ (k - 1) * n + 1 := by
      have := decrease_le_mul_pred F
      rw [Nat.mul_comm] at this
      omega
    exact Nat.clog_mono_right k hle
  · have hle := Finset.le_sup
      (f := fun F : KValSys k n m => invComplexity (basisLuk k hk) F)
      (Finset.mem_univ (extremalMultiSys k n m hk))
    rw [km15_theorem3_luk hk, decrease_extremalMultiSys k n m hk hm] at hle
    exact hle

/-! ## Section 4: Concrete `k = 3`, `k = 4`, and General `k ≥ 3` Separations (`I_{B_L} < I_{B_P}`) -/

/-- Exact `k = 3` unary separation: `I_{B_L}(lukNeg 3) = 1 < 2 = I_{B_P}(lukNeg 3)`. -/
theorem km15_sep_k3_lukNeg :
    invComplexity (basisLuk 3 (by decide)) (singleSys (lukNeg 3 (by decide))) = 1 ∧
      invComplexity (basisPost 3 (by decide)) (singleSys (lukNeg 3 (by decide))) = 2 := by
  rw [km15_theorem3_luk, km15_theorem3_post, decrease_lukNeg]
  decide

/-- Exact `k = 4` unary separation: `I_{B_L}(lukNeg 4) = 1 < 2 = I_{B_P}(lukNeg 4)`. -/
theorem km15_sep_k4_lukNeg :
    invComplexity (basisLuk 4 (by decide)) (singleSys (lukNeg 4 (by decide))) = 1 ∧
      invComplexity (basisPost 4 (by decide)) (singleSys (lukNeg 4 (by decide))) = 2 := by
  rw [km15_theorem3_luk, km15_theorem3_post, decrease_lukNeg]
  decide

/-- Exact `k = 3, n = 4` Shannon separation: `I_{B_L}(4) = 2 < 3 = I_{B_P}(4)`. -/
theorem km15_sep_k3_shannon_n4 :
    shannonSingle (basisLuk 3 (by decide)) 4 = 2 ∧
      shannonSingle (basisPost 3 (by decide)) 4 = 3 := by
  rw [km15_theorem4_luk_single, km15_theorem4_post_single]
  decide

/-- Exact `k = 4, n = 5` Shannon separation (2x gate reduction): `I_{B_L}(5) = 2 < 4 = I_{B_P}(5)`. -/
theorem km15_sep_k4_shannon_n5 :
    shannonSingle (basisLuk 4 (by decide)) 5 = 2 ∧
      shannonSingle (basisPost 4 (by decide)) 5 = 4 := by
  rw [km15_theorem4_luk_single, km15_theorem4_post_single]
  decide

/-- General `k ≥ 3` strict separation: for every `k ≥ 3`, `lukNeg k` requires `1` gate in `B_L`
and at least `2` gates (`Nat.clog 2 k`) in `B_P`. -/
theorem km15_sep_general_k (k : Nat) (hk : 3 ≤ k) :
    invComplexity (basisLuk k (by omega)) (singleSys (lukNeg k (by omega))) = 1 ∧
      2 ≤ invComplexity (basisPost k (by omega)) (singleSys (lukNeg k (by omega))) := by
  rw [km15_theorem3_luk, km15_theorem3_post, decrease_lukNeg]
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1]
  constructor
  · exact Nat.clog_eq_one (by omega) le_rfl
  · by_contra hlt
    have hle1 : Nat.clog 2 k ≤ 1 := by omega
    rw [Nat.clog_le_iff_le_pow (by decide), Nat.pow_one] at hle1
    omega

end PNP.KM15PostLukasiewiczInversionTheorem
