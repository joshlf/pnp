/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.EghbaliW18RoundReductionCore

/-!
# Pure-`ℕ` Turán, `Claim 24`, `Lemma 25`, and `Claim 26` Round Steps (Eghbali–Woelfel 2018)

Formalization of the combinatorial Turán bounds, `Claim 24`, `Lemma 25` (Case 1, `(30, 180)` with
`ℓ' = max ℓ 2`), and `Claim 26` (`8ℓ + 3`, parameterized by `allTook : Bool` for both positive-RMR
and unstepped `t_p = 0` Round 1 processes) from Eghbali & Woelfel (*DISC* 2018, `arXiv:1805.04840v1`).
-/

set_option autoImplicit false

namespace PNP.EghbaliW18RoundStepCore

open PNP.EghbaliW18SignalModelCore
open PNP.EghbaliW18SignalModelCore.AbortableLEAlg
open PNP.EghbaliW18RoundReductionCore
open PNP.EghbaliW18RoundReductionCore.AbortableLEAlg

/-! ## Section 1: Pure-`ℕ` Turán Independent Set and `K₃`-Free Edge Bounds (`0`-Real, `0`-`ℚ`) -/

private theorem two_mul_amgm_nat (a b : Nat) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h <;>
    [obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h] <;>
    (rw [hd]; nlinarith)

/-- Undirected degree of `v` inside vertex set `V` for adjacency predicate `adj`. -/
def graphDeg {α : Type*} [DecidableEq α] (V : Finset α) (adj : α → α → Bool) (v : α) : Nat :=
  (V.filter (fun u => u ≠ v && adj v u)).card

/-- Sum of undirected degrees over `V`. -/
def graphSumDeg {α : Type*} [DecidableEq α] (V : Finset α) (adj : α → α → Bool) : Nat := ∑ v ∈ V, graphDeg V adj v

private theorem graphDeg_subset {α : Type*} [DecidableEq α] {V' V : Finset α}
    (hsub : V' ⊆ V) (adj : α → α → Bool) (v : α) :
    graphDeg V' adj v ≤ graphDeg V adj v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

/-- Pure-`ℕ` Turán independent-set theorem via minimum-degree greedy induction (`0`-`ℝ`, `0`-`ℚ`).
For any symmetric Boolean relation `adj` on `V`, there exists an independent subset `I ⊆ V` with
`V.card ^ 2 ≤ I.card * (V.card + graphSumDeg V adj)`. -/
theorem turan_indep_nat {α : Type*} [DecidableEq α] (V : Finset α) (adj : α → α → Bool)
    (h_sym : ∀ u v, adj u v = adj v u) :
    ∃ I ⊆ V, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → adj u v = false) ∧ V.card ^ 2 ≤ I.card * (V.card + graphSumDeg V adj) := by
  suffices h : ∀ m (V : Finset α), V.card ≤ m → ∃ I ⊆ V,
      (∀ u ∈ I, ∀ v ∈ I, u ≠ v → adj u v = false) ∧ V.card ^ 2 ≤ I.card * (V.card + graphSumDeg V adj) from
    h V.card V le_rfl
  intro m; induction m with
  | zero =>
      intro V hm; have h0 : V = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
      subst h0; exact ⟨∅, Finset.Subset.refl _, (fun _ h => by cases h), by simp⟩
  | succ m ih =>
      intro V hVm; by_cases hne : V.Nonempty
      · obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Finset.exists_min_image V (graphDeg V adj) hne
        let N₀ : Finset α := V.filter (fun u => u ≠ v₀ && adj v₀ u)
        let R : Finset α := insert v₀ N₀; let V' : Finset α := V \ R; have hv₀_not_N₀ : v₀ ∉ N₀ := (by simp [N₀])
        have hR_sub : R ⊆ V := fun x hx =>
          (Finset.mem_insert.1 hx).elim (· ▸ hv₀_mem) fun hxN => (Finset.mem_filter.1 hxN).1
        have hR_card : R.card = graphDeg V adj v₀ + 1 := by rw [Finset.card_insert_of_notMem hv₀_not_N₀]; rfl
        have hV_split : V'.card + R.card = V.card := Finset.card_sdiff_add_card_eq_card hR_sub
        obtain ⟨I', hI'_sub, hI'_ind, hI'_turan⟩ := ih V' (by omega); have hV'_sub_V : V' ⊆ V := Finset.sdiff_subset
        have hv₀_not_V' : v₀ ∉ V' := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_insert_self v₀ N₀)
        let I : Finset α := insert v₀ I'
        refine ⟨I, fun x hx => (Finset.mem_insert.1 hx).elim (· ▸ hv₀_mem) fun h => hV'_sub_V (hI'_sub h),
          fun u hu v hv huv => ?_, ?_⟩
        · have no_adj_v0 : ∀ w ∈ V', adj v₀ w = false := fun w hw => by
            have hwN : w ∉ N₀ := fun h => (Finset.mem_sdiff.1 hw).2 (Finset.mem_insert_of_mem h)
            have hwne : w ≠ v₀ := fun h => False.elim (hv₀_not_V' (h ▸ hw)); by_contra hbad
            exact hwN (Finset.mem_filter.2 ⟨hV'_sub_V hw, by simp [hwne, Bool.eq_true_of_not_eq_false hbad]⟩)
          rcases Finset.mem_insert.1 hu with rfl | huI <;> rcases Finset.mem_insert.1 hv with rfl | hvI
          · exact absurd rfl huv
          · exact no_adj_v0 v (hI'_sub hvI)
          · rw [h_sym]; exact no_adj_v0 u (hI'_sub huI)
          · exact hI'_ind u huI v hvI huv
        · let d := graphDeg V adj v₀; let n' := V'.card; let k' := I'.card
          let D' := graphSumDeg V' adj; let D := graphSumDeg V adj
          have hI_card : I.card = k' + 1 := Finset.card_insert_of_notMem (fun h => hv₀_not_V' (hI'_sub h))
          have hV_card : V.card = n' + (d + 1) := (by rw [← hV_split, hR_card])
          have hD_ge : D' + d * (d + 1) ≤ D := by
            have hsum_V : D = (∑ x ∈ V', graphDeg V adj x) + ∑ y ∈ R, graphDeg V adj y := by
              change (∑ x ∈ V, graphDeg V adj x) = _
              rw [(Finset.sdiff_union_of_subset hR_sub).symm, Finset.sum_union disjoint_sdiff_self_left]
            have h1 : D' ≤ ∑ x ∈ V', graphDeg V adj x := Finset.sum_le_sum (fun x _ => graphDeg_subset hV'_sub_V adj x)
            have h2 : d * (d + 1) ≤ ∑ y ∈ R, graphDeg V adj y := calc
              d * (d + 1) = ∑ _ ∈ R, d := by rw [Finset.sum_const, smul_eq_mul, hR_card, mul_comm]
              _ ≤ ∑ y ∈ R, graphDeg V adj y := Finset.sum_le_sum (fun y hy => hv₀_min y (hR_sub hy))
            omega
          let S' := n' + D'; let r := d + 1
          have hS_ge : S' + r ^ 2 ≤ V.card + D := by
            have hr2 : r ^ 2 = r + d * r := by dsimp [r]; ring
            dsimp only [S', r] at *; rw [hV_card, hr2]; linarith [hD_ge]
          rw [hI_card]; by_cases hn0 : n' = 0
          · have hS_le : r ^ 2 ≤ V.card + D := Nat.le_trans (Nat.le_add_left _ _) hS_ge
            dsimp only [r] at hS_le; rw [hV_card, hn0, zero_add]; nlinarith
          · have hS'_pos : 0 < S' := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hn0) (Nat.le_add_right _ _)
            have h_mul : (n' + r) ^ 2 * S' ≤ (k' + 1) * (S' + r ^ 2) * S' := by
              have h_amgm : 2 * (n' * r) * S' ≤ (n' * r) ^ 2 + S' ^ 2 := two_mul_amgm_nat (n' * r) S'
              have hkS : n' ^ 2 * S' ≤ k' * S' * S' := Nat.mul_le_mul_right S' hI'_turan
              have hkr : n' ^ 2 * r ^ 2 ≤ k' * S' * r ^ 2 := Nat.mul_le_mul_right (r ^ 2) hI'_turan
              have : (n' * r) ^ 2 = n' ^ 2 * r ^ 2 := (by ring)
              calc (n' + r) ^ 2 * S' = n' ^ 2 * S' + 2 * (n' * r) * S' + r ^ 2 * S' := by ring
                _ ≤ n' ^ 2 * S' + ((n' * r) ^ 2 + S' ^ 2) + r ^ 2 * S' := by nlinarith
                _ ≤ k' * S' * S' + k' * S' * r ^ 2 + S' ^ 2 + r ^ 2 * S' := by nlinarith
                _ = (k' + 1) * (S' + r ^ 2) * S' := by ring
            have h_div := Nat.le_of_mul_le_mul_right h_mul hS'_pos
            dsimp only [r, D] at h_div hS_ge; rw [← hV_card] at h_div
            exact le_trans h_div (Nat.mul_le_mul_left _ hS_ge)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
        exact ⟨∅, Finset.Subset.refl _, (fun _ h => by cases h), by simp⟩

private theorem sum_card_filter_eq_card_product {α : Type*} [DecidableEq α] (V : Finset α) (p : α → α → Bool) :
    ∑ u ∈ V, (V.filter (fun v => p u v)).card = ((V ×ˢ V).filter (fun pq => p pq.1 pq.2)).card := by
  rw [Finset.card_filter, Finset.sum_product]; exact Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)

/-- Directed-graph wrapper for `turan_indep_nat`: symmetrizing `edge u v || edge v u` gives
`graphSumDeg V adj ≤ 2 * |E_dir|`, yielding an independent subset `I ⊆ V` where both directions
are false and `V.card ^ 2 ≤ I.card * (V.card + 2 * edges.card)`. -/
theorem turan_indep_dir_nat {α : Type*} [DecidableEq α] (V : Finset α) (edge : α → α → Bool) :
    let Edir := (V ×ˢ V).filter (fun pq => pq.1 ≠ pq.2 && edge pq.1 pq.2)
    ∃ I ⊆ V, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → edge u v = false ∧ edge v u = false) ∧
      V.card ^ 2 ≤ I.card * (V.card + 2 * Edir.card) := by
  intro Edir; let adj : α → α → Bool := fun u v => edge u v || edge v u
  obtain ⟨I, hIsub, hIind, hIturan⟩ := turan_indep_nat V adj (fun u v => Bool.or_comm _ _)
  refine ⟨I, hIsub, fun u hu v hv huv => by simpa [adj] using hIind u hu v hv huv, ?_⟩
  have hsum_bound : graphSumDeg V adj ≤ 2 * Edir.card := by
    have hout : ∑ u ∈ V, (V.filter (fun v => v ≠ u && edge u v)).card = Edir.card := by
      rw [sum_card_filter_eq_card_product]; congr 1; ext ⟨u, v⟩; simp [Edir, ne_comm]
    have hin : ∑ u ∈ V, (V.filter (fun v => v ≠ u && edge v u)).card = Edir.card := by
      rw [sum_card_filter_eq_card_product]; refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) (fun ⟨u, v⟩ hpq => ?_)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl) (fun ⟨u, v⟩ hpq => ?_) <;>
        simp only [Edir, Finset.mem_filter, Finset.mem_product, Bool.and_eq_true, decide_eq_true_eq] at hpq
      · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hpq.1.2, hpq.1.1⟩, by simp [hpq.2.1, hpq.2.2]⟩
      · exact ⟨(v, u), by simp [Finset.mem_filter, hpq.1.2, hpq.1.1, hpq.2.1, hpq.2.2], rfl⟩
    have hdeg_le : ∀ u ∈ V, graphDeg V adj u ≤
        (V.filter (fun v => v ≠ u && edge u v)).card + (V.filter (fun v => v ≠ u && edge v u)).card :=
      fun u _ => le_trans (Finset.card_le_card fun v hv => by
        simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq, adj, Bool.or_eq_true,
          Finset.mem_union] at hv ⊢
        exact hv.2.2.elim (fun h1 => Or.inl ⟨hv.1, hv.2.1, h1⟩) (fun h2 => Or.inr ⟨hv.1, hv.2.1, h2⟩))
        (Finset.card_union_le _ _)
    calc graphSumDeg V adj ≤ ∑ u ∈ V, ((V.filter (fun v => v ≠ u && edge u v)).card +
            (V.filter (fun v => v ≠ u && edge v u)).card) := Finset.sum_le_sum hdeg_le
      _ = 2 * Edir.card := by rw [Finset.sum_add_distrib, hout, hin]; ring
  exact le_trans hIturan (Nat.mul_le_mul_left _ (Nat.add_le_add_left hsum_bound _))

/-- Pure-`ℕ` repaired `(30, 180)` Turán division lemma for `Lemma 25`:
with `ℓ' = max ℓ 2`, if `|V| ≥ |P| / (30 * ℓ')` and `|I| * (7 + 2 * ℓ) ≥ |V|`, then
`|I| ≥ |P| / (180 * ℓ'^2)`. -/
theorem turan_30_180_arith (Pcard ℓ Vcard Icard : Nat)
    (hV : Pcard / (30 * max ℓ 2) ≤ Vcard) (hI : Vcard ≤ Icard * (7 + 2 * ℓ)) :
    Pcard / (180 * (max ℓ 2) ^ 2) ≤ Icard := by
  set ℓ' := max ℓ 2; have hℓ'2 : 2 ≤ ℓ' := le_max_right ℓ 2; have hℓℓ' : ℓ ≤ ℓ' := le_max_left ℓ 2
  have hA_pos : 0 < 7 + 2 * ℓ := (by omega); have hB_pos : 0 < 30 * ℓ' := (by omega)
  have h7 : 7 + 2 * ℓ ≤ 6 * ℓ' := (by omega); set q := Pcard / (180 * ℓ' ^ 2)
  have hq_mul : (30 * ℓ') * (q * (7 + 2 * ℓ)) ≤ Pcard := calc
    (30 * ℓ') * (q * (7 + 2 * ℓ)) ≤ (30 * ℓ') * (q * (6 * ℓ')) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h7)
    _ = 180 * ℓ' ^ 2 * q := by ring
    _ ≤ Pcard := Nat.mul_div_le Pcard (180 * ℓ' ^ 2)
  have hdiv : (7 + 2 * ℓ) * q ≤ Pcard / (30 * ℓ') := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hB_pos).mpr (by rw [mul_comm (30 * ℓ')] at hq_mul; exact hq_mul)
  exact Nat.le_of_mul_le_mul_right ((mul_comm q _).trans_le (hdiv.trans (hV.trans hI))) hA_pos

/-- Arithmetic check for repaired `Eq.(42)` in `Claim 26`: for every `ℓ ≥ 1`, choosing from
`m ≥ 8 * ℓ - 1` vertices avoids all `m * (2 * ℓ)` bad unordered pairs (`16*ℓ^2 - 10*ℓ + 1 ≥ 7`). -/
theorem claim26_pair_arith (m ℓ : Nat) (hℓ : 1 ≤ ℓ) (hm : 8 * ℓ - 1 ≤ m) :
    m * (2 * ℓ) < m * (m - 1) / 2 := by
  have hm2 : 2 ≤ m := (by omega); suffices h : 2 * (m * (2 * ℓ)) + 2 ≤ m * (m - 1) by omega
  have h1 : 4 * ℓ * m + m ≤ m * (m - 1) := calc
    4 * ℓ * m + m = (4 * ℓ + 1) * m := by ring
    _ ≤ (m - 1) * m := Nat.mul_le_mul_right m (by omega)
    _ = m * (m - 1) := mul_comm _ _
  have h2 : 2 * (m * (2 * ℓ)) + 2 = 4 * ℓ * m + 2 := (by ring); omega

/-! ## Section 2: `PoisedRMR`, RMR-Index Injection, and `Claim 24` -/

/-- Register accessed by an `ExecOp`, if shared-memory. -/
def opAccessReg {R n : Nat} {V : Type} : ExecOp R n V → Option (Fin R)
  | .read r _ => some r
  | .write r _ => some r
  | .abort => none

/-- Register written by an `ExecOp`, if a write. -/
def opWriteReg {R n : Nat} {V : Type} : ExecOp R n V → Option (Fin R)
  | .write r _ => some r
  | _ => none

/-- Register accessed by process `p`'s next step in `C`, if unhalted. -/
def poisedReg {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V) (C : Config n R S V) (p : Fin n) : Option (Fin R) :=
  match A.action p (C.proc p) with
  | .read r _ => some r
  | .write r _ _ => some r
  | .halted _ => none

/-- Register read by process `p`'s next step in `C`, if poised to read. -/
def poisedReadReg {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (C : Config n R S V) (p : Fin n) : Option (Fin R) :=
  match A.action p (C.proc p) with
  | .read r _ => some r
  | _ => none

/-- Register written by process `p`'s next step in `C`, if poised to write. -/
def poisedWriteReg {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (C : Config n R S V) (p : Fin n) : Option (Fin R) :=
  match A.action p (C.proc p) with
  | .write r _ _ => some r
  | _ => none

/-- Process `p` is poised to perform an RMR step in configuration `C` relative to prior trace `E₀`. -/
def PoisedRMR {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (E₀ : List (ExecEvent n R V)) (C : Config n R S V) (p : Fin n) : Prop :=
  match A.action p (C.proc p) with
  | .halted _ => False
  | .write r _ _ => A.owner r ≠ p
  | .read r _ => A.owner r ≠ p ∧ hasValidCache p r E₀ = false

/-- A `PoisedRMR` process is not yet halted. -/
theorem poisedRMR_unhalted {n R : Nat} {S V : Type} {A : AbortableLEAlg n R S V}
    {E₀ : List (ExecEvent n R V)} {C : Config n R S V} {p : Fin n}
    (hp : PoisedRMR A E₀ C p) : A.isHalted C p = false := by
  simp only [PoisedRMR] at hp; simp only [isHalted]
  cases hact : A.action p (C.proc p) <;> simp [hact, RegAction.isHalted] at hp ⊢

/-- If `hasValidCache p r E = false` and `p` takes no events in `E'`, its cache on `r` remains
`false` after `E ++ E'`. -/
theorem hasValidCache_false_of_no_proc_mem {n R : Nat} {V : Type} (p : Fin n) (r : Fin R)
    {E E' : List (ExecEvent n R V)} (hf : hasValidCache p r E = false)
    (hno : ∀ ev ∈ E', ev.proc ≠ p) : hasValidCache p r (E ++ E') = false := by
  rw [hasValidCache_append, hf]; induction E' with
  | nil => rfl
  | cons ev E' ih =>
      simp only [List.foldl_cons]; have hne : ev.proc ≠ p := hno ev List.mem_cons_self
      have hsc : stepCache p r false ev = false := by
        cases hop : ev.op with
        | abort => simp [stepCache, hop]
        | read r' _ => simp [stepCache, hop, beq_false_of_ne hne]
        | write r' _ => by_cases hr : r' = r <;> simp [stepCache, hop, hr, beq_false_of_ne hne, beq_false_of_ne]
      rw [hsc]; exact ih (fun e he => hno e (List.mem_cons_of_mem ev he))

/-- Adding `rmrAfter` distributes over trace concatenation on `rmrSetAfter`. -/
theorem rmrSetAfter_append {n R : Nat} {V : Type} (owner : Fin R → Fin n) (Q : Finset (Fin n))
    (E E₁ E₂ : List (ExecEvent n R V)) :
    rmrSetAfter owner Q E (E₁ ++ E₂) = rmrSetAfter owner Q E E₁ + rmrSetAfter owner Q (E ++ E₁) E₂ := by
  simp only [rmrSetAfter]
  rw [Finset.sum_congr rfl (fun p _ => rmrAfter_append owner E E₁ E₂ p), Finset.sum_add_distrib]

private theorem runRMRState_rmr_step_add {n R : Nat} {V : Type} (owner : Fin R → Fin n)
    (st : RMRState n R) (ev : ExecEvent n R V) (Q : Finset (Fin n)) :
    (∑ p ∈ Q, (stepRMRState owner st ev).rmr p) =
      (∑ p ∈ Q, st.rmr p) + if ev.proc ∈ Q ∧ evIncursRMR owner (st.cache ev.proc) ev then 1 else 0 := by
  simp only [stepRMRState]; cases hinc : evIncursRMR owner (st.cache ev.proc) ev with
  | false => simp
  | true =>
      by_cases hmem : ev.proc ∈ Q
      · simp only [hmem, true_and, ↓reduceIte]
        have hsp := Finset.add_sum_erase Q st.rmr hmem
        have hsp2 := Finset.add_sum_erase Q (Function.update st.rmr ev.proc (st.rmr ev.proc + 1)) hmem
        have her : ∑ x ∈ Q.erase ev.proc, Function.update st.rmr ev.proc (st.rmr ev.proc + 1) x =
            ∑ x ∈ Q.erase ev.proc, st.rmr x :=
          Finset.sum_congr rfl (fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _)
        rw [← hsp2, Function.update_self, her, ← hsp]; ring
      · simp only [hmem, false_and, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl (fun x hx => Function.update_of_ne (fun h => hmem (by subst h; exact hx)) _ _)

/-- Boolean predicate indicating whether index `i < E.length` incurs an RMR in trace `E`. -/
def isRMRIdx {n R : Nat} {V : Type} (owner : Fin R → Fin n) (E : List (ExecEvent n R V)) (i : Nat) : Bool :=
  if h : i < E.length then
    evIncursRMR owner ((runRMRState owner (initRMRState n R) (E.take i)).cache (E[i]'h).proc) (E[i]'h)
  else false

/-- Total RMRs incurred by `Q` over trace `E` equals the number of RMR indices `i < E.length`
whose event belongs to `Q`. -/
theorem rmrSet_eq_card_isRMRIdx_proc {n R : Nat} {V : Type} (owner : Fin R → Fin n)
    (Q : Finset (Fin n)) (E : List (ExecEvent n R V)) :
    rmrSet owner Q E = ((Finset.univ : Finset (Fin E.length)).filter
        (fun i => (E[i.1]'i.2).proc ∈ Q ∧ isRMRIdx owner E i.1)).card := by
  suffices h : ∀ k (hk : k ≤ E.length), rmrSet owner Q (E.take k) = ((Finset.univ : Finset (Fin E.length)).filter
        (fun i => i.1 < k ∧ (E[i.1]'i.2).proc ∈ Q ∧ isRMRIdx owner E i.1)).card by
    have hfull := h E.length le_rfl; rw [List.take_length] at hfull
    exact hfull.trans (congrArg Finset.card (by ext i; simp))
  intro k hk; induction k with
  | zero =>
      simp only [List.take_zero, rmrSet, rmrProc, runRMRState, List.foldl_nil, initRMRState, Finset.sum_const_zero]
      symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp
  | succ k ih =>
      have hk_lt : k < E.length := Nat.lt_of_succ_le hk
      rw [List.take_succ_eq_append_getElem hk_lt, rmrSet_append, ih (Nat.le_of_lt hk_lt)]
      have hstep : rmrSetAfter owner Q (E.take k) [E[k]'hk_lt] =
          if (E[k]'hk_lt).proc ∈ Q ∧ isRMRIdx owner E k then 1 else 0 := by
        simp only [rmrSetAfter, rmrAfter, runRMRState, List.foldl_cons, List.foldl_nil, isRMRIdx, hk_lt, ↓reduceDIte]
        have hthis := runRMRState_rmr_step_add owner
          ⟨(runRMRState owner (initRMRState n R) (E.take k)).cache, fun _ => 0⟩ (E[k]'hk_lt) Q
        simp only [Finset.sum_const_zero, zero_add, runRMRState] at hthis; exact hthis
      rw [hstep]; set Fk : Finset (Fin E.length) := Finset.univ.filter
        (fun i => i.1 < k ∧ (E[i.1]'i.2).proc ∈ Q ∧ isRMRIdx owner E i.1)
      let idx : Fin E.length := ⟨k, hk_lt⟩; by_cases hc : (E[k]'hk_lt).proc ∈ Q ∧ isRMRIdx owner E k = true
      · have h_ins : Finset.univ.filter
            (fun i : Fin E.length => i.1 < k + 1 ∧ (E[i.1]'i.2).proc ∈ Q ∧ isRMRIdx owner E i.1) =
            insert idx Fk := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx, Fk]
          exact ⟨fun ⟨hlt, hmem, hr⟩ => (Nat.lt_succ_iff_lt_or_eq.1 hlt).elim
            (fun hlt' => Or.inr ⟨hlt', hmem, hr⟩) Or.inl,
            fun h => h.elim (fun heq => by
                have : i = idx := Fin.ext heq; subst this; exact ⟨Nat.lt_succ_self _, hc.1, hc.2⟩)
              fun ⟨hlt, hmem, hr⟩ => ⟨Nat.lt_succ_of_lt hlt, hmem, hr⟩⟩
        rw [h_ins, Finset.card_insert_of_notMem (by simp [Fk, idx])]; simp [hc]
      · have h_eq : Finset.univ.filter
            (fun i : Fin E.length => i.1 < k + 1 ∧ (E[i.1]'i.2).proc ∈ Q ∧ isRMRIdx owner E i.1) = Fk := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fk]
          exact ⟨fun ⟨hlt, hmem, hr⟩ => (Nat.lt_succ_iff_lt_or_eq.1 hlt).elim (fun hlt' => ⟨hlt', hmem, hr⟩)
            fun heq => False.elim (hc (by have : i = idx := Fin.ext heq; subst this; exact ⟨hmem, hr⟩)),
            fun ⟨hlt, hmem, hr⟩ => ⟨Nat.lt_succ_of_lt hlt, hmem, hr⟩⟩
        rw [h_eq]; simp [hc]

/-- If `hasValidCache p r E = true` and `owner r ≠ p`, there is an index `i < E.length` where
`p` accessed `r` and incurred an RMR. -/
theorem hasValidCache_exists_rmrIdx {n R : Nat} {V : Type} (owner : Fin R → Fin n)
    {p : Fin n} {r : Fin R} (hown : owner r ≠ p) (E : List (ExecEvent n R V))
    (hc : hasValidCache p r E = true) :
    ∃ i : Fin E.length, isRMRIdx owner E i.1 = true ∧ (E[i.1]'i.2).proc = p ∧ opAccessReg (E[i.1]'i.2).op = some r := by
  induction E using List.reverseRecOn with
  | nil => cases hc
  | append_singleton E ev ih =>
      have extend_ih : hasValidCache p r E = true →
          ∃ i : Fin (E ++ [ev]).length, isRMRIdx owner (E ++ [ev]) i.1 = true ∧
            ((E ++ [ev])[i.1]'i.2).proc = p ∧ opAccessReg ((E ++ [ev])[i.1]'i.2).op = some r := by
        intro hcE; obtain ⟨i, hrmr, hp, hreg⟩ := ih hcE; have hlt : i.1 < (E ++ [ev]).length := (by simp)
        refine ⟨⟨i.1, hlt⟩, ?_, by simpa [List.getElem_append_left i.2] using hp,
          by simpa [List.getElem_append_left i.2] using hreg⟩
        simp only [isRMRIdx, i.2, ↓reduceDIte] at hrmr; simp only [isRMRIdx, hlt, ↓reduceDIte]
        rwa [List.take_append_of_le_length (by omega), List.getElem_append_left i.2]
      rw [hasValidCache_append] at hc; simp only [List.foldl_cons, List.foldl_nil] at hc; cases hop : ev.op with
      | abort => simp only [stepCache, hop] at hc; exact extend_ih hc
      | read r' v =>
          simp only [stepCache, hop] at hc; by_cases hp : ev.proc = p <;> by_cases hr : r' = r
          · subst hp hr
            by_cases hcE : hasValidCache ev.proc r' E = true
            · exact extend_ih hcE
            · have hf : hasValidCache ev.proc r' E = false := Bool.eq_false_iff.mpr hcE
              have hlt : E.length < (E ++ [ev]).length := (by simp)
              refine ⟨⟨E.length, hlt⟩, ?_, by simp, by simp [hop, opAccessReg]⟩
              simp only [isRMRIdx, hlt, ↓reduceDIte, List.take_left, List.getElem_concat_length]
              have hc_eq : (runRMRState owner (initRMRState n R) E).cache ev.proc r' = false := by
                rw [runRMRState_cache]; exact hf
              simp [evIncursRMR, hop, hc_eq, bne_iff_ne, hown]
          · exact extend_ih (by simpa [hp, beq_false_of_ne hr] using hc)
          · exact extend_ih (by simpa [beq_false_of_ne hp] using hc)
          · exact extend_ih (by simpa [beq_false_of_ne hp, beq_false_of_ne hr] using hc)
      | write r' v =>
          simp only [stepCache, hop] at hc; by_cases hr : r' = r
          · subst hr; simp only [beq_self_eq_true, beq_iff_eq] at hc
            have hlt : E.length < (E ++ [ev]).length := (by simp)
            refine ⟨⟨E.length, hlt⟩, ?_, by simp [hc], by simp [hop, opAccessReg]⟩
            simp only [isRMRIdx, hlt, ↓reduceDIte, List.take_left, List.getElem_concat_length]
            simp [evIncursRMR, hop, hc, bne_iff_ne, hown]
          · exact extend_ih (by simpa [beq_false_of_ne hr] using hc)

private theorem execCfg_proc_eq_of_not_mem {n R : Nat} {S V : Type}
    (A : AbortableLEAlg n R S V) (C : Config n R S V) (σ : Schedule n) (p : Fin n)
    (hno : ∀ b ∈ σ, schedProc b ≠ p) : (A.execCfg C σ).proc p = C.proc p := by
  induction σ generalizing C with
  | nil => rfl
  | cons b σ' ih =>
      rw [execCfg_cons, ih (A.stepCfg C b) (fun x hx => hno x (List.mem_cons_of_mem _ hx))]
      exact (A.stepCfg_other_proc C (hno b List.mem_cons_self) b rfl).1

/-- A single `.step p` transition by a `PoisedRMR` process `p` not yet occurring in `σ'`
incurs `1` RMR (`0` for all `q ≠ p`) and emits a shared-memory event by `p`. -/
theorem step_poisedRMR {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {E₀ : List (ExecEvent n R V)} {C : Config n R S V} {p : Fin n} (hp : PoisedRMR A E₀ C p)
    {σ' : Schedule n} (hno : ∀ a ∈ σ', schedProc a ≠ p) :
    let C₁ := A.execCfg C σ'; let E₁ := A.execTrace C σ'; ∃ ev : ExecEvent n R V,
      A.stepEvent C₁ (.step p) = some ev ∧ ev.proc = p ∧ ev.op.isSharedMem = true ∧
      evIncursRMR A.owner ((runRMRState A.owner (initRMRState n R) (E₀ ++ E₁)).cache p) ev = true ∧
      ∀ Q : Finset (Fin n), rmrSetAfter A.owner Q (E₀ ++ E₁) [ev] = if p ∈ Q then 1 else 0 := by
  intro C₁ E₁; have hproc : C₁.proc p = C.proc p := execCfg_proc_eq_of_not_mem A C σ' p hno
  have hno_ev : ∀ ev ∈ E₁, ev.proc ≠ p := fun ev hev heq => by
    obtain ⟨a, ha, hp_eq⟩ := A.mem_execTrace_proc_mem hev; exact hno a ha (hp_eq ▸ heq)
  have hfin : ∀ ev : ExecEvent n R V, ev.proc = p →
      evIncursRMR A.owner ((runRMRState A.owner (initRMRState n R) (E₀ ++ E₁)).cache p) ev = true →
      ∀ Q : Finset (Fin n), rmrSetAfter A.owner Q (E₀ ++ E₁) [ev] = if p ∈ Q then 1 else 0 :=
    fun ev hevp hinc Q => by
      have hthis := runRMRState_rmr_step_add A.owner
        ⟨(List.foldl (stepRMRState A.owner) (initRMRState n R) (E₀ ++ E₁)).cache, fun _ => 0⟩ ev Q
      simp only [Finset.sum_const_zero, zero_add] at hthis
      simp only [rmrSetAfter, rmrAfter, runRMRState, List.foldl_cons, List.foldl_nil]; simp only [runRMRState] at hinc
      rw [hthis, hevp, hinc]; simp
  simp only [PoisedRMR] at hp; cases hact : A.action p (C.proc p) with
  | halted _ => simp [hact] at hp
  | write r pay nxt =>
      simp only [hact] at hp
      have hinc : evIncursRMR A.owner ((runRMRState A.owner (initRMRState n R) (E₀ ++ E₁)).cache p)
          ⟨p, .write r (p, some (C₁.writeSeq p, pay)), (A.action p nxt).isHalted⟩ = true := by
        simp [evIncursRMR, bne_iff_ne, hp]
      exact ⟨_, by simp [stepEvent, hproc, hact], rfl, rfl, hinc, hfin _ rfl hinc⟩
  | read r cont =>
      simp only [hact] at hp
      have hcache : (runRMRState A.owner (initRMRState n R) (E₀ ++ E₁)).cache p r = false := by
        rw [runRMRState_cache]; exact hasValidCache_false_of_no_proc_mem p r hp.2 hno_ev
      have hinc : evIncursRMR A.owner ((runRMRState A.owner (initRMRState n R) (E₀ ++ E₁)).cache p)
          ⟨p, .read r (C₁.mem r), (A.action p (cont (C₁.mem r))).isHalted⟩ = true := by
        simp [evIncursRMR, bne_iff_ne, hp.1, hcache]
      exact ⟨_, by simp [stepEvent, hproc, hact], rfl, rfl, hinc, hfin _ rfl hinc⟩

/-- Any single-step schedule `σ` over `P` where each `p ∈ P` is `PoisedRMR` incurs exactly
`σ.length` RMRs over `P`, with `1` RMR per stepped process and `0` otherwise. -/
theorem rmrSetAfter_poised_sched {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {E₀ : List (ExecEvent n R V)} {C : Config n R S V} {P : Finset (Fin n)}
    (hpoised : ∀ p ∈ P, PoisedRMR A E₀ C p) {σ : Schedule n}
    (hsub : ∀ a ∈ σ, ∃ p ∈ P, a = .step p) (hnodup : (σ.map schedProc).Nodup) :
    rmrSetAfter A.owner P E₀ (A.execTrace C σ) = σ.length ∧
    ∀ p ∈ P, rmrAfter A.owner E₀ (A.execTrace C σ) p = if SchedAct.step p ∈ σ then 1 else 0 := by
  induction σ using List.reverseRecOn with
  | nil =>
      simp only [execTrace_nil, List.length_nil, List.not_mem_nil, ↓reduceIte]
      exact ⟨by simp [rmrSetAfter, rmrAfter, runRMRState], fun _ _ => by simp [rmrAfter, runRMRState]⟩
  | append_singleton σ act ih =>
      obtain ⟨p, hpP, rfl⟩ := hsub act (by simp)
      have hno : ∀ a ∈ σ, schedProc a ≠ p := fun a ha heq => by
        rw [List.map_append, List.map_singleton] at hnodup
        exact (List.nodup_append.1 hnodup).2.2 p (List.mem_map.2 ⟨a, ha, heq⟩) p List.mem_cons_self rfl
      obtain ⟨ih_tot, ih_each⟩ := ih (fun a ha => hsub a (by simp [ha]))
        (by rw [List.map_append] at hnodup; exact (List.nodup_append.1 hnodup).1)
      obtain ⟨ev, hsev, _, _, _, hrmr⟩ := step_poisedRMR A (hpoised p hpP) hno
      have htr : A.execTrace C (σ ++ [.step p]) = A.execTrace C σ ++ [ev] := by
        rw [execTrace_append, execTrace, hsev]; rfl
      rw [htr, rmrSetAfter_append, hrmr P]; simp only [hpP, ↓reduceIte]
      rw [ih_tot, List.length_append, List.length_singleton]; refine ⟨rfl, fun q hqP => ?_⟩
      have hq_step : rmrAfter A.owner (E₀ ++ A.execTrace C σ) [ev] q = if q = p then 1 else 0 := by
        have h1 := hrmr {q}; simp only [rmrSetAfter, Finset.sum_singleton, Finset.mem_singleton] at h1
        simpa [eq_comm] using h1
      rw [rmrAfter_append, ih_each q hqP, hq_step]; by_cases hqp : q = p
      · subst hqp; simp [show (.step q : SchedAct n) ∉ σ from fun hm => hno (.step q) hm rfl]
      · simp [hqp, show (.step q : SchedAct n) ≠ .step p from fun h => hqp (SchedAct.step.inj h)]

/-- **`Claim 24(a)` (`claim24_part_a`):** Starting in a safe configuration `C = Conf(Γ, σ₀)` where
all processes in `P` are unlost, have already taken a shared step, and are `PoisedRMR`, any
one-step-per-process schedule `σ` in `P^*` adds at most `2 · RMR(Exec(C, σ))` pairs to
`K(C, σ) ∩ (P × P)`. -/
theorem claim24_part_a {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {P : Finset (Fin n)}
    (hdisj : Disjoint P (A.lostSet (A.execCfg A.initConfig σ₀)))
    (htook : ∀ p ∈ P, tookSharedStep p (A.execTrace A.initConfig σ₀) = true)
    (hpoised : ∀ p ∈ P, PoisedRMR A (A.execTrace A.initConfig σ₀) (A.execCfg A.initConfig σ₀) p)
    {σ : Schedule n} (hsub : ∀ a ∈ σ, ∃ p ∈ P, a = .step p) (hnodup : (σ.map schedProc).Nodup) :
    ((P ×ˢ P).filter (fun pq =>
      inK A.owner pq.1 pq.2 (A.execTrace A.initConfig σ₀ ++ A.execTrace (A.execCfg A.initConfig σ₀) σ))).card ≤
      2 * rmrSetAfter A.owner P (A.execTrace A.initConfig σ₀) (A.execTrace (A.execCfg A.initConfig σ₀) σ) := by
  set C := A.execCfg A.initConfig σ₀; set E₀ := A.execTrace A.initConfig σ₀; induction σ using List.reverseRecOn with
  | nil =>
      simp only [execTrace_nil, List.append_nil, rmrSetAfter, rmrAfter, runRMRState, List.foldl_nil,
        Finset.sum_const_zero, mul_zero]
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun pq hpq hin => Finset.disjoint_left.1 hdisj (Finset.mem_product.1 hpq).2 (hsafe.1 pq.1 pq.2 hin)
  | append_singleton σ act ih =>
      obtain ⟨p, hpP, rfl⟩ := hsub act (by simp)
      have hno : ∀ a ∈ σ, schedProc a ≠ p := fun a ha heq => by
        rw [List.map_append, List.map_singleton] at hnodup
        exact (List.nodup_append.1 hnodup).2.2 p (List.mem_map.2 ⟨a, ha, heq⟩) p List.mem_cons_self rfl
      obtain ⟨ev, hsev, hevp, hevsm, _, hrmr⟩ := step_poisedRMR A (hpoised p hpP) hno
      have htr : A.execTrace C (σ ++ [.step p]) = A.execTrace C σ ++ [ev] := by
        rw [execTrace_append, execTrace, hsev]; rfl
      rw [htr, rmrSetAfter_append, hrmr P]; simp only [hpP, ↓reduceIte]
      have hih := ih (fun a ha => hsub a (by simp [ha]))
        (by rw [List.map_append] at hnodup; exact (List.nodup_append.1 hnodup).1)
      set E₁ := E₀ ++ A.execTrace C σ
      have htook_E₁ : ∀ y ∈ P, tookSharedStep y E₁ = true := fun y hyP => by
        simp only [E₁, tookSharedStep, List.any_append, Bool.or_eq_true]; exact Or.inl (htook y hyP)
      have new_bound : ∃ pr1 pr2 : Fin n × Fin n, ∀ pq ∈ P ×ˢ P,
          inK A.owner pq.1 pq.2 (E₁ ++ [ev]) = true → inK A.owner pq.1 pq.2 E₁ = false →
          pq = pr1 ∨ pq = pr2 := by
        have hk3_impl : ∀ x ∈ P, ∀ y ∈ P, inK3 A.owner x y (E₁ ++ [ev]) = true → inK3 A.owner x y E₁ = false →
            ∃ r0 val0, ev.op = .write r0 val0 ∧ ev.proc = y ∧ A.owner r0 = x := fun x hxP y _ h1 h0 => by
          have htx1 : tookSharedStep x (E₁ ++ [ev]) = true := by
            simp only [tookSharedStep, List.any_append, Bool.or_eq_true]; exact Or.inl (htook_E₁ x hxP)
          simp only [inK3, htook_E₁ x hxP, htx1, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at h1 h0
          simp only [bne_iff_ne.2 h1.1, Bool.true_and] at h0
          exact hasWriteToOwnedBeforeHalt_append_singleton A.owner x y E₁ ev h0 h1.2
        cases hop : ev.op with
        | abort => rw [hop] at hevsm; cases hevsm
        | read r v =>
            refine ⟨(p, v.1), (p, A.owner r), fun pq hpq h1 h0 => ?_⟩; rcases Finset.mem_product.1 hpq with ⟨hxP, hyP⟩
            simp only [inK, Bool.or_eq_true, Bool.or_eq_false_iff] at h1 h0; rcases h1 with (hk1 | hk2) | hk3
            · simp only [inK1, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
                Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, hop] at hk1
              have hpq : ev.proc = pq.1 ∧ v.1 = pq.2 := by
                by_contra hbad; apply Bool.false_ne_true (h0.1.1.symm.trans _)
                simp only [inK1, Bool.and_eq_true, bne_iff_ne, ne_eq]
                exact ⟨hk1.1, hk1.2.elim id (fun h => absurd ⟨h.1, h.2.1⟩ hbad)⟩
              exact Or.inl (Prod.ext (hpq.1.symm.trans hevp) hpq.2.symm)
            · have hy_took := htook_E₁ pq.2 hyP
              simp only [inK2, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
                Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, hop] at hk2
              have hpq : ev.proc = pq.1 ∧ A.owner r = pq.2 := by
                by_contra hbad; apply Bool.false_ne_true (h0.1.2.symm.trans _)
                simp only [inK2, Bool.and_eq_true, bne_iff_ne, ne_eq]
                exact ⟨⟨hk2.1.1, hy_took⟩, hk2.2.elim id (fun h => absurd h hbad)⟩
              exact Or.inr (Prod.ext (hpq.1.symm.trans hevp) hpq.2.symm)
            · obtain ⟨_, _, hwr, _, _⟩ := hk3_impl pq.1 hxP pq.2 hyP hk3 h0.2; rw [hop] at hwr; cases hwr
        | write r v =>
            refine ⟨(A.owner r, p), (A.owner r, p), fun pq hpq h1 h0 => ?_⟩
            rcases Finset.mem_product.1 hpq with ⟨hxP, hyP⟩
            simp only [inK, Bool.or_eq_true, Bool.or_eq_false_iff] at h1 h0; rcases h1 with (hk1 | hk2) | hk3
            · simp only [inK1, List.any_append, List.any_cons, List.any_nil, Bool.or_false, hop, Bool.and_false] at hk1
              simp only [inK1] at h0; rw [hk1] at h0; cases h0.1.1
            · have hy_took := htook_E₁ pq.2 hyP
              simp only [inK2, List.any_append, List.any_cons, List.any_nil, Bool.or_false, hop, Bool.and_false] at hk2
              exfalso; apply Bool.false_ne_true (h0.1.2.symm.trans _)
              simp only [inK2, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk2 ⊢; exact ⟨⟨hk2.1.1, hy_took⟩, hk2.2⟩
            · obtain ⟨r0, _, hwr, hevy, hown⟩ := hk3_impl pq.1 hxP pq.2 hyP hk3 h0.2
              rw [hop] at hwr; cases hwr; exact Or.inl (Prod.ext hown.symm (hevy.symm.trans hevp))
      obtain ⟨pr1, pr2, hnew⟩ := new_bound
      have hsub_fin : (P ×ˢ P).filter (fun pq => inK A.owner pq.1 pq.2 (E₁ ++ [ev])) ⊆
          insert pr1 (insert pr2 ((P ×ˢ P).filter (fun pq => inK A.owner pq.1 pq.2 E₁))) := fun pq hpq => by
        simp only [Finset.mem_filter] at hpq; by_cases h0 : inK A.owner pq.1 pq.2 E₁ = true
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hpq.1, h0⟩))
        · rcases hnew pq hpq.1 hpq.2 (Bool.eq_false_iff.mpr h0) with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hcard_le : ((P ×ˢ P).filter (fun pq => inK A.owner pq.1 pq.2 (E₁ ++ [ev]))).card ≤
          ((P ×ˢ P).filter (fun pq => inK A.owner pq.1 pq.2 E₁)).card + 2 :=
        (Finset.card_le_card hsub_fin).trans ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
      dsimp only [E₁] at hcard_le hih; rw [List.append_assoc] at hcard_le
      change _ ≤ 2 * (rmrSetAfter A.owner P E₀ (A.execTrace C σ) + 1); omega

/-- Helper: every event produced by `A.execTrace C σ` whose `.proc = p` comes from an action
in `σ` with `schedProc = p`, so if `(σ.map schedProc).Nodup`, two events in `A.execTrace C σ`
with the same `.proc` must be the exact same event at the unique write step of `p`. -/
private theorem execTrace_event_unique_of_nodup {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {C : Config n R S V} {σ : Schedule n} (hnodup : (σ.map schedProc).Nodup)
    {ev₁ ev₂ : ExecEvent n R V} (h₁ : ev₁ ∈ A.execTrace C σ) (h₂ : ev₂ ∈ A.execTrace C σ)
    (hp : ev₁.proc = ev₂.proc) : ev₁ = ev₂ := by
  induction σ generalizing C with
  | nil => simp [execTrace] at h₁
  | cons a σ ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup; simp only [execTrace] at h₁ h₂
      cases hs : A.stepEvent C a with
      | none => rw [hs] at h₁ h₂; exact ih hnodup.2 h₁ h₂
      | some ev =>
          rw [hs] at h₁ h₂
          have hno : ∀ e ∈ A.execTrace (A.stepCfg C a) σ, e.proc ≠ ev.proc := fun e he heq => by
            obtain ⟨b, hb, hbp⟩ := A.mem_execTrace_proc_mem he
            exact hnodup.1 (List.mem_map.2 ⟨b, hb, hbp.symm.trans (heq.trans (stepEvent_proc hs))⟩)
          rcases List.mem_cons.1 h₁ with rfl | h1' <;> rcases List.mem_cons.1 h₂ with rfl | h2'
          · rfl
          · exact absurd hp.symm (hno ev₂ h2')
          · exact absurd hp (hno ev₁ h1')
          · exact ih hnodup.2 h1' h2'

/-- **`Claim 24(b)` (`claim24_part_b`):** Under the single-step and at-most-one-write-per-register
assumptions on `σ`, the set `M` of pairs `(p, q) ∈ P × P` (`p ≠ q`) where `q` writes a register in
`R_p ∪ Cache_p(C)` during `Exec(C, σ)` satisfies `|M| ≤ RMR_P(E_{→ C}) + RMR_P(Exec(C, σ))`. -/
theorem claim24_part_b {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V) {σ₀ : Schedule n} {P : Finset (Fin n)}
    (hpoised : ∀ p ∈ P, PoisedRMR A (A.execTrace A.initConfig σ₀) (A.execCfg A.initConfig σ₀) p)
    {σ : Schedule n} (hsub : ∀ a ∈ σ, ∃ p ∈ P, a = .step p) (hnodup : (σ.map schedProc).Nodup)
    (hwrite1 : ∀ ev₁ ∈ A.execTrace (A.execCfg A.initConfig σ₀) σ,
      ∀ ev₂ ∈ A.execTrace (A.execCfg A.initConfig σ₀) σ, ∀ r,
        opWriteReg ev₁.op = some r → opWriteReg ev₂.op = some r → ev₁.proc = ev₂.proc) :
    let C := A.execCfg A.initConfig σ₀; let E₀ := A.execTrace A.initConfig σ₀; let E := A.execTrace C σ
    let M := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2 ∧
      ∃ ev ∈ E, ev.proc = pq.2 ∧ ∃ r, opWriteReg ev.op = some r ∧ (A.owner r = pq.1 ∨ hasValidCache pq.1 r E₀ = true))
    M.card ≤ rmrSet A.owner P E₀ + rmrSetAfter A.owner P E₀ E := by
  intro C E₀ E M; classical
  let M_own := M.filter (fun pq => ∃ ev ∈ E, ev.proc = pq.2 ∧ ∃ r, opWriteReg ev.op = some r ∧ A.owner r = pq.1)
  let M_cache := M \ M_own; have hM_split : M.card ≤ M_own.card + M_cache.card := (Finset.card_le_card fun x hx =>
      if h : x ∈ M_own then Finset.mem_union_left _ h else Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, h⟩)).trans
      (Finset.card_union_le _ _)
  have hown_le : M_own.card ≤ rmrSetAfter A.owner P E₀ E := by
    let Qw := M_own.image Prod.snd
    have hinj : ∀ x ∈ M_own, ∀ y ∈ M_own, x.2 = y.2 → x = y := fun x h₁ y h₂ hq => by
      rcases x with ⟨p₁, q₁⟩; rcases y with ⟨p₂, q₂⟩
      dsimp only at hq; subst hq; simp only [M_own, Finset.mem_filter] at h₁ h₂
      obtain ⟨ev₁, hev₁, hp₁, r₁, hr₁, ho₁⟩ := h₁.2; obtain ⟨ev₂, hev₂, hp₂, r₂, hr₂, ho₂⟩ := h₂.2
      have hev := execTrace_event_unique_of_nodup A hnodup hev₁ hev₂ (hp₁.trans hp₂.symm); subst hev
      rw [hr₁] at hr₂; cases hr₂; exact Prod.ext (ho₁.symm.trans ho₂) rfl
    have hQw_sub : Qw ⊆ P := fun q hq => by
      obtain ⟨⟨p, q'⟩, hm, hqq⟩ := Finset.mem_image.1 hq; change q' = q at hqq; subst q'
      simp only [M_own, Finset.mem_filter, M, Finset.mem_product] at hm; exact hm.1.1.2
    have hrmr_q : ∀ q ∈ Qw, 1 ≤ rmrAfter A.owner E₀ E q := fun q hq => by
      obtain ⟨⟨p, q'⟩, hm, hqq⟩ := Finset.mem_image.1 hq; change q' = q at hqq; subst q'
      simp only [M_own, Finset.mem_filter, M, Finset.mem_product] at hm; obtain ⟨ev, hev, hevp, r, hwr, hown⟩ := hm.2
      obtain ⟨a, ha, hap⟩ := A.mem_execTrace_proc_mem hev; obtain ⟨q0, hq0P, rfl⟩ := hsub a ha
      have hqq0 : q0 = q := (by simpa [schedProc] using hap.symm.trans hevp)
      subst q0; rw [(rmrSetAfter_poised_sched A hpoised hsub hnodup).2 q hq0P]; simp [ha]
    calc M_own.card = Qw.card := (Finset.card_image_of_injOn hinj).symm
      _ = ∑ _ ∈ Qw, 1 := by simp
      _ ≤ ∑ q ∈ Qw, rmrAfter A.owner E₀ E q := Finset.sum_le_sum hrmr_q
      _ ≤ ∑ q ∈ P, rmrAfter A.owner E₀ E q := Finset.sum_le_sum_of_subset hQw_sub
      _ = rmrSetAfter A.owner P E₀ E := rfl
  have hcache_le : M_cache.card ≤ rmrSet A.owner P E₀ := by
    rw [rmrSet_eq_card_isRMRIdx_proc]; let Ridx := (Finset.univ : Finset (Fin E₀.length)).filter
      (fun i => (E₀[i.1]'i.2).proc ∈ P ∧ isRMRIdx A.owner E₀ i.1)
    have hspec : ∀ pq : Fin n × Fin n, pq ∈ M_cache → ∃ i : Fin E₀.length, i ∈ Ridx ∧
        (E₀[i.1]'i.2).proc = pq.1 ∧ ∃ ev ∈ E, ev.proc = pq.2 ∧
        ∃ r, opWriteReg ev.op = some r ∧ opAccessReg (E₀[i.1]'i.2).op = some r := fun ⟨p, q⟩ hm => by
      simp only [M_cache, Finset.mem_sdiff, M_own, M, Finset.mem_filter, Finset.mem_product] at hm
      obtain ⟨⟨⟨hpP, hqP⟩, hne, ev, hev, hevq, r, hwr, hcond⟩, hnot_own⟩ := hm
      have hown_ne : A.owner r ≠ p := fun ho =>
        hnot_own ⟨⟨⟨hpP, hqP⟩, hne, ev, hev, hevq, r, hwr, hcond⟩, ev, hev, hevq, r, hwr, ho⟩
      rcases hcond with ho | hvc
      · exact absurd ho hown_ne
      · obtain ⟨i, hrmr, hip, hir⟩ := hasValidCache_exists_rmrIdx A.owner hown_ne E₀ hvc
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hip ▸ hpP, hrmr⟩, hip, ev, hev, hevq, r, hwr, hir⟩
    by_cases hE_emp : E₀.length = 0
    · have hem : M_cache = ∅ := Finset.eq_empty_of_forall_notMem fun pq hpq => by
        obtain ⟨i, _⟩ := hspec pq hpq; exact absurd i.2 (by omega)
      rw [hem, Finset.card_empty]; exact Nat.zero_le _
    · have hE_pos : 0 < E₀.length := Nat.pos_of_ne_zero hE_emp
      let f : Fin n × Fin n → Fin E₀.length := fun pq => if h : pq ∈ M_cache then (hspec pq h).choose else ⟨0, hE_pos⟩
      refine Finset.card_le_card_of_injOn f (fun pq h => by
          simp only [Finset.mem_coe] at h; simp only [f, h, ↓reduceDIte]; exact (hspec pq h).choose_spec.1)
        (fun pq₁ h₁ pq₂ h₂ heq => ?_)
      simp only [Finset.mem_coe] at h₁ h₂
      have hs₁ := (hspec pq₁ h₁).choose_spec; have hs₂ := (hspec pq₂ h₂).choose_spec
      simp only [f, h₁, h₂, ↓reduceDIte] at heq
      have hieq : (hspec pq₁ h₁).choose = (hspec pq₂ h₂).choose := Fin.ext (congrArg Fin.val heq)
      obtain ⟨ev₁, hev₁, hq₁, r₁, hr₁, hacc₁⟩ := hs₁.2.2; obtain ⟨ev₂, hev₂, hq₂, r₂, hr₂, hacc₂⟩ := hs₂.2.2
      have hr_eq : r₁ = r₂ := Option.some.inj (hacc₁.symm.trans ((congrArg (fun i : Fin E₀.length =>
        opAccessReg (E₀[i.1]'i.2).op) hieq).trans hacc₂))
      subst hr_eq; exact Prod.ext (by rw [← hs₁.2.1, ← hs₂.2.1, hieq])
        (by rw [← hq₁, ← hq₂]; exact hwrite1 ev₁ hev₁ ev₂ hev₂ r₁ hr₁ hr₂)
  omega

/-- Any read event in `execTrace C σ` returns the register's `lastWriteVal` at that point in the trace. -/
private theorem execTrace_read_val {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (C : Config n R S V) (σ : Schedule n) :
    ∀ (E₁ E₂ : List (ExecEvent n R V)) (ev : ExecEvent n R V) (r : Fin R) (val : RegVal n V),
      A.execTrace C σ = E₁ ++ [ev] ++ E₂ → ev.op = .read r val →
      val = E₁.foldl (stepLastWrite r) (C.mem r) := by
  induction σ generalizing C with
  | nil => intro E₁ _ _ _ _ h _; cases E₁ <;> simp [execTrace] at h
  | cons a σ ih =>
      intro E₁ E₂ ev r val h hop; simp only [execTrace] at h; cases hs : A.stepEvent C a with
      | none =>
          rw [hs] at h
          have hmem : (A.stepCfg C a).mem = C.mem := by
            cases a with
            | abort q => simp only [stepEvent] at hs; split_ifs at hs with c; simp [stepCfg, c]
            | step q =>
                simp only [stepEvent] at hs; cases ha : A.action q (C.proc q) <;> simp [ha] at hs; simp [stepCfg, ha]
          simpa [hmem] using ih (A.stepCfg C a) E₁ E₂ ev r val h hop
      | some ev₀ =>
          rw [hs] at h; cases E₁ with
          | nil =>
              simp only [List.nil_append, List.singleton_append, List.cons.injEq] at h; cases a with
              | abort q =>
                  simp only [stepEvent] at hs; split_ifs at hs with c
                  rw [← Option.some.inj hs] at h; rw [← h.1] at hop; cases hop
              | step q =>
                  simp only [stepEvent] at hs
                  cases ha : A.action q (C.proc q) <;> simp [ha] at hs <;> rw [← hs] at h <;> rw [← h.1] at hop
                  · cases hop; rfl
                  · cases hop
          | cons e0 E₁' =>
              simp only [List.cons_append, List.cons.injEq] at h
              have hval := ih (A.stepCfg C a) E₁' E₂ ev r val h.2 hop
              have hstep_mem : (A.stepCfg C a).mem r = stepLastWrite r (C.mem r) e0 := by
                rw [← h.1]; cases a with
                | abort q =>
                    simp only [stepEvent] at hs; split_ifs at hs with c
                    rw [← Option.some.inj hs]; simp [stepCfg, c, stepLastWrite]
                | step q =>
                    simp only [stepEvent] at hs; cases ha : A.action q (C.proc q) with
                    | halted _ => simp [ha] at hs
                    | read _ _ => rw [ha] at hs; rw [← Option.some.inj hs]; simp [stepCfg, ha, stepLastWrite]
                    | write r0 pl nxt =>
                        rw [ha] at hs; rw [← Option.some.inj hs]; by_cases hr : r0 = r
                        · subst hr; simp [stepCfg, ha, Function.update_self, stepLastWrite]
                        · simp [stepCfg, ha, Function.update_of_ne (Ne.symm hr), stepLastWrite, beq_false_of_ne hr]
              rw [hstep_mem] at hval; simpa [List.foldl_cons] using hval

private theorem lastWriteVal_foldl_mem_suffix {n R : Nat} {V : Type} (r : Fin R)
    (L0 : List (ExecEvent n R V)) (init : RegVal n V)
    (hwr : ∃ w ∈ L0, ∃ v, w.op = .write r v) :
    ∃ ev ∈ L0, ev.op = .write r (L0.foldl (stepLastWrite r) init) := by
  induction L0 generalizing init with
  | nil => obtain ⟨_, h, _⟩ := hwr; cases h
  | cons e L0 ih =>
      rw [List.foldl_cons]; by_cases htail : ∃ w ∈ L0, ∃ v, w.op = .write r v
      · obtain ⟨ev, hev, hop⟩ := ih (stepLastWrite r init e) htail; exact ⟨ev, List.mem_cons_of_mem e hev, hop⟩
      · obtain ⟨w, hw, vw, hwow⟩ := hwr
        rcases List.mem_cons.1 hw with rfl | hwt
        · have hno : ∀ x ∈ L0, ∀ v, x.op ≠ .write r v := fun x hx v hop => htail ⟨x, hx, v, hop⟩
          have heq : L0.foldl (stepLastWrite r) (stepLastWrite r init w) = vw := by
            rw [foldl_stepLastWrite_eq_of_no_write r _ L0 hno]; simp [stepLastWrite, hwow]
          exact ⟨w, List.mem_cons_self, by rw [heq, hwow]⟩
        · exact False.elim (htail ⟨w, hwt, vw, hwow⟩)

private theorem split_projTrace {n R : Nat} {V : Type} (P_sub : Finset (Fin n))
    (E S₁ S₂ : List (ExecEvent n R V)) (ev : ExecEvent n R V)
    (h : projTrace P_sub E = S₁ ++ [ev] ++ S₂) :
    ∃ E₁ E₂ : List (ExecEvent n R V), E = E₁ ++ [ev] ++ E₂ ∧ projTrace P_sub E₂ = S₂ := by
  induction E generalizing S₁ with
  | nil => simp only [projTrace, List.filter_nil] at h; cases S₁ <;> simp at h
  | cons e E' ih =>
      unfold projTrace at h; rw [List.filter_cons] at h; by_cases heP : e.proc ∈ P_sub
      · simp only [heP, decide_true, ↓reduceIte] at h
        cases S₁ with
        | nil =>
            simp only [List.nil_append, List.singleton_append, List.cons.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact ⟨[], E', rfl, rfl⟩
        | cons s S₁' =>
            rw [List.cons_append, List.cons_append] at h; simp only [List.cons.injEq] at h
            obtain ⟨E₁, E₂, hE', hP2⟩ := ih S₁' h.2
            exact ⟨e :: E₁, E₂, by rw [h.1, hE', List.cons_append, List.cons_append], hP2⟩
      · simp only [heP, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨E₁, E₂, hE', hP2⟩ := ih S₁ h; exact ⟨e :: E₁, E₂, by rw [hE', List.cons_append, List.cons_append], hP2⟩

private theorem hiddenRemote_prefix_overwritten {n R : Nat} {S V : Type}
    (A : AbortableLEAlg n R S V) {σ : Schedule n} (hsafe : A.SafeSched σ)
    {P_sub : Finset (Fin n)} (hlost : A.lostSet (A.execCfg A.initConfig σ) ⊆ P_sub)
    {r : Fin R} {b : Fin n} (hbP : b ∈ P_sub) {E₁ : List (ExecEvent n R V)}
    {ev_b : ExecEvent n R V} (_hbp : ev_b.proc = b) :
    ∀ (L_pre L_suf : List (ExecEvent n R V)), A.execTrace A.initConfig σ = (E₁ ++ [ev_b]) ++ L_pre ++ L_suf →
      (∀ e ∈ L_pre, e.proc ∈ P_sub → ∀ v, e.op ≠ .write r v) →
      (¬ (∃ e ∈ L_pre, ∃ v, e.op = .write r v) →
        L_pre.foldl (stepHiddenRemote (A.lostSet (A.execCfg A.initConfig σ)) b r) .ownAccess = .ownAccess) ∧
      ((∃ e ∈ L_pre, ∃ v, e.op = .write r v) →
        L_pre.foldl (stepHiddenRemote (A.lostSet (A.execCfg A.initConfig σ)) b r) .ownAccess = .overwritten) := by
  set E := A.execTrace A.initConfig σ; set L := A.lostSet (A.execCfg A.initConfig σ); intro L_pre
  induction L_pre using List.reverseRecOn with
  | nil => intro _ _ _; exact ⟨fun _ => rfl, fun ⟨_, h, _⟩ => by cases h⟩
  | append_singleton L0 e ih =>
      intro L_suf hsplit hnoP
      have hsplit' : E = (E₁ ++ [ev_b]) ++ L0 ++ (e :: L_suf) := (by simpa [List.append_assoc] using hsplit)
      have hnoP0 : ∀ x ∈ L0, x.proc ∈ P_sub → ∀ v, x.op ≠ .write r v := fun x hx => hnoP x (List.mem_append_left [e] hx)
      obtain ⟨ih_no, ih_yes⟩ := ih (e :: L_suf) hsplit' hnoP0; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hex0 : ∃ x ∈ L0, ∃ v, x.op = .write r v
      · refine ⟨fun h => False.elim (h ?_), fun _ => ?_⟩
        · obtain ⟨w, hw0, vw, hwow⟩ := hex0; exact ⟨w, List.mem_append_left [e] hw0, vw, hwow⟩
        · rw [ih_yes hex0]
          cases hop : e.op with
          | abort => simp [stepHiddenRemote, hop]
          | write r' v' =>
              by_cases hr' : r' = r
              · rw [hr'] at hop
                have hep : e.proc ∉ P_sub := fun hp =>
                  hnoP e (List.mem_append_right L0 List.mem_cons_self) hp v' hop
                simp [stepHiddenRemote, hop, beq_false_of_ne (fun heq : e.proc = b => hep (heq ▸ hbP)),
                  show e.proc ∉ L from fun hl => hep (hlost hl)]
              · simp [stepHiddenRemote, hop, beq_false_of_ne hr']
          | read r' val =>
              by_cases hr' : r' = r
              · rw [hr'] at hop
                by_cases heb : e.proc = b
                · exfalso
                  have hsplit_e : E = ((E₁ ++ [ev_b]) ++ L0) ++ [e] ++ L_suf := by
                    simpa [List.append_assoc] using hsplit
                  have hval := execTrace_read_val A A.initConfig σ ((E₁ ++ [ev_b]) ++ L0) L_suf e r val hsplit_e hop
                  rw [List.foldl_append] at hval
                  obtain ⟨ev_w, hev_w, hop_w⟩ := lastWriteVal_foldl_mem_suffix r L0 _ hex0; rw [← hval] at hop_w
                  have hew_mem_E : ev_w ∈ E := by rw [hsplit_e]; simp [hev_w]
                  have hwp := execTrace_write_proc_eq A A.initConfig σ ev_w hew_mem_E r val hop_w
                  have hws := execTrace_write_isSome A A.initConfig σ ev_w hew_mem_E r val hop_w
                  have hew_notP : ev_w.proc ∉ P_sub := fun hp => hnoP0 ev_w hev_w hp val hop_w
                  have hval_ne_b : val.1 ≠ b := fun heq => hew_notP (hwp ▸ heq ▸ hbP)
                  have he_mem_E : e ∈ E := by rw [hsplit_e]; simp
                  have hk1 : inK A.owner b val.1 E = true := by
                    simp only [inK, inK1, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
                    exact Or.inl (Or.inl ⟨hval_ne_b.symm, e, he_mem_E, beq_iff_eq.mpr heb, by rw [hop]; simp [hws]⟩)
                  exact hew_notP (hwp ▸ hlost (hsafe.1 b val.1 hk1))
                · simp [stepHiddenRemote, hop, beq_false_of_ne heb]
              · simp [stepHiddenRemote, hop, beq_false_of_ne hr']
      · rw [ih_no hex0]
        by_cases hex_e : ∃ v, e.op = .write r v
        · obtain ⟨v', hop_e⟩ := hex_e
          have hep : e.proc ∉ P_sub := fun hp =>
            hnoP e (List.mem_append_right L0 List.mem_cons_self) hp v' hop_e
          exact ⟨fun h => False.elim (h ⟨e, List.mem_append_right L0 List.mem_cons_self, v', hop_e⟩), fun _ => by
              simp [stepHiddenRemote, hop_e, beq_false_of_ne (fun heq : e.proc = b => hep (heq ▸ hbP)),
                show e.proc ∉ L from fun hl => hep (hlost hl)]⟩
        · refine ⟨fun _ => ?_, fun ⟨x, hx, vx, hox⟩ => False.elim ?_⟩
          · cases hop : e.op with
            | abort => simp [stepHiddenRemote, hop]
            | write r' v' => simp [stepHiddenRemote, hop, beq_false_of_ne (fun heq : r' = r => hex_e ⟨v', heq ▸ hop⟩)]
            | read r' _ =>
                by_cases hep : e.proc = b <;> by_cases hr' : r' = r <;> simp [stepHiddenRemote, hop, hep, hr']
          · rcases List.mem_append.1 hx with hx0 | hx1
            · exact hex0 ⟨x, hx0, vx, hox⟩
            · rw [List.mem_singleton.1 hx1] at hox; exact hex_e ⟨vx, hox⟩

/-- In a safe schedule `σ` with `L(C) ⊆ P_sub`, if projecting onto `P_sub` ends with an unlost
writer `(C_sub.mem r) = (q, some tag)` (`q ∉ L(C)`), then `q` was already the last writer of `r`
in `σ` (`C.mem r = (q, some tag)`). -/
theorem proj_safe_mem_unlost_eq {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ : Schedule n} (hsafe : A.SafeSched σ) {P_sub : Finset (Fin n)}
    (hlost : A.lostSet (A.execCfg A.initConfig σ) ⊆ P_sub) (r : Fin R)
    {q : Fin n} {tag : Nat × V}
    (hm : (A.execCfg A.initConfig (projSched P_sub σ)).mem r = (q, some tag))
    (hqL : q ∉ A.lostSet (A.execCfg A.initConfig σ)) :
    (A.execCfg A.initConfig σ).mem r = (q, some tag) := by
  set E := A.execTrace A.initConfig σ; set L := A.lostSet (A.execCfg A.initConfig σ)
  obtain ⟨hTr, _, _⟩ := cor11_proj_safe A hsafe hlost
  have hlast_sub : lastWriteVal A.owner r (projTrace P_sub E) = (q, some tag) := by
    rw [hTr, lastWriteVal_execTrace]; exact hm
  obtain ⟨S₁, S₂, b, hA, hS, hnoS⟩ := lastWriteVal_some_spec A.owner r (projTrace P_sub E) hlast_sub
  have hbq : b = q := by
    have hmemS : (⟨b, ExecOp.write r (q, some tag), hA⟩ : ExecEvent n R V) ∈ projTrace P_sub E := by rw [hS]; simp
    rw [hTr] at hmemS; exact execTrace_write_proc_eq A A.initConfig _ _ hmemS r (q, some tag) rfl
  subst hbq; let ev_b : ExecEvent n R V := ⟨b, .write r (b, some tag), hA⟩
  have hev_mem_S : ev_b ∈ projTrace P_sub E := by rw [hS]; simp [ev_b]
  have hbP : b ∈ P_sub := (by simpa using (List.mem_filter.1 hev_mem_S).2)
  by_cases hnow : ∃ E₁ E₂ : List (ExecEvent n R V), E = E₁ ++ [ev_b] ++ E₂ ∧ ∀ e ∈ E₂, ∀ v, e.op ≠ .write r v
  · obtain ⟨E₁, E₂, hE, hnoE⟩ := hnow
    rw [← lastWriteVal_execTrace]; change lastWriteVal A.owner r E = (b, some tag); rw [hE]; unfold lastWriteVal
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [stepLastWrite, ev_b, beq_self_eq_true, ↓reduceIte]; exact foldl_stepLastWrite_eq_of_no_write r _ E₂ hnoE
  · exfalso
    obtain ⟨E₁, E₂, hE, hP2⟩ := split_projTrace P_sub E S₁ S₂ ev_b hS
    have hnoP2 : ∀ e ∈ E₂, e.proc ∈ P_sub → ∀ v, e.op ≠ .write r v := fun e he heP v hop =>
      hnoS e (by rw [← hP2]; exact List.mem_filter.2 ⟨he, by simp [heP]⟩) v hop
    have hex_w : ∃ e ∈ E₂, ∃ v, e.op = .write r v := by
      by_contra hnone; push Not at hnone; exact hnow ⟨E₁, E₂, hE, hnone⟩
    have htook_b : tookSharedStep b E = true := by
      simp only [tookSharedStep, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨ev_b, (List.mem_filter.1 hev_mem_S).1, rfl, rfl⟩
    have hhid : isHidden A.owner L b E = true := by
      cases hh : isHidden A.owner L b E with
      | true => rfl
      | false =>
          rcases hsafe.2 b hh with h1 | h2
          · exact absurd h1 hqL
          · rw [htook_b] at h2; cases h2
    have hhr := (List.all_eq_true.1 hhid) r (List.mem_finRange r); by_cases hown : A.owner r = b
    · obtain ⟨e_w, he_w, v_w, hop_w⟩ := hex_w
      have hew_not_P : e_w.proc ∉ P_sub := fun hp => hnoP2 e_w he_w hp v_w hop_w
      simp only [isHiddenAt, beq_iff_eq.mpr hown, ↓reduceIte, List.all_eq_true] at hhr
      have hbad := hhr e_w (by rw [hE]; simp [he_w])
      simp [hop_w, bne_iff_ne.mpr (fun heq : e_w.proc = b => hew_not_P (heq ▸ hbP)),
        show e_w.proc ∉ L from fun hl => hew_not_P (hlost hl)] at hbad
    · simp only [isHiddenAt, beq_false_of_ne hown, Bool.false_eq_true, ↓reduceIte,
        hiddenRemoteAux, bne_iff_ne, ne_eq] at hhr
      have hfold_E₂ := (hiddenRemote_prefix_overwritten A hsafe hlost hbP rfl E₂ [] (by simpa using hE) hnoP2).2 hex_w
      have hfold_ev_b : (E₁ ++ [ev_b]).foldl (stepHiddenRemote L b r) .clean = .ownAccess := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; simp [stepHiddenRemote, ev_b]
      exact hhr (by rw [hE, List.foldl_append, hfold_ev_b, hfold_E₂])

private theorem foldl_stepLastWrite_isSome {n R : Nat} {V : Type} (r : Fin R)
    (E : List (ExecEvent n R V)) (cur : RegVal n V)
    (hgood : ∀ e ∈ E, ∀ r0 v0, e.op = .write r0 v0 → v0.2.isSome = true) :
    (cur.2.isSome = true → (E.foldl (stepLastWrite r) cur).2.isSome = true) ∧
    ((∃ ev ∈ E, ∃ v, ev.op = .write r v) → (E.foldl (stepLastWrite r) cur).2.isSome = true) := by
  induction E generalizing cur with
  | nil => exact ⟨id, fun ⟨_, h, _⟩ => by cases h⟩
  | cons e E ih =>
      have ih_st := ih (stepLastWrite r cur e) (fun e' he' => hgood e' (List.mem_cons_of_mem e he'))
      refine ⟨fun hc => ih_st.1 ?_, fun ⟨ev, hev, v, hop⟩ => ?_⟩
      · cases hop0 : e.op with
        | abort => simpa [stepLastWrite, hop0] using hc
        | read _ _ => simpa [stepLastWrite, hop0] using hc
        | write r0 v0 =>
            by_cases hr0 : r0 = r
            · subst hr0; simpa [stepLastWrite, hop0] using hgood e List.mem_cons_self r0 v0 hop0
            · simpa [stepLastWrite, hop0, beq_false_of_ne hr0] using hc
      · rw [List.foldl_cons]
        rcases List.mem_cons.1 hev with rfl | he'
        · exact ih_st.1 (by simpa [stepLastWrite, hop] using hgood ev List.mem_cons_self r v hop)
        · exact ih_st.2 ⟨ev, he', v, hop⟩

/-- In a safe schedule `σ` with `L(C) ⊆ P_sub`, if any non-`none` writer of `r` at `C` belongs to
`P_sub`, projecting `σ` onto `P_sub` preserves `C.mem r`. -/
theorem mem_eq_of_proj_safe_writer {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ : Schedule n} (hsafe : A.SafeSched σ) {P_sub : Finset (Fin n)}
    (hlost : A.lostSet (A.execCfg A.initConfig σ) ⊆ P_sub) (r : Fin R)
    (hwr : ∀ q tag, (A.execCfg A.initConfig σ).mem r = (q, some tag) → q ∈ P_sub) :
    (A.execCfg A.initConfig (projSched P_sub σ)).mem r = (A.execCfg A.initConfig σ).mem r := by
  set E := A.execTrace A.initConfig σ; obtain ⟨hTr, _, _⟩ := cor11_proj_safe A hsafe hlost
  rw [← lastWriteVal_execTrace, ← lastWriteVal_execTrace, ← hTr]
  by_cases hnone : ∃ q tag, lastWriteVal A.owner r E = (q, some tag)
  · obtain ⟨q, tag, hlast⟩ := hnone
    obtain ⟨E₁, E₂, b, hA, hE, hno⟩ := lastWriteVal_some_spec A.owner r E hlast
    have hmemE : (⟨b, ExecOp.write r (q, some tag), hA⟩ : ExecEvent n R V) ∈ E := by rw [hE]; simp
    have hbq : b = q := execTrace_write_proc_eq A A.initConfig σ _ hmemE r (q, some tag) rfl; subst hbq
    have hb_in : b ∈ P_sub := hwr b tag (by rw [← lastWriteVal_execTrace]; exact hlast)
    dsimp only [E] at hE; rw [hE]; exact lastWriteVal_projTrace_of_last A.owner P_sub r rfl hb_in hno
  · have hno_wr : ∀ ev ∈ E, ∀ v, ev.op ≠ .write r v := fun ev hev v hop => by
      have hsome := (foldl_stepLastWrite_isSome r E (A.owner r, none)
        (fun e he => execTrace_write_isSome A A.initConfig σ e he)).2 ⟨ev, hev, v, hop⟩
      change (lastWriteVal A.owner r E).2.isSome = true at hsome; cases hval : lastWriteVal A.owner r E with
      | mk q o => cases o with | none => simp [hval] at hsome | some t => exact hnone ⟨q, t, hval⟩
    exact lastWriteVal_projTrace_of_no_write A.owner P_sub r E hno_wr

/-- Every event produced in a single-step nodup execution over `P` comes from a unique `p ∈ P`
acting with its initial `C.proc p` state. -/
private theorem execTrace_step_mem_poised {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {C : Config n R S V} {P : Finset (Fin n)} {σ : Schedule n}
    (hsub : ∀ a ∈ σ, ∃ p ∈ P, a = .step p) (hnodup : (σ.map schedProc).Nodup) :
    ∀ ev ∈ A.execTrace C σ, ev.proc ∈ P ∧ SchedAct.step ev.proc ∈ σ ∧
      (∀ r, opWriteReg ev.op = some r → poisedWriteReg A C ev.proc = some r) ∧
      (∀ r, opAccessReg ev.op = some r → poisedReg A C ev.proc = some r) := by
  induction σ generalizing C with
  | nil => intro _ h; simp [execTrace] at h
  | cons a σ ih =>
      obtain ⟨p, hpP, rfl⟩ := hsub a List.mem_cons_self; simp only [List.map_cons, List.nodup_cons, schedProc] at hnodup
      have lift_tail : ∀ ev ∈ A.execTrace (A.stepCfg C (.step p)) σ, (ev.proc ∈ P ∧ SchedAct.step ev.proc ∈ σ ∧
            (∀ r, opWriteReg ev.op = some r → poisedWriteReg A (A.stepCfg C (.step p)) ev.proc = some r) ∧
            (∀ r, opAccessReg ev.op = some r → poisedReg A (A.stepCfg C (.step p)) ev.proc = some r)) →
          ev.proc ∈ P ∧ SchedAct.step ev.proc ∈ .step p :: σ ∧
            (∀ r, opWriteReg ev.op = some r → poisedWriteReg A C ev.proc = some r) ∧
            (∀ r, opAccessReg ev.op = some r → poisedReg A C ev.proc = some r) := fun ev _ ⟨h1, h2, h3, h4⟩ => by
        have hpr := (A.stepCfg_other_proc C (fun heq : p = ev.proc =>
          hnodup.1 (heq ▸ List.mem_map.2 ⟨.step ev.proc, h2, rfl⟩)) (.step p) rfl).1
        exact ⟨h1, List.mem_cons_of_mem _ h2, fun r hw => by simpa [poisedWriteReg, hpr] using h3 r hw,
          fun r ha => by simpa [poisedReg, hpr] using h4 r ha⟩
      intro ev hev; simp only [execTrace] at hev; cases hs : A.stepEvent C (.step p) with
      | none =>
          rw [hs] at hev; exact lift_tail ev hev (ih (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) hnodup.2 ev hev)
      | some ev0 =>
          rw [hs] at hev; rcases List.mem_cons.1 hev with rfl | htail
          · have hp_eq : ev.proc = p := stepEvent_proc hs; rw [hp_eq]
            refine ⟨hpP, List.mem_cons_self, fun r hw => ?_, fun r ha => ?_⟩
            · simp only [stepEvent] at hs
              cases hact : A.action p (C.proc p) <;> simp [hact] at hs <;> rw [← hs] at hw
              · simp [opWriteReg] at hw
              · simp [opWriteReg] at hw; subst hw; simp [poisedWriteReg, hact]
            · simp only [stepEvent] at hs
              cases hact : A.action p (C.proc p) <;> simp [hact] at hs <;> rw [← hs] at ha <;>
                (simp [opAccessReg] at ha; subst ha; simp [poisedReg, hact])
          · exact lift_tail ev htail (ih (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) hnodup.2 ev htail)

private theorem execTrace_write_unique_of_disjoint {n R : Nat} {S V : Type}
    (A : AbortableLEAlg n R S V) {C : Config n R S V} {P : Finset (Fin n)} {σ : Schedule n}
    (hsub : ∀ a ∈ σ, ∃ p ∈ P, a = .step p) (hnodup : (σ.map schedProc).Nodup)
    (hdisjW : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ r, poisedWriteReg A C p = some r → poisedReg A C q ≠ some r) :
    ∀ ev₁ ∈ A.execTrace C σ, ∀ ev₂ ∈ A.execTrace C σ, ∀ r,
      opWriteReg ev₁.op = some r → opWriteReg ev₂.op = some r → ev₁.proc = ev₂.proc := by
  intro ev₁ h₁ ev₂ h₂ r hw₁ hw₂; obtain ⟨hp₁, _, hpw₁, _⟩ := execTrace_step_mem_poised A hsub hnodup ev₁ h₁
  obtain ⟨hp₂, _, _, hpr₂⟩ := execTrace_step_mem_poised A hsub hnodup ev₂ h₂; by_contra hne
  exact hdisjW ev₁.proc hp₁ ev₂.proc hp₂ hne r (hpw₁ r hw₁) (hpr₂ r (by
    cases hop : ev₂.op <;> simp [hop, opWriteReg] at hw₂; simp [opAccessReg, hw₂]))

/-! ### Section 2b: Low-Contention (`Lemma 25`) and High-Contention (`Claim 26`, `Lemma 27`) -/

/-- If process `p` is `PoisedRMR`, its `poisedReg` is `some r`. -/
theorem poisedReg_of_poisedRMR {n R : Nat} {S V : Type} {A : AbortableLEAlg n R S V}
    {E₀ : List (ExecEvent n R V)} {C : Config n R S V} {p : Fin n}
    (hp : PoisedRMR A E₀ C p) : (poisedReg A C p).isSome = true := by
  simp only [PoisedRMR] at hp; simp only [poisedReg]; cases hact : A.action p (C.proc p) <;> simp [hact] at hp ⊢

/-- `poisedReg` splits cleanly into `poisedReadReg` and `poisedWriteReg`. -/
theorem poisedReg_cases {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (C : Config n R S V) (p : Fin n) (r : Fin R) :
    poisedReg A C p = some r ↔ poisedReadReg A C p = some r ∨ poisedWriteReg A C p = some r := by
  simp only [poisedReg, poisedReadReg, poisedWriteReg]; cases A.action p (C.proc p) <;> simp [eq_comm]

/-- A `PoisedRMR` process poised to write register `r` cannot own `r`. -/
theorem poisedWriteReg_owner_ne {n R : Nat} {S V : Type} {A : AbortableLEAlg n R S V}
    {E₀ : List (ExecEvent n R V)} {C : Config n R S V} {p : Fin n} {r : Fin R}
    (hp : PoisedRMR A E₀ C p) (hw : poisedWriteReg A C p = some r) : A.owner r ≠ p := by
  simp only [PoisedRMR] at hp; simp only [poisedWriteReg] at hw
  cases hact : A.action p (C.proc p) <;> simp [hact] at hp hw; subst hw; exact hp

/-- A process poised to read cannot also be poised to write. -/
theorem poisedRead_not_write {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V) (C : Config n R S V) (p : Fin n) :
    (poisedReadReg A C p).isSome = true → (poisedWriteReg A C p).isSome = false := by
  simp only [poisedReadReg, poisedWriteReg]; cases A.action p (C.proc p) <;> simp

private theorem poised_disjoint_write_of_read_preferring {n R : Nat} {S V : Type}
    (A : AbortableLEAlg n R S V) (C : Config n R S V) (P : Finset (Fin n)) (ℓ : Nat)
    (hlow : P.card / 2 ≤ (P.filter (fun p => (poisedReadReg A C p).isSome)).card ∨
      P.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r => ∃ p ∈ P, poisedReg A C p = some r)).card) :
    ∃ V ⊆ P, P.card / (30 * max ℓ 2) ≤ V.card ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ r, poisedWriteReg A C u = some r → poisedReg A C v ≠ some r) := by
  classical
  let P_read := P.filter (fun p => (poisedReadReg A C p).isSome)
  let RegP : Finset (Fin R) := Finset.univ.filter (fun r => ∃ p ∈ P, poisedReg A C p = some r)
  let RegW : Finset (Fin R) := RegP.filter (fun r => ∀ p ∈ P, poisedReadReg A C p ≠ some r)
  have hpick : ∀ r ∈ RegW, ∃ p ∈ P, poisedWriteReg A C p = some r := fun r hr => by
    simp only [RegW, RegP, Finset.mem_filter, Finset.mem_univ, true_and] at hr; obtain ⟨⟨p, hp, hreg⟩, hno⟩ := hr
    exact (poisedReg_cases A C p r).1 hreg |>.elim (fun hrd => False.elim (hno p hp hrd)) (⟨p, hp, ·⟩)
  let pickW : {r : Fin R // r ∈ RegW} → Fin n := fun ⟨r, hr⟩ => Classical.choose (hpick r hr)
  have hpickW : ∀ r (hr : r ∈ RegW), pickW ⟨r, hr⟩ ∈ P ∧ poisedWriteReg A C (pickW ⟨r, hr⟩) = some r :=
    fun r hr => Classical.choose_spec (hpick r hr)
  let V_write : Finset (Fin n) := RegW.attach.image pickW; let V : Finset (Fin n) := P_read ∪ V_write
  have hdisj_rw : Disjoint P_read V_write := Finset.disjoint_left.2 fun p hpR hpW => by
    obtain ⟨⟨r, hrW⟩, _, rfl⟩ := Finset.mem_image.1 hpW
    have h1 := poisedRead_not_write A C (pickW ⟨r, hrW⟩) (Finset.mem_filter.1 hpR).2
    have h2 := (hpickW r hrW).2; simp [h2] at h1
  have hVw_card : V_write.card = RegW.card := by
    rw [Finset.card_image_of_injOn fun ⟨r₁, h₁⟩ _ ⟨r₂, h₂⟩ _ heq => Subtype.ext (Option.some.inj (by
      have hw₁ := (hpickW r₁ h₁).2; rw [heq, (hpickW r₂ h₂).2] at hw₁; exact hw₁.symm)), Finset.card_attach]
  have h_reg_le : RegP.card ≤ P_read.card + RegW.card := by
    let RegR := RegP \ RegW
    have hmap : ∀ r ∈ RegR, ∃ p ∈ P_read, poisedReadReg A C p = some r := fun r hr => by
      simp only [RegR, RegW, RegP, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      by_contra hnone; push Not at hnone
      exact hr.2 ⟨hr.1, fun p hp hrd => hnone p (Finset.mem_filter.2 ⟨hp, by simp [hrd]⟩) hrd⟩
    let g : {r : Fin R // r ∈ RegR} → Fin n := fun ⟨r, hr⟩ => Classical.choose (hmap r hr)
    have hle : RegR.attach.card ≤ P_read.card :=
      Finset.card_le_card_of_injOn g (fun ⟨r, hr⟩ _ => (Classical.choose_spec (hmap r hr)).1)
        fun ⟨r₁, h₁⟩ _ ⟨r₂, h₂⟩ _ heq => Subtype.ext (Option.some.inj (by
          have s₁ := Classical.choose_spec (hmap r₁ h₁); have s₂ := Classical.choose_spec (hmap r₂ h₂)
          have hread := s₁.2; change g ⟨r₁, h₁⟩ = g ⟨r₂, h₂⟩ at heq; dsimp only [g] at heq
          rw [heq, s₂.2] at hread; exact hread.symm))
    have hu : RegR ∪ RegW = RegP := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
    rw [← hu, Finset.card_union_of_disjoint disjoint_sdiff_self_left]
    simpa [Finset.card_attach] using Nat.add_le_add_right hle RegW.card
  refine ⟨V, fun v hv => (Finset.mem_union.1 hv).elim (fun hr => (Finset.mem_filter.1 hr).1)
    (fun hw => by obtain ⟨⟨r, hr⟩, _, rfl⟩ := Finset.mem_image.1 hw; exact (hpickW r hr).1), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj_rw, hVw_card]
    rcases hlow with hR | hReg
    · exact le_trans (Nat.div_le_div_left (by have := le_max_right ℓ 2; omega) (by omega) |>.trans hR)
        (Nat.le_add_right _ _)
    · exact le_trans hReg h_reg_le
  · intro u hu v hv huv r hwu hregv
    have huW : u ∈ V_write := (Finset.mem_union.1 hu).elim
      (fun hr => by have hb := poisedRead_not_write A C u (Finset.mem_filter.1 hr).2; simp [hwu] at hb) id
    obtain ⟨⟨r₁, hr₁⟩, _, rfl⟩ := Finset.mem_image.1 huW
    have hr₁_eq : r₁ = r := Option.some.inj (((hpickW r₁ hr₁).2).symm.trans hwu); subst hr₁_eq
    rcases Finset.mem_union.1 hv with hvR | hvW
    · exact (poisedReg_cases A C v r₁).1 hregv |>.elim ((Finset.mem_filter.1 hr₁).2 v (Finset.mem_filter.1 hvR).1)
        fun hwr => by have hb := poisedRead_not_write A C v (Finset.mem_filter.1 hvR).2; simp [hwr] at hb
    · obtain ⟨⟨r₂, hr₂⟩, _, rfl⟩ := Finset.mem_image.1 hvW
      have hr₂_eq : r₂ = r₁ := (poisedReg_cases A C _ r₁).1 hregv |>.elim
        (fun hrd => False.elim ((Finset.mem_filter.1 hr₁).2 _ (hpickW r₂ hr₂).1 hrd))
        (fun hwr => Option.some.inj (((hpickW r₂ hr₂).2).symm.trans hwr))
      subst hr₂_eq; exact huv rfl

private theorem hasValidCache_of_hiddenRemote_ownAccess {n R : Nat} {V : Type}
    (L : Finset (Fin n)) (p : Fin n) (r : Fin R) (E : List (ExecEvent n R V))
    (hst : E.foldl (stepHiddenRemote L p r) .clean = .ownAccess) :
    hasValidCache p r E = true := by
  suffices h : ∀ (E' : List (ExecEvent n R V)) (st : HiddenRemoteState) (c : Bool), (st = .ownAccess → c = true) →
      E'.foldl (stepHiddenRemote L p r) st = .ownAccess → E'.foldl (stepCache p r) c = true from
    h E .clean false (fun h0 => by cases h0) hst
  intro E'; induction E' with
  | nil => intro st c hc hfold; exact hc hfold
  | cons ev E' ih =>
      intro st c hc hfold; simp only [List.foldl_cons] at hfold ⊢; refine ih _ _ (fun hst' => ?_) hfold
      cases hop : ev.op with
      | abort => simp [stepHiddenRemote, hop] at hst'; simp [stepCache, hop, hc hst']
      | read r' _ =>
          cases hpp : (ev.proc == p) <;> cases hrr : (r' == r) <;> simp only [stepHiddenRemote, hop, hpp, hrr] at hst'
          · simp [stepCache, hop, hpp, hrr]; exact hc hst'
          · simp [stepCache, hop, hpp, hrr]; exact hc hst'
          · simp [stepCache, hop, hpp, hrr]; exact hc hst'
          · simp [stepCache, hop, hpp, hrr]
      | write r' _ =>
          by_cases hr' : r' = r
          · by_cases hep : ev.proc = p
            · simp [stepCache, hop, hr', hep]
            · simp only [stepHiddenRemote, hop, beq_iff_eq.mpr hr', beq_false_of_ne hep] at hst'
              by_cases hl : ev.proc ∈ L <;> simp [hl] at hst'; cases st <;> cases hst'
          · simp [stepHiddenRemote, hop, beq_false_of_ne hr'] at hst'
            simp [stepCache, hop, beq_false_of_ne hr', hc hst']

private theorem poised_sched_tail_hyps {n R : Nat} {S V : Type}
    (A : AbortableLEAlg n R S V) (C₀ C : Config n R S V) (p : Fin n) (σ : Schedule n)
    (hstep : ∀ a ∈ SchedAct.step p :: σ, ∃ x, a = .step x)
    (hnodup : ((SchedAct.step p :: σ).map schedProc).Nodup)
    (hproc : ∀ a ∈ SchedAct.step p :: σ, C.proc (schedProc a) = C₀.proc (schedProc a))
    (hpoised : ∀ a ∈ SchedAct.step p :: σ, (poisedReg A C₀ (schedProc a)).isSome = true)
    (hdisjW : ∀ a ∈ SchedAct.step p :: σ, ∀ b ∈ SchedAct.step p :: σ, schedProc a ≠ schedProc b → ∀ r,
        poisedWriteReg A C₀ (schedProc a) = some r → poisedReg A C₀ (schedProc b) ≠ some r) :
    (∀ b ∈ σ, ∃ x, b = .step x) ∧ (σ.map schedProc).Nodup ∧
      (∀ b ∈ σ, (A.stepCfg C (.step p)).proc (schedProc b) = C₀.proc (schedProc b)) ∧
      (∀ b ∈ σ, (poisedReg A C₀ (schedProc b)).isSome = true) ∧
      (∀ b ∈ σ, ∀ c ∈ σ, schedProc b ≠ schedProc c → ∀ r,
        poisedWriteReg A C₀ (schedProc b) = some r → poisedReg A C₀ (schedProc c) ≠ some r) ∧
      C.proc p = C₀.proc p ∧ (poisedReg A C₀ p).isSome = true ∧ (∀ b ∈ σ, p ≠ schedProc b) ∧
      (∀ r0, poisedWriteReg A C₀ p = some r0 → ∀ b ∈ σ, ∀ r, poisedReg A C₀ (schedProc b) = some r → r ≠ r0) := by
  simp only [List.map_cons, List.nodup_cons, schedProc] at hnodup
  have hno : ∀ b ∈ σ, p ≠ schedProc b := fun b hb h => hnodup.1 (h ▸ List.mem_map.2 ⟨b, hb, rfl⟩)
  exact ⟨fun b hb => hstep b (List.mem_cons_of_mem _ hb), hnodup.2,
    fun b hb => (A.stepCfg_other_proc C (hno b hb) (.step p) rfl).1.trans (hproc b (List.mem_cons_of_mem _ hb)),
    fun b hb => hpoised b (List.mem_cons_of_mem _ hb),
    fun b hb c hc => hdisjW b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc),
    hproc (.step p) List.mem_cons_self, hpoised (.step p) List.mem_cons_self, hno,
    fun r0 hw b hb r hr heq => hdisjW (.step p) List.mem_cons_self b (List.mem_cons_of_mem _ hb)
      (hno b hb) r0 hw (heq ▸ hr)⟩

/-- Unique-write-disjointness preserves each poised step event in `A.execTrace C σ`. -/
theorem execTrace_poised_unique_events {n R : Nat} {S V : Type}
    (A : AbortableLEAlg n R S V) (C₀ C : Config n R S V) (σ : Schedule n)
    (hstep : ∀ a ∈ σ, ∃ p, a = .step p) (hnodup : (σ.map schedProc).Nodup)
    (hproc : ∀ a ∈ σ, C.proc (schedProc a) = C₀.proc (schedProc a))
    (hpoised : ∀ a ∈ σ, (poisedReg A C₀ (schedProc a)).isSome = true)
    (hdisjW : ∀ a ∈ σ, ∀ b ∈ σ, schedProc a ≠ schedProc b → ∀ r,
      poisedWriteReg A C₀ (schedProc a) = some r → poisedReg A C₀ (schedProc b) ≠ some r) :
    (∀ ev ∈ A.execTrace C σ, SchedAct.step ev.proc ∈ σ ∧
      ((∃ r val, ev.op = .write r val ∧ poisedWriteReg A C₀ ev.proc = some r) ∨
       (∃ r, ev.op = .read r (C.mem r) ∧ poisedReadReg A C₀ ev.proc = some r))) ∧
    (∀ a ∈ σ, ∃ ev ∈ A.execTrace C σ, ev.proc = schedProc a ∧
      (∀ r, poisedWriteReg A C₀ (schedProc a) = some r → ∃ val, ev.op = .write r val) ∧
      (∀ r, poisedReadReg A C₀ (schedProc a) = some r → ev.op = .read r (C.mem r))) := by
  induction σ generalizing C with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons a σ ih =>
      obtain ⟨p, rfl⟩ := hstep a List.mem_cons_self
      obtain ⟨hstep', hnodup', hproc', hpoised', hdisjW', hp0, hpr0, _, htail_wr⟩ :=
        poised_sched_tail_hyps A C₀ C p σ hstep hnodup hproc hpoised hdisjW
      simp only [poisedReg] at hpr0
      obtain ⟨ih_all, ih_each⟩ := ih (A.stepCfg C (.step p)) hstep' hnodup' hproc' hpoised' hdisjW'
      cases hact : A.action p (C₀.proc p) with
      | halted _ => rw [hact] at hpr0; cases hpr0
      | read r0 cont =>
          have hmem : (A.stepCfg C (.step p)).mem = C.mem := (by simp [stepCfg, hp0, hact])
          let evp : ExecEvent n R V := ⟨p, .read r0 (C.mem r0), (A.action p (cont (C.mem r0))).isHalted⟩
          have htr : A.execTrace C (.step p :: σ) = evp :: A.execTrace (A.stepCfg C (.step p)) σ := by
            simp [execTrace, stepEvent, hp0, hact, evp]
          rw [htr]; refine ⟨fun ev hev => ?_, fun b hb => ?_⟩
          · rcases List.mem_cons.1 hev with rfl | ht
            · exact ⟨List.mem_cons_self, Or.inr ⟨r0, rfl, by simp [evp, poisedReadReg, hact]⟩⟩
            · obtain ⟨hm, hor⟩ := ih_all ev ht; exact ⟨List.mem_cons_of_mem _ hm, hmem ▸ hor⟩
          · rcases List.mem_cons.1 hb with rfl | ht
            · exact ⟨evp, List.mem_cons_self, rfl, fun _ hw => by simp [schedProc, poisedWriteReg, hact] at hw,
                fun r hr => by simp [schedProc, poisedReadReg, hact] at hr; subst hr; rfl⟩
            · obtain ⟨ev, hev, hevp, hw, hr⟩ := ih_each b ht
              exact ⟨ev, List.mem_cons_of_mem _ hev, hevp, hw, hmem ▸ hr⟩
      | write r0 pay nxt =>
          have hmem : ∀ r, r ≠ r0 → (A.stepCfg C (.step p)).mem r = C.mem r := fun r hr => by
            simp [stepCfg, hp0, hact, Function.update_of_ne hr]
          have hno_r0 := htail_wr r0 (by simp [poisedWriteReg, hact])
          let evp : ExecEvent n R V := ⟨p, .write r0 (p, some (C.writeSeq p, pay)), (A.action p nxt).isHalted⟩
          have htr : A.execTrace C (.step p :: σ) = evp :: A.execTrace (A.stepCfg C (.step p)) σ := by
            simp [execTrace, stepEvent, hp0, hact, evp]
          rw [htr]; refine ⟨fun ev hev => ?_, fun b hb => ?_⟩
          · rcases List.mem_cons.1 hev with rfl | ht
            · exact ⟨List.mem_cons_self, Or.inl ⟨r0, _, rfl, by simp [evp, poisedWriteReg, hact]⟩⟩
            · obtain ⟨hm, hor⟩ := ih_all ev ht
              exact ⟨List.mem_cons_of_mem _ hm, hor.elim Or.inl fun ⟨r, hop, hread⟩ => Or.inr ⟨r, by
                have hnr := hno_r0 (.step ev.proc) hm r ((poisedReg_cases A C₀ _ r).2 (Or.inl hread))
                rwa [hmem r hnr] at hop, hread⟩⟩
          · rcases List.mem_cons.1 hb with rfl | ht
            · exact ⟨evp, List.mem_cons_self, rfl,
                fun r hw => by simp [schedProc, poisedWriteReg, hact] at hw; subst hw; exact ⟨_, rfl⟩,
                fun r hr => by simp [schedProc, poisedReadReg, hact] at hr⟩
            · obtain ⟨ev, hev, hevp, hw, hr⟩ := ih_each b ht
              exact ⟨ev, List.mem_cons_of_mem _ hev, hevp, hw, fun r hrb => by
                have hres := hr r hrb; have hnr := hno_r0 b ht r ((poisedReg_cases A C₀ _ r).2 (Or.inl hrb))
                rwa [hmem r hnr] at hres⟩

/-- Halting status of `p` after a single-step nodup execution matches its poised step outcome. -/
theorem execCfg_isHalted_poised_step {n R : Nat} {S V : Type}
    (A : AbortableLEAlg n R S V) (C₀ C₁ : Config n R S V) (σ : Schedule n)
    (hstep : ∀ a ∈ σ, ∃ p, a = .step p) (hnodup : (σ.map schedProc).Nodup)
    (hproc : ∀ a ∈ σ, C₁.proc (schedProc a) = C₀.proc (schedProc a))
    (hpoised : ∀ a ∈ σ, (poisedReg A C₀ (schedProc a)).isSome = true)
    (hdisjW : ∀ a ∈ σ, ∀ b ∈ σ, schedProc a ≠ schedProc b → ∀ r,
      poisedWriteReg A C₀ (schedProc a) = some r → poisedReg A C₀ (schedProc b) ≠ some r)
    {p : Fin n} (hp : SchedAct.step p ∈ σ) :
    (∀ r pay nxt, A.action p (C₀.proc p) = .write r pay nxt →
      A.isHalted (A.execCfg C₁ σ) p = (A.action p nxt).isHalted) ∧
    (∀ r cont, A.action p (C₀.proc p) = .read r cont →
      A.isHalted (A.execCfg C₁ σ) p = (A.action p (cont (C₁.mem r))).isHalted) := by
  induction σ generalizing C₁ with
  | nil => cases hp
  | cons a σ ih =>
      obtain ⟨q, rfl⟩ := hstep a List.mem_cons_self
      obtain ⟨hstep', hnodup', hproc', hpoised', hdisjW', hq0, hqr0, hno_q, htail_wr⟩ :=
        poised_sched_tail_hyps A C₀ C₁ q σ hstep hnodup hproc hpoised hdisjW
      simp only [poisedReg] at hqr0; rcases List.mem_cons.1 hp with hqp | htail
      · cases hqp
        have hkeep := execCfg_proc_eq_of_not_mem A (A.stepCfg C₁ (.step p)) σ p (fun b hb => (hno_q b hb).symm)
        refine ⟨fun r pay nxt hact => ?_, fun r cont hact => ?_⟩ <;>
          (rw [execCfg_cons, show A.isHalted (A.execCfg (A.stepCfg C₁ (.step p)) σ) p =
            (A.action p ((A.stepCfg C₁ (.step p)).proc p)).isHalted by simp [isHalted, hkeep]];
            simp [stepCfg, hq0, hact, Function.update_self])
      · obtain ⟨ihw, ihr⟩ := ih (A.stepCfg C₁ (.step q)) hstep' hnodup' hproc' hpoised' hdisjW' htail
        cases hactq : A.action q (C₀.proc q) with
        | halted _ => rw [hactq] at hqr0; cases hqr0
        | read rq contq =>
            have hmem : (A.stepCfg C₁ (.step q)).mem = C₁.mem := (by simp [stepCfg, hq0, hactq])
            exact ⟨ihw, fun r cont hr => by simpa [hmem] using ihr r cont hr⟩
        | write rq payq nxtq =>
            refine ⟨ihw, fun r cont hr => ?_⟩
            have hne_reg : r ≠ rq :=
              htail_wr rq (by simp [poisedWriteReg, hactq]) (.step p) htail r (by simp [schedProc, poisedReg, hr])
            have hmem : (A.stepCfg C₁ (.step q)).mem r = C₁.mem r := by
              simp [stepCfg, hq0, hactq, Function.update_of_ne hne_reg]
            simpa [hmem] using ihr r cont hr

private theorem isHidden_of_safe_took {n R : Nat} {S V : Type} {A : AbortableLEAlg n R S V}
    {σ : Schedule n} (hsafe : A.SafeSched σ) {p : Fin n}
    (hpL : p ∉ A.lostSet (A.execCfg A.initConfig σ))
    (htook : tookSharedStep p (A.execTrace A.initConfig σ) = true) :
    isHidden A.owner (A.lostSet (A.execCfg A.initConfig σ)) p (A.execTrace A.initConfig σ) = true := by
  by_contra hf; rcases hsafe.2 p (Bool.eq_false_iff.2 hf) with hl | hnt
  · exact hpL hl
  · rw [htook] at hnt; cases hnt

/-- A `PoisedRMR` process remains `PoisedRMR` under a safe schedule projection onto `P_sub`. -/
theorem poisedRMR_proj_safe {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {P_sub : Finset (Fin n)}
    (hlost : A.lostSet (A.execCfg A.initConfig σ₀) ⊆ P_sub) {p : Fin n}
    (hp_mem : p ∈ P_sub) (hp_unlost : p ∉ A.lostSet (A.execCfg A.initConfig σ₀))
    (htook : tookSharedStep p (A.execTrace A.initConfig σ₀) = true)
    (hpoised : PoisedRMR A (A.execTrace A.initConfig σ₀) (A.execCfg A.initConfig σ₀) p) :
    PoisedRMR A (A.execTrace A.initConfig (projSched P_sub σ₀)) (A.execCfg A.initConfig (projSched P_sub σ₀)) p := by
  obtain ⟨hTr, hPr, _⟩ := cor11_proj_safe A hsafe hlost
  rw [PoisedRMR, (hPr p hp_mem).1]; simp only [PoisedRMR] at hpoised
  cases hact : A.action p ((A.execCfg A.initConfig σ₀).proc p) with
  | halted _ => rw [hact] at hpoised; exact hpoised
  | write _ _ _ => rw [hact] at hpoised; exact hpoised
  | read r cont =>
      rw [hact] at hpoised; refine ⟨hpoised.1, ?_⟩; by_contra htrue
      have hT : hasValidCache p r (projTrace P_sub (A.execTrace A.initConfig σ₀)) = true :=
        hTr ▸ Bool.eq_true_of_not_eq_false htrue
      have hr_hid := (List.all_eq_true.1 (isHidden_of_safe_took hsafe hp_unlost htook)) r (List.mem_finRange r)
      simp only [isHiddenAt, beq_false_of_ne hpoised.1, Bool.false_eq_true, ↓reduceIte,
        hiddenRemoteAux, bne_iff_ne] at hr_hid
      have hbad : hasValidCache p r (A.execTrace A.initConfig σ₀) = true :=
        hiddenRemote_cache_invariant hp_mem hlost r (A.execTrace A.initConfig σ₀)
          false false .clean (fun h => by cases h) (fun h => by cases h) hT hr_hid
      rw [hpoised.2] at hbad; cases hbad

private theorem hasWriteToOwnedBeforeHalt_split {n R : Nat} {V : Type}
    (owner : Fin R → Fin n) (p q : Fin n) (E₁ E₂ : List (ExecEvent n R V))
    (h12 : hasWriteToOwnedBeforeHalt owner p q (E₁ ++ E₂) = true)
    (h1 : hasWriteToOwnedBeforeHalt owner p q E₁ = false) :
    (∀ e ∈ E₁, ¬ (e.proc = p ∧ e.haltedAfter = true)) ∧ hasWriteToOwnedBeforeHalt owner p q E₂ = true := by
  induction E₁ with
  | nil => exact ⟨(fun _ h => by cases h), h12⟩
  | cons e E₁ ih =>
      simp only [List.cons_append, hasWriteToOwnedBeforeHalt] at h12 h1
      by_cases hhalt : e.proc = p ∧ e.haltedAfter = true
      · simp [hhalt.1, hhalt.2] at h12
      · have hbool : (e.proc == p && e.haltedAfter) = false := by
          rw [Bool.and_eq_false_iff]; exact (eq_or_ne e.proc p).elim
            (fun heq => Or.inr (Bool.eq_false_iff.2 fun ht => hhalt ⟨heq, ht⟩))
            (fun hne => Or.inl (beq_false_of_ne hne))
        simp only [hbool, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.or_eq_false_iff] at h12 h1
        rcases h12 with hm | ht
        · rw [hm] at h1; cases h1.1
        · obtain ⟨hno, ht2⟩ := ih ht h1.2; exact ⟨fun x hx => (List.mem_cons.1 hx).elim (· ▸ hhalt) (hno x), ht2⟩

private theorem hasWriteToOwnedBeforeHalt_exists {n R : Nat} {V : Type}
    (owner : Fin R → Fin n) (p q : Fin n) (E : List (ExecEvent n R V))
    (h : hasWriteToOwnedBeforeHalt owner p q E = true) :
    ∃ ev ∈ E, ev.proc = q ∧ ∃ r v, ev.op = .write r v ∧ owner r = p := by
  induction E with
  | nil => cases h
  | cons ev E ih =>
      simp only [hasWriteToOwnedBeforeHalt] at h; split_ifs at h; simp only [Bool.or_eq_true] at h
      rcases h with hw | ht
      · cases hop : ev.op <;> simp [hop, Bool.and_eq_true, beq_iff_eq] at hw
        exact ⟨ev, List.mem_cons_self, hw.1, _, _, hop, hw.2⟩
      · obtain ⟨e, he, hex⟩ := ih ht; exact ⟨e, List.mem_cons_of_mem _ he, hex⟩

/-- If `p` transitions from unhalted to halted along `σ`, some trace event records `haltedAfter = true`. -/
theorem exists_haltedEvent_of_isHalted {n R : Nat} {S V : Type}
    (A : AbortableLEAlg n R S V) (C₀ : Config n R S V) (σ : Schedule n) {p : Fin n}
    (h0 : A.isHalted C₀ p = false) (h1 : A.isHalted (A.execCfg C₀ σ) p = true) :
    ∃ ev ∈ A.execTrace C₀ σ, ev.proc = p ∧ ev.haltedAfter = true := by
  by_contra hno; push Not at hno
  induction σ generalizing C₀ with
  | nil => rw [execCfg_nil, h0] at h1; cases h1
  | cons a σ ih =>
      simp only [execCfg_cons, execTrace] at h1 hno; cases hs : A.stepEvent C₀ a with
      | none =>
          rw [hs] at hno
          have hmem : (A.stepCfg C₀ a).proc p = C₀.proc p := by
            cases a with
            | abort q => simp only [stepEvent] at hs; split_ifs at hs with cond; simp [stepCfg, cond]
            | step q =>
                simp only [stepEvent] at hs
                cases hact : A.action q (C₀.proc q) <;> simp [hact] at hs; simp [stepCfg, hact]
          exact ih (A.stepCfg C₀ a) (by simpa [isHalted, hmem] using h0) h1 hno
      | some ev =>
          rw [hs] at hno; by_cases hev : ev.proc = p ∧ ev.haltedAfter = true
          · exact hno ev List.mem_cons_self hev.1 hev.2
          · have h0' : A.isHalted (A.stepCfg C₀ a) p = false := by
              by_cases hp : schedProc a = p
              · cases a with
                | abort q =>
                    simp only [schedProc] at hp; subst hp; simp only [stepEvent] at hs; split_ifs at hs with cond
                    simp only [Option.some.injEq] at hs
                    have hne : ev.haltedAfter = false := Bool.eq_false_iff.mpr fun ht => hev ⟨by rw [← hs], ht⟩
                    rw [← hs] at hne; simpa [isHalted, stepCfg, cond] using hne
                | step q =>
                    simp only [schedProc] at hp; subst hp; simp only [stepEvent] at hs
                    cases hact : A.action q (C₀.proc q) with
                    | halted _ => simp [hact] at hs
                    | read _ _ =>
                        simp only [hact, Option.some.injEq] at hs
                        have hne : ev.haltedAfter = false := Bool.eq_false_iff.mpr fun ht => hev ⟨by rw [← hs], ht⟩
                        rw [← hs] at hne; simpa [isHalted, stepCfg, hact] using hne
                    | write _ _ _ =>
                        simp only [hact, Option.some.injEq] at hs
                        have hne : ev.haltedAfter = false := Bool.eq_false_iff.mpr fun ht => hev ⟨by rw [← hs], ht⟩
                        rw [← hs] at hne; simpa [isHalted, stepCfg, hact] using hne
              · simpa [isHalted, (A.stepCfg_other_proc C₀ hp a rfl).1] using h0
            exact ih (A.stepCfg C₀ a) h0' h1 (fun e he => hno e (List.mem_cons_of_mem _ he))

/-- Mapping `SchedAct.step` over `S.toList` yields a schedule with nodup `schedProc`s. -/
theorem nodup_map_step {n : Nat} (S : Finset (Fin n)) :
    ((S.toList.map (SchedAct.step : Fin n → SchedAct n)).map schedProc).Nodup := by
  rw [List.map_map, show schedProc ∘ (SchedAct.step : Fin n → SchedAct n) = id from funext (fun _ => rfl), List.map_id]
  exact S.nodup_toList

/-- Safe projection preserves `rmrProc` for every process `p ∈ P_sub`. -/
theorem rmrProc_proj_safe {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V) [DecidableEq V]
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {P_sub : Finset (Fin n)}
    (hlost : A.lostSet (A.execCfg A.initConfig σ₀) ⊆ P_sub) {p : Fin n} (hp : p ∈ P_sub) :
    rmrProc A.owner p (A.execTrace A.initConfig (projSched P_sub σ₀)) =
      rmrProc A.owner p (A.execTrace A.initConfig σ₀) := by
  apply claim10a_proj_same_rmr A _ hp
  obtain ⟨hTr, _, _⟩ := cor11_proj_safe A hsafe hlost; rw [← hTr, projTrace_inter, Finset.inter_self]

/-- An already halted process emits no events in `A.execTrace C σ`. -/
theorem execTrace_no_proc_of_halted {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (C : Config n R S V) (σ : Schedule n) {p : Fin n} (hhal : A.isHalted C p = true) :
    ∀ ev ∈ A.execTrace C σ, ev.proc ≠ p := by
  induction σ generalizing C with
  | nil => intro _ hev; cases hev
  | cons act σ ih =>
      intro ev hev hpeq; simp only [execTrace] at hev; cases hs : A.stepEvent C act with
      | none => rw [hs] at hev; exact ih (A.stepCfg C act) (A.halted_preserved_step C p hhal act).2.2.2.1 ev hev hpeq
      | some ev0 =>
          rw [hs] at hev; rcases List.mem_cons.1 hev with rfl | htl
          · have hap : schedProc act = p := hpeq ▸ (stepEvent_proc hs).symm
            cases act with
            | step q =>
                simp only [schedProc] at hap; rw [hap] at hs; simp only [stepEvent] at hs
                cases hact : A.action p (C.proc p) <;> simp [isHalted, RegAction.isHalted, hact] at hhal hs
            | abort q =>
                simp only [schedProc] at hap; rw [hap] at hs; simp only [stepEvent] at hs; split_ifs at hs with cond
                simp only [isHalted, Bool.and_eq_true, Bool.not_eq_true'] at hhal cond
                exact absurd hhal (by rw [cond.2]; decide)
          · exact ih (A.stepCfg C act) (A.halted_preserved_step C p hhal act).2.2.2.1 ev htl hpeq

private theorem hasWriteToOwnedBeforeHalt_append_of_halted {n R : Nat} {V : Type}
    (owner : Fin R → Fin n) (p q : Fin n) (E₁ E₂ : List (ExecEvent n R V))
    (hhal : ∃ eh ∈ E₁, eh.proc = p ∧ eh.haltedAfter = true) :
    hasWriteToOwnedBeforeHalt owner p q (E₁ ++ E₂) = hasWriteToOwnedBeforeHalt owner p q E₁ := by
  induction E₁ with
  | nil => obtain ⟨_, h, _⟩ := hhal; cases h
  | cons e E₁ ih =>
      obtain ⟨eh, heh, hpe, hhe⟩ := hhal; simp only [List.cons_append, hasWriteToOwnedBeforeHalt]
      rcases List.mem_cons.1 heh with rfl | htl
      · simp [hpe, hhe]
      · by_cases hc : (e.proc == p && e.haltedAfter) = true
        · simp [hc]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rw [ih ⟨eh, htl, hpe, hhe⟩]

private theorem hasWriteToOwnedBeforeHalt_eq_left_of_lost {n R : Nat} {S V : Type}
    (A : AbortableLEAlg n R S V) (σ_p : Schedule n) {p z : Fin n}
    (E_t : List (ExecEvent n R V)) (hp_lost : p ∈ A.lostSet (A.execCfg A.initConfig σ_p))
    (hep : ∃ e ∈ A.execTrace A.initConfig σ_p, e.proc = p) :
    hasWriteToOwnedBeforeHalt A.owner p z (A.execTrace A.initConfig σ_p ++ E_t) =
      hasWriteToOwnedBeforeHalt A.owner p z (A.execTrace A.initConfig σ_p) := by
  obtain ⟨e0, he0, he0p⟩ := hep; have hnot_h : A.isHalted A.initConfig p = false := Bool.eq_false_iff.mpr fun hht =>
    execTrace_no_proc_of_halted A A.initConfig σ_p hht e0 he0 he0p
  have hp_h : A.isHalted (A.execCfg A.initConfig σ_p) p = true := by
    simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, outcome, isHalted] at hp_lost ⊢
    cases hact : A.action p ((A.execCfg A.initConfig σ_p).proc p) <;> simp [hact, RegAction.decision?] at hp_lost
    simp [RegAction.isHalted]
  obtain ⟨eh, heh, hehp, hehh⟩ := exists_haltedEvent_of_isHalted A A.initConfig σ_p hnot_h hp_h
  exact hasWriteToOwnedBeforeHalt_append_of_halted A.owner p z (A.execTrace A.initConfig σ_p) E_t ⟨eh, heh, hehp, hehh⟩

private theorem stepHiddenRemote_no_write_not_overwritten {n R : Nat} {V : Type}
    (L : Finset (Fin n)) (p : Fin n) (r : Fin R) (E : List (ExecEvent n R V))
    (st : HiddenRemoteState) (hne : st ≠ .overwritten) (hno : ∀ ev ∈ E, ∀ v, ev.op ≠ .write r v) :
    E.foldl (stepHiddenRemote L p r) st ≠ .overwritten := by
  induction E generalizing st with
  | nil => exact hne
  | cons ev E ih =>
      refine ih _ ?_ (fun e he => hno e (List.mem_cons_of_mem _ he))
      cases hop : ev.op with
      | abort => simpa [stepHiddenRemote, hop] using hne
      | read r' _ =>
          cases hpp : (ev.proc == p) <;> cases hrr : (r' == r) <;> simp [stepHiddenRemote, hop, hpp, hrr, hne]
      | write r' v' =>
          have hne_r : r' ≠ r := fun heq => hno ev List.mem_cons_self v' (heq ▸ hop)
          simp [stepHiddenRemote, hop, beq_false_of_ne hne_r, hne]

private theorem proj_safe_mem_writer_in_set {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {P_sub L : Finset (Fin n)}
    (hL : L = A.lostSet (A.execCfg A.initConfig σ₀)) (hlost : L ⊆ P_sub) {r : Fin R} {w : Fin n}
    {tag : Nat × V} (hcm : (A.execCfg A.initConfig (projSched P_sub σ₀)).mem r = (w, some tag)) : w ∈ P_sub := by
  subst hL; have hTr := (cor11_proj_safe A hsafe hlost).1; rw [← lastWriteVal_execTrace] at hcm
  obtain ⟨_, _, b, hA, hE, _⟩ := lastWriteVal_some_spec A.owner r _ hcm
  have hbm : (⟨b, .write r (w, some tag), hA⟩ : ExecEvent n R V) ∈
      A.execTrace A.initConfig (projSched P_sub σ₀) := by rw [hE]; simp
  have hbw := execTrace_write_proc_eq A A.initConfig _ _ hbm r _ rfl
  dsimp only at hbw; rw [← hTr, hbw] at hbm; simpa [projTrace] using (List.mem_filter.1 hbm).2

/-- Extending with a schedule over `Q` where all `q ∈ Q` remain unhalted leaves `lostSet` unchanged. -/
theorem lostSet_append_eq_of_unhalted {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {C_pre : Config n R S V} {Q L : Finset (Fin n)} {σ_ext : Schedule n}
    (hL : A.lostSet C_pre = L) (hsub : ∀ a ∈ σ_ext, schedProc a ∈ Q)
    (hunh : ∀ q ∈ Q, A.isHalted (A.execCfg C_pre σ_ext) q = false) :
    A.lostSet (A.execCfg C_pre σ_ext) = L := by
  ext p; refine ⟨fun hp => by_contra fun hpL => ?_, fun hpL => A.lostSet_subset_exec C_pre σ_ext (hL ▸ hpL)⟩
  by_cases hpQ : p ∈ Q
  · have hnh := hunh p hpQ
    simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, outcome, isHalted] at hp hnh
    cases hact : A.action p ((A.execCfg C_pre σ_ext).proc p) <;>
      simp [hact, RegAction.decision?, RegAction.isHalted] at hp hnh
  · have hkeep := execCfg_proc_eq_of_not_mem A C_pre σ_ext p (fun a ha h => hpQ (h ▸ hsub a ha))
    simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, outcome] at hp
    exact hpL (hL ▸ by simp [lostSet, outcome, ← hkeep, hp])

private theorem stepHiddenRemote_foldl_ne_overwritten_of_owner_only {n R : Nat} {V : Type}
    (L : Finset (Fin n)) (p : Fin n) (r : Fin R) (E : List (ExecEvent n R V))
    (st : HiddenRemoteState) (hne : st ≠ .overwritten)
    (hno : ∀ ev ∈ E, ∀ v, ev.op = .write r v → ev.proc = p) :
    E.foldl (stepHiddenRemote L p r) st ≠ .overwritten := by
  induction E generalizing st with
  | nil => exact hne
  | cons ev E ih =>
      refine ih _ ?_ (fun e he => hno e (List.mem_cons_of_mem _ he))
      cases hop : ev.op with
      | abort => simpa [stepHiddenRemote, hop] using hne
      | read r' _ =>
          cases hpp : (ev.proc == p) <;> cases hrr : (r' == r) <;> simp [stepHiddenRemote, hop, hpp, hrr, hne]
      | write r' v' =>
          by_cases hr' : r' = r
          · subst hr'; simp [stepHiddenRemote, hop, hno ev List.mem_cons_self v' hop]
          · simpa [stepHiddenRemote, hop, beq_false_of_ne hr'] using hne

private theorem stepHiddenRemote_foldl_eq_clean_of_no_access {n R : Nat} {V : Type}
    (L : Finset (Fin n)) (p : Fin n) (r : Fin R) (E : List (ExecEvent n R V))
    (hno : ∀ ev ∈ E, ev.proc = p → opAccessReg ev.op ≠ some r) :
    E.foldl (stepHiddenRemote L p r) .clean = .clean := by
  induction E with
  | nil => rfl
  | cons ev E ih =>
      simp only [List.foldl_cons]
      have hc : stepHiddenRemote L p r .clean ev = .clean := by
        cases hop : ev.op with
        | abort => simp [stepHiddenRemote, hop]
        | read r' _ =>
            by_cases heq : ev.proc = p
            · simp [stepHiddenRemote, hop, heq,
                beq_false_of_ne (fun h : r' = r => hno ev List.mem_cons_self heq (by simp [hop, opAccessReg, h]))]
            · simp [stepHiddenRemote, hop, beq_false_of_ne heq]
        | write r' _ =>
            by_cases hr' : r' = r
            · subst hr'
              have hep_ne : ev.proc ≠ p := fun h => hno ev List.mem_cons_self h (by simp [hop, opAccessReg])
              by_cases hl : ev.proc ∈ L <;> simp [stepHiddenRemote, hop, beq_false_of_ne hep_ne, hl]
            · simp [stepHiddenRemote, hop, beq_false_of_ne hr']
      rw [hc]; exact ih (fun e he => hno e (List.mem_cons_of_mem _ he))

/-- If `A.outcome C p` is `some _`, then `A.isHalted C p = true`. -/
theorem outcome_halted {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {C : Config n R S V} {p : Fin n} (h : (A.outcome C p).isSome = true) : A.isHalted C p = true := by
  simp only [outcome, isHalted] at h ⊢
  cases hact : A.action p (C.proc p) <;> simp [hact, RegAction.decision?, RegAction.isHalted] at h ⊢

/-- If `aborted p = true` after `σ`, then `.abort p ∈ σ`. -/
theorem aborted_in_sched_of_true {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (σ : Schedule n) (p : Fin n) (ht : (A.execCfg A.initConfig σ).aborted p = true) :
    SchedAct.abort p ∈ σ := by
  by_contra hno; rw [A.aborted_false_of_not_mem A.initConfig rfl hno] at ht; cases ht

/-- A schedule `τ` containing no actions of `q` preserves `proc q`, `aborted q`, and `writeSeq q`. -/
theorem execCfg_other_eq {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (C₀ : Config n R S V) (τ : Schedule n) {q : Fin n} (hq : ∀ act ∈ τ, schedProc act ≠ q) :
    (A.execCfg C₀ τ).proc q = C₀.proc q ∧ (A.execCfg C₀ τ).aborted q = C₀.aborted q ∧
      (A.execCfg C₀ τ).writeSeq q = C₀.writeSeq q := by
  induction τ generalizing C₀ with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons act τ ih =>
      have ho := A.stepCfg_other_proc C₀ (hq act List.mem_cons_self) act rfl
      have h := ih (A.stepCfg C₀ act) (fun b hb => hq b (List.mem_cons_of_mem _ hb))
      exact ⟨h.1.trans ho.1, h.2.1.trans ho.2.1, h.2.2.trans ho.2.2⟩

/-- Appending trace `E₂` with no events by `p` leaves `tookSharedStep p` unchanged. -/
theorem tookSharedStep_append_eq_of_no_proc {n R : Nat} {V : Type} (p : Fin n)
    (E₁ E₂ : List (ExecEvent n R V)) (hno : ∀ ev ∈ E₂, ev.proc ≠ p) :
    tookSharedStep p (E₁ ++ E₂) = tookSharedStep p E₁ := by
  apply Bool.eq_iff_iff.2
  simp only [tookSharedStep, List.any_append, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun | Or.inl h => h | Or.inr ⟨ev, hev, hp, _⟩ => absurd hp (hno ev hev), Or.inl⟩

/-- Splits `inK1 p q (E₁ ++ E₂)` into `inK1 p q E₁` or a witness read event in `E₂`. -/
theorem inK1_append_elim {n R : Nat} {V : Type} (p q : Fin n)
    (E₁ E₂ : List (ExecEvent n R V)) (h : inK1 p q (E₁ ++ E₂) = true) :
    inK1 p q E₁ = true ∨ ∃ ev ∈ E₂, ev.proc = p ∧ ∃ r' tag, ev.op = .read r' (q, some tag) := by
  simp only [inK1, Bool.and_eq_true, bne_iff_ne, List.any_append, Bool.or_eq_true] at h; rcases h.2 with h1 | h2
  · left; simp only [inK1, Bool.and_eq_true, bne_iff_ne]; exact ⟨h.1, h1⟩
  · right; obtain ⟨ev, hev, hevp⟩ := List.any_eq_true.1 h2; simp only [Bool.and_eq_true, beq_iff_eq] at hevp
    cases hop : ev.op <;> simp [hop, Bool.and_eq_true, beq_iff_eq] at hevp
    rename_i r' val; cases hopt : val.2 with
    | none => simp [hopt] at hevp
    | some tag => exact ⟨ev, hev, hevp.1, r', tag, (Prod.ext hevp.2.1 hopt : val = (q, some tag)) ▸ hop⟩

/-- Splits `inK2 owner p q (E₁ ++ E₂)` when `q` emits no events in `E₂`. -/
theorem inK2_append_elim {n R : Nat} {V : Type} (owner : Fin R → Fin n) (p q : Fin n)
    (E₁ E₂ : List (ExecEvent n R V)) (hnoq : ∀ ev ∈ E₂, ev.proc ≠ q)
    (h : inK2 owner p q (E₁ ++ E₂) = true) :
    inK2 owner p q E₁ = true ∨ ∃ ev ∈ E₂, ev.proc = p ∧ ∃ r' val, ev.op = .read r' val ∧ owner r' = q := by
  simp only [inK2, Bool.and_eq_true, bne_iff_ne, List.any_append, Bool.or_eq_true] at h
  have hqt : tookSharedStep q E₁ = true := (tookSharedStep_append_eq_of_no_proc q E₁ E₂ hnoq) ▸ h.1.2
  rcases h.2 with h1 | h2
  · left; simp only [inK2, Bool.and_eq_true, bne_iff_ne]; exact ⟨⟨h.1.1, hqt⟩, h1⟩
  · right; obtain ⟨ev, hev, hevp⟩ := List.any_eq_true.1 h2; simp only [Bool.and_eq_true, beq_iff_eq] at hevp
    cases hop : ev.op <;> simp [hop, beq_iff_eq] at hevp; exact ⟨ev, hev, hevp.1, _, _, hop, hevp.2⟩

private theorem stepHiddenRemote_foldl_eq_of_write_ne {n R : Nat} {V : Type} (L : Finset (Fin n))
    (p : Fin n) (r' : Fin R) (E : List (ExecEvent n R V))
    (hwr : ∀ ev ∈ E, ∃ w v, ev.op = .write w v ∧ w ≠ r') (st : HiddenRemoteState) :
    E.foldl (stepHiddenRemote L p r') st = st := by
  induction E generalizing st with
  | nil => rfl
  | cons ev E ih =>
      obtain ⟨w, v, hop, hne⟩ := hwr ev List.mem_cons_self
      simp only [List.foldl_cons, stepHiddenRemote, hop, beq_false_of_ne hne]
      exact ih (fun e he => hwr e (List.mem_cons_of_mem _ he)) st

/-- If `tookSharedStep p (execTrace initConfig (projSched S_pre σ)) = true`, then `p ∈ S_pre`. -/
theorem mem_of_tookSharedStep_proj {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {S_pre : Finset (Fin n)} {σ : Schedule n} {p : Fin n}
    (ht : tookSharedStep p (A.execTrace A.initConfig (projSched S_pre σ)) = true) : p ∈ S_pre := by
  simp only [tookSharedStep, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨ev, hev, rfl, _⟩ := ht; obtain ⟨act, hm, hp⟩ := A.mem_execTrace_proc_mem hev
  rw [hp]; simpa [projSched] using (List.mem_filter.1 hm).2

/-- Lemma 25 (Low contention): in an execution where either at least `|P|/2` poised processes are
about to read or at least `|P| / (30 * max ℓ 2)` distinct registers are poised, an independent
subset `Q ⊆ P` of size `|P| / (180 * (max ℓ 2)^2) - 1` advances by one poised step each,
increasing each `q ∈ Q`'s RMR count by `1`, preserving safety and keeping `Q` disjoint from the
lost set and unhalted. -/
theorem lemma25_low_contention {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    [DecidableEq V] (hsafe_alg : A.AbortableLESafety) (ℓ : Nat) {σ₀ : Schedule n}
    (hsafe : A.SafeSched σ₀) {P : Finset (Fin n)}
    (hdisj : Disjoint P (A.lostSet (A.execCfg A.initConfig σ₀)))
    (htook : ∀ p ∈ P, tookSharedStep p (A.execTrace A.initConfig σ₀) = true)
    (hpoised : ∀ p ∈ P, PoisedRMR A (A.execTrace A.initConfig σ₀) (A.execCfg A.initConfig σ₀) p)
    (hrmr : ∀ p ∈ P, rmrProc A.owner p (A.execTrace A.initConfig σ₀) ≤ ℓ)
    (hno_ab : ∀ p ∈ P, SchedAct.abort p ∉ σ₀)
    (hlow : P.card / 2 ≤ (P.filter (fun p =>
        (poisedReadReg A (A.execCfg A.initConfig σ₀) p).isSome)).card ∨
      P.card / (30 * max ℓ 2) ≤ (Finset.univ.filter (fun r =>
        ∃ p ∈ P, poisedReg A (A.execCfg A.initConfig σ₀) p = some r)).card) :
    ∃ Q ⊆ P, ∃ σ : Schedule n, P.card / (180 * (max ℓ 2) ^ 2) - 1 ≤ Q.card ∧
      (∀ a ∈ σ, schedProc a ∈ Q ∪ A.lostSet (A.execCfg A.initConfig σ₀)) ∧
      A.SafeSched σ ∧
      Disjoint Q (A.lostSet (A.execCfg A.initConfig σ)) ∧
      (∀ q ∈ Q, rmrProc A.owner q (A.execTrace A.initConfig σ) = rmrProc A.owner q (A.execTrace A.initConfig σ₀) + 1) ∧
      (∀ q ∈ Q, tookSharedStep q (A.execTrace A.initConfig σ) = true) ∧
      (∀ p, SchedAct.abort p ∈ σ → SchedAct.abort p ∈ σ₀) := by
  classical
  set C := A.execCfg A.initConfig σ₀; set E₀ := A.execTrace A.initConfig σ₀; set L := A.lostSet C
  obtain ⟨V_set, hV_sub, hV_ge, hV_disjW⟩ := poised_disjoint_write_of_read_preferring A C P ℓ hlow
  let σ_V : Schedule n := V_set.toList.map .step
  have hV_in : ∀ a ∈ σ_V, ∃ p ∈ V_set, a = .step p := fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact ⟨p, Finset.mem_toList.1 hp, rfl⟩
  have hV_nodup : (σ_V.map schedProc).Nodup := nodup_map_step V_set
  let C' := A.execCfg A.initConfig (projSched (V_set ∪ L) σ₀)
  let E' := A.execTrace A.initConfig (projSched (V_set ∪ L) σ₀); let E_V := A.execTrace C' σ_V
  have hsafe' : A.SafeSched (projSched (V_set ∪ L) σ₀) := claim21_proj_safe A hsafe Finset.subset_union_right
  obtain ⟨hTr', hProc', hLost'⟩ := cor11_proj_safe A hsafe (Finset.subset_union_right : L ⊆ V_set ∪ L)
  have hdisj' : Disjoint V_set (A.lostSet C') := by rw [hLost']; exact Finset.disjoint_of_subset_left hV_sub hdisj
  have htook' : ∀ v ∈ V_set, tookSharedStep v E' = true := fun v hv => by
    rw [show E' = projTrace (V_set ∪ L) E₀ from hTr'.symm, tookSharedStep_projTrace (Finset.mem_union_left _ hv)]
    exact htook v (hV_sub hv)
  have hpoised' : ∀ v ∈ V_set, PoisedRMR A E' C' v := fun v hv =>
    poisedRMR_proj_safe A hsafe Finset.subset_union_right (Finset.mem_union_left _ hv)
      (Finset.disjoint_left.1 hdisj (hV_sub hv)) (htook v (hV_sub hv)) (hpoised v (hV_sub hv))
  have hV_write1 : ∀ ev₁ ∈ E_V, ∀ ev₂ ∈ E_V, ∀ r,
      opWriteReg ev₁.op = some r → opWriteReg ev₂.op = some r → ev₁.proc = ev₂.proc :=
    execTrace_write_unique_of_disjoint A hV_in hV_nodup fun u hu v hv hne r hwu hregv => by
      have hup := (hProc' u (Finset.mem_union_left _ hu)).1; have hvp := (hProc' v (Finset.mem_union_left _ hv)).1
      dsimp only [C'] at hwu hregv; simp only [poisedWriteReg, hup] at hwu; simp only [poisedReg, hvp] at hregv
      exact hV_disjW u hu v hv hne r hwu hregv
  let edge : Fin n → Fin n → Bool := fun u v => inK A.owner u v (E' ++ E_V) ||
    decide (∃ ev ∈ E_V, ev.proc = v ∧ ∃ r, opWriteReg ev.op = some r ∧ (A.owner r = u ∨ hasValidCache u r E' = true))
  obtain ⟨Q', hQ'_sub, hQ'_ind, hQ'_turan⟩ := turan_indep_dir_nat V_set edge
  have hQ'_ge : P.card / (180 * (max ℓ 2) ^ 2) ≤ Q'.card := by
    let Edir := (V_set ×ˢ V_set).filter (fun pq => pq.1 ≠ pq.2 && edge pq.1 pq.2)
    let EK := (V_set ×ˢ V_set).filter (fun pq => inK A.owner pq.1 pq.2 (E' ++ E_V))
    let EM := (V_set ×ˢ V_set).filter (fun pq => pq.1 ≠ pq.2 ∧
      ∃ ev ∈ E_V, ev.proc = pq.2 ∧ ∃ r, opWriteReg ev.op = some r ∧ (A.owner r = pq.1 ∨ hasValidCache pq.1 r E' = true))
    have hlen : σ_V.length = V_set.card := (by simp [σ_V, Finset.length_toList])
    have hrmr_ev := (rmrSetAfter_poised_sched A hpoised' hV_in hV_nodup).1
    have hEK_le : EK.card ≤ 2 * V_set.card := by
      have hc := claim24_part_a A hsafe' hdisj' htook' hpoised' hV_in hV_nodup
      change EK.card ≤ 2 * rmrSetAfter A.owner V_set E' E_V at hc; rwa [hrmr_ev, hlen] at hc
    have hEM_le : EM.card ≤ ℓ * V_set.card + V_set.card := by
      have hc := claim24_part_b A hpoised' hV_in hV_nodup hV_write1
      have hpre : rmrSet A.owner V_set E' ≤ ℓ * V_set.card := by
        calc ∑ v ∈ V_set, rmrProc A.owner v E' = ∑ v ∈ V_set, rmrProc A.owner v E₀ := Finset.sum_congr rfl fun v hv =>
                rmrProc_proj_safe A hsafe Finset.subset_union_right (Finset.mem_union_left L hv)
          _ ≤ ∑ _ ∈ V_set, ℓ := Finset.sum_le_sum (fun v hv => hrmr v (hV_sub hv))
          _ = ℓ * V_set.card := by simp [mul_comm]
      change EM.card ≤ rmrSet A.owner V_set E' + rmrSetAfter A.owner V_set E' E_V at hc; rw [hrmr_ev, hlen] at hc; omega
    have hEdir_le : Edir.card ≤ (3 + ℓ) * V_set.card := by
      have hsub : Edir ⊆ EK ∪ EM := fun ⟨u, v⟩ hpq => by
        simp only [Edir, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq, edge, Bool.or_eq_true] at hpq
        exact hpq.2.2.elim (fun hk => Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpq.1, hk⟩))
          (fun hm => Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpq.1, hpq.2.1, hm⟩))
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by nlinarith))
    have hV_le_Q : V_set.card ≤ Q'.card * (7 + 2 * ℓ) := by
      by_cases hV0 : V_set.card = 0; · rw [hV0]; exact Nat.zero_le _
      · have hmul : V_set.card * V_set.card ≤ (Q'.card * (7 + 2 * ℓ)) * V_set.card := calc
          V_set.card * V_set.card = V_set.card ^ 2 := by ring
          _ ≤ Q'.card * (V_set.card + 2 * Edir.card) := hQ'_turan
          _ ≤ Q'.card * (V_set.card + 2 * ((3 + ℓ) * V_set.card)) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hEdir_le) _)
          _ = (Q'.card * (7 + 2 * ℓ)) * V_set.card := by ring
        exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero hV0)
    exact turan_30_180_arith P.card ℓ V_set.card Q'.card hV_ge hV_le_Q
  have hS_props : ∀ (S : Finset (Fin n)) (hS : S ⊆ V_set),
      let C_S := A.execCfg A.initConfig (projSched (S ∪ L) σ₀); let σ_S : Schedule n := S.toList.map .step
      ((∀ ev ∈ A.execTrace C_S σ_S, ev.proc ∈ S ∧
        ((∃ r val, ev.op = .write r val ∧ poisedWriteReg A C ev.proc = some r) ∨
         (∃ r, ev.op = .read r (C_S.mem r) ∧ poisedReadReg A C ev.proc = some r))) ∧
       (∀ s ∈ S, ∃ ev ∈ A.execTrace C_S σ_S, ev.proc = s ∧
        (∀ r, poisedWriteReg A C s = some r → ∃ val, ev.op = .write r val) ∧
        (∀ r, poisedReadReg A C s = some r → ev.op = .read r (C_S.mem r)))) ∧
      (∀ s ∈ S, (∀ r pay nxt, A.action s (C.proc s) = .write r pay nxt →
          A.isHalted (A.execCfg C_S σ_S) s = (A.action s nxt).isHalted) ∧
        (∀ r cont, A.action s (C.proc s) = .read r cont →
          A.isHalted (A.execCfg C_S σ_S) s = (A.action s (cont (C_S.mem r))).isHalted)) := by
    intro S hS C_S σ_S; obtain ⟨_, hPr_S, _⟩ := cor11_proj_safe A hsafe (Finset.subset_union_right : L ⊆ S ∪ L)
    have hS_step : ∀ a ∈ σ_S, ∃ p, a = .step p := fun a ha =>
      by obtain ⟨p, _, rfl⟩ := List.mem_map.1 ha; exact ⟨p, rfl⟩
    have hS_proc : ∀ a ∈ σ_S, C_S.proc (schedProc a) = C.proc (schedProc a) := fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact (hPr_S p (Finset.mem_union_left L (Finset.mem_toList.1 hp))).1
    have hS_poised : ∀ a ∈ σ_S, (poisedReg A C (schedProc a)).isSome = true := fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      exact poisedReg_of_poisedRMR (hpoised p (hV_sub (hS (Finset.mem_toList.1 hp))))
    have hS_disj : ∀ a ∈ σ_S, ∀ b ∈ σ_S, schedProc a ≠ schedProc b → ∀ r,
        poisedWriteReg A C (schedProc a) = some r → poisedReg A C (schedProc b) ≠ some r := fun a ha b hb hne r => by
      obtain ⟨pa, hpa, rfl⟩ := List.mem_map.1 ha; obtain ⟨pb, hpb, rfl⟩ := List.mem_map.1 hb
      exact hV_disjW pa (hS (Finset.mem_toList.1 hpa)) pb (hS (Finset.mem_toList.1 hpb)) hne r
    obtain ⟨h1, h2⟩ := execTrace_poised_unique_events A C C_S σ_S hS_step (nodup_map_step S) hS_proc hS_poised hS_disj
    exact ⟨⟨fun ev hev => by
        obtain ⟨hm, hor⟩ := h1 ev hev; obtain ⟨x, hx, heqx⟩ := List.mem_map.1 hm
        exact ⟨by cases heqx; exact Finset.mem_toList.1 hx, hor⟩,
      fun s hs => h2 (.step s) (List.mem_map.2 ⟨s, Finset.mem_toList.2 hs, rfl⟩)⟩,
      fun s hs => execCfg_isHalted_poised_step A C C_S σ_S hS_step
        (nodup_map_step S) hS_proc hS_poised hS_disj (List.mem_map.2 ⟨s, Finset.mem_toList.2 hs, rfl⟩)⟩
  obtain ⟨hEV_all, hEV_each⟩ := (hS_props V_set (Finset.Subset.refl _)).1
  have hEV_read_edge : ∀ {p q} (hp : p ∈ Q') (hq : q ∈ Q') (hne : p ≠ q) {r}
      (hrd : poisedReadReg A C p = some r) (hcond : (∃ tag, C'.mem r = (q, some tag)) ∨ A.owner r = q), False :=
    fun {p q} hp hq hne {r} hrd hcond => by
      obtain ⟨ev', hev', hevp', _, hrd'⟩ := hEV_each p (hQ'_sub hp)
      have hbad : edge p q = true := by
        simp only [edge, inK, inK1, inK2, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
          List.any_append, List.any_eq_true]
        rcases hcond with ⟨tag, hmem⟩ | hown
        · exact Or.inl (Or.inl (Or.inl ⟨hne, Or.inr ⟨ev', hev', beq_iff_eq.mpr hevp', by rw [hrd' r hrd, hmem]; simp⟩⟩))
        · have htz : tookSharedStep q (E' ++ E_V) = true := by
            simp only [tookSharedStep, List.any_append, Bool.or_eq_true]; exact Or.inl (htook' q (hQ'_sub hq))
          exact Or.inl (Or.inl (Or.inr
            ⟨⟨hne, htz⟩, Or.inr ⟨ev', hev', beq_iff_eq.mpr hevp', by rw [hrd' r hrd]; simp [hown]⟩⟩))
      rw [(hQ'_ind p hp q hq hne).1] at hbad; cases hbad
  have hEV_write_edge : ∀ {p q} (hp : p ∈ Q') (hq : q ∈ Q') (hne : p ≠ q) {r}
      (hwr : poisedWriteReg A C q = some r) (hcond : A.owner r = p ∨ hasValidCache p r E' = true), False :=
    fun {p q} hp hq hne {r} hwr hcond => by
      obtain ⟨ev', hev', hevp', hwr', _⟩ := hEV_each q (hQ'_sub hq); obtain ⟨v1, hop'⟩ := hwr' r hwr
      have hbad : edge p q = true := by
        simp only [edge, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨ev', hev', hevp', r, by rw [hop']; rfl, hcond⟩
      rw [(hQ'_ind p hp q hq hne).1] at hbad; cases hbad
  have hS_mem_eq_C' : ∀ {S : Finset (Fin n)} (hS : S ⊆ V_set) {r w tag},
      (A.execCfg A.initConfig (projSched (S ∪ L) σ₀)).mem r = (w, some tag) → w ∉ L →
      w ∈ S ∧ C'.mem r = (w, some tag) := fun {S} hS {r w tag} hcm hwL => by
    have hw_S := (Finset.mem_union.1
      (proj_safe_mem_writer_in_set A hsafe rfl (Finset.subset_union_right : L ⊆ S ∪ L) hcm)).resolve_right hwL
    have hC_mem := proj_safe_mem_unlost_eq A hsafe (Finset.subset_union_right : L ⊆ S ∪ L) r hcm hwL
    refine ⟨hw_S, ?_⟩; rw [← hC_mem]
    exact mem_eq_of_proj_safe_writer A hsafe (Finset.subset_union_right : L ⊆ V_set ∪ L) r
      (fun q' tag' hq' => by rw [hC_mem] at hq'; cases hq'; exact Finset.mem_union_left L (hS hw_S))
  have hS_wr_reg : ∀ {S} (hS : S ⊆ V_set) {ev}
      (hev : ev ∈ A.execTrace (A.execCfg A.initConfig (projSched (S ∪ L) σ₀)) (S.toList.map .step))
      {r v}, ev.op = .write r v → ev.proc ∈ S ∧ poisedWriteReg A C ev.proc = some r :=
    fun {S} hS {ev} hev {r v} hop => by
      refine ⟨((hS_props S hS).1.1 ev hev).1, ?_⟩
      rcases ((hS_props S hS).1.1 ev hev).2 with ⟨r1, v1, hop1, hwr1⟩ | ⟨r1, hop1, _⟩ <;>
        rw [hop] at hop1 <;> cases hop1; exact hwr1
  have hS_rd_reg : ∀ {S} (hS : S ⊆ V_set) {ev}
      (hev : ev ∈ A.execTrace (A.execCfg A.initConfig (projSched (S ∪ L) σ₀)) (S.toList.map .step))
      {r val}, ev.op = .read r val →
      ev.proc ∈ S ∧ val = (A.execCfg A.initConfig (projSched (S ∪ L) σ₀)).mem r ∧
        poisedReadReg A C ev.proc = some r := fun {S} hS {ev} hev {r val} hop => by
    refine ⟨((hS_props S hS).1.1 ev hev).1, ?_⟩
    rcases ((hS_props S hS).1.1 ev hev).2 with ⟨r1, v1, hop1, _⟩ | ⟨r1, hop1, hrd1⟩ <;>
      rw [hop] at hop1 <;> cases hop1; exact ⟨rfl, hrd1⟩
  have hS_no_K_between : ∀ (S : Finset (Fin n)) (hS : S ⊆ Q'),
      let σ_S_pre := projSched (S ∪ L) σ₀; let C_S := A.execCfg A.initConfig σ_S_pre
      let E_S_pre := A.execTrace A.initConfig σ_S_pre; let E_S := A.execTrace C_S (S.toList.map .step)
      ∀ p z, inK A.owner p z (E_S_pre ++ E_S) = true → z ∈ L ∨ inK A.owner p z E_S_pre = true := by
    intro S hS σ_S_pre C_S E_S_pre E_S p z hk; by_cases hzL : z ∈ L; · exact Or.inl hzL
    by_cases hk0 : inK A.owner p z E_S_pre = true; · exact Or.inr hk0
    exfalso; have hk0f := Bool.eq_false_iff.2 hk0
    obtain ⟨hTr_S, _, hLost_S⟩ := cor11_proj_safe A hsafe (Finset.subset_union_right : L ⊆ S ∪ L)
    have hS_V : S ⊆ V_set := Finset.Subset.trans hS hQ'_sub; obtain ⟨hES_all, _⟩ := (hS_props S hS_V).1
    have hne_pz : p ≠ z := by
      simp only [inK, inK1, inK2, inK3, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at hk
      rcases hk with (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨⟨h, _⟩, _⟩ <;> exact h
    have hmem_Epre : ∀ ev ∈ E_S_pre, ev.proc ∈ S ∪ L := fun ev hev => by
      dsimp only [E_S_pre] at hev; rw [← hTr_S] at hev; simpa [projTrace] using (List.mem_filter.1 hev).2
    simp only [inK, Bool.or_eq_true, Bool.or_eq_false_iff] at hk hk0f; rcases hk with (hk1 | hk2) | hk3
    · rcases inK1_append_elim p z E_S_pre E_S hk1 with hpre | ⟨ev, hev, hevp, r0, tag, hop0⟩
      · rw [hpre] at hk0f; cases hk0f.1.1
      · obtain ⟨hpS, hcm, hrd0⟩ := hS_rd_reg hS_V hev hop0
        obtain ⟨hzS, hC'_mem⟩ := hS_mem_eq_C' hS_V hcm.symm hzL
        exact hEV_read_edge (hS (hevp ▸ hpS)) (hS hzS) hne_pz (hevp ▸ hrd0) (Or.inl ⟨tag, hC'_mem⟩)
    · simp only [inK2, tookSharedStep, List.any_append, Bool.or_eq_true, Bool.and_eq_true,
        bne_iff_ne, List.any_eq_true] at hk2
      have hz_in_S : z ∈ S := by
        rcases hk2.1.2 with ⟨ev, hev, hevz, _⟩ | ⟨ev, hev, hevz, _⟩
        · exact (beq_iff_eq.1 hevz) ▸ ((Finset.mem_union.1 (hmem_Epre ev hev)).resolve_right
            fun hl => hzL ((beq_iff_eq.1 hevz) ▸ hl))
        · exact (beq_iff_eq.1 hevz) ▸ (hES_all ev hev).1
      have hz_took0 : tookSharedStep z E_S_pre = true := by
        dsimp only [E_S_pre]; rw [← hTr_S, tookSharedStep_projTrace (Finset.mem_union_left L hz_in_S)]
        exact htook z (hV_sub (hQ'_sub (hS hz_in_S)))
      rcases hk2.2 with hp0 | ⟨ev, hev, hevp, hm⟩
      · have : inK2 A.owner p z E_S_pre = true := by
          simp only [inK2, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]; exact ⟨⟨hk2.1.1, hz_took0⟩, hp0⟩
        rw [this] at hk0f; cases hk0f.1.2
      · cases hop0 : ev.op <;> simp [hop0] at hm
        obtain ⟨hpS, _, hrd0⟩ := hS_rd_reg hS_V hev hop0
        exact hEV_read_edge (hS (beq_iff_eq.1 hevp ▸ hpS)) (hS hz_in_S) hne_pz
          (beq_iff_eq.1 hevp ▸ hrd0) (Or.inr (by simpa using hm))
    · simp only [inK3, Bool.and_eq_true, bne_iff_ne] at hk3
      have hp_in_S : p ∈ S := by
        simp only [tookSharedStep, List.any_append, Bool.or_eq_true, List.any_eq_true] at hk3
        rcases hk3.1.2 with ⟨ep, hep, hep_b⟩ | ⟨ep, hep, hep_b⟩
        · have hep_eq : ep.proc = p := by simp only [Bool.and_eq_true, beq_iff_eq] at hep_b; exact hep_b.1
          rcases Finset.mem_union.1 (hmem_Epre ep hep) with hs | hl
          · exact hep_eq ▸ hs
          · exfalso
            have heq_left := hasWriteToOwnedBeforeHalt_eq_left_of_lost A σ_S_pre (z := z) E_S
              (hLost_S ▸ (hep_eq ▸ hl)) ⟨ep, hep, hep_eq⟩
            change hasWriteToOwnedBeforeHalt A.owner p z (E_S_pre ++ E_S) =
              hasWriteToOwnedBeforeHalt A.owner p z E_S_pre at heq_left
            rw [heq_left] at hk3
            have : inK3 A.owner p z E_S_pre = true := by
              simp only [inK3, Bool.and_eq_true, bne_iff_ne]
              exact ⟨⟨hne_pz, List.any_eq_true.2 ⟨ep, hep, hep_b⟩⟩, hk3.2⟩
            rw [this] at hk0f; cases hk0f.2
        · exact (by simp only [Bool.and_eq_true, beq_iff_eq] at hep_b; exact hep_b.1 : ep.proc = p) ▸ (hES_all ep hep).1
      have hno_k3_pre : hasWriteToOwnedBeforeHalt A.owner p z E_S_pre = false := by
        by_contra htrue
        have hp_took0 : tookSharedStep p E_S_pre = true := by
          dsimp only [E_S_pre]; rw [← hTr_S, tookSharedStep_projTrace (Finset.mem_union_left L hp_in_S)]
          exact htook p (hV_sub (hQ'_sub (hS hp_in_S)))
        have : inK3 A.owner p z E_S_pre = true := by
          simp only [inK3, Bool.and_eq_true, bne_iff_ne]; exact ⟨⟨hne_pz, hp_took0⟩, Bool.eq_true_of_not_eq_false htrue⟩
        rw [this] at hk0f; cases hk0f.2
      obtain ⟨_, hwr_post⟩ := hasWriteToOwnedBeforeHalt_split A.owner p z E_S_pre E_S hk3.2 hno_k3_pre
      obtain ⟨ew, hew, hewz, r0, v0, hopw, hownp⟩ := hasWriteToOwnedBeforeHalt_exists A.owner p z E_S hwr_post
      obtain ⟨hz_in_S, hzw_reg⟩ := hS_wr_reg hS_V hew hopw
      exact hEV_write_edge (hS hp_in_S) (hS (hewz ▸ hz_in_S)) hne_pz (hewz ▸ hzw_reg) (Or.inl hownp)
  let σ_mid_pre := projSched (Q' ∪ L) σ₀; let C_mid := A.execCfg A.initConfig σ_mid_pre
  let σ_Q' : Schedule n := Q'.toList.map .step; let X := Q'.filter (fun q => A.isHalted (A.execCfg C_mid σ_Q') q)
  have hX_le : X.card ≤ 1 := by
    rw [Finset.card_le_one]; intro q₁ h₁ q₂ h₂
    have hX_win : ∀ q ∈ X, A.outcome (A.execCfg C_mid σ_Q') q = some .leader := fun q hqX => by
      simp only [X, Finset.mem_filter] at hqX
      have hsafe_mid : A.SafeSched σ_mid_pre := claim21_proj_safe A hsafe Finset.subset_union_right
      obtain ⟨_, _, hLost_mid⟩ := cor11_proj_safe A hsafe (Finset.subset_union_right : L ⊆ Q' ∪ L)
      have hqL_mid : q ∉ A.lostSet C_mid := by
        rw [hLost_mid]; exact Finset.disjoint_left.1 hdisj (hV_sub (hQ'_sub hqX.1))
      have hno_ab_q : SchedAct.abort q ∉ σ_mid_pre ++ σ_Q' := fun hm => (List.mem_append.1 hm).elim
        (fun h1 => hno_ab q (hV_sub (hQ'_sub hqX.1)) (List.mem_filter.1 h1).1)
        fun h2 => by obtain ⟨x, _, hxq⟩ := List.mem_map.1 h2; cases hxq
      have hw := claim16_wins_starting_in_safe A hsafe_alg hsafe_mid hqL_mid hno_ab_q (fun z hkz => by
          rw [execTrace_append] at hkz; exact (hS_no_K_between Q' (Finset.Subset.refl _) q z hkz).elim
            (fun hzL => Or.inl (hLost_mid ▸ hzL)) Or.inr)
        (by rw [execCfg_append]; exact hqX.2)
      rwa [execCfg_append] at hw
    have ho₁ := hX_win q₁ h₁; have ho₂ := hX_win q₂ h₂; rw [← execCfg_append] at ho₁ ho₂
    exact hsafe_alg.won_unique (σ_mid_pre ++ σ_Q') q₁ q₂ ho₁ ho₂
  let Q := Q' \ X; have hQ_sub_P : Q ⊆ P := fun q hq => hV_sub (hQ'_sub (Finset.sdiff_subset hq))
  have hQ_card : P.card / (180 * (max ℓ 2) ^ 2) - 1 ≤ Q.card := by
    have hcard_eq : Q.card + X.card = Q'.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
    omega
  let σ_pre := projSched (Q ∪ L) σ₀; let C'' := A.execCfg A.initConfig σ_pre; let E'' := A.execTrace A.initConfig σ_pre
  let σ_Q : Schedule n := Q.toList.map .step; let E_Q := A.execTrace C'' σ_Q; let σ := σ_pre ++ σ_Q
  have hsafe'' : A.SafeSched σ_pre := claim21_proj_safe A hsafe Finset.subset_union_right
  obtain ⟨hTr'', _, hLost''⟩ := cor11_proj_safe A hsafe (Finset.subset_union_right : L ⊆ Q ∪ L)
  have hQ_V : Q ⊆ V_set := Finset.Subset.trans Finset.sdiff_subset hQ'_sub
  obtain ⟨⟨hEQ_all, _⟩, hQ_step⟩ := hS_props Q hQ_V; obtain ⟨_, hQ'_step⟩ := hS_props Q' hQ'_sub
  have hQ_unhalted : ∀ q ∈ Q, A.isHalted (A.execCfg C'' σ_Q) q = false := fun q hq => by
    rcases Finset.mem_sdiff.1 hq with ⟨hqQ', hqX⟩
    have hnh_mid : A.isHalted (A.execCfg C_mid σ_Q') q = false :=
      Bool.eq_false_iff.2 fun hh => hqX (Finset.mem_filter.2 ⟨hqQ', hh⟩)
    cases hact : A.action q (C.proc q) with
    | halted _ =>
        have hpq := poisedRMR_unhalted (hpoised q (hQ_sub_P hq))
        simp only [isHalted] at hpq; rw [hact] at hpq; cases hpq
    | write r pay nxt => rw [(hQ_step q hq).1 r pay nxt hact, ← (hQ'_step q hqQ').1 r pay nxt hact]; exact hnh_mid
    | read r cont =>
        have hmem_eq : C''.mem r = C_mid.mem r := by
          obtain ⟨_, _, hLost_mid⟩ := cor11_proj_safe A hsafe (Finset.subset_union_right : L ⊆ Q' ∪ L)
          have hinter : projSched (Q ∪ L) σ_mid_pre = σ_pre := by
            dsimp only [σ_pre, σ_mid_pre]
            rw [projSched_inter, Finset.inter_eq_right.2 (Finset.union_subset_union_left Finset.sdiff_subset)]
          have hsafe_mid : A.SafeSched σ_mid_pre := claim21_proj_safe A hsafe Finset.subset_union_right
          have hlost_sub : A.lostSet C_mid ⊆ Q ∪ L := by rw [hLost_mid]; exact Finset.subset_union_right
          rw [show C'' = A.execCfg A.initConfig (projSched (Q ∪ L) σ_mid_pre) by rw [hinter]]
          refine mem_eq_of_proj_safe_writer A hsafe_mid hlost_sub r fun w tag hmw => ?_
          rcases Finset.mem_union.1
              (proj_safe_mem_writer_in_set A hsafe rfl (Finset.subset_union_right : L ⊆ Q' ∪ L) hmw) with
            hwQ' | hwL
          · by_cases hwX : w ∈ X
            · exfalso
              obtain ⟨_, hC'_mem⟩ := hS_mem_eq_C' hQ'_sub hmw (Finset.disjoint_left.1 hdisj (hV_sub (hQ'_sub hwQ')))
              exact hEV_read_edge hqQ' hwQ' (fun heq => hqX (heq ▸ hwX))
                (by simp [poisedReadReg, hact]) (Or.inl ⟨tag, hC'_mem⟩)
            · exact Finset.mem_union_left L (Finset.mem_sdiff.2 ⟨hwQ', hwX⟩)
          · exact Finset.mem_union_right Q hwL
        rw [(hQ_step q hq).2 r cont hact, hmem_eq, ← (hQ'_step q hqQ').2 r cont hact]; exact hnh_mid
  have h_lost_fin : A.lostSet (A.execCfg A.initConfig σ) = L := by
    rw [show σ = σ_pre ++ σ_Q from rfl, execCfg_append]; exact lostSet_append_eq_of_unhalted A hLost''
      (fun a ha => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha; exact Finset.mem_toList.1 hq) hQ_unhalted
  refine ⟨Q, hQ_sub_P, σ, hQ_card, fun a ha => (List.mem_append.1 ha).elim
    (fun h1 => by simpa [σ_pre, projSched] using (List.mem_filter.1 h1).2)
    (fun h2 => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h2; exact Finset.mem_union_left L (Finset.mem_toList.1 hq)),
    ⟨fun p z hk => by
      rw [h_lost_fin]; rw [show σ = σ_pre ++ σ_Q from rfl, execTrace_append] at hk
      exact (hS_no_K_between Q Finset.sdiff_subset p z hk).elim id fun hk0 => by
        change A.lostSet C'' = L at hLost''; rw [← hLost'']; exact hsafe''.1 p z hk0,
    fun p hhidF => by
      by_cases hpL : p ∈ A.lostSet (A.execCfg A.initConfig σ); · exact Or.inl hpL
      right; by_contra hnt; have hpL0 : p ∉ L := (by rwa [← h_lost_fin])
      have hpQ : p ∈ Q := by
        obtain ⟨ev, hev, hconj⟩ := List.any_eq_true.1 (Bool.eq_true_of_not_eq_false hnt)
        have hep : ev.proc = p := by simp only [Bool.and_eq_true, beq_iff_eq] at hconj; exact hconj.1
        rw [show σ = σ_pre ++ σ_Q from rfl, execTrace_append] at hev; exact (List.mem_append.1 hev).elim (fun h1 => by
            dsimp only [σ_pre] at h1; rw [← hTr''] at h1; exact (Finset.mem_union.1
              (by rw [← hep]; simpa [projTrace] using (List.mem_filter.1 h1).2)).resolve_right hpL0)
          (fun h2 => hep ▸ (hEQ_all ev h2).1)
      have hpQ' : p ∈ Q' := Finset.sdiff_subset hpQ; have hpV : p ∈ V_set := hQ'_sub hpQ'
      have htook_pre : tookSharedStep p E'' = true := by
        dsimp only [E'']; rw [← hTr'', tookSharedStep_projTrace (Finset.mem_union_left L hpQ)]
        exact htook p (hQ_sub_P hpQ)
      have hhid_pre : isHidden A.owner L p E'' = true := by
        have := isHidden_of_safe_took hsafe'' (show p ∉ A.lostSet C'' by rwa [hLost'']) htook_pre; rwa [hLost''] at this
      have hhid_tot : isHidden A.owner (A.lostSet (A.execCfg A.initConfig σ)) p
          (A.execTrace A.initConfig σ) = true := by
        rw [h_lost_fin, show σ = σ_pre ++ σ_Q from rfl, execTrace_append]
        simp only [isHidden, List.all_eq_true] at hhid_pre ⊢; intro r _; have hr_pre := hhid_pre r (List.mem_finRange r)
        by_cases hown : A.owner r = p
        · simp only [isHiddenAt, beq_iff_eq.mpr hown, ↓reduceIte, List.all_eq_true] at hr_pre ⊢
          intro ev hev; rcases List.mem_append.1 hev with h1 | h2
          · exact hr_pre ev h1
          · cases hop : ev.op with
            | abort => simp | read _ _ => simp
            | write r0 v0 =>
                by_cases hr0 : r0 = r
                · by_cases hep : ev.proc = p; · simp [hep]
                  · obtain ⟨hevQ, hevw⟩ := hS_wr_reg hQ_V h2 hop
                    exact False.elim (hEV_write_edge hpQ' (Finset.sdiff_subset hevQ) (Ne.symm hep)
                      (hr0 ▸ hevw) (Or.inl hown))
                · simp [beq_false_of_ne hr0]
        · simp only [isHiddenAt, beq_false_of_ne hown, Bool.false_eq_true, ↓reduceIte,
            hiddenRemoteAux, bne_iff_ne] at hr_pre ⊢
          rw [List.foldl_append]; by_cases hexw : ∃ ev ∈ E_Q, ∃ v, ev.op = .write r v
          · obtain ⟨ew, hew, vw, hopw⟩ := hexw; obtain ⟨hewQ, hew_wr⟩ := hS_wr_reg hQ_V hew hopw
            by_cases hep : ew.proc = p
            · subst hep
              refine stepHiddenRemote_foldl_ne_overwritten_of_owner_only L ew.proc r E_Q _ hr_pre
                (fun ev hev v hop => by_contra fun hne => ?_)
              obtain ⟨hevQ, hevr⟩ := hS_wr_reg hQ_V hev hop
              exact hV_disjW ew.proc hpV ev.proc (hQ'_sub (Finset.sdiff_subset hevQ)) (Ne.symm hne) r hew_wr
                ((poisedReg_cases A C ev.proc r).2 (Or.inr hevr))
            · have hst_clean : E''.foldl (stepHiddenRemote L p r) .clean = .clean := by
                cases hst : E''.foldl (stepHiddenRemote L p r) .clean with
                | clean => rfl | overwritten => exact absurd hst hr_pre
                | ownAccess =>
                    have hc_pre := hasValidCache_of_hiddenRemote_ownAccess L p r E'' hst
                    have hhr_p := (List.all_eq_true.1 (isHidden_of_safe_took hsafe
                      (Finset.disjoint_left.1 hdisj (hQ_sub_P hpQ)) (htook p (hQ_sub_P hpQ)))) r (List.mem_finRange r)
                    simp only [isHiddenAt, beq_false_of_ne hown, Bool.false_eq_true, ↓reduceIte,
                      hiddenRemoteAux, bne_iff_ne] at hhr_p
                    dsimp only [E''] at hc_pre; rw [← hTr''] at hc_pre
                    have hc0 := hiddenRemote_cache_invariant (Finset.mem_union_left L hpQ)
                      (Finset.subset_union_right : L ⊆ Q ∪ L) r E₀ false false .clean
                      (fun h => by cases h) (fun h => by cases h) hc_pre hhr_p
                    have hc' : hasValidCache p r E' = true := by
                      dsimp only [E']; rw [← hTr']
                      exact hasValidCache_projTrace_of_hasValidCache (Finset.mem_union_left L hpV) r E₀ hc0
                    exact False.elim (hEV_write_edge hpQ' (Finset.sdiff_subset hewQ) (Ne.symm hep) hew_wr (Or.inr hc'))
              rw [hst_clean]
              have hno_p_acc : ∀ ev ∈ E_Q, ev.proc = p → opAccessReg ev.op ≠ some r := fun ev hev heq hacc => by
                have hev_reg : poisedReg A C p = some r := ((hEQ_all ev hev).2).elim (fun ⟨r1, v1, hop1, hwr1⟩ => by
                    rw [hop1] at hacc; exact (poisedReg_cases A C p r).2 (Or.inr (heq ▸ (Option.some.inj hacc ▸ hwr1))))
                  fun ⟨r1, hop1, hrd1⟩ => by
                    rw [hop1] at hacc; exact (poisedReg_cases A C p r).2 (Or.inl (heq ▸ (Option.some.inj hacc ▸ hrd1)))
                exact hV_disjW ew.proc (hQ'_sub (Finset.sdiff_subset hewQ)) p hpV hep r hew_wr hev_reg
              rw [stepHiddenRemote_foldl_eq_clean_of_no_access L p r E_Q hno_p_acc]; simp
          · push Not at hexw
            exact stepHiddenRemote_foldl_ne_overwritten_of_owner_only L p r E_Q _ hr_pre
              (fun ev hev v hop => absurd hop (hexw ev hev v))
      rw [hhid_tot] at hhidF; cases hhidF⟩,
    by rw [h_lost_fin]; exact Finset.disjoint_of_subset_left hQ_sub_P hdisj,
    fun q hq => by
      rw [show σ = σ_pre ++ σ_Q from rfl, execTrace_append, rmrProc_append]
      have hpre_eq := rmrProc_proj_safe A hsafe Finset.subset_union_right (Finset.mem_union_left L hq)
      have hQ_in : ∀ a ∈ σ_Q, ∃ p ∈ Q, a = .step p := fun a ha => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact ⟨p, Finset.mem_toList.1 hp, rfl⟩
      have hQ_poised : ∀ x ∈ Q, PoisedRMR A E'' C'' x := fun x hx => poisedRMR_proj_safe A hsafe
        Finset.subset_union_right (Finset.mem_union_left L hx)
        (Finset.disjoint_left.1 hdisj (hQ_sub_P hx)) (htook x (hQ_sub_P hx)) (hpoised x (hQ_sub_P hx))
      have hstep1 := (rmrSetAfter_poised_sched A hQ_poised hQ_in (nodup_map_step Q)).2 q hq
      simp only [show SchedAct.step q ∈ σ_Q from List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩, ↓reduceIte] at hstep1
      change rmrProc A.owner q E'' + rmrAfter A.owner E'' E_Q q = rmrProc A.owner q E₀ + 1; rw [hpre_eq, hstep1],
    fun q hq => by
      rw [show σ = σ_pre ++ σ_Q from rfl, execTrace_append]
      simp only [tookSharedStep, List.any_append, Bool.or_eq_true]; left
      change tookSharedStep q (A.execTrace A.initConfig σ_pre) = true; dsimp only [σ_pre]
      rw [← hTr'', tookSharedStep_projTrace (Finset.mem_union_left L hq)]; exact htook q (hQ_sub_P hq),
    fun p hp => (List.mem_append.1 hp).elim (fun h1 => (List.mem_filter.1 h1).1)
      fun h2 => by obtain ⟨q, _, hq⟩ := List.mem_map.1 h2; cases hq⟩

/-- A process in `lostSet C` has outcome `some .notLeader` and `isHalted = true`. -/
theorem lostSet_mem_halted {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {C : Config n R S V} {p : Fin n} (hp : p ∈ A.lostSet C) :
    A.outcome C p = some .notLeader ∧ A.isHalted C p = true := by
  simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hp
  exact ⟨hp, outcome_halted A (by rw [hp]; rfl)⟩

/-- From a prefix `σ₀` over `{p} ∪ L` where every `q ∈ L` is halted, `p` halts in a solo suffix. -/
theorem solo_halts_of_lost_complement {n R : Nat} {S V : Type}
    (A : AbortableLEAlg n R S V) (hdf : A.DeadlockFreeParticipating)
    {σ₀ : Schedule n} {p : Fin n} {L : Finset (Fin n)}
    (hsub : ∀ a ∈ σ₀, schedProc a ∈ ({p} : Finset (Fin n)) ∪ L)
    (hL : ∀ q ∈ L, A.isHalted (A.execCfg A.initConfig σ₀) q = true) :
    ∃ k : Nat, A.isHalted (A.execCfg (A.execCfg A.initConfig σ₀) (List.replicate k (.step p))) p = true := by
  have hf := fairTermFrom_of_proj A hdf (a := p) (b := p) (L := L) (fun a ha => by simpa using hsub a ha) hL
  have hsf : SchedFair ({p, p} : Finset (Fin n)) (fun _ => .step p) :=
    ⟨fun _ => by simp [schedProc], fun q hq m => ⟨m, le_rfl, by
      have hqp : q = p := (by simpa using hq); dsimp only; rw [hqp]⟩⟩
  obtain ⟨⟨t, ht⟩, _⟩ := hf [] (fun _ h => by cases h) (fun _ => .step p) hsf
  have hrep : schedPrefix (fun _ : Nat => SchedAct.step p) t = List.replicate t (.step p) :=
    List.ext_getElem (by simp [schedPrefix]) (fun i _ _ => by simp [schedPrefix])
  rw [List.nil_append, hrep] at ht; exact ⟨t, ht⟩

private theorem inK3_of_unhalted_mem {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ₀ : Schedule n} {x q : Fin n} {r' : Fin R} {tag : Nat × V}
    (hne : x ≠ q) (htook : tookSharedStep x (A.execTrace A.initConfig σ₀) = true)
    (hunh : A.isHalted (A.execCfg A.initConfig σ₀) x = false)
    (hmem : (A.execCfg A.initConfig σ₀).mem r' = (q, some tag)) (hown : A.owner r' = x) :
    inK3 A.owner x q (A.execTrace A.initConfig σ₀) = true := by
  have hno := not_haltedEvent_of_not_isHalted A A.initConfig σ₀ hunh
  rw [← lastWriteVal_execTrace] at hmem; obtain ⟨_, _, b, hA, hE, _⟩ := lastWriteVal_some_spec A.owner r' _ hmem
  have hbm : (⟨b, .write r' (q, some tag), hA⟩ : ExecEvent n R V) ∈ A.execTrace A.initConfig σ₀ := by rw [hE]; simp
  have hbw := execTrace_write_proc_eq A A.initConfig σ₀ _ hbm r' _ rfl; dsimp only at hbw; rw [hbw] at hbm
  have hwr : ∀ E : List (ExecEvent n R V), (∀ e ∈ E, ¬ (e.proc = x ∧ e.haltedAfter = true)) →
      (⟨q, .write r' (q, some tag), hA⟩ : ExecEvent n R V) ∈ E → hasWriteToOwnedBeforeHalt A.owner x q E = true := by
    intro E hEno hm; induction E with
    | nil => cases hm
    | cons ev E ih =>
        simp only [hasWriteToOwnedBeforeHalt]
        have hnh : (ev.proc == x && ev.haltedAfter) = false := Bool.eq_false_iff.2 fun hc => by
          simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hEno ev List.mem_cons_self hc
        simp only [hnh, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]; rcases List.mem_cons.1 hm with rfl | htl
        · exact Or.inl (by simp [hown])
        · exact Or.inr (ih (fun e he => hEno e (List.mem_cons_of_mem _ he)) htl)
  simp only [inK3, Bool.and_eq_true, bne_iff_ne]; exact ⟨⟨hne, htook⟩, hwr _ hno hbm⟩

private theorem no_cross_mem_of_safe_took {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {P : Finset (Fin n)}
    (hdisj : Disjoint P (A.lostSet (A.execCfg A.initConfig σ₀)))
    (htook : ∀ q ∈ P, tookSharedStep q (A.execTrace A.initConfig σ₀) = true)
    {x q : Fin n} (hx : x ∈ P) (hq : q ∈ P) (hxq : x ≠ q)
    (hx_unh : A.isHalted (A.execCfg A.initConfig σ₀) x = false)
    {r' : Fin R} {tag : Nat × V} (hmem : (A.execCfg A.initConfig σ₀).mem r' = (q, some tag)) :
    A.owner r' ≠ x := fun hown =>
  Finset.disjoint_left.1 hdisj hq
    (hsafe.1 x q (by simp [inK, inK3_of_unhalted_mem A hxq (htook x hx) hx_unh hmem hown]))

private theorem isRMRIdx_take {n R : Nat} {V : Type} (owner : Fin R → Fin n)
    (E : List (ExecEvent n R V)) (m i : Nat) (him : i < m) (hmE : m ≤ E.length) :
    isRMRIdx owner (E.take m) i = isRMRIdx owner E i := by
  have hiE : i < E.length := Nat.lt_of_lt_of_le him hmE
  have him' : i < (E.take m).length := (by simp [List.length_take, Nat.min_eq_left hmE, him])
  simp only [isRMRIdx, him', hiE, ↓reduceDIte, List.take_take, Nat.min_eq_left (Nat.le_of_lt him), List.getElem_take]

private theorem hasValidCache_take_of_read {n R : Nat} {V : Type} (p : Fin n) (r : Fin R)
    (E : List (ExecEvent n R V)) (j : Fin E.length) (hjp : (E[j.1]'j.2).proc = p)
    (hjop : ∃ v, (E[j.1]'j.2).op = .read r v) : hasValidCache p r (E.take (j.1 + 1)) = true := by
  rw [List.take_succ_eq_append_getElem j.2, hasValidCache, List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨v, hv⟩ := hjop; simp [stepCache, hv, hjp]

/-- Bounding distinct non-owned read registers by `rmrProc`. -/
theorem card_read_nonowned_le_rmrProc {n R : Nat} {V : Type}
    (owner : Fin R → Fin n) (p : Fin n) (E : List (ExecEvent n R V)) (R_acc : Finset (Fin R))
    (hown : ∀ r ∈ R_acc, owner r ≠ p) (hread : ∀ r ∈ R_acc, ∃ ev ∈ E, ev.proc = p ∧ ∃ v, ev.op = .read r v) :
    R_acc.card ≤ rmrProc owner p E := by
  classical
  have hrmr_one : ∀ r ∈ R_acc, ∃ i : Fin E.length,
      isRMRIdx owner E i.1 = true ∧ (E[i.1]'i.2).proc = p ∧ opAccessReg (E[i.1]'i.2).op = some r := by
    intro r hr; obtain ⟨ev, hev, hevp, v, hevop⟩ := hread r hr; obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.1 hev
    obtain ⟨i, hri, hip, hiop⟩ := hasValidCache_exists_rmrIdx owner (hown r hr) (E.take (j + 1))
      (hasValidCache_take_of_read p r E ⟨j, hj_lt⟩ hevp ⟨v, hevop⟩)
    have hlen : (E.take (j + 1)).length = j + 1 := by simp [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hj_lt)]
    have hi_le : i.1 < j + 1 := Nat.lt_of_lt_of_eq i.2 hlen
    exact ⟨⟨i.1, Nat.lt_of_lt_of_le hi_le (Nat.succ_le_of_lt hj_lt)⟩,
      by rwa [← isRMRIdx_take owner E (j + 1) i.1 hi_le (Nat.succ_le_of_lt hj_lt)],
      by simpa [List.getElem_take] using hip, by simpa [List.getElem_take] using hiop⟩
  rcases R_acc.eq_empty_or_nonempty with rfl | ⟨r0, hr0⟩
  · simp
  · let f : Fin R → Fin E.length := fun r =>
      if hr : r ∈ R_acc then (hrmr_one r hr).choose
      else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (hrmr_one r0 hr0).choose.2⟩
    let T : Finset (Fin E.length) :=
      Finset.univ.filter fun i => (E[i.1]'i.2).proc ∈ ({p} : Finset (Fin n)) ∧ isRMRIdx owner E i.1
    have hcard : R_acc.card ≤ T.card := Finset.card_le_card_of_injOn f (fun r hr => by
        obtain ⟨h1, h2, _⟩ := (hrmr_one r hr).choose_spec; have hr' : r ∈ R_acc := hr
        dsimp only [f]; simp only [hr', ↓reduceDIte]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton.2 h2, h1⟩)
      fun r₁ hr₁ r₂ hr₂ heq => by
        have h1 := (hrmr_one r₁ hr₁).choose_spec.2.2; have h2 := (hrmr_one r₂ hr₂).choose_spec.2.2
        have hr1' : r₁ ∈ R_acc := hr₁; have hr2' : r₂ ∈ R_acc := hr₂
        dsimp only [f] at heq; simp only [hr1', hr2', ↓reduceDIte] at heq
        rw [heq, h2] at h1; exact (Option.some.inj h1).symm
    simpa [rmrSet] using hcard.trans (rmrSet_eq_card_isRMRIdx_proc owner {p} E).symm.le

private theorem readRef_card_le_2rmr {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V) [DecidableEq V]
    {ℓ : Nat} (C : Config n R S V) {x : Fin n}
    {E_x : List (ExecEvent n R V)} (hrmr : rmrProc A.owner x E_x ≤ ℓ)
    {S_x : Finset (Fin n)} (hno_x : x ∉ S_x)
    (hno_cross : ∀ q ∈ S_x, ∀ r' tag, C.mem r' = (q, some tag) → A.owner r' ≠ x)
    (hS_spec : ∀ q ∈ S_x, ∃ ev ∈ E_x, ev.proc = x ∧ ∃ r' val, ev.op = .read r' val ∧
      (A.owner r' = q ∨ ∃ tag, C.mem r' = (q, some tag))) : S_x.card ≤ 2 * ℓ := by
  classical
  let Rx : Finset (Fin R) := Finset.univ.filter fun r' =>
    (∃ q ∈ S_x, A.owner r' = q ∨ ∃ tag, C.mem r' = (q, some tag)) ∧
      ∃ ev ∈ E_x, ev.proc = x ∧ ∃ val, ev.op = .read r' val
  have hSx_sub : S_x ⊆ Rx.biUnion (fun r' => {A.owner r', (C.mem r').1}) := fun q hq => by
    obtain ⟨ev, hev, hevp, r', val, hop, hrel⟩ := hS_spec q hq; refine Finset.mem_biUnion.2 ⟨r',
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨q, hq, hrel⟩, ev, hev, hevp, val, hop⟩, ?_⟩
    rcases hrel with h1 | ⟨tag, h2⟩ <;> simp [*]
  have hSx_2Rx : S_x.card ≤ 2 * Rx.card := calc
    S_x.card ≤ (Rx.biUnion fun r' => ({A.owner r', (C.mem r').1} : Finset (Fin n))).card := Finset.card_le_card hSx_sub
    _ ≤ ∑ r' ∈ Rx, ({A.owner r', (C.mem r').1} : Finset (Fin n)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Rx, 2 := Finset.sum_le_sum (fun _ _ => (Finset.card_insert_le _ _).trans (by simp))
    _ = 2 * Rx.card := by simp [mul_comm]
  have hRx_own : ∀ r' ∈ Rx, A.owner r' ≠ x := fun r' hr' hown => by
    simp only [Rx, Finset.mem_filter, Finset.mem_univ, true_and] at hr'
    obtain ⟨q, hqS, hrel⟩ := hr'.1; have hxq : x ≠ q := fun heq => hno_x (heq ▸ hqS)
    exact hrel.elim (fun h1 => hxq (hown.symm.trans h1)) fun ⟨tag, h2⟩ => hno_cross q hqS r' tag h2 hown
  exact hSx_2Rx.trans (Nat.mul_le_mul_left 2 ((card_read_nonowned_le_rmrProc A.owner x E_x Rx hRx_own
      (fun r' hr' => (Finset.mem_filter.1 hr').2.2)).trans hrmr))

private def soloZPred {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (σ₀ : Schedule n) (L : Finset (Fin n)) (C : Config n R S V) (p q : Fin n) : Prop :=
  ∃ k : Nat, ∃ ev ∈ A.execTrace (A.execCfg A.initConfig (projSched (L ∪ {p}) σ₀)) (List.replicate k (.step p)),
    ∃ r' val, ev.op = .read r' val ∧ (A.owner r' = q ∨ ∃ tag, C.mem r' = (q, some tag))

private theorem execTrace_replicate_step_mono {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (C₀ : Config n R S V) (p : Fin n) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    ∀ ev ∈ A.execTrace C₀ (List.replicate k₁ (.step p)),
      ev ∈ A.execTrace C₀ (List.replicate k₂ (.step p)) := fun ev hev => by
  rw [show List.replicate k₂ (SchedAct.step p) = List.replicate k₁ (.step p) ++ List.replicate (k₂ - k₁) (.step p) from
    by rw [← List.replicate_add, Nat.add_sub_of_le hle], execTrace_append]
  exact List.mem_append_left _ hev

private theorem execTrace_replicate_step_proc {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (C₀ : Config n R S V) (p : Fin n) (k : Nat) :
    ∀ ev ∈ A.execTrace C₀ (List.replicate k (.step p)), ev.proc = p := fun ev hev => by
  obtain ⟨a, ha, hp⟩ := mem_execTrace_proc_mem hev; rw [List.eq_of_mem_replicate ha] at hp; exact hp

private theorem soloZ_card_le {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V) [DecidableEq V]
    {ℓ : Nat} {σ₀ : Schedule n} {P_r : Finset (Fin n)}
    (h_all_le : ∀ σ q, rmrProc A.owner q (A.execTrace A.initConfig σ) ≤ ℓ)
    {p : Fin n}
    (hno_cross : ∀ q ∈ P_r \ {p}, ∀ r' tag, (A.execCfg A.initConfig σ₀).mem r' = (q, some tag) → A.owner r' ≠ p) :
    ((P_r \ {p}).filter (fun q =>
      @decide (soloZPred A σ₀ (A.lostSet (A.execCfg A.initConfig σ₀)) (A.execCfg A.initConfig σ₀) p q)
        (Classical.propDecidable _))).card ≤ 2 * ℓ := by
  classical
  set C := A.execCfg A.initConfig σ₀; set L := A.lostSet C
  set σ_p := projSched (L ∪ {p}) σ₀; set C_p := A.execCfg A.initConfig σ_p; set E_p := A.execTrace A.initConfig σ_p
  let Z := (P_r \ {p}).filter (fun q => decide (soloZPred A σ₀ L C p q))
  have hZ_spec : ∀ q ∈ Z, soloZPred A σ₀ L C p q := fun q hq => by
    simp only [Z, Finset.mem_filter, decide_eq_true_eq] at hq; exact hq.2
  let kOf : Fin n → Nat := fun q => if hq : q ∈ Z then (hZ_spec q hq).choose else 0
  let K := Z.sup kOf; let E_K := A.execTrace C_p (List.replicate K (.step p))
  have hrmr_K : rmrProc A.owner p (E_p ++ E_K) ≤ ℓ := by
    rw [show E_p ++ E_K = A.execTrace A.initConfig (σ_p ++ List.replicate K (.step p)) by rw [execTrace_append]]
    exact h_all_le _ p
  refine readRef_card_le_2rmr A C hrmr_K
    (fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).2 (Finset.mem_singleton_self p))
    (fun q hq => hno_cross q (Finset.mem_filter.1 hq).1)
    fun q hq => by
      obtain ⟨ev, hev, r', val, hop, hrel⟩ := (hZ_spec q hq).choose_spec; have hqZ : q ∈ Z := hq
      have hev_K := execTrace_replicate_step_mono A C_p p
        ((Finset.le_sup (f := kOf) hq).trans' (by simp [kOf, hqZ])) ev hev
      exact ⟨ev, List.mem_append_right E_p hev_K, execTrace_replicate_step_proc A C_p p K ev hev_K, r', val, hop, hrel⟩

private theorem hasWriteToOwnedBeforeHalt_append_of_no_write {n R : Nat} {V : Type}
    (owner : Fin R → Fin n) (p q : Fin n) (E₁ E₂ : List (ExecEvent n R V))
    (hno : ∀ ev ∈ E₂, ev.proc = q → ∀ r v, ev.op = .write r v → owner r ≠ p) :
    hasWriteToOwnedBeforeHalt owner p q (E₁ ++ E₂) = true → hasWriteToOwnedBeforeHalt owner p q E₁ = true := by
  intro h; induction E₁ with
  | nil =>
      obtain ⟨ev, hev, hq, r, v, hop, hown⟩ := hasWriteToOwnedBeforeHalt_exists owner p q E₂ (by simpa using h)
      exact False.elim (hno ev hev hq r v hop hown)
  | cons e E₁ ih =>
      simp only [List.cons_append, hasWriteToOwnedBeforeHalt] at h ⊢
      by_cases hc : (e.proc == p && e.haltedAfter) = true; · simp [hc] at h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h ⊢
        exact h.elim Or.inl fun ht => Or.inr (ih ht)

private theorem solo_exec_agree_of_not_soloZ {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {a b : Fin n} (hne : a ≠ b)
    (haL : a ∉ A.lostSet (A.execCfg A.initConfig σ₀)) (hbL : b ∉ A.lostSet (A.execCfg A.initConfig σ₀))
    (htook_or_no : tookSharedStep a (A.execTrace A.initConfig σ₀) = true ∨
      ∀ ev ∈ A.execTrace A.initConfig σ₀, ev.proc ≠ a ∧ ev.proc ≠ b)
    (hnotZ : ¬ soloZPred A σ₀ (A.lostSet (A.execCfg A.initConfig σ₀)) (A.execCfg A.initConfig σ₀) a b) :
    let C := A.execCfg A.initConfig σ₀; let L := A.lostSet C
    let D := A.execCfg A.initConfig (projSched (L ∪ {a, b}) σ₀)
    let C_a := A.execCfg A.initConfig (projSched (L ∪ {a}) σ₀)
    let E_D := A.execTrace A.initConfig (projSched (L ∪ {a, b}) σ₀); ∀ k : Nat,
      ((A.execCfg D (List.replicate k (.step a))).proc a = (A.execCfg C_a (List.replicate k (.step a))).proc a ∧
        (A.execCfg D (List.replicate k (.step a))).aborted a = (A.execCfg C_a (List.replicate k (.step a))).aborted a ∧
        (A.execCfg D (List.replicate k (.step a))).writeSeq a =
          (A.execCfg C_a (List.replicate k (.step a))).writeSeq a) ∧
      (∀ r', (A.execCfg D (List.replicate k (.step a))).mem r' ≠ (A.execCfg C_a (List.replicate k (.step a))).mem r' →
        ∃ tag, C.mem r' = (b, some tag)) ∧
      (∀ q, inK A.owner a q (E_D ++ A.execTrace D (List.replicate k (.step a))) = true →
        q ∈ L ∨ inK A.owner a q E_D = true) := by
  intro C L D C_a E_D k; set σ_D := projSched (L ∪ {a, b}) σ₀; set σ_a := projSched (L ∪ {a}) σ₀
  have hsafe_D : A.SafeSched σ_D := claim21_proj_safe A hsafe Finset.subset_union_left
  obtain ⟨hTr_D, hPr_D, hLost_D⟩ := cor11_proj_safe A hsafe (Finset.subset_union_left : L ⊆ L ∪ {a, b})
  have hinter_a : projSched (L ∪ {a}) σ_D = σ_a := by
    dsimp only [σ_D, σ_a]; rw [projSched_inter, Finset.inter_eq_right.2
      (Finset.union_subset_union_right (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a {b})))]
  obtain ⟨_, hPr_a, _⟩ := cor11_proj_safe A hsafe (Finset.subset_union_left : L ⊆ L ∪ {a}); induction k with
  | zero =>
      refine ⟨⟨(hPr_D a (by simp)).1.trans (hPr_a a (by simp)).1.symm,
        (hPr_D a (by simp)).2.1.trans (hPr_a a (by simp)).2.1.symm,
        (hPr_D a (by simp)).2.2.trans (hPr_a a (by simp)).2.2.symm⟩,
        fun r' hne_mem => ?_, fun q hq => Or.inr (by simpa using hq)⟩
      by_contra hno_b; apply hne_mem
      have hlost_a : A.lostSet D ⊆ L ∪ {a} := by rw [hLost_D]; exact Finset.subset_union_left
      rw [show C_a = A.execCfg A.initConfig (projSched (L ∪ {a}) σ_D) by dsimp only [C_a]; rw [hinter_a]]
      refine (mem_eq_of_proj_safe_writer A hsafe_D hlost_a r' fun w tag hmw => ?_).symm
      rcases Finset.mem_union.1
          (proj_safe_mem_writer_in_set A hsafe rfl (Finset.subset_union_left : L ⊆ L ∪ {a, b}) hmw) with
        hwL | hwab
      · exact Finset.mem_union_left _ hwL
      · rcases Finset.mem_insert.1 hwab with rfl | hwb; · exact Finset.mem_union_right _ (by simp)
        · rw [Finset.mem_singleton.1 hwb] at hmw
          exact absurd ⟨tag, proj_safe_mem_unlost_eq A hsafe Finset.subset_union_left r' hmw hbL⟩ hno_b
  | succ k ih =>
      obtain ⟨⟨ih_proc, ih_ab, ih_ws⟩, ih_mem, ih_K⟩ := ih; have hrep_split : ∀ C₀ : Config n R S V,
          A.execCfg C₀ (List.replicate (k + 1) (.step a)) =
            A.stepCfg (A.execCfg C₀ (List.replicate k (.step a))) (.step a) :=
        fun C₀ => by rw [List.replicate_succ', execCfg_append, execCfg_cons, execCfg_nil]
      have hrep_tr : ∀ C₀ : Config n R S V, A.execTrace C₀ (List.replicate (k + 1) (.step a)) =
          A.execTrace C₀ (List.replicate k (.step a)) ++
            A.execTrace (A.execCfg C₀ (List.replicate k (.step a))) [.step a] :=
        fun C₀ => by rw [List.replicate_succ', execTrace_append]
      have step_K : ∀ (evD : ExecEvent n R V), evD.proc = a → (∀ r0 val0, evD.op = .read r0 val0 →
            A.owner r0 ≠ b ∧ ∀ q tag, q ∉ L → a ≠ q → val0 = (q, some tag) → False) →
          ∀ q, inK A.owner a q (E_D ++ A.execTrace D (List.replicate k (.step a)) ++ [evD]) = true →
            q ∈ L ∨ inK A.owner a q E_D = true :=
        fun evD hevp hnoR q hq => by
          by_cases hqL : q ∈ L; exact Or.inl hqL
          by_cases hqED : inK A.owner a q E_D = true; exact Or.inr hqED
          exfalso
          have hnk : inK A.owner a q (E_D ++ A.execTrace D (List.replicate k (.step a))) = false := by
            cases hk : inK A.owner a q (E_D ++ A.execTrace D (List.replicate k (.step a))); rfl
            exact (ih_K q hk).elim (absurd · hqL) (absurd · hqED)
          simp only [inK, Bool.or_eq_true] at hq; rcases hq with (hk1 | hk2) | hk3
          · have haq : a ≠ q := by simp only [inK1, Bool.and_eq_true, bne_iff_ne] at hk1; exact hk1.1
            rcases inK1_append_elim a q _ [evD] hk1 with h1 | ⟨ev, hev, _, r', tag, hop⟩
            · simp [inK, h1] at hnk
            · rw [List.mem_singleton.1 hev] at hop; exact (hnoR r' (q, some tag) hop).2 q tag hqL haq rfl
          · have haq : a ≠ q := by simp only [inK2, Bool.and_eq_true, bne_iff_ne] at hk2; exact hk2.1.1
            have hq_no_ev : ∀ e ∈ [evD], e.proc ≠ q := fun e he h => haq (hevp.symm.trans (List.mem_singleton.1 he ▸ h))
            rcases inK2_append_elim A.owner a q _ [evD] hq_no_ev hk2 with h2 | ⟨ev, hev, _, r', val, hop, hownq⟩
            · simp [inK, h2] at hnk
            · rw [List.mem_singleton.1 hev] at hop
              have hqtook : tookSharedStep q (E_D ++ A.execTrace D (List.replicate k (.step a))) = true := by
                simp only [inK2, Bool.and_eq_true] at hk2
                rw [← tookSharedStep_append_eq_of_no_proc q _ [evD] hq_no_ev]; exact hk2.1.2
              have hqin : q ∈ L ∪ {a, b} := by
                simp only [tookSharedStep, List.any_append, Bool.or_eq_true, List.any_eq_true,
                  Bool.and_eq_true, beq_iff_eq] at hqtook
                rcases hqtook with ⟨ev0, hev0, hqev, _⟩ | ⟨ev0, hev0, hqev, _⟩
                · obtain ⟨act, hact_m, hact_p⟩ := A.mem_execTrace_proc_mem hev0
                  rw [← hqev, hact_p]; simpa [projSched] using (List.mem_filter.1 hact_m).2
                · exact absurd ((execTrace_replicate_step_proc A D a k ev0 hev0).symm.trans hqev) haq
              have hqb : q = b := ((Finset.mem_union.1 hqin).resolve_left hqL |> Finset.mem_insert.1).elim
                (absurd ·.symm haq) Finset.mem_singleton.1
              exact (hnoR r' val hop).1 (hownq.trans hqb)
          · simp only [inK3, Bool.and_eq_true, bne_iff_ne] at hk3
            have hhw := hasWriteToOwnedBeforeHalt_append_of_no_write A.owner a q _ [evD]
              (fun e he hqp _ _ _ => False.elim (hk3.1.1 (hevp.symm.trans (List.mem_singleton.1 he ▸ hqp)))) hk3.2
            rcases htook_or_no with htook_a | hno_ab
            · have htook_ED : tookSharedStep a E_D = true := by
                dsimp only [E_D]; rw [← hTr_D, tookSharedStep_projTrace (by simp : a ∈ L ∪ {a, b})]; exact htook_a
              have hbad : inK3 A.owner a q (E_D ++ A.execTrace D (List.replicate k (.step a))) = true := by
                simp only [inK3, Bool.and_eq_true, bne_iff_ne, tookSharedStep, List.any_append, Bool.or_eq_true]
                exact ⟨⟨hk3.1.1, Or.inl htook_ED⟩, hhw⟩
              simp [inK, hbad] at hnk
            · obtain ⟨evw, hevw, hevq, _, _, _, _⟩ := hasWriteToOwnedBeforeHalt_exists A.owner a q _ hhw
              rcases List.mem_append.1 hevw with hw_ED | hw_rep
              · dsimp only [E_D] at hw_ED; rw [← hTr_D] at hw_ED
                have hmem_s := List.mem_filter.1 hw_ED
                have hq_in : q ∈ L ∪ {a, b} := by rw [← hevq]; simpa [projTrace] using hmem_s.2
                have hno := hno_ab evw hmem_s.1; rcases Finset.mem_union.1 hq_in with hql | hqab; · exact absurd hql hqL
                · exact (Finset.mem_insert.1 hqab).elim (fun ha => hno.1 (hevq.trans ha))
                    (fun hb => hno.2 (hevq.trans (Finset.mem_singleton.1 hb)))
              · exact absurd ((execTrace_replicate_step_proc A D a k evw hw_rep).symm.trans hevq) hk3.1.1
      cases hact : A.action a ((A.execCfg C_a (List.replicate k (.step a))).proc a) with
      | halted res =>
          have hactD : A.action a ((A.execCfg D (List.replicate k (.step a))).proc a) = .halted res := by
            rw [ih_proc, hact]
          have htr_D0 : A.execTrace (A.execCfg D (List.replicate k (.step a))) [.step a] = [] := by
            simp [execTrace, stepEvent, hactD]
          rw [hrep_split, hrep_split, hrep_tr, htr_D0, List.append_nil]; simp only [stepCfg, hactD, hact]
          exact ⟨⟨ih_proc, ih_ab, ih_ws⟩, ih_mem, ih_K⟩
      | write r0 pay nxt =>
          have hactD : A.action a ((A.execCfg D (List.replicate k (.step a))).proc a) = .write r0 pay nxt := by
            rw [ih_proc, hact]
          let evD : ExecEvent n R V := ⟨a,
            .write r0 (a, some ((A.execCfg D (List.replicate k (.step a))).writeSeq a, pay)),
            (A.action a nxt).isHalted⟩
          have htr_D1 : A.execTrace (A.execCfg D (List.replicate k (.step a))) [.step a] = [evD] := by
            simp [execTrace, stepEvent, hactD, evD]
          rw [hrep_split, hrep_split, hrep_tr, htr_D1, ← List.append_assoc, stepCfg, stepCfg, hactD, hact]
          refine ⟨⟨by simp, ih_ab, by simp [ih_ws]⟩, fun r' hne_r => ?_, step_K evD rfl (fun _ _ hop => by cases hop)⟩
          by_cases hr : r' = r0
          · subst hr; simp [ih_ws] at hne_r
          · simp only [Function.update_of_ne hr] at hne_r; exact ih_mem r' hne_r
      | read r0 cont =>
          have hactD : A.action a ((A.execCfg D (List.replicate k (.step a))).proc a) = .read r0 cont := by
            rw [ih_proc, hact]
          have hev_Ca : ⟨a, .read r0 ((A.execCfg C_a (List.replicate k (.step a))).mem r0),
              (A.action a (cont ((A.execCfg C_a (List.replicate k (.step a))).mem r0))).isHalted⟩ ∈
              A.execTrace C_a (List.replicate (k + 1) (.step a)) := by rw [hrep_tr]; simp [execTrace, stepEvent, hact]
          have hown_ne : A.owner r0 ≠ b := fun h => hnotZ ⟨k + 1, _, hev_Ca, r0, _, rfl, Or.inl h⟩
          have hmem_eq : (A.execCfg D (List.replicate k (.step a))).mem r0 =
              (A.execCfg C_a (List.replicate k (.step a))).mem r0 := by
            by_contra hne_r0; exact hnotZ ⟨k + 1, _, hev_Ca, r0, _, rfl, Or.inr (ih_mem r0 hne_r0)⟩
          let evD : ExecEvent n R V := ⟨a, .read r0 ((A.execCfg D (List.replicate k (.step a))).mem r0),
            (A.action a (cont ((A.execCfg D (List.replicate k (.step a))).mem r0))).isHalted⟩
          have htr_D1 : A.execTrace (A.execCfg D (List.replicate k (.step a))) [.step a] = [evD] := by
            simp [execTrace, stepEvent, hactD, evD]
          rw [hrep_split, hrep_split, hrep_tr, htr_D1, ← List.append_assoc]
          simp only [stepCfg, hactD, hact, hmem_eq, Function.update_self]
          refine ⟨⟨trivial, ih_ab, ih_ws⟩, ih_mem, step_K evD rfl fun r' val' hop => ?_⟩
          simp only [evD, ExecOp.read.injEq] at hop; refine ⟨hop.1 ▸ hown_ne, fun q tag hqL haq hval => ?_⟩
          have hlw : lastWriteVal A.owner r0
              (A.execTrace A.initConfig (σ_a ++ List.replicate k (.step a))) = (q, some tag) := by
            rw [lastWriteVal_execTrace, execCfg_append, ← hmem_eq, hop.2, hval]
          obtain ⟨_, _, w, hA, hE_eq, _⟩ := lastWriteVal_some_spec A.owner r0 _ hlw
          have hwm : ⟨w, .write r0 (q, some tag), hA⟩ ∈
              A.execTrace A.initConfig (σ_a ++ List.replicate k (.step a)) := by rw [hE_eq]; simp
          have hwp := execTrace_write_proc_eq A A.initConfig _ _ hwm r0 _ rfl
          obtain ⟨act, hact_m, hact_p⟩ := A.mem_execTrace_proc_mem hwm
          have hqin : q ∈ L ∪ {a} := by
            dsimp only at hwp hact_p; rw [← hwp, hact_p]
            exact (List.mem_append.1 hact_m).elim (fun h1 => by simpa [projSched] using (List.mem_filter.1 h1).2)
              fun h2 => by rw [(List.mem_replicate.1 h2).2]; simp [schedProc]
          exact (Finset.mem_union.1 hqin).elim hqL fun hqa => haq (Finset.mem_singleton.1 hqa).symm

private theorem stronglyBivalent_of_pair {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (hcor : A.AbortableLECorrect) {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {a b : Fin n} (hne : a ≠ b)
    (haL : a ∉ A.lostSet (A.execCfg A.initConfig σ₀)) (hbL : b ∉ A.lostSet (A.execCfg A.initConfig σ₀))
    (ha_unh : A.isHalted (A.execCfg A.initConfig σ₀) a = false)
    (hb_unh : A.isHalted (A.execCfg A.initConfig σ₀) b = false)
    (hnoAb_a : SchedAct.abort a ∉ σ₀) (hnoAb_b : SchedAct.abort b ∉ σ₀)
    (htook_or_no : (tookSharedStep a (A.execTrace A.initConfig σ₀) = true ∧
        tookSharedStep b (A.execTrace A.initConfig σ₀) = true) ∨
      ∀ ev ∈ A.execTrace A.initConfig σ₀, ev.proc ≠ a ∧ ev.proc ≠ b)
    {r : Fin R} (hwa : poisedWriteReg A (A.execCfg A.initConfig σ₀) a = some r)
    (hwb : poisedWriteReg A (A.execCfg A.initConfig σ₀) b = some r)
    (hnotZ_ab : ¬ soloZPred A σ₀ (A.lostSet (A.execCfg A.initConfig σ₀)) (A.execCfg A.initConfig σ₀) a b)
    (hnotZ_ba : ¬ soloZPred A σ₀ (A.lostSet (A.execCfg A.initConfig σ₀)) (A.execCfg A.initConfig σ₀) b a) :
    let L := A.lostSet (A.execCfg A.initConfig σ₀); let D := A.execCfg A.initConfig (projSched (L ∪ {a, b}) σ₀)
    let Da := A.stepCfg D (.step a); StronglyBivalent A Da a b ∧ A.Reachable Da ∧
      FairTermFrom A Da a b ∧ Da.aborted a = false ∧ Da.aborted b = false := by
  intro L D Da; set σ_D := projSched (L ∪ {a, b}) σ₀
  obtain ⟨hTr_D, hPr_D, hLost_D⟩ := cor11_proj_safe A hsafe (Finset.subset_union_left : L ⊆ L ∪ {a, b})
  have ha_unh_D : A.isHalted D a = false := by rw [isHalted, (hPr_D a (by simp)).1]; exact ha_unh
  have hb_unh_D : A.isHalted D b = false := by rw [isHalted, (hPr_D b (by simp)).1]; exact hb_unh
  have ha_ab_D : D.aborted a = false := by
    rw [(hPr_D a (by simp)).2.1]; exact Bool.eq_false_iff.2 fun h => hnoAb_a (aborted_in_sched_of_true A σ₀ a h)
  have hb_ab_D : D.aborted b = false := by
    rw [(hPr_D b (by simp)).2.1]; exact Bool.eq_false_iff.2 fun h => hnoAb_b (aborted_in_sched_of_true A σ₀ b h)
  have mk_wr : ∀ {x : Fin n}, x ∈ ({a, b} : Finset (Fin n)) → poisedWriteReg A (A.execCfg A.initConfig σ₀) x = some r →
      ∃ pay nxt, A.action x (D.proc x) = .write r pay nxt := fun {x} hx hwx => by
    rw [(hPr_D x (Finset.mem_union_right _ hx)).1]; simp only [poisedWriteReg] at hwx
    cases h : A.action x ((A.execCfg A.initConfig σ₀).proc x) <;> simp [h] at hwx; exact ⟨_, _, by rw [hwx]⟩
  obtain ⟨pa, na, ha_wr⟩ := mk_wr (by simp) hwa; obtain ⟨pb, nb, hb_wr⟩ := mk_wr (by simp) hwb
  have solo_win : ∀ {x y : Fin n}, x ≠ y → x ∉ L → y ∉ L →
      A.isHalted (A.execCfg A.initConfig (projSched (L ∪ {x, y}) σ₀)) x = false → SchedAct.abort x ∉ σ₀ →
      (tookSharedStep x (A.execTrace A.initConfig σ₀) = true ∨
        ∀ ev ∈ A.execTrace A.initConfig σ₀, ev.proc ≠ x ∧ ev.proc ≠ y) →
      ¬ soloZPred A σ₀ L (A.execCfg A.initConfig σ₀) x y →
      ∃ kx : Nat, 1 ≤ kx ∧ A.outcome (A.execCfg (A.execCfg A.initConfig (projSched (L ∪ {x, y}) σ₀))
        (List.replicate kx (.step x))) x = some .leader := fun {x y} hxy hxL hyL hx_unhD hnoAb_x htook_xy hnotZ => by
    set σ_xy := projSched (L ∪ {x, y}) σ₀; set Dxy := A.execCfg A.initConfig σ_xy
    have hsafe_xy : A.SafeSched σ_xy := claim21_proj_safe A hsafe Finset.subset_union_left
    obtain ⟨_, _, hLost_xy⟩ := cor11_proj_safe A hsafe (Finset.subset_union_left : L ⊆ L ∪ {x, y})
    obtain ⟨_, _, hLost_x⟩ := cor11_proj_safe A hsafe (Finset.subset_union_left : L ⊆ L ∪ {x})
    obtain ⟨kx, hkx⟩ := solo_halts_of_lost_complement A hcor.deadlockFree
      (fun act ha => by simpa [projSched] using (List.mem_filter.1 ha).2)
      (fun q hq => (lostSet_mem_halted A
        (show q ∈ A.lostSet (A.execCfg A.initConfig (projSched (L ∪ {x}) σ₀)) from hLost_x ▸ hq)).2)
    have hagree := solo_exec_agree_of_not_soloZ A hsafe hxy hxL hyL htook_xy hnotZ kx
    have hhal_D : A.isHalted (A.execCfg Dxy (List.replicate kx (.step x))) x = true := by
      unfold isHalted at hkx ⊢; rw [hagree.1.1]; exact hkx
    have hnoAb_Dx : SchedAct.abort x ∉ σ_xy ++ List.replicate kx (.step x) := fun hm =>
      (List.mem_append.1 hm).elim (fun h1 => hnoAb_x (List.mem_filter.1 h1).1)
        fun h2 => by cases (List.mem_replicate.1 h2).2
    have hwin := claim16_wins_starting_in_safe A hcor.safety hsafe_xy (hLost_xy ▸ hxL) hnoAb_Dx (fun q hq => by
        rw [execTrace_append] at hq; exact (hagree.2.2 q hq).elim (fun h1 => Or.inl (hLost_xy ▸ h1)) Or.inr)
      (by rw [execCfg_append]; exact hhal_D)
    have hpos : 1 ≤ kx := by
      rcases Nat.eq_zero_or_pos kx with rfl | hp; simp at hhal_D; rw [hhal_D] at hx_unhD; cases hx_unhD; exact hp
    exact ⟨kx, hpos, by rw [← execCfg_append]; exact hwin⟩
  obtain ⟨ka, hka_pos, hka_win⟩ :=
    solo_win hne haL hbL ha_unh_D hnoAb_a (htook_or_no.elim (fun h => Or.inl h.1) Or.inr) hnotZ_ab
  have hD_sym : projSched (L ∪ {b, a}) σ₀ = σ_D := by
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨kb, hkb_pos, hkb_win⟩ := solo_win hne.symm hbL haL (hD_sym ▸ hb_unh_D) hnoAb_b
    (htook_or_no.elim (fun h => Or.inl h.2) (fun h => Or.inr fun ev he => (h ev he).symm)) hnotZ_ba
  rw [hD_sym] at hkb_win
  have hDa_solo : ∃ ka', A.outcome (A.execCfg Da (List.replicate ka' (.step a))) a = some .leader := ⟨ka - 1, by
      rw [← execCfg_cons (σ := List.replicate (ka - 1) (.step a)), ← List.replicate_succ, Nat.sub_add_cancel hka_pos]
      exact hka_win⟩
  have hDb_ind : IndistOn A {b} Finset.univ (A.stepCfg Da (.step b)) (A.stepCfg D (.step b)) := by
    have hop_Da := A.stepCfg_other_proc D hne (.step a) rfl
    have hb_wr_Da : A.action b (Da.proc b) = .write r pb nb := (by rw [hop_Da.1, hb_wr])
    refine ⟨fun z hz => by rw [Finset.mem_singleton.1 hz]; exact ⟨by simp [stepCfg, hb_wr_Da, hb_wr],
      by simp only [stepCfg, hb_wr_Da, hb_wr]; exact hop_Da.2.1,
      by simp only [stepCfg, hb_wr_Da, hb_wr, Function.update_self]; rw [hop_Da.2.2]⟩,
      fun r' _ => by
        by_cases hr' : r' = r <;> [subst hr'; skip] <;> simp [stepCfg, Da, Function.update_of_ne, hne.symm, *]⟩
  have hDb_solo : ∃ kb', A.outcome (A.execCfg Da (List.replicate kb' (.step b))) b = some .leader := ⟨kb, by
    rw [(Nat.sub_add_cancel hkb_pos).symm, List.replicate_succ, execCfg_cons] at hkb_win ⊢
    have he := (indistOn_exec A hDb_ind (σ := List.replicate (kb - 1) (.step b))
      (fun c hc => by rw [(List.mem_replicate.1 hc).2]; simp [schedProc])).1 b (Finset.mem_singleton_self b)
    unfold outcome at hkb_win ⊢; rw [he.1]; exact hkb_win⟩
  have hf_D : FairTermFrom A D a b := fairTermFrom_of_proj A hcor.deadlockFree (fun act ha => by
      have hm := (List.mem_filter.1 ha).2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq] at hm ⊢
      tauto) (fun q hq => (lostSet_mem_halted A (hLost_D ▸ hq)).2)
  have hf_Da : FairTermFrom A Da a b :=
    fairTermFrom_exec A hf_D (τ := [.step a]) (fun c hc => by rw [List.mem_singleton.1 hc]; simp [schedProc])
  have halt_both : outcomeVectors A Da a b (.leader, .notLeader) ∧ outcomeVectors A Da a b (.notLeader, .leader) := by
    let f : Nat → SchedAct n := fun m => if m % 2 = 0 then .step a else .step b
    have hsf : SchedFair {a, b} f := ⟨fun m => by by_cases hm : m % 2 = 0 <;> simp [f, hm, schedProc], fun q hq m =>
      (Finset.mem_insert.1 hq).elim (· ▸ ⟨2 * m, Nat.le_mul_of_pos_left m (by decide), by simp [f]⟩)
        fun hqb => (Finset.mem_singleton.1 hqb) ▸ ⟨2 * m + 1, by omega, by simp [f, Nat.add_mod]⟩⟩
    have not_leader_of_other : ∀ (τ : Schedule n) (x y : Fin n), x ≠ y →
        A.outcome (A.execCfg Da τ) x = some .leader → A.isHalted (A.execCfg Da τ) y = true →
        A.outcome (A.execCfg Da τ) y = some .notLeader := fun τ x y hxy hx_win hy_hal => by
      cases hy_act : A.action y ((A.execCfg Da τ).proc y) with
      | read _ _ => simp [isHalted, RegAction.isHalted, hy_act] at hy_hal
      | write _ _ _ => simp [isHalted, RegAction.isHalted, hy_act] at hy_hal
      | halted res => cases res with
        | notLeader => simp [outcome, hy_act, RegAction.decision?]
        | leader =>
            have hax : ∀ z, A.outcome (A.execCfg Da τ) z = some .leader →
                A.outcome (A.execCfg A.initConfig (σ_D ++ [.step a] ++ τ)) z = some .leader :=
              fun z hz => by rwa [execCfg_append, execCfg_append, execCfg_cons, execCfg_nil]
            exact absurd (hcor.safety.won_unique _ x y
              (hax x hx_win) (hax y (by simp [outcome, hy_act, RegAction.decision?]))) hxy
    have mk_vec : ∀ {x y : Fin n}, x ≠ y → ∀ (τ₀ : Schedule n), OnlyStep a b τ₀ →
        A.outcome (A.execCfg Da τ₀) x = some .leader →
        (∀ f' : Nat → SchedAct n, SchedFair {a, b} f' →
          ∃ t, A.isHalted (A.execCfg Da (τ₀ ++ schedPrefix f' t)) y = true) →
        ∃ τ, OnlyStep a b τ ∧ A.outcome (A.execCfg Da τ) x = some .leader ∧
          A.outcome (A.execCfg Da τ) y = some .notLeader :=
      fun {x y} hxy τ₀ hτ₀ hw0 hy_hal => by
        obtain ⟨t, ht⟩ := hy_hal f hsf
        have hw : A.outcome (A.execCfg Da (τ₀ ++ schedPrefix f t)) x = some .leader := by
          rw [execCfg_append]
          exact (A.halted_preserved_exec _ x (outcome_halted A (by rw [hw0]; rfl)) _).2.2.2.2.trans hw0
        exact ⟨τ₀ ++ schedPrefix f t, fun c hc => (List.mem_append.1 hc).elim (hτ₀ c)
          fun h2 => by obtain ⟨j, _, rfl⟩ := mem_schedPrefix h2; by_cases hm : j % 2 = 0 <;> simp [f, hm],
          hw, not_leader_of_other _ _ _ hxy hw ht⟩
    obtain ⟨ka', hka'⟩ := hDa_solo; obtain ⟨kb', hkb'⟩ := hDb_solo
    exact ⟨mk_vec hne (List.replicate ka' (.step a)) (fun c hc => Or.inl (List.mem_replicate.1 hc).2) hka'
        (fun f' hf' => (hf_Da _ (fun c hc => by simp [(List.mem_replicate.1 hc).2, schedProc]) f' hf').2),
      let p2 := mk_vec hne.symm (List.replicate kb' (.step b)) (fun c hc => Or.inr (List.mem_replicate.1 hc).2) hkb'
        (fun f' hf' => (hf_Da _ (fun c hc => by simp [(List.mem_replicate.1 hc).2, schedProc]) f' hf').1)
      ⟨p2.choose, p2.choose_spec.1, p2.choose_spec.2.2, p2.choose_spec.2.1⟩⟩
  have hno_ll : ¬ outcomeVectors A Da a b (.leader, .leader) := fun ⟨τ, _, ha1, hb1⟩ =>
    hne (hcor.safety.won_unique (σ_D ++ [.step a] ++ τ) a b
      (by rw [execCfg_append, execCfg_append, execCfg_cons, execCfg_nil]; exact ha1)
      (by rw [execCfg_append, execCfg_append, execCfg_cons, execCfg_nil]; exact hb1))
  have hno_nl : ¬ outcomeVectors A Da a b (.notLeader, .notLeader) := by
    rintro ⟨τ, hτ, ha1, hb1⟩; let σ := σ_D ++ [.step a] ++ τ
    have htook_a_σ : tookSharedStep a (A.execTrace A.initConfig σ) = true := by
      dsimp only [σ]; rw [execTrace_append, execTrace_append]
      simp only [tookSharedStep, List.any_append, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      have hstep_a : A.stepEvent D (.step a) =
          some ⟨a, .write r (a, some (D.writeSeq a, pa)), (A.action a na).isHalted⟩ := by
        simp [stepEvent, ha_wr]
      exact Or.inl (Or.inr ⟨_, (by
        change _ ∈ A.execTrace D [.step a]; rw [execTrace, hstep_a]; exact List.mem_cons_self), rfl, rfl⟩)
    have hall : ∀ p, tookSharedStep p (A.execTrace A.initConfig σ) = true →
        A.outcome (A.execCfg A.initConfig σ) p = some .notLeader := fun p hp => by
      simp only [tookSharedStep, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨ev, hev, hpeq, _⟩ := hp; obtain ⟨act, hact_m, hact_p⟩ := A.mem_execTrace_proc_mem hev
      have hmem_lab : p ∈ L ∪ {a, b} := by
        rw [← hpeq, hact_p]; rcases List.mem_append.1 hact_m with h1 | h2
        · exact (List.mem_append.1 h1).elim (fun h11 => by simpa [projSched] using (List.mem_filter.1 h11).2)
            fun h12 => by rw [List.mem_singleton.1 h12]; simp [schedProc]
        · rcases hτ act h2 with rfl | rfl <;> simp [schedProc]
      rcases Finset.mem_union.1 hmem_lab with hpL | hpab
      · obtain ⟨hoL, hhL⟩ := lostSet_mem_halted A (show p ∈ A.lostSet D from hLost_D ▸ hpL)
        have ho_fin := (A.halted_preserved_exec D p hhL (.step a :: τ)).2.2.2.2.trans hoL
        rwa [show A.execCfg A.initConfig σ = A.execCfg D (.step a :: τ) from
          by simp only [σ, D, σ_D, execCfg_append, execCfg_cons, execCfg_nil]]
      · rcases Finset.mem_insert.1 hpab with rfl | hpb <;>
          [skip; rw [Finset.mem_singleton.1 hpb]] <;>
          rw [execCfg_append, execCfg_append, execCfg_cons, execCfg_nil] <;> assumption
    have hab := hcor.safety.no_all_lost_unaborted σ ⟨a, htook_a_σ⟩ hall a htook_a_σ
    dsimp only [σ] at hab; rcases List.mem_append.1 hab with h1 | h2
    · exact (List.mem_append.1 h1).elim (fun h11 => hnoAb_a (List.mem_filter.1 h11).1)
        fun h12 => by cases List.mem_singleton.1 h12
    · rcases hτ (.abort a) h2 with h | h <;> cases h
  exact ⟨⟨⟨halt_both.1, halt_both.2, hno_ll, hno_nl⟩, hDa_solo, hDb_solo⟩,
    ⟨σ_D ++ [.step a], by rw [execCfg_append, execCfg_cons, execCfg_nil]⟩,
    hf_Da, by cases h : A.action a (D.proc a) <;> simp [Da, stepCfg, h, ha_ab_D],
    by cases h : A.action a (D.proc a) <;> simp [Da, stepCfg, h, hb_ab_D]⟩

private theorem execCfg_agree_on_reads {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (a b : Fin n) (B_set : Finset (Fin n)) (C_ref : Config n R S V) (τ : Schedule n)
    (hτ : ∀ act ∈ τ, act = .step a ∨ act = .step b ∨ act = .abort a ∨ act = .abort b) :
    ∀ (D₁ D₂ : Config n R S V),
      (D₁.proc a = D₂.proc a ∧ D₁.proc b = D₂.proc b) → (D₁.aborted a = D₂.aborted a ∧ D₁.aborted b = D₂.aborted b) →
      (D₁.writeSeq a = D₂.writeSeq a ∧ D₁.writeSeq b = D₂.writeSeq b) →
      (∀ r', D₁.mem r' ≠ D₂.mem r' → ∃ w ∈ B_set, ∃ tag, C_ref.mem r' = (w, some tag)) →
      (∀ ev ∈ A.execTrace D₁ τ, ∀ r' val, ev.op = .read r' val → ∀ w ∈ B_set, ¬ ∃ tag, C_ref.mem r' = (w, some tag)) →
      ((A.execCfg D₁ τ).proc a = (A.execCfg D₂ τ).proc a ∧ (A.execCfg D₁ τ).proc b = (A.execCfg D₂ τ).proc b) ∧
      ((A.execCfg D₁ τ).aborted a = (A.execCfg D₂ τ).aborted a ∧
        (A.execCfg D₁ τ).aborted b = (A.execCfg D₂ τ).aborted b) ∧
      ((A.execCfg D₁ τ).writeSeq a = (A.execCfg D₂ τ).writeSeq a ∧
        (A.execCfg D₁ τ).writeSeq b = (A.execCfg D₂ τ).writeSeq b) ∧
      (∀ r', (A.execCfg D₁ τ).mem r' ≠ (A.execCfg D₂ τ).mem r' → ∃ w ∈ B_set, ∃ tag, C_ref.mem r' = (w, some tag)) ∧
      A.execTrace D₁ τ = A.execTrace D₂ τ := by
  induction τ with
  | nil => intro D₁ D₂ hp ha hw hm _; exact ⟨hp, ha, hw, hm, rfl⟩
  | cons act τ ih =>
      intro D₁ D₂ ⟨hpa, hpb⟩ ⟨haa, hab⟩ ⟨hwa, hwb⟩ hmem hnoRead
      have hτ' : ∀ c ∈ τ, c = .step a ∨ c = .step b ∨ c = .abort a ∨ c = .abort b :=
        fun c hc => hτ c (List.mem_cons_of_mem _ hc)
      have mk_other : ∀ (act0 : SchedAct n) {x : Fin n}, schedProc act0 = x →
          ((A.stepCfg D₁ act0).proc x = (A.stepCfg D₂ act0).proc x ∧
            (A.stepCfg D₁ act0).aborted x = (A.stepCfg D₂ act0).aborted x ∧
            (A.stepCfg D₁ act0).writeSeq x = (A.stepCfg D₂ act0).writeSeq x) →
          ((A.stepCfg D₁ act0).proc a = (A.stepCfg D₂ act0).proc a ∧
            (A.stepCfg D₁ act0).proc b = (A.stepCfg D₂ act0).proc b) ∧
          ((A.stepCfg D₁ act0).aborted a = (A.stepCfg D₂ act0).aborted a ∧
            (A.stepCfg D₁ act0).aborted b = (A.stepCfg D₂ act0).aborted b) ∧
          ((A.stepCfg D₁ act0).writeSeq a = (A.stepCfg D₂ act0).writeSeq a ∧
            (A.stepCfg D₁ act0).writeSeq b = (A.stepCfg D₂ act0).writeSeq b) :=
        fun act0 {x} hsp hs => by
          have one : ∀ y, (y = a ∨ y = b) → (A.stepCfg D₁ act0).proc y = (A.stepCfg D₂ act0).proc y ∧
              (A.stepCfg D₁ act0).aborted y = (A.stepCfg D₂ act0).aborted y ∧
              (A.stepCfg D₁ act0).writeSeq y = (A.stepCfg D₂ act0).writeSeq y := fun y hy => by
            by_cases h : y = x; · exact h ▸ hs
            · have o1 := A.stepCfg_other_proc D₁ (Ne.symm h) act0 hsp
              have o2 := A.stepCfg_other_proc D₂ (Ne.symm h) act0 hsp; rcases hy with rfl | rfl
              · exact ⟨o1.1.trans (hpa.trans o2.1.symm), o1.2.1.trans (haa.trans o2.2.1.symm),
                  o1.2.2.trans (hwa.trans o2.2.2.symm)⟩
              · exact ⟨o1.1.trans (hpb.trans o2.1.symm), o1.2.1.trans (hab.trans o2.2.1.symm),
                  o1.2.2.trans (hwb.trans o2.2.2.symm)⟩
          have ea := one a (Or.inl rfl); have eb := one b (Or.inr rfl)
          exact ⟨⟨ea.1, eb.1⟩, ⟨ea.2.1, eb.2.1⟩, ⟨ea.2.2, eb.2.2⟩⟩
      obtain ⟨x, hx, hact'⟩ : ∃ x, (x = a ∨ x = b) ∧ (act = .step x ∨ act = .abort x) := by
        rcases hτ act List.mem_cons_self with h | h | h | h <;> [exact ⟨a, Or.inl rfl, Or.inl h⟩;
          exact ⟨b, Or.inr rfl, Or.inl h⟩; exact ⟨a, Or.inl rfl, Or.inr h⟩; exact ⟨b, Or.inr rfl, Or.inr h⟩]
      have hpx : D₁.proc x = D₂.proc x := hx.elim (· ▸ hpa) (· ▸ hpb)
      have hax : D₁.aborted x = D₂.aborted x := hx.elim (· ▸ haa) (· ▸ hab)
      have hwx : D₁.writeSeq x = D₂.writeSeq x := hx.elim (· ▸ hwa) (· ▸ hwb); have ⟨hp1, ha1, hw1, hm1, hsev1, hnr1⟩ :
          ((A.stepCfg D₁ act).proc a = (A.stepCfg D₂ act).proc a ∧
            (A.stepCfg D₁ act).proc b = (A.stepCfg D₂ act).proc b) ∧
          ((A.stepCfg D₁ act).aborted a = (A.stepCfg D₂ act).aborted a ∧
            (A.stepCfg D₁ act).aborted b = (A.stepCfg D₂ act).aborted b) ∧
          ((A.stepCfg D₁ act).writeSeq a = (A.stepCfg D₂ act).writeSeq a ∧
            (A.stepCfg D₁ act).writeSeq b = (A.stepCfg D₂ act).writeSeq b) ∧
          (∀ r', (A.stepCfg D₁ act).mem r' ≠ (A.stepCfg D₂ act).mem r' →
            ∃ w ∈ B_set, ∃ tag, C_ref.mem r' = (w, some tag)) ∧
          A.stepEvent D₁ act = A.stepEvent D₂ act ∧
          (∀ ev ∈ A.execTrace (A.stepCfg D₁ act) τ, ∀ r' val, ev.op = .read r' val →
            ∀ w ∈ B_set, ¬ ∃ tag, C_ref.mem r' = (w, some tag)) := by
        rcases hact' with rfl | rfl
        · cases hstep : A.action x (D₁.proc x) with
          | halted res =>
              have hstep2 : A.action x (D₂.proc x) = .halted res := (by rw [← hpx, hstep])
              exact ⟨⟨by simp [stepCfg, hstep, hstep2, hpa], by simp [stepCfg, hstep, hstep2, hpb]⟩,
                ⟨by simp [stepCfg, hstep, hstep2, haa], by simp [stepCfg, hstep, hstep2, hab]⟩,
                ⟨by simp [stepCfg, hstep, hstep2, hwa], by simp [stepCfg, hstep, hstep2, hwb]⟩,
                fun r' hr => hmem r' (by simpa [stepCfg, hstep, hstep2] using hr),
                by simp [stepEvent, hstep, hstep2],
                fun ev hev => hnoRead ev (by simp [execTrace, stepEvent, hstep]; exact hev)⟩
          | write r0 pay nxt =>
              have hstep2 : A.action x (D₂.proc x) = .write r0 pay nxt := (by rw [← hpx, hstep])
              let ev0 : ExecEvent n R V := ⟨x, .write r0 (x, some (D₁.writeSeq x, pay)), (A.action x nxt).isHalted⟩
              have hev0 : A.stepEvent D₁ (.step x) = some ev0 := (by simp [stepEvent, hstep, ev0])
              obtain ⟨hp', ha', hw'⟩ := mk_other (.step x) rfl (by simp [stepCfg, schedProc, hstep, hstep2, hax, hwx])
              exact ⟨hp', ha', hw', fun r' hr => by
                by_cases hr0 : r' = r0
                · subst hr0; simp [stepCfg, hstep, hstep2, hwx] at hr
                · exact hmem r' (by simpa [stepCfg, hstep, hstep2, Function.update_of_ne hr0] using hr),
                by simp [stepEvent, hstep, hstep2, hwx],
                fun ev hev => hnoRead ev (by simp only [execTrace, hev0]; exact List.mem_cons_of_mem _ hev)⟩
          | read r0 cont =>
              have hstep2 : A.action x (D₂.proc x) = .read r0 cont := (by rw [← hpx, hstep])
              let ev0 : ExecEvent n R V := ⟨x, .read r0 (D₁.mem r0), (A.action x (cont (D₁.mem r0))).isHalted⟩
              have hev0 : A.stepEvent D₁ (.step x) = some ev0 := (by simp [stepEvent, hstep, ev0])
              have hmem_r0 : D₁.mem r0 = D₂.mem r0 := by
                by_contra hne_r0; obtain ⟨w, hwB, tag, hcm⟩ := hmem r0 hne_r0
                exact hnoRead ev0 (by simp [execTrace, hev0]) r0 (D₁.mem r0) rfl w hwB ⟨tag, hcm⟩
              obtain ⟨hp', ha', hw'⟩ :=
                mk_other (.step x) rfl (by simp [stepCfg, schedProc, hstep, hstep2, hmem_r0, hax, hwx])
              exact ⟨hp', ha', hw', fun r' hr => hmem r' (by simpa [stepCfg, hstep, hstep2] using hr),
                by simp [stepEvent, hstep, hstep2, hmem_r0],
                fun ev hev => hnoRead ev (by simp only [execTrace, hev0]; exact List.mem_cons_of_mem _ hev)⟩
        · have hmem' : ∀ r', (A.stepCfg D₁ (.abort x)).mem r' ≠ (A.stepCfg D₂ (.abort x)).mem r' →
              ∃ w ∈ B_set, ∃ tag, C_ref.mem r' = (w, some tag) := fun r' hr => by
            have hm_eq : ∀ D : Config n R S V, (A.stepCfg D (.abort x)).mem r' = D.mem r' := fun D => by
              by_cases c : (!D.aborted x && !(A.action x (D.proc x)).isHalted) = true <;> simp [stepCfg, c]
            rw [hm_eq D₁, hm_eq D₂] at hr; exact hmem r' hr
          obtain ⟨hp', ha', hw'⟩ := mk_other (.abort x) rfl (by
            simp only [stepCfg, schedProc, hpx, hax]; split_ifs <;> simp [Function.update_self, hwx, hpx, hax])
          exact ⟨hp', ha', hw', hmem', by simp [stepEvent, hpx, hax], fun ev hev => by
            cases hs : A.stepEvent D₁ (.abort x) with
            | none => exact hnoRead ev (by simp only [execTrace, hs]; exact hev)
            | some _ => exact hnoRead ev (by simp only [execTrace, hs]; exact List.mem_cons_of_mem _ hev)⟩
      obtain ⟨ihp, iha, ihw, ihm, ihtr⟩ := ih hτ' (A.stepCfg D₁ act) (A.stepCfg D₂ act) hp1 ha1 hw1 hm1 hnr1
      refine ⟨ihp, iha, ihw, ihm, ?_⟩; simp only [execTrace, hsev1]; cases A.stepEvent D₂ act <;> simp [ihtr]

private theorem stepHiddenRemote_foldl_ne_overwritten_of_in_L {n R : Nat} {V : Type}
    (L : Finset (Fin n)) (p : Fin n) (r : Fin R) (E : List (ExecEvent n R V))
    (st : HiddenRemoteState) (hne : st ≠ .overwritten) (hin : ∀ ev ∈ E, ev.proc ≠ p ∧ ev.proc ∈ L) :
    E.foldl (stepHiddenRemote L p r) st ≠ .overwritten := by
  induction E generalizing st with
  | nil => exact hne
  | cons ev E ih =>
      refine ih _ ?_ (fun e he => hin e (List.mem_cons_of_mem _ he)); obtain ⟨hp, hL⟩ := hin ev List.mem_cons_self
      cases hop : ev.op with
      | abort => simp [stepHiddenRemote, hop, hne]
      | read r' _ => by_cases hr' : r' = r <;> simp [stepHiddenRemote, hop, hr', beq_false_of_ne hp, hne]
      | write r' _ =>
          by_cases hr' : r' = r
          · simp [stepHiddenRemote, hop, hr', beq_false_of_ne hp, hL]
          · simp [stepHiddenRemote, hop, beq_false_of_ne hr', hne]

private theorem execTrace_read_last_mem_eq_or_in {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (a b : Fin n) (C₀ : Config n R S V) (τ : Schedule n) (hτ : ∀ act ∈ τ, schedProc act ∈ ({a, b} : Finset (Fin n)))
    {ev : ExecEvent n R V} (hev : ev ∈ A.execTrace C₀ τ) {r' : Fin R} {q : Fin n} {tag : Nat × V}
    (hop : ev.op = .read r' (q, some tag)) (hqa : q ≠ a) (hqb : q ≠ b) : C₀.mem r' = (q, some tag) := by
  induction τ generalizing C₀ with
  | nil => cases hev
  | cons act τ ih =>
      have hp_ab := hτ act List.mem_cons_self
      have hno_wr : (A.stepCfg C₀ act).mem r' = (q, some tag) → C₀.mem r' = (q, some tag) := fun hm => by
        cases act with
        | abort x =>
            by_cases c : (!C₀.aborted x && !(A.action x (C₀.proc x)).isHalted) = true <;> simpa [stepCfg, c] using hm
        | step x =>
            simp only [schedProc, Finset.mem_insert, Finset.mem_singleton] at hp_ab
            cases hact : A.action x (C₀.proc x) with
            | halted _ => simpa [stepCfg, hact] using hm
            | read _ _ => simpa [stepCfg, hact] using hm
            | write rw _ _ =>
                by_cases hrw : r' = rw
                · subst hrw; simp only [stepCfg, hact, Function.update_self, Prod.mk.injEq] at hm
                  rcases hp_ab with rfl | rfl <;> [exact absurd hm.1.symm hqa; exact absurd hm.1.symm hqb]
                · simpa [stepCfg, hact, Function.update_of_ne hrw] using hm
      simp only [execTrace] at hev; cases hs : A.stepEvent C₀ act with
      | none => rw [hs] at hev; exact hno_wr (ih (A.stepCfg C₀ act) (fun c hc => hτ c (List.mem_cons_of_mem _ hc)) hev)
      | some ev0 =>
          rw [hs] at hev; rcases List.mem_cons.1 hev with rfl | htl
          · cases act with
            | step x =>
                simp only [stepEvent] at hs; cases hact : A.action x (C₀.proc x) with
                | halted _ => simp [hact] at hs
                | read _ _ =>
                    simp only [hact, Option.some.injEq] at hs; rw [← hs] at hop
                    simp only [ExecOp.read.injEq] at hop; exact hop.1 ▸ hop.2
                | write _ _ _ => simp [hact] at hs; rw [← hs] at hop; cases hop
            | abort x =>
                simp only [stepEvent] at hs; split_ifs at hs
                simp only [Option.some.injEq] at hs; rw [← hs] at hop; cases hop
          · exact hno_wr (ih (A.stepCfg C₀ act) (fun c hc => hτ c (List.mem_cons_of_mem _ hc)) htl)

private theorem mem_lostSet_of_exec_eq {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {C₁ C₂ : Config n R S V} {τ : Schedule n} {p : Fin n} (heq : C₂ = A.execCfg C₁ τ)
    (hp : p ∈ A.lostSet C₁) : p ∈ A.lostSet C₂ := by
  rw [heq]; exact Finset.mem_of_subset (A.lostSet_subset_exec C₁ τ) hp

private theorem claim26_lost_ext {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    (hc : A.AbortableLECorrect) {σ_pre σ_wr lam : Schedule n} {L P_rem : Finset (Fin n)} {a b : Fin n}
    (hsafe_pre : A.SafeSched σ_pre) (hLost_pre : A.lostSet (A.execCfg A.initConfig σ_pre) = L)
    (hdisj_Prem : Disjoint P_rem L) (hnoAb_pre : ∀ p ∈ P_rem, SchedAct.abort p ∉ σ_pre)
    (hwr_step : ∀ act ∈ σ_wr, ∃ x ∈ P_rem, act = .step x)
    (hwr_other : ∀ {q}, q ∉ P_rem →
      (A.execCfg (A.execCfg A.initConfig σ_pre) σ_wr).proc q = (A.execCfg A.initConfig σ_pre).proc q)
    (hK_mid : ∀ p q, inK A.owner p q
        (A.execTrace A.initConfig σ_pre ++ A.execTrace (A.execCfg A.initConfig σ_pre) σ_wr) = true →
      q ∈ L ∨ inK A.owner p q (A.execTrace A.initConfig σ_pre) = true)
    (hlam_sub : ∀ act ∈ lam, schedProc act ∈ ({a, b} : Finset (Fin n)))
    (ha_lose : A.outcome (A.execCfg A.initConfig (σ_pre ++ σ_wr ++ [.step a] ++ lam)) a = some .notLeader)
    (hb_lose : A.outcome (A.execCfg A.initConfig (σ_pre ++ σ_wr ++ [.step a] ++ lam)) b = some .notLeader) :
    let C_pre := A.execCfg A.initConfig σ_pre; let C_wr := A.execCfg C_pre σ_wr
    let C' := A.execCfg A.initConfig (σ_pre ++ σ_wr ++ [.step a] ++ lam)
    A.lostSet C_wr = L ∧ (∀ {q : Fin n}, q ∉ ({a, b} : Finset (Fin n)) → C'.proc q = C_wr.proc q) ∧
      A.lostSet C' = L ∪ {a, b} := by
  intro C_pre C_wr C'
  have hLost_wr : A.lostSet C_wr = L := by
    ext p
    refine ⟨fun hp => ?_, fun hp => by
      rw [← hLost_pre] at hp; exact Finset.mem_of_subset (A.lostSet_subset_exec C_pre σ_wr) hp⟩
    by_cases hpPr : p ∈ P_rem
    · exfalso
      have hnoAb_p : SchedAct.abort p ∉ σ_pre ++ σ_wr := fun h =>
        (List.mem_append.1 h).elim (hnoAb_pre p hpPr)
          fun h2 => by obtain ⟨_, _, hc'⟩ := hwr_step (.abort p) h2; cases hc'
      have hwin := claim16_wins_starting_in_safe A hc.safety hsafe_pre
        (hLost_pre ▸ Finset.disjoint_left.1 hdisj_Prem hpPr) hnoAb_p
        (fun q hq => by
          rw [execTrace_append] at hq; exact (hK_mid p q hq).elim (fun hl => Or.inl (hLost_pre ▸ hl)) Or.inr)
        (by rw [execCfg_append]; exact (lostSet_mem_halted A hp).2)
      rw [execCfg_append] at hwin; have hp_o := (lostSet_mem_halted A hp).1
      change A.outcome C_wr p = some .leader at hwin; rw [hwin] at hp_o; cases hp_o
    · rw [← hLost_pre]
      simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, outcome, C_wr, C_pre] at hp ⊢
      rwa [hwr_other hpPr] at hp
  have hC'_wr : C' = A.execCfg C_wr ([.step a] ++ lam) := (by simp only [C', C_wr, C_pre, execCfg_append])
  have hc'_other : ∀ {q : Fin n}, q ∉ ({a, b} : Finset (Fin n)) → C'.proc q = C_wr.proc q := fun {q} hq => by
    rw [hC'_wr]; exact (execCfg_other_eq A C_wr ([.step a] ++ lam) (q := q) fun act ha heq =>
      (List.mem_append.1 ha).elim
        (fun h1 => by rw [List.mem_singleton.1 h1] at heq; exact hq (heq ▸ Finset.mem_insert_self a {b}))
        fun h2 => hq (heq ▸ hlam_sub act h2)).1
  have hLost_fin : A.lostSet C' = L ∪ {a, b} := by
    ext p
    refine ⟨fun hp => if hpab : p ∈ ({a, b} : Finset (Fin n)) then Finset.mem_union_right _ hpab else
      Finset.mem_union_left _ (by
        rw [← hLost_wr]; simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, outcome] at hp ⊢
        rwa [hc'_other hpab] at hp),
      fun hp => (Finset.mem_union.1 hp).elim
        (fun hpL => by rw [← hLost_wr] at hpL; exact mem_lostSet_of_exec_eq A hC'_wr hpL)
        fun hpab => by
          simp only [lostSet, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
          exact (Finset.mem_insert.1 hpab).elim (· ▸ ha_lose) fun hpb => Finset.mem_singleton.1 hpb ▸ hb_lose⟩
  exact ⟨hLost_wr, hc'_other, hLost_fin⟩

private theorem claim26_hidden_of_pre {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    {σ_pre : Schedule n} {L P_rem : Finset (Fin n)} {a b p : Fin n} {r : Fin R}
    (hsafe_pre : A.SafeSched σ_pre) (hLost_pre : A.lostSet (A.execCfg A.initConfig σ_pre) = L)
    (hp_nL : p ∉ L) (hp_nab : p ∉ ({a, b} : Finset (Fin n))) (hown_ne_r : A.owner r ≠ p)
    {E_wr E_lamD E' : List (ExecEvent n R V)} {ev_a : ExecEvent n R V}
    (hwr_events : ∀ ev ∈ E_wr, ev.proc ∈ P_rem ∧ ∃ v, ev.op = .write r v)
    (heva_proc : ev_a.proc = a) (heva_wr : ∃ v, ev_a.op = .write r v)
    (hlam_ev_ab : ∀ ev ∈ [ev_a] ++ E_lamD, ev.proc ∈ ({a, b} : Finset (Fin n)))
    (hE' : E' = (A.execTrace A.initConfig σ_pre ++ E_wr) ++ ([ev_a] ++ E_lamD))
    (hp_took_pre : tookSharedStep p (A.execTrace A.initConfig σ_pre) = true) :
    isHidden A.owner (L ∪ {a, b}) p E' = true := by
  set E_pre := A.execTrace A.initConfig σ_pre
  have hp_no_end : ∀ ev ∈ [ev_a] ++ E_lamD, ev.proc ≠ p := fun ev hev heq => hp_nab (heq ▸ hlam_ev_ab ev hev)
  have hhid_pre := isHidden_of_safe_took hsafe_pre (show p ∉ A.lostSet (A.execCfg A.initConfig σ_pre) by
    rw [hLost_pre]; exact hp_nL) hp_took_pre
  rw [hLost_pre] at hhid_pre; simp only [isHidden, List.all_eq_true] at hhid_pre ⊢
  intro r' hr'; have hr'_pre := hhid_pre r' hr'; rw [hE']; by_cases hown : A.owner r' = p
  · have hr'_ne : r' ≠ r := fun h => hown_ne_r (h ▸ hown)
    simp only [isHiddenAt, beq_iff_eq.2 hown, ↓reduceIte, List.all_eq_true] at hr'_pre ⊢
    intro ev hev; rcases List.mem_append.1 hev with h1 | h2
    · rcases List.mem_append.1 h1 with h11 | h12
      · have hok := hr'_pre ev h11
        cases hop : ev.op with
        | abort => simp | read _ _ => simp
        | write _ _ =>
            simp only [hop, Bool.not_and, Bool.not_eq_true', Bool.or_eq_true, Bool.not_eq_false',
              decide_eq_true_eq] at hok ⊢
            rcases hok with (h | h) | h <;>
              [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr (Finset.mem_union_left _ h)]
      · obtain ⟨_, _, hop⟩ := hwr_events ev h12; simp [hop, beq_false_of_ne hr'_ne.symm]
    · cases hop : ev.op with
      | abort => simp | read _ _ => simp
      | write _ _ =>
          simp only [Bool.not_and, Bool.not_eq_true', Bool.or_eq_true, Bool.not_eq_false', decide_eq_true_eq]
          exact Or.inr (Finset.mem_union_right _ (hlam_ev_ab ev h2))
  · simp only [isHiddenAt, beq_false_of_ne hown, Bool.false_eq_true, ↓reduceIte,
      hiddenRemoteAux, bne_iff_ne] at hr'_pre ⊢
    rw [← List.append_assoc, List.foldl_append, List.foldl_append, List.foldl_append]; by_cases hr'r : r' = r
    · obtain ⟨va, heva_op⟩ := heva_wr
      have ha_cl : stepHiddenRemote (L ∪ {a, b}) p r'
          (E_wr.foldl (stepHiddenRemote (L ∪ {a, b}) p r')
            (E_pre.foldl (stepHiddenRemote (L ∪ {a, b}) p r') .clean)) ev_a = .clean := by
        simp [stepHiddenRemote, heva_op, heva_proc, hr'r,
          beq_false_of_ne (fun h : a = p => hp_nab (h.symm ▸ Finset.mem_insert_self a {b}))]
      rw [List.foldl_cons, List.foldl_nil, ha_cl, stepHiddenRemote_foldl_eq_clean_of_no_access
        (L ∪ {a, b}) p r' E_lamD (fun ev hev hpeq _ => hp_no_end ev (List.mem_cons_of_mem _ hev) hpeq)]
      intro h; cases h
    · have h1 : E_pre.foldl (stepHiddenRemote (L ∪ {a, b}) p r') .clean ≠ .overwritten := fun h => hr'_pre
        ((hiddenRemote_L_mono (Finset.subset_union_left : L ⊆ L ∪ {a, b}) p r' E_pre .clean .clean
          ⟨(fun h0 => by cases h0), (fun h0 => by cases h0)⟩).1 h)
      have hwr_id := stepHiddenRemote_foldl_eq_of_write_ne (L ∪ {a, b}) p r' E_wr
        (fun e he => ⟨r, (hwr_events e he).2.choose, (hwr_events e he).2.choose_spec, Ne.symm hr'r⟩)
        (E_pre.foldl (stepHiddenRemote (L ∪ {a, b}) p r') .clean)
      obtain ⟨va, heva_op⟩ := heva_wr; have ha_id : stepHiddenRemote (L ∪ {a, b}) p r'
          (E_pre.foldl (stepHiddenRemote (L ∪ {a, b}) p r') .clean) ev_a =
          E_pre.foldl (stepHiddenRemote (L ∪ {a, b}) p r') .clean := by
        simp [stepHiddenRemote, heva_op, beq_false_of_ne (Ne.symm hr'r)]
      rw [hwr_id, List.foldl_cons, ha_id]
      exact stepHiddenRemote_foldl_ne_overwritten_of_in_L (L ∪ {a, b}) p r' E_lamD _ h1
        (fun ev hev => ⟨fun h => hp_nab (h ▸ hlam_ev_ab ev (List.mem_cons_of_mem _ hev)),
          Finset.mem_union_right _ (hlam_ev_ab ev (List.mem_cons_of_mem _ hev))⟩)

private theorem claim26_hidden_of_prem {n R : Nat} {V : Type} (owner : Fin R → Fin n)
    {L P_rem : Finset (Fin n)} {a b p : Fin n} {r : Fin R}
    (hp_nab : p ∉ ({a, b} : Finset (Fin n))) (hown_ne_r : owner r ≠ p)
    {E_pre E_wr E_lamD E' : List (ExecEvent n R V)} {ev_a : ExecEvent n R V}
    (hp_no_pre : ∀ ev ∈ E_pre, ev.proc ≠ p)
    (hpre_write_own : ∀ r', owner r' = p → ∀ ev ∈ E_pre, ∀ v, ev.op = .write r' v → ev.proc ∈ L ∪ {a, b})
    (hwr_events : ∀ ev ∈ E_wr, ev.proc ∈ P_rem ∧ ∃ v, ev.op = .write r v)
    (heva_proc : ev_a.proc = a) (heva_wr : ∃ v, ev_a.op = .write r v)
    (hlam_ev_ab : ∀ ev ∈ [ev_a] ++ E_lamD, ev.proc ∈ ({a, b} : Finset (Fin n)))
    (hE' : E' = (E_pre ++ E_wr) ++ ([ev_a] ++ E_lamD)) :
    isHidden owner (L ∪ {a, b}) p E' = true := by
  have hp_no_end : ∀ ev ∈ [ev_a] ++ E_lamD, ev.proc ≠ p := fun ev hev heq => hp_nab (heq ▸ hlam_ev_ab ev hev)
  simp only [isHidden, List.all_eq_true]; intro r' _; rw [hE']; by_cases hown : owner r' = p
  · have hr'_ne : r' ≠ r := fun h => hown_ne_r (h ▸ hown)
    simp only [isHiddenAt, beq_iff_eq.2 hown, ↓reduceIte, List.all_eq_true]; intro ev hev; cases hop : ev.op with
    | abort => simp
    | read _ _ => simp
    | write r0 v0 =>
        by_cases hr0 : r0 = r'
        · subst hr0
          have hmem : ev.proc ∈ L ∪ {a, b} := by
            rcases List.mem_append.1 hev with h1 | h2
            · rcases List.mem_append.1 h1 with h11 | h12
              · exact hpre_write_own r0 hown ev h11 v0 hop
              · obtain ⟨_, _, hop'⟩ := hwr_events ev h12; rw [hop'] at hop; cases hop; exact absurd rfl hr'_ne
            · exact Finset.mem_union_right _ (hlam_ev_ab ev h2)
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
          simp; exact hmem.elim (fun h => Or.inr (Or.inr (Or.inr h))) fun h => Or.inr (h.elim Or.inl (Or.inr ∘ Or.inl))
        · simp [beq_false_of_ne hr0]
  · simp only [isHiddenAt, beq_false_of_ne hown, Bool.false_eq_true, ↓reduceIte, hiddenRemoteAux, bne_iff_ne]
    by_cases hr'r : r' = r
    · rw [hr'r]
      rw [show (E_pre ++ E_wr) ++ ([ev_a] ++ E_lamD) = ((E_pre ++ E_wr) ++ [ev_a]) ++ E_lamD by simp,
        List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨va, heva_op⟩ := heva_wr; have ha_cl : stepHiddenRemote (L ∪ {a, b}) p r
          ((E_pre ++ E_wr).foldl (stepHiddenRemote (L ∪ {a, b}) p r) .clean) ev_a = .clean := by
        simp [stepHiddenRemote, heva_op, heva_proc,
          beq_false_of_ne (fun h : a = p => hp_nab (h.symm ▸ Finset.mem_insert_self a {b}))]
      rw [ha_cl, stepHiddenRemote_foldl_eq_clean_of_no_access (L ∪ {a, b}) p r E_lamD
        (fun ev hev hpeq _ => hp_no_end ev (List.mem_cons_of_mem _ hev) hpeq)]
      intro h; cases h
    · rw [stepHiddenRemote_foldl_eq_clean_of_no_access (L ∪ {a, b}) p r' _ fun ev hev hpeq hacc => by
        rcases List.mem_append.1 hev with h1 | h2
        · rcases List.mem_append.1 h1 with h11 | h12
          · exact absurd hpeq (hp_no_pre ev h11)
          · obtain ⟨_, _, hop⟩ := hwr_events ev h12; rw [hop] at hacc; simp [opAccessReg, Ne.symm hr'r] at hacc
        · exact absurd hpeq (hp_no_end ev h2)]
      intro h; cases h

/-- **`Claim 26` (`claim:highContention`):** Single-register elimination step for `Lemma 27`,
parameterized by `allTook : Bool` to handle both positive-RMR rounds (`allTook = true`) and
un-stepped `t_p = 0` processes at Round 1 (`allTook = false`). -/
theorem claim26_high_contention_reg {n R : Nat} {S V : Type} (A : AbortableLEAlg n R S V)
    [DecidableEq V] (hcor : A.AbortableLECorrect) (ℓ : Nat) (hℓ : 1 ≤ ℓ)
    (h_all_le : ∀ σ q, rmrProc A.owner q (A.execTrace A.initConfig σ) ≤ ℓ)
    {σ₀ : Schedule n} (hsafe : A.SafeSched σ₀) {Done Rem P_r : Finset (Fin n)}
    (hdisjDR : Disjoint Done Rem)
    (hdisjL : Disjoint (Done ∪ Rem) (A.lostSet (A.execCfg A.initConfig σ₀)))
    (allTook : Bool)
    (htook_true : allTook = true → ∀ p ∈ Done ∪ Rem, tookSharedStep p (A.execTrace A.initConfig σ₀) = true)
    (hinit_inv : allTook = false → (∀ p ∈ Done, tookSharedStep p (A.execTrace A.initConfig σ₀) = true) ∧
      (∀ p ∈ Rem, ∀ act ∈ σ₀, schedProc act ≠ p) ∧
      (∀ ev ∈ A.execTrace A.initConfig σ₀, ev.proc ∈ Done ∪ Rem →
        ∀ r' v, ev.op = .write r' v → A.owner r' ∉ Done ∪ Rem) ∧
      (∀ ev ∈ A.execTrace A.initConfig σ₀, ∀ r' v, ev.op = .read r' v → A.owner r' ∉ Rem))
    (hno_ab : ∀ p ∈ Done ∪ Rem, SchedAct.abort p ∉ σ₀)
    (hRem_wr : ∀ p ∈ Rem, PoisedRMR A (A.execTrace A.initConfig σ₀) (A.execCfg A.initConfig σ₀) p ∧
      (poisedWriteReg A (A.execCfg A.initConfig σ₀) p).isSome = true)
    (r : Fin R) (hPr_sub : P_r ⊆ Rem)
    (hPr_wr : ∀ p ∈ P_r, poisedWriteReg A (A.execCfg A.initConfig σ₀) p = some r) :
    ∃ (σ' : Schedule n) (Done' Rem' : Finset (Fin n)), A.SafeSched σ' ∧ Disjoint Done' Rem' ∧
      Done' ⊆ Done ∪ P_r ∧ Rem' ⊆ Rem \ P_r ∧
      (Done ∪ Rem).card ≤ (Done' ∪ Rem').card + (8 * ℓ + 3) ∧
      Disjoint (Done' ∪ Rem') (A.lostSet (A.execCfg A.initConfig σ')) ∧
      (allTook = true → ∀ p ∈ Done' ∪ Rem', tookSharedStep p (A.execTrace A.initConfig σ') = true) ∧
      (allTook = false → (∀ p ∈ Done', tookSharedStep p (A.execTrace A.initConfig σ') = true) ∧
        (∀ p ∈ Rem', ∀ act ∈ σ', schedProc act ≠ p) ∧
        (∀ ev ∈ A.execTrace A.initConfig σ', ev.proc ∈ Done' ∪ Rem' →
          ∀ r' v, ev.op = .write r' v → A.owner r' ∉ Done' ∪ Rem') ∧
        (∀ ev ∈ A.execTrace A.initConfig σ', ∀ r' v, ev.op = .read r' v → A.owner r' ∉ Rem')) ∧
      (∀ p ∈ Done' ∪ Rem', SchedAct.abort p ∉ σ') ∧
      (∀ p ∈ Done', p ∈ Done → rmrProc A.owner p (A.execTrace A.initConfig σ') =
        rmrProc A.owner p (A.execTrace A.initConfig σ₀)) ∧
      (∀ p ∈ Done', p ∈ P_r → rmrProc A.owner p (A.execTrace A.initConfig σ') =
        rmrProc A.owner p (A.execTrace A.initConfig σ₀) + 1) ∧
      (∀ p ∈ Rem', rmrProc A.owner p (A.execTrace A.initConfig σ') = rmrProc A.owner p (A.execTrace A.initConfig σ₀) ∧
        (A.execCfg A.initConfig σ').proc p = (A.execCfg A.initConfig σ₀).proc p ∧
        PoisedRMR A (A.execTrace A.initConfig σ') (A.execCfg A.initConfig σ') p ∧
        (poisedWriteReg A (A.execCfg A.initConfig σ') p).isSome = true) := by
  classical
  set C := A.execCfg A.initConfig σ₀; set E₀ := A.execTrace A.initConfig σ₀; set L := A.lostSet C; set P := Done ∪ Rem
  have hno_cross : ∀ x ∈ P, ∀ q ∈ P, x ≠ q → A.isHalted C x = false →
      ∀ r' tag, C.mem r' = (q, some tag) → A.owner r' ≠ x := by
    intro x hxP q hqP hxq hx_unh r' tag hmem hown; by_cases hat : allTook = true
    · exact no_cross_mem_of_safe_took A hsafe hdisjL (htook_true hat) hxP hqP hxq hx_unh hmem hown
    · have hinv := hinit_inv (Bool.eq_false_iff.2 hat)
      rw [← lastWriteVal_execTrace] at hmem; obtain ⟨_, _, b, hA, hE_eq, _⟩ := lastWriteVal_some_spec A.owner r' _ hmem
      have hbm : (⟨b, .write r' (q, some tag), hA⟩ : ExecEvent n R V) ∈ E₀ := by
        change _ ∈ A.execTrace A.initConfig σ₀; rw [hE_eq]; simp
      have hbw := execTrace_write_proc_eq A A.initConfig σ₀ _ hbm r' _ rfl; dsimp only at hbw; rw [hbw] at hbm
      exact hinv.2.2.1 _ hbm hqP r' _ rfl (hown.symm ▸ hxP)
  by_cases hsmall : P_r.card < 8 * ℓ - 1
  · let X : Finset (Fin n) := P_r ∪ {A.owner r}
    have hP_sub_sdiff : ∀ p ∈ Done \ X ∪ Rem \ P_r, p ∈ P := fun p hp => (Finset.mem_union.1 hp).elim
      (fun h => Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1)
      (fun h => Finset.mem_union_right _ (Finset.mem_sdiff.1 h).1)
    refine ⟨σ₀, Done \ X, Rem \ P_r, hsafe,
      Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisjDR),
      Finset.Subset.trans Finset.sdiff_subset Finset.subset_union_left, Finset.Subset.refl _, ?_,
      Finset.disjoint_of_subset_left hP_sub_sdiff hdisjL,
      (fun hat p hp => htook_true hat p (hP_sub_sdiff p hp)),
      (fun haf => have hi := hinit_inv haf; ⟨fun p hp => hi.1 p (Finset.mem_sdiff.1 hp).1,
        fun p hp => hi.2.1 p (Finset.mem_sdiff.1 hp).1,
        fun ev hev hp r' v hop hown => hi.2.2.1 ev hev (hP_sub_sdiff _ hp) r' v hop (hP_sub_sdiff _ hown),
        fun ev hev r' v hop hown => hi.2.2.2 ev hev r' v hop (Finset.mem_sdiff.1 hown).1⟩),
      fun p hp => hno_ab p (hP_sub_sdiff p hp), fun _ _ _ => rfl,
      fun p hp hpr => absurd (Finset.mem_union_left _ hpr) (Finset.mem_sdiff.1 hp).2,
      fun p hp => have hpR := (Finset.mem_sdiff.1 hp).1; ⟨rfl, rfl, (hRem_wr p hpR).1, (hRem_wr p hpR).2⟩⟩
    have hX_le : X.card ≤ 8 * ℓ + 3 :=
      (Finset.card_union_le P_r {A.owner r}).trans (by simp only [Finset.card_singleton]; omega)
    refine (Finset.card_le_card fun x hx => ?_).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hX_le _))
    by_cases hxX : x ∈ X; exact Finset.mem_union_right _ hxX
    exact (Finset.mem_union.1 hx).elim
      (fun hd => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hd, hxX⟩)))
      fun hr => Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hr, fun h => hxX (Finset.mem_union_left _ h)⟩))
  · have hbig : 8 * ℓ - 1 ≤ P_r.card := Nat.le_of_not_lt hsmall
    have h_unh : ∀ p ∈ P_r, A.isHalted C p = false := fun p hp => poisedRMR_unhalted (hRem_wr p (hPr_sub hp)).1
    let Z : Fin n → Finset (Fin n) := fun p => (P_r \ {p}).filter (fun q => decide (soloZPred A σ₀ L C p q))
    let B : Finset (Fin n × Fin n) := P_r.offDiag.filter (fun pq => decide (soloZPred A σ₀ L C pq.1 pq.2))
    have hZ_bound : ∀ p ∈ P_r, (Z p).card ≤ 2 * ℓ := fun p hp => soloZ_card_le A h_all_le (p := p)
      (fun q hq => hno_cross p (Finset.mem_union_right _ (hPr_sub hp)) q
        (Finset.mem_union_right _ (hPr_sub (Finset.mem_sdiff.1 hq).1))
        (fun heq => (Finset.mem_sdiff.1 hq).2 (Finset.mem_singleton.2 heq.symm)) (h_unh p hp))
    have hB_le : B.card ≤ P_r.card * (2 * ℓ) := by
      have hsub : B ⊆ P_r.biUnion (fun p => (Z p).image (fun q => (p, q))) := fun ⟨p, q⟩ hpq => by
        simp only [B, Finset.mem_filter, Finset.mem_offDiag, decide_eq_true_eq] at hpq
        refine Finset.mem_biUnion.2 ⟨p, hpq.1.1, Finset.mem_image.2 ⟨q, ?_, rfl⟩⟩
        simp only [Z, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton, decide_eq_true_eq]
        exact ⟨⟨hpq.1.2.1, hpq.1.2.2.symm⟩, hpq.2⟩
      calc B.card ≤ (P_r.biUnion (fun p => (Z p).image (fun q => (p, q)))).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ P_r, ((Z p).image (fun q => (p, q))).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P_r, (Z p).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
        _ ≤ ∑ _ ∈ P_r, 2 * ℓ := Finset.sum_le_sum hZ_bound
        _ = P_r.card * (2 * ℓ) := by simp [mul_comm]
    let Bad : Finset (Fin n × Fin n) := B ∪ B.image Prod.swap
    have hBad_lt : Bad.card < P_r.offDiag.card := by
      have harith := claim26_pair_arith P_r.card ℓ hℓ hbig
      have hcard_off : P_r.offDiag.card = P_r.card * (P_r.card - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
      have hbad_le : Bad.card ≤ 2 * (P_r.card * (2 * ℓ)) :=
        (Finset.card_union_le _ _).trans (Nat.le_trans (Nat.add_le_add_left Finset.card_image_le _) (by omega))
      omega
    have hgood_ne : (P_r.offDiag \ Bad).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_sdiff_of_subset]; omega; exact Finset.union_subset (Finset.filter_subset _ _) fun ⟨p, q⟩ h => by
        obtain ⟨⟨q0, p0⟩, hmem, heq⟩ := Finset.mem_image.1 h; simp only [Prod.swap, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩; have h1 := Finset.mem_offDiag.1 (Finset.filter_subset _ _ hmem)
        exact Finset.mem_offDiag.2 ⟨h1.2.1, h1.1, h1.2.2.symm⟩)
    obtain ⟨⟨a, b⟩, hab_mem⟩ := hgood_ne
    simp only [Finset.mem_sdiff, Finset.mem_offDiag, Bad, Finset.mem_union, Finset.mem_image,
      Prod.exists, Prod.swap, Prod.mk.injEq, not_or, not_exists, not_and] at hab_mem
    rcases hab_mem with ⟨⟨haPr, hbPr, hne⟩, ⟨hna, hnb⟩⟩
    have hnotZ_ab : ¬ soloZPred A σ₀ L C a b := fun h =>
      hna (by simp only [B, Finset.mem_filter, Finset.mem_offDiag, decide_eq_true_eq]; exact ⟨⟨haPr, hbPr, hne⟩, h⟩)
    have hnotZ_ba : ¬ soloZPred A σ₀ L C b a := fun h => hnb b a
      (by simp only [B, Finset.mem_filter, Finset.mem_offDiag, decide_eq_true_eq]; exact ⟨⟨hbPr, haPr, hne.symm⟩, h⟩)
      rfl rfl
    have haP : a ∈ P := Finset.mem_union_right _ (hPr_sub haPr)
    have hbP : b ∈ P := Finset.mem_union_right _ (hPr_sub hbPr)
    have haL : a ∉ L := Finset.disjoint_left.1 hdisjL haP; have hbL : b ∉ L := Finset.disjoint_left.1 hdisjL hbP
    have htook_or_no : (tookSharedStep a E₀ = true ∧ tookSharedStep b E₀ = true) ∨
        ∀ ev ∈ E₀, ev.proc ≠ a ∧ ev.proc ≠ b := by
      by_cases hat : allTook = true
      · exact Or.inl ⟨htook_true hat a haP, htook_true hat b hbP⟩
      · have hno := (hinit_inv (Bool.eq_false_iff.2 hat)).2.1
        refine Or.inr fun ev hev => ?_
        obtain ⟨act, ha_m, ha_p⟩ := A.mem_execTrace_proc_mem hev
        exact ⟨fun h => hno a (hPr_sub haPr) act ha_m (ha_p ▸ h), fun h => hno b (hPr_sub hbPr) act ha_m (ha_p ▸ h)⟩
    obtain ⟨hsbv, hreach_Da, hf_Da, ha_ab_Da, hb_ab_Da⟩ :=
      stronglyBivalent_of_pair A hcor hsafe hne haL hbL (h_unh a haPr) (h_unh b hbPr) (hno_ab a haP)
        (hno_ab b hbP) htook_or_no (hPr_wr a haPr) (hPr_wr b hbPr) hnotZ_ab hnotZ_ba
    obtain ⟨lam, hlam, ha_lose, hb_lose⟩ := lemma_bothLose A hcor hreach_Da hne hf_Da ha_ab_Da hb_ab_Da hsbv
    set σ_D := projSched (L ∪ {a, b}) σ₀; set D := A.execCfg A.initConfig σ_D
    set Da := A.stepCfg D (.step a); set E_D := A.execTrace A.initConfig σ_D
    let E_lamD := A.execTrace Da lam; let E_tot := E_D ++ A.execTrace D [.step a] ++ E_lamD
    let YPred : Fin n → Prop := fun q => ∃ ev ∈ E_tot, (ev.proc = a ∨ ev.proc = b) ∧
      ∃ r' val, ev.op = .read r' val ∧ (A.owner r' = q ∨ ∃ tag, C.mem r' = (q, some tag))
    let Y : Finset (Fin n) := (P \ {a, b}).filter (fun q => decide (YPred q))
    let X : Finset (Fin n) := ({a, b} : Finset (Fin n)) ∪ Z a ∪ Z b ∪ Y ∪ {A.owner r}
    have hY_le : Y.card ≤ 4 * ℓ := by
      let YOf : Fin n → Finset (Fin n) := fun x => (P \ {a, b}).filter (fun q => decide
        (∃ ev ∈ E_tot, ev.proc = x ∧ ∃ r' val, ev.op = .read r' val ∧
          (A.owner r' = q ∨ ∃ tag, C.mem r' = (q, some tag))))
      have hYx : ∀ x ∈ ({a, b} : Finset (Fin n)), (YOf x).card ≤ 2 * ℓ := fun x hx => by
        have hxP : x ∈ P := (Finset.mem_insert.1 hx).elim (· ▸ haP) (Finset.mem_singleton.1 · ▸ hbP)
        have hx_unh : A.isHalted C x = false :=
          (Finset.mem_insert.1 hx).elim (· ▸ h_unh a haPr) (Finset.mem_singleton.1 · ▸ h_unh b hbPr)
        have hrmr_all : rmrProc A.owner x E_tot ≤ ℓ := by
          rw [show E_tot = A.execTrace A.initConfig (σ_D ++ [.step a] ++ lam) by
            simp only [E_tot, E_D, E_lamD, execTrace_append, execCfg_append, execCfg_cons, execCfg_nil, D, Da]]
          exact h_all_le _ x
        refine readRef_card_le_2rmr A C hrmr_all (fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).2
            ((Finset.mem_insert.1 hx).elim (fun h1 => by rw [h1]; simp)
              fun h2 => by rw [Finset.mem_singleton.1 h2]; simp))
          (fun q hq r' tag hmem hown => hno_cross x hxP q (Finset.mem_sdiff.1 (Finset.mem_filter.1 hq).1).1
            (fun heq => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hq).1).2 (by
              rcases Finset.mem_insert.1 hx with rfl | h2 <;> [skip; rw [Finset.mem_singleton.1 h2] at heq] <;>
                simp [← heq]))
            hx_unh r' tag hmem hown)
          fun q hq => by simp only [YOf, Finset.mem_filter, decide_eq_true_eq] at hq; exact hq.2
      have hY_sub : Y ⊆ YOf a ∪ YOf b := fun q hq => by
        simp only [Y, Finset.mem_filter, decide_eq_true_eq, YPred] at hq; obtain ⟨ev, hev, hproc, hex⟩ := hq.2
        rcases hproc with h | h <;>
          [exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq.1, decide_eq_true ⟨ev, hev, h, hex⟩⟩);
           exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq.1, decide_eq_true ⟨ev, hev, h, hex⟩⟩)]
      exact (Finset.card_le_card hY_sub).trans ((Finset.card_union_le _ _).trans
        (by have h1 := hYx a (by simp); have h2 := hYx b (by simp); omega))
    have hX_le : X.card ≤ 8 * ℓ + 3 := by
      have h1 := hZ_bound a haPr; have h2 := hZ_bound b hbPr
      have hc1 : ({a, b} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      have hc2 := Finset.card_union_le (({a, b} : Finset (Fin n)) ∪ Z a ∪ Z b) Y
      have hc3 := Finset.card_union_le (({a, b} : Finset (Fin n)) ∪ Z a) (Z b)
      have hc4 := Finset.card_union_le ({a, b} : Finset (Fin n)) (Z a)
      have hc5 := Finset.card_union_le (({a, b} : Finset (Fin n)) ∪ Z a ∪ Z b ∪ Y) {A.owner r}
      simp only [Finset.card_singleton] at hc5; dsimp only [X]; omega
    let P' : Finset (Fin n) := P \ X; let P_rem : Finset (Fin n) := P_r \ X
    let Done' : Finset (Fin n) := (Done \ X) ∪ P_rem; let Rem' : Finset (Fin n) := (Rem \ P_r) \ X
    have hP'_nab : ∀ {p}, p ∈ P' → p ∉ ({a, b} : Finset (Fin n)) := fun hp h => (Finset.mem_sdiff.1 hp).2
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
    have hownX : A.owner r ∈ X := (by simp [X])
    have hDR' : Disjoint Done' Rem' := Finset.disjoint_left.2 fun x hxD hxR => by
      have hx_R := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hxR).1).1; rcases Finset.mem_union.1 hxD with h1 | h2
      · exact Finset.disjoint_left.1 hdisjDR (Finset.mem_sdiff.1 h1).1 hx_R
      · exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hxR).1).2 (Finset.mem_sdiff.1 h2).1
    have hD'_sub : Done' ⊆ Done ∪ P_r := fun x hx => (Finset.mem_union.1 hx).elim
      (fun h => Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1)
      (fun h => Finset.mem_union_right _ (Finset.mem_sdiff.1 h).1)
    have hDR'_eq : Done' ∪ Rem' = P' := by
      ext x; simp only [Done', Rem', P_rem, P', P, Finset.mem_union, Finset.mem_sdiff]
      by_cases hxX : x ∈ X <;> by_cases hxD : x ∈ Done <;> by_cases hxR : x ∈ Rem <;>
        by_cases hxPr : x ∈ P_r <;> simp [hxX, hxD, hxR, hxPr]; exact hxR (hPr_sub hxPr)
    have hcard_le : P.card ≤ (Done' ∪ Rem').card + (8 * ℓ + 3) := by
      rw [hDR'_eq]
      exact (Finset.card_le_card fun x hx => by
        by_cases hxX : x ∈ X; exact Finset.mem_union_right _ hxX
        exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxX⟩)).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hX_le _))
    let S_pre : Finset (Fin n) := P' ∪ {a, b} ∪ L; let σ_pre := projSched S_pre σ₀
    let σ_wr := P_rem.toList.map SchedAct.step; let σ' := σ_pre ++ σ_wr ++ [.step a] ++ lam
    have hsafe_pre : A.SafeSched σ_pre := claim21_proj_safe A hsafe Finset.subset_union_right
    obtain ⟨hTr_pre, hPr_pre, hLost_pre⟩ := cor11_proj_safe A hsafe (Finset.subset_union_right : L ⊆ S_pre)
    set C_pre := A.execCfg A.initConfig σ_pre; set E_pre := A.execTrace A.initConfig σ_pre
    set C_wr := A.execCfg C_pre σ_wr; set E_wr := A.execTrace C_pre σ_wr
    set C_wr_a := A.stepCfg C_wr (.step a); set C' := A.execCfg A.initConfig σ'; set E' := A.execTrace A.initConfig σ'
    have hP'_S : P' ⊆ S_pre := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have hsub_DS : L ∪ {a, b} ⊆ S_pre := Finset.union_subset Finset.subset_union_right
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
    have hS_to_P' : ∀ x ∈ S_pre, x ∉ L → x ∉ ({a, b} : Finset (Fin n)) → x ∈ P' := fun x hx hxL hxab =>
      (Finset.mem_union.1 hx).elim (fun h1 => (Finset.mem_union.1 h1).elim id (fun h => absurd h hxab))
        (fun h => absurd h hxL)
    have hinter_D : projSched (L ∪ {a, b}) σ_pre = σ_D := by
      dsimp only [σ_pre, σ_D]; rw [projSched_inter, Finset.inter_eq_right.2 hsub_DS]
    obtain ⟨_, hPr_D, _⟩ := cor11_proj_safe A hsafe (Finset.subset_union_left : L ⊆ L ∪ {a, b})
    have hPrem_sub_P' : P_rem ⊆ P' := fun x hx => Finset.mem_sdiff.2
      ⟨Finset.mem_union_right _ (hPr_sub (Finset.mem_sdiff.1 hx).1), (Finset.mem_sdiff.1 hx).2⟩
    have hPrem_sub_S : P_rem ⊆ S_pre := Finset.Subset.trans hPrem_sub_P' hP'_S
    have hPrem_poised : ∀ x ∈ P_rem, PoisedRMR A E_pre C_pre x ∧ poisedWriteReg A C_pre x = some r := fun x hx => by
      have hxPr := (Finset.mem_sdiff.1 hx).1; have hpw := hPr_wr x hxPr
      have hown_ne := poisedWriteReg_owner_ne (hRem_wr x (hPr_sub hxPr)).1 hpw
      have hproc_eq := (hPr_pre x (hPrem_sub_S hx)).1
      refine ⟨?_, by simp only [poisedWriteReg] at hpw ⊢; rwa [hproc_eq]⟩
      simp only [PoisedRMR, hproc_eq]; simp only [poisedWriteReg] at hpw
      cases hact : A.action x (C.proc x) <;> simp [hact] at hpw ⊢; exact hpw ▸ hown_ne
    have hwr_step : ∀ act ∈ σ_wr, ∃ x ∈ P_rem, act = .step x := fun act ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact ⟨x, Finset.mem_toList.1 hx, rfl⟩
    have hwr_nodup : (σ_wr.map schedProc).Nodup := nodup_map_step P_rem
    have hgen : ∀ (σs : Schedule n) (Cs : Config n R S V), (σs.map schedProc).Nodup →
        (∀ act ∈ σs, ∃ x ∈ P_rem, act = .step x ∧ Cs.proc x = C_pre.proc x) →
        (∀ ev ∈ A.execTrace Cs σs, ev.proc ∈ P_rem ∧ ∃ v, ev.op = .write r v) ∧
        (∀ act ∈ σs, ∃ x, act = .step x ∧ ∃ ev ∈ A.execTrace Cs σs, ev.proc = x ∧ ∃ v, ev.op = .write r v) :=
      fun σs => by
        induction σs with
        | nil => intro _ _ _; exact ⟨(fun _ hev => by cases hev), (fun _ h => by cases h)⟩
        | cons act σs ih =>
            intro Cs hnd hs; obtain ⟨x, hxPr, rfl, hpx⟩ := hs act List.mem_cons_self
            have hact_wr : ∃ pay nxt, A.action x (Cs.proc x) = .write r pay nxt := by
              rw [hpx]; have hpw := (hPrem_poised x hxPr).2; simp only [poisedWriteReg] at hpw
              cases hx : A.action x (C_pre.proc x) <;> simp [hx] at hpw; exact ⟨_, _, by rw [hpw]⟩
            obtain ⟨pay, nxt, hwr_x⟩ := hact_wr; have hnd_c := List.nodup_cons.1 hnd
            let ev0 : ExecEvent n R V := ⟨x, .write r (x, some (Cs.writeSeq x, pay)), (A.action x nxt).isHalted⟩
            have htr_c : A.execTrace Cs (.step x :: σs) = ev0 :: A.execTrace (A.stepCfg Cs (.step x)) σs := by
              simp [execTrace, stepEvent, hwr_x, ev0]
            obtain ⟨ih1, ih2⟩ := ih (A.stepCfg Cs (.step x)) hnd_c.2 fun a ha => by
              obtain ⟨y, hyPr, rfl, hpy⟩ := hs a (List.mem_cons_of_mem _ ha)
              have hyx : y ≠ x := fun heq => hnd_c.1 (List.mem_map.2 ⟨.step y, ha, by simp [schedProc, heq]⟩)
              exact ⟨y, hyPr, rfl,
                (A.stepCfg_other_proc Cs (by simp [schedProc, Ne.symm hyx]) (.step x) rfl).1.trans hpy⟩
            refine ⟨fun ev hev => ?_, fun a ha => ?_⟩
            · rw [htr_c] at hev; rcases List.mem_cons.1 hev with rfl | htl; exact ⟨hxPr, _, rfl⟩; exact ih1 ev htl
            · rcases List.mem_cons.1 ha with rfl | htl
              · exact ⟨x, rfl, ev0, by rw [htr_c]; exact List.mem_cons_self, rfl, _, rfl⟩
              · obtain ⟨y, rfl, ev, hev, hy, v, hop⟩ := ih2 a htl
                exact ⟨y, rfl, ev, by rw [htr_c]; exact List.mem_cons_of_mem _ hev, hy, v, hop⟩
    have hgen0 := hgen σ_wr C_pre hwr_nodup
      (fun act ha => by obtain ⟨x, hx, rfl⟩ := hwr_step act ha; exact ⟨x, hx, rfl, rfl⟩)
    have hwr_events : ∀ ev ∈ E_wr, ev.proc ∈ P_rem ∧ ∃ v, ev.op = .write r v := hgen0.1
    have hwr_took : ∀ x ∈ P_rem, tookSharedStep x E_wr = true := fun x hx => by
      obtain ⟨_, heq, ev, hev, hevp, v, hop⟩ := hgen0.2 (.step x) (List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩)
      cases heq; simp only [tookSharedStep, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨ev, hev, hevp, by simp [hop, ExecOp.isSharedMem]⟩
    have hwr_other_eq : ∀ {q : Fin n}, q ∉ P_rem → C_wr.proc q = C_pre.proc q ∧ C_wr.aborted q = C_pre.aborted q ∧
        C_wr.writeSeq q = C_pre.writeSeq q := fun {q} hq =>
      execCfg_other_eq A C_pre σ_wr (fun act ha heq => by obtain ⟨x, hx, rfl⟩ := hwr_step act ha; exact hq (heq ▸ hx))
    have hD_wr : ∀ (x : Fin n), x ∈ ({a, b} : Finset (Fin n)) → x ∉ P_rem →
        D.proc x = C_wr.proc x ∧ D.aborted x = C_wr.aborted x ∧ D.writeSeq x = C_wr.writeSeq x := fun x hx hxPr => by
      have ho := hwr_other_eq hxPr; have hp1 := hPr_D x (Finset.mem_union_right _ hx)
      have hp2 := hPr_pre x (hsub_DS (Finset.mem_union_right _ hx))
      exact ⟨hp1.1.trans (hp2.1.symm.trans ho.1.symm), hp1.2.1.trans (hp2.2.1.symm.trans ho.2.1.symm),
        hp1.2.2.trans (hp2.2.2.symm.trans ho.2.2.symm)⟩
    have ha_D_wr := hD_wr a (by simp) (fun h => hP'_nab (hPrem_sub_P' h) (by simp))
    have hb_D_wr := hD_wr b (by simp) (fun h => hP'_nab (hPrem_sub_P' h) (by simp))
    obtain ⟨pa, na, hwa_D⟩ : ∃ pa na, A.action a (D.proc a) = .write r pa na := by
      rw [(hPr_D a (by simp)).1]; have := hPr_wr a haPr; simp only [poisedWriteReg] at this
      cases h : A.action a (C.proc a) <;> simp [h] at this; exact ⟨_, _, by rw [this]⟩
    have hwa_wr : A.action a (C_wr.proc a) = .write r pa na := (by rw [← ha_D_wr.1, hwa_D])
    have hwr_mem_ne : ∀ r' ≠ r, C_wr.mem r' = C_pre.mem r' := fun r' hr' => by
      rw [show C_wr = A.execCfg A.initConfig (σ_pre ++ σ_wr) by rw [execCfg_append],
        ← lastWriteVal_execTrace, ← lastWriteVal_execTrace, execTrace_append]
      change lastWriteVal A.owner r' (E_pre ++ E_wr) = lastWriteVal A.owner r' E_pre
      rw [lastWriteVal, List.foldl_append]
      exact foldl_stepLastWrite_eq_of_no_write r' _ E_wr (fun e he v hop => by
        obtain ⟨_, v', hop'⟩ := hwr_events e he; rw [hop'] at hop; cases hop; exact hr' rfl)
    have hmem_diff_Da : ∀ r', Da.mem r' ≠ C_wr_a.mem r' → ∃ w ∈ P', ∃ tag, C.mem r' = (w, some tag) := by
      intro r' hne_r
      have hr'_ne_r : r' ≠ r := fun h => by subst h; simp [Da, C_wr_a, stepCfg, hwa_D, hwa_wr, ha_D_wr.2.2] at hne_r
      have hD_ne_pre : D.mem r' ≠ C_pre.mem r' := by
        simpa [Da, C_wr_a, stepCfg, hwa_D, hwa_wr, Function.update_of_ne hr'_ne_r, hwr_mem_ne r' hr'_ne_r] using hne_r
      by_contra hnoP'; apply hD_ne_pre
      rw [show D = A.execCfg A.initConfig (projSched (L ∪ {a, b}) σ_pre) by dsimp only [D]; rw [hinter_D]]
      refine mem_eq_of_proj_safe_writer A hsafe_pre (hLost_pre ▸ Finset.subset_union_left) r' (fun w tag hwm => ?_)
      have hwS := proj_safe_mem_writer_in_set A hsafe rfl (Finset.subset_union_right : L ⊆ S_pre) hwm; by_contra hnot
      have hwL : w ∉ L := fun h => hnot (Finset.mem_union_left _ h)
      exact hnoP' ⟨w, hS_to_P' w hwS hwL (fun h => hnot (Finset.mem_union_right _ h)), tag,
        proj_safe_mem_unlost_eq A hsafe Finset.subset_union_right r' hwm hwL⟩
    have hnoRead_lam : ∀ ev ∈ E_lamD, ∀ r' val, ev.op = .read r' val →
        ∀ w ∈ P', ¬ (A.owner r' = w ∨ ∃ tag, C.mem r' = (w, some tag)) := by
      intro ev hev r' val hop w hwP' hmem
      have hevp : ev.proc = a ∨ ev.proc = b := by
        obtain ⟨act, ha_m, ha_p⟩ := A.mem_execTrace_proc_mem hev
        rcases hlam act ha_m with rfl | rfl | rfl | rfl <;> simp [schedProc] at ha_p <;> simp [ha_p]
      have hwY : w ∈ Y := by
        simp only [Y, Finset.mem_filter, Finset.mem_sdiff, decide_eq_true_eq, YPred]
        exact ⟨⟨(Finset.mem_sdiff.1 hwP').1, hP'_nab hwP'⟩, ev, List.mem_append_right _ hev, hevp, r', val, hop, hmem⟩
      exact (Finset.mem_sdiff.1 hwP').2 (Finset.mem_union_left _ (Finset.mem_union_right _ hwY))
    have hagree := execCfg_agree_on_reads A a b P' C lam hlam Da C_wr_a ⟨by simp [Da, C_wr_a, stepCfg, hwa_D, hwa_wr],
       (A.stepCfg_other_proc D hne (.step a) rfl).1.trans
         (hb_D_wr.1.trans (A.stepCfg_other_proc C_wr hne (.step a) rfl).1.symm)⟩
      ⟨by simp [Da, C_wr_a, stepCfg, hwa_D, hwa_wr, ha_D_wr.2.1],
       by simp [Da, C_wr_a, stepCfg, hwa_D, hwa_wr, hb_D_wr.2.1]⟩
      ⟨by simp [Da, C_wr_a, stepCfg, hwa_D, hwa_wr, ha_D_wr.2.2], (A.stepCfg_other_proc D hne (.step a) rfl).2.2.trans
         (hb_D_wr.2.2.trans (A.stepCfg_other_proc C_wr hne (.step a) rfl).2.2.symm)⟩
      hmem_diff_Da (fun ev hev r' val hop w hw h => hnoRead_lam ev hev r' val hop w hw (Or.inr h))
    have hlam_sub_ab : ∀ act ∈ lam, schedProc act ∈ ({a, b} : Finset (Fin n)) := fun act ha => by
      rcases hlam act ha with rfl | rfl | rfl | rfl <;> simp [schedProc]
    have hC'_app : C' = A.execCfg C_wr_a lam := by
      dsimp only [C', σ', C_wr_a, C_wr, C_pre]; rw [execCfg_append, execCfg_append, execCfg_append]; simp
    have ha_lose' : A.outcome C' a = some .notLeader := by rw [hC'_app, outcome, ← hagree.1.1]; exact ha_lose
    have hb_lose' : A.outcome C' b = some .notLeader := by rw [hC'_app, outcome, ← hagree.1.2]; exact hb_lose
    have hwr_no_proc : ∀ {q}, q ∉ P_rem → ∀ ev ∈ E_wr, ev.proc ≠ q := fun hq ev hev heq =>
      hq (heq ▸ (hwr_events ev hev).1)
    have hK_mid : ∀ p q, inK A.owner p q (E_pre ++ E_wr) = true → q ∈ L ∨ inK A.owner p q E_pre = true := by
      intro p q hk; by_cases hqL : q ∈ L; · exact Or.inl hqL
      right; simp only [inK, Bool.or_eq_true] at hk ⊢; rcases hk with (hk1 | hk2) | hk3
      · left; left; rcases inK1_append_elim p q E_pre E_wr hk1 with h1 | ⟨ev, hev, _, _, _, hop⟩
        exact h1; obtain ⟨_, _, hop'⟩ := hwr_events ev hev; rw [hop'] at hop; cases hop
      · left; right
        have hqt_mid : tookSharedStep q (E_pre ++ E_wr) = true := by
          simp only [inK2, Bool.and_eq_true] at hk2; exact hk2.1.2
        have hk2_split := inK2_append_elim A.owner p q E_pre E_wr; by_cases hq_mem : q ∈ P_rem
        · by_cases hat : allTook = true
          · have hqt : tookSharedStep q E_pre = true := by
              rw [← hTr_pre, tookSharedStep_projTrace (hPrem_sub_S hq_mem)]
              exact htook_true hat q (Finset.mem_union_right _ (hPr_sub (Finset.mem_sdiff.1 hq_mem).1))
            simp only [inK2, Bool.and_eq_true, bne_iff_ne, List.any_append, Bool.or_eq_true, List.any_eq_true] at hk2 ⊢
            exact ⟨⟨hk2.1.1, hqt⟩, hk2.2.elim id fun ⟨ev, hev, _, hm⟩ => by
              obtain ⟨_, _, hop'⟩ := hwr_events ev hev; simp [hop'] at hm⟩
          · exfalso; have hinv := hinit_inv (Bool.eq_false_iff.2 hat)
            simp only [inK2, Bool.and_eq_true, List.any_append, Bool.or_eq_true, List.any_eq_true] at hk2
            rcases hk2.2 with ⟨ev, hev, _, hm⟩ | ⟨ev, hev, _, hm⟩
            · cases hop : ev.op <;> simp [hop, beq_iff_eq] at hm
              have hev' : ev ∈ projTrace S_pre E₀ := hTr_pre ▸ hev
              exact hinv.2.2.2 ev (List.mem_filter.1 hev').1 _ _ hop (hm.symm ▸ hPr_sub (Finset.mem_sdiff.1 hq_mem).1)
            · obtain ⟨_, _, hop'⟩ := hwr_events ev hev; simp [hop'] at hm
        · exact (hk2_split (hwr_no_proc hq_mem) hk2).elim id fun ⟨ev, hev, _, _, _, hop, _⟩ => by
            obtain ⟨_, _, hop'⟩ := hwr_events ev hev; rw [hop'] at hop; cases hop
      · right; have hp_took_mid : tookSharedStep p (E_pre ++ E_wr) = true := by
          simp only [inK3, Bool.and_eq_true] at hk3; exact hk3.1.2
        simp only [inK3, Bool.and_eq_true, bne_iff_ne] at hk3 ⊢; by_cases hp_mem : p ∈ P_rem
        · have hown_ne : A.owner r ≠ p := fun h => (Finset.mem_sdiff.1 (hPrem_sub_P' hp_mem)).2 (h ▸ hownX)
          have hhw := hasWriteToOwnedBeforeHalt_append_of_no_write A.owner p q E_pre E_wr
            (fun ev hev _ r0 v hop hown0 => by
              obtain ⟨_, v', hop'⟩ := hwr_events ev hev; rw [hop'] at hop; cases hop; exact hown_ne hown0) hk3.2
          by_cases hat : allTook = true
          · have hp_took : tookSharedStep p E_pre = true := by
              rw [← hTr_pre, tookSharedStep_projTrace (hPrem_sub_S hp_mem)]
              exact htook_true hat p (Finset.mem_union_right _ (hPr_sub (Finset.mem_sdiff.1 hp_mem).1))
            exact ⟨⟨hk3.1.1, hp_took⟩, hhw⟩
          · exfalso; have hinv := hinit_inv (Bool.eq_false_iff.2 hat)
            obtain ⟨ev, hev, hevq, r0, v0, hop, hown0⟩ := hasWriteToOwnedBeforeHalt_exists A.owner p q E_pre hhw
            have hev' : ev ∈ projTrace S_pre E₀ := hTr_pre ▸ hev
            have hq_S : q ∈ S_pre := (by rw [← hevq]; simpa [projTrace] using (List.mem_filter.1 hev').2)
            by_cases hq_ab : q ∈ ({a, b} : Finset (Fin n))
            · obtain ⟨act, ha_m, ha_p⟩ := A.mem_execTrace_proc_mem (List.mem_filter.1 hev').1
              have hqr : q ∈ Rem := (Finset.mem_insert.1 hq_ab).elim
                (· ▸ hPr_sub haPr) (fun h => Finset.mem_singleton.1 h ▸ hPr_sub hbPr)
              exact hinv.2.1 q hqr act ha_m (ha_p ▸ hevq)
            · exact hinv.2.2.1 ev (List.mem_filter.1 hev').1
                (hevq.symm ▸ Finset.sdiff_subset (hS_to_P' q hq_S hqL hq_ab)) r0 v0 hop
                (hown0.symm ▸ Finset.mem_union_right _ (hPr_sub (Finset.mem_sdiff.1 hp_mem).1))
        · have hp_took : tookSharedStep p E_pre = true := by
            rwa [tookSharedStep_append_eq_of_no_proc p E_pre E_wr (hwr_no_proc hp_mem)] at hp_took_mid
          refine ⟨⟨hk3.1.1, hp_took⟩, ?_⟩
          by_cases hown : A.owner r = p
          · have hpS := mem_of_tookSharedStep_proj A hp_took
            have hpL : p ∈ L := by
              by_contra hp_nL
              have hne_ab : p ∉ ({a, b} : Finset (Fin n)) := fun h => by
                rcases Finset.mem_insert.1 h with h1 | h2
                · exact poisedWriteReg_owner_ne (hRem_wr a (hPr_sub haPr)).1 (hPr_wr a haPr) (hown.trans h1)
                · exact poisedWriteReg_owner_ne (hRem_wr b (hPr_sub hbPr)).1 (hPr_wr b hbPr)
                    (hown.trans (Finset.mem_singleton.1 h2))
              exact (Finset.mem_sdiff.1 (hS_to_P' p hpS hp_nL hne_ab)).2 (hown ▸ hownX)
            have hpL_pre : p ∈ A.lostSet C_pre := hLost_pre ▸ hpL; have hp_hal := (lostSet_mem_halted A hpL_pre).2
            have hp_init : A.isHalted A.initConfig p = false := Bool.eq_false_iff.2 fun h => by
              simp only [tookSharedStep, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hp_took
              obtain ⟨ev, hev, hep, _⟩ := hp_took; exact execTrace_no_proc_of_halted A A.initConfig σ_pre h ev hev hep
            obtain ⟨eh, heh, hpe, hhe⟩ := exists_haltedEvent_of_isHalted A A.initConfig σ_pre hp_init hp_hal
            rw [← hasWriteToOwnedBeforeHalt_append_of_halted A.owner p q E_pre E_wr ⟨eh, heh, hpe, hhe⟩]; exact hk3.2
          · exact hasWriteToOwnedBeforeHalt_append_of_no_write A.owner p q E_pre E_wr (fun ev hev _ r0 v hop hown0 => by
              obtain ⟨_, v', hop'⟩ := hwr_events ev hev; rw [hop'] at hop; cases hop; exact hown hown0) hk3.2
    obtain ⟨hLost_wr, hc'_other, hLost_fin⟩ := claim26_lost_ext A hcor hsafe_pre hLost_pre
      (Finset.disjoint_of_subset_left (Finset.Subset.trans Finset.sdiff_subset
        (Finset.Subset.trans hPr_sub Finset.subset_union_right)) hdisjL)
      (fun p hp hm => hno_ab p (Finset.mem_union_right _ (hPr_sub (Finset.mem_sdiff.1 hp).1))
        (List.mem_filter.1 hm).1) hwr_step (fun hq => (hwr_other_eq hq).1) hK_mid hlam_sub_ab ha_lose' hb_lose'
    let ev_a : ExecEvent n R V := ⟨a, .write r (a, some (C_wr.writeSeq a, pa)), (A.action a na).isHalted⟩
    have hev_a : A.stepEvent C_wr (.step a) = some ev_a := (by simp [stepEvent, hwa_wr, ev_a])
    have hE'_split : E' = (E_pre ++ E_wr) ++ ([ev_a] ++ E_lamD) := by
      dsimp only [E', σ']; rw [List.append_assoc, execTrace_append, execTrace_append]
      rw [show A.execTrace (A.execCfg A.initConfig (σ_pre ++ σ_wr)) ([.step a] ++ lam) = [ev_a] ++ E_lamD by
        rw [execTrace_append, execCfg_append]
        change A.execTrace C_wr [.step a] ++ A.execTrace (A.execCfg C_wr [.step a]) lam = _
        rw [show A.execTrace C_wr [.step a] = [ev_a] by simp [execTrace, hev_a],
          show A.execCfg C_wr [.step a] = C_wr_a from rfl, ← hagree.2.2.2.2]]
    have hlam_ev_ab : ∀ ev ∈ [ev_a] ++ E_lamD, ev.proc ∈ ({a, b} : Finset (Fin n)) := fun ev hev =>
      (List.mem_cons.1 hev).elim (fun h => by simp [h, ev_a]) fun htl => by
        obtain ⟨act, ha_m, ha_p⟩ := A.mem_execTrace_proc_mem htl; exact ha_p ▸ hlam_sub_ab act ha_m
    have htook_mid_S : ∀ {p}, p ∉ ({a, b} : Finset (Fin n)) →
        tookSharedStep p (E_pre ++ E_wr) = true → p ∈ S_pre := fun {p} hp_nab hp_took => by
      simp only [tookSharedStep, List.any_append, Bool.or_eq_true] at hp_took; rcases hp_took with h1 | h2
      · exact mem_of_tookSharedStep_proj A
          (h1 : tookSharedStep p (A.execTrace A.initConfig (projSched S_pre σ₀)) = true)
      · obtain ⟨e, he, hpe⟩ := List.any_eq_true.1 h2
        simp only [Bool.and_eq_true, beq_iff_eq] at hpe; exact hPrem_sub_S (hpe.1 ▸ (hwr_events e he).1)
    have hsafe' : A.SafeSched σ' := by
      constructor
      · intro p q hk; by_contra hq_nL; rw [hLost_fin] at hq_nL
        have hqL : q ∉ L := fun h => hq_nL (Finset.mem_union_left _ h)
        have hq_nab : q ∉ ({a, b} : Finset (Fin n)) := fun h => hq_nL (Finset.mem_union_right _ h)
        have hqa : q ≠ a := fun h => hq_nab (by simp [h]); have hqb : q ≠ b := fun h => hq_nab (by simp [h])
        have hq_no_end : ∀ ev ∈ [ev_a] ++ E_lamD, ev.proc ≠ q := fun ev hev heq => hq_nab (heq ▸ hlam_ev_ab ev hev)
        change inK A.owner p q E' = true at hk; rw [hE'_split] at hk; simp only [inK, Bool.or_eq_true] at hk
        rcases hk with (hk1 | hk2) | hk3
        · rcases inK1_append_elim p q (E_pre ++ E_wr) ([ev_a] ++ E_lamD) hk1 with
            h1 | ⟨ev, hev, _, r', tag, hop'⟩
          · exact hqL ((hK_mid p q (by simp [inK, h1])).elim id
              fun h => by simpa [C_pre, hLost_pre] using hsafe_pre.1 p q h)
          · rcases List.mem_cons.1 hev with rfl | hev_lam
            · simp [ev_a] at hop'
            · have hcm_a := execTrace_read_last_mem_eq_or_in A a b C_wr_a lam hlam_sub_ab
                (hagree.2.2.2.2 ▸ hev_lam) hop' hqa hqb
              have hr'_ne : r' ≠ r := fun h => by
                subst h; simp only [C_wr_a, stepCfg, hwa_wr, Function.update_self, Prod.mk.injEq] at hcm_a
                exact hqa hcm_a.1.symm
              have hcm_pre : C_pre.mem r' = (q, some tag) := by
                have hcw : C_wr.mem r' = (q, some tag) := by
                  simpa [C_wr_a, stepCfg, hwa_wr, Function.update_of_ne hr'_ne] using hcm_a
                rwa [← hwr_mem_ne r' hr'_ne]
              have hqS := proj_safe_mem_writer_in_set A hsafe rfl Finset.subset_union_right hcm_pre
              exact hnoRead_lam ev hev_lam r' _ hop' q (hS_to_P' q hqS hqL hq_nab)
                (Or.inr ⟨tag, proj_safe_mem_unlost_eq A hsafe Finset.subset_union_right r' hcm_pre hqL⟩)
        · rcases inK2_append_elim A.owner p q (E_pre ++ E_wr) ([ev_a] ++ E_lamD) hq_no_end hk2 with
            h2 | ⟨ev, hev, _, r', val, hop', hown_q⟩
          · exact hqL ((hK_mid p q (by simp [inK, h2])).elim id
              fun h => by simpa [C_pre, hLost_pre] using hsafe_pre.1 p q h)
          · rcases List.mem_cons.1 hev with rfl | hev_lam; simp [ev_a] at hop'
            have ht_mid : tookSharedStep q (E_pre ++ E_wr) = true := by
              simp only [inK2, Bool.and_eq_true] at hk2
              rw [← tookSharedStep_append_eq_of_no_proc q _ _ hq_no_end]; exact hk2.1.2
            exact hnoRead_lam ev hev_lam r' val hop' q
              (hS_to_P' q (htook_mid_S hq_nab ht_mid) hqL hq_nab) (Or.inl hown_q)
        · simp only [inK3, Bool.and_eq_true, bne_iff_ne] at hk3
          have hhw := hasWriteToOwnedBeforeHalt_append_of_no_write A.owner p q (E_pre ++ E_wr) ([ev_a] ++ E_lamD)
            (fun ev hev hqp _ _ _ => False.elim (hq_no_end ev hev hqp)) hk3.2
          by_cases hpab : p ∈ ({a, b} : Finset (Fin n))
          · by_cases hat : allTook = true
            · have hp_took_mid : tookSharedStep p (E_pre ++ E_wr) = true := by
                simp only [tookSharedStep, List.any_append, Bool.or_eq_true]; left; change tookSharedStep p E_pre = true
                rw [← hTr_pre, tookSharedStep_projTrace (Finset.mem_union_left _ (Finset.mem_union_right _ hpab))]
                exact htook_true hat p
                  ((Finset.mem_insert.1 hpab).elim (· ▸ haP) fun h => Finset.mem_singleton.1 h ▸ hbP)
              exact hqL ((hK_mid p q (by simp [inK, inK3, hk3.1.1, hp_took_mid, hhw])).elim id
                fun h => by simpa [C_pre, hLost_pre] using hsafe_pre.1 p q h)
            · have hinv := hinit_inv (Bool.eq_false_iff.2 hat)
              have hown_ne : A.owner r ≠ p := (Finset.mem_insert.1 hpab).elim
                (fun h => h ▸ poisedWriteReg_owner_ne (hRem_wr a (hPr_sub haPr)).1 (hPr_wr a haPr))
                (fun h => Finset.mem_singleton.1 h ▸
                  poisedWriteReg_owner_ne (hRem_wr b (hPr_sub hbPr)).1 (hPr_wr b hbPr))
              have hhw0 := hasWriteToOwnedBeforeHalt_append_of_no_write A.owner p q E_pre E_wr
                (fun ev hev _ r0 v hop hown0 => by
                  obtain ⟨_, _, hop'⟩ := hwr_events ev hev; rw [hop'] at hop; cases hop; exact hown_ne hown0) hhw
              obtain ⟨ev, hev, hevq, r0, v0, hop, hown0⟩ := hasWriteToOwnedBeforeHalt_exists A.owner p q E_pre hhw0
              have hev' : ev ∈ projTrace S_pre E₀ := hTr_pre ▸ hev
              have hqS : q ∈ S_pre := (by rw [← hevq]; simpa [projTrace] using (List.mem_filter.1 hev').2)
              exact hinv.2.2.1 ev (List.mem_filter.1 hev').1
                (hevq.symm ▸ Finset.sdiff_subset (hS_to_P' q hqS hqL hq_nab)) r0 v0 hop
                (hown0.symm ▸ (Finset.mem_insert.1 hpab).elim (· ▸ haP) fun h => Finset.mem_singleton.1 h ▸ hbP)
          · have hp_took_mid : tookSharedStep p (E_pre ++ E_wr) = true := by
              have h0 := hk3.1.2; rwa [tookSharedStep_append_eq_of_no_proc p (E_pre ++ E_wr) ([ev_a] ++ E_lamD)
                (fun ev hev hpe => hpab (hpe ▸ hlam_ev_ab ev hev))] at h0
            exact hqL ((hK_mid p q (by simp [inK, inK3, hk3.1.1, hp_took_mid, hhw])).elim id
              fun h => by simpa [C_pre, hLost_pre] using hsafe_pre.1 p q h)
      · intro p hhid; by_cases hpL' : p ∈ A.lostSet C'; exact Or.inl hpL'
        refine Or.inr ?_; by_contra htook_t
        have hp_took' : tookSharedStep p E' = true := Bool.eq_true_of_not_eq_false htook_t; rw [hLost_fin] at hpL'
        have hp_nL : p ∉ L := fun h => hpL' (Finset.mem_union_left _ h)
        have hp_nab : p ∉ ({a, b} : Finset (Fin n)) := fun h => hpL' (Finset.mem_union_right _ h)
        have hp_no_end : ∀ ev ∈ [ev_a] ++ E_lamD, ev.proc ≠ p := fun ev hev heq => hp_nab (heq ▸ hlam_ev_ab ev hev)
        have hp_took_mid : tookSharedStep p (E_pre ++ E_wr) = true := by
          rwa [hE'_split, tookSharedStep_append_eq_of_no_proc p _ _ hp_no_end] at hp_took'
        have hpP' : p ∈ P' := hS_to_P' p (htook_mid_S hp_nab hp_took_mid) hp_nL hp_nab
        have hid_of_pre : tookSharedStep p E₀ = true → isHidden A.owner (L ∪ {a, b}) p E' = true := fun hp_t0 =>
          claim26_hidden_of_pre A hsafe_pre hLost_pre hp_nL hp_nab
            (fun h => (Finset.mem_sdiff.1 hpP').2 (h ▸ hownX)) hwr_events rfl ⟨_, rfl⟩ hlam_ev_ab hE'_split
            (by change tookSharedStep p E_pre = true
                rw [← hTr_pre, tookSharedStep_projTrace (hP'_S hpP')]; exact hp_t0)
        have hhid' : isHidden A.owner (L ∪ {a, b}) p E' = true := by
          by_cases hat : allTook = true
          · exact hid_of_pre (htook_true hat p (Finset.mem_sdiff.1 hpP').1)
          · have hinv := hinit_inv (Bool.eq_false_iff.2 hat)
            rw [← hDR'_eq] at hpP'; rcases Finset.mem_union.1 hpP' with hpD' | hpR'
            · rcases Finset.mem_union.1 hpD' with hpDx | hpPrem
              · exact hid_of_pre (hinv.1 p (Finset.mem_sdiff.1 hpDx).1)
              · exact claim26_hidden_of_prem A.owner hp_nab
                  (fun h => (Finset.mem_sdiff.1 (hPrem_sub_P' hpPrem)).2 (h ▸ hownX))
                  (fun ev hev hpe => by
                    have hev' : ev ∈ projTrace S_pre E₀ := hTr_pre ▸ hev
                    obtain ⟨act, ha_m, ha_p⟩ := A.mem_execTrace_proc_mem (List.mem_filter.1 hev').1
                    exact hinv.2.1 p (hPr_sub (Finset.mem_sdiff.1 hpPrem).1) act ha_m (ha_p ▸ hpe))
                  (fun r' hown ev hev v hop => by
                    have hev' : ev ∈ projTrace S_pre E₀ := hTr_pre ▸ hev
                    have hprocS : ev.proc ∈ S_pre := (by simpa [projTrace] using (List.mem_filter.1 hev').2)
                    by_cases hepL : ev.proc ∈ L; · exact Finset.mem_union_left _ hepL
                    by_cases hepab : ev.proc ∈ ({a, b} : Finset (Fin n))
                    · exact Finset.mem_union_right _ hepab
                    · exfalso; exact hinv.2.2.1 ev (List.mem_filter.1 hev').1
                        (Finset.sdiff_subset (hS_to_P' ev.proc hprocS hepL hepab)) _ _ hop
                        (hown.symm ▸ Finset.mem_union_right _ (hPr_sub (Finset.mem_sdiff.1 hpPrem).1)))
                  hwr_events rfl ⟨_, rfl⟩ hlam_ev_ab hE'_split
            · exfalso
              have hpR := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hpR').1).1; have hp_noPrem : p ∉ P_rem := fun h =>
                (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hpR').1).2 (Finset.mem_sdiff.1 h).1
              simp only [tookSharedStep, List.any_append, Bool.or_eq_true, List.any_eq_true,
                Bool.and_eq_true, beq_iff_eq] at hp_took_mid
              rcases hp_took_mid with ⟨ev, hev, hevp, _⟩ | ⟨ev, hev, hevp, _⟩
              · have hev' : ev ∈ projTrace S_pre E₀ := hTr_pre ▸ hev
                obtain ⟨act, ha_m, ha_p⟩ := A.mem_execTrace_proc_mem (List.mem_filter.1 hev').1
                exact hinv.2.1 p hpR act ha_m (ha_p ▸ hevp)
              · exact hp_noPrem (hevp ▸ (hwr_events ev hev).1)
        rw [← hLost_fin] at hhid'; rw [hhid'] at hhid; cases hhid
    have hrmr_Prem : ∀ p ∈ P_rem, rmrProc A.owner p E' = rmrProc A.owner p E₀ + 1 := fun p hp => by
      have h1 := rmrProc_proj_safe A hsafe Finset.subset_union_right (hPrem_sub_S hp)
      have h2 := (rmrSetAfter_poised_sched A (fun x hx => (hPrem_poised x hx).1) hwr_step hwr_nodup).2 p hp
      simp only [show SchedAct.step p ∈ σ_wr from List.mem_map.2 ⟨p, Finset.mem_toList.2 hp, rfl⟩, ↓reduceIte] at h2
      have h3 := rmrAfter_eq_zero_of_not_mem A.owner (E_pre ++ E_wr) ([ev_a] ++ E_lamD) (p := p)
        (fun ev hev hpeq => hP'_nab (hPrem_sub_P' hp) (hpeq ▸ hlam_ev_ab ev hev))
      rw [hE'_split, rmrProc_append, rmrProc_append]; change rmrProc A.owner p E_pre + rmrAfter A.owner E_pre E_wr p +
        rmrAfter A.owner (E_pre ++ E_wr) ([ev_a] ++ E_lamD) p = rmrProc A.owner p E₀ + 1
      rw [h1, h2, h3, Nat.add_zero]
    have hrmr_noPrem : ∀ p ∈ P', p ∉ P_rem → rmrProc A.owner p E' = rmrProc A.owner p E₀ := fun p hp hp_no => by
      have h1 := rmrProc_proj_safe A hsafe Finset.subset_union_right (hP'_S hp)
      have h2 := rmrAfter_eq_zero_of_not_mem A.owner E_pre (E_wr ++ ([ev_a] ++ E_lamD)) (p := p)
        (fun ev hev heq => (List.mem_append.1 hev).elim (fun h_w => hp_no (heq ▸ (hwr_events ev h_w).1))
          (fun h_l => hP'_nab hp (heq ▸ hlam_ev_ab ev h_l)))
      rw [hE'_split, List.append_assoc, rmrProc_append]
      change rmrProc A.owner p E_pre + rmrAfter A.owner E_pre (E_wr ++ ([ev_a] ++ E_lamD)) p = rmrProc A.owner p E₀
      rw [h1, h2, Nat.add_zero]
    refine ⟨σ', Done', Rem', hsafe', hDR', hD'_sub, Finset.sdiff_subset, hcard_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hLost_fin, hDR'_eq, Finset.disjoint_left]; intro p hpP' hpLu
      exact (Finset.mem_union.1 hpLu).elim (Finset.disjoint_left.1 hdisjL (Finset.mem_sdiff.1 hpP').1) (hP'_nab hpP')
    · intro hat p hp; rw [hDR'_eq] at hp; change tookSharedStep p E' = true; rw [hE'_split]
      simp only [tookSharedStep, List.any_append, Bool.or_eq_true]; left; left
      change tookSharedStep p E_pre = true; rw [← hTr_pre, tookSharedStep_projTrace (hP'_S hp)]
      exact htook_true hat p (Finset.mem_sdiff.1 hp).1
    · intro haf; have hinv := hinit_inv haf; refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hpD'
        rcases Finset.mem_union.1 hpD' with hpDx | hpPrem
        · change tookSharedStep p E' = true; rw [hE'_split]
          simp only [tookSharedStep, List.any_append, Bool.or_eq_true]; left; left; change tookSharedStep p E_pre = true
          rw [← hTr_pre, tookSharedStep_projTrace (hP'_S (hDR'_eq ▸ Finset.mem_union_left _ hpD'))]
          exact hinv.1 p (Finset.mem_sdiff.1 hpDx).1
        · change tookSharedStep p E' = true; rw [hE'_split]
          simp only [tookSharedStep, List.any_append, Bool.or_eq_true]; left; right; exact hwr_took p hpPrem
      · intro p hpR' act hact
        have hpR := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hpR').1).1
        have hp_nPr : p ∉ P_r := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hpR').1).2
        have hpP' : p ∈ P' := hDR'_eq ▸ Finset.mem_union_right _ hpR'; dsimp only [σ'] at hact
        rcases List.mem_append.1 hact with h1 | h2
        · rcases List.mem_append.1 h1 with h11 | h12
          · rcases List.mem_append.1 h11 with h111 | h112
            · exact hinv.2.1 p hpR act (List.mem_filter.1 h111).1
            · obtain ⟨x, hx, rfl⟩ := hwr_step act h112; exact fun heq => hp_nPr (heq ▸ (Finset.mem_sdiff.1 hx).1)
          · rw [List.mem_singleton.1 h12]; exact fun heq => hP'_nab hpP' (heq ▸ Finset.mem_insert_self a {b})
        · exact fun heq => hP'_nab hpP' (heq ▸ hlam_sub_ab act h2)
      · intro ev hev hevp r' v hop hown
        have hevp' : ev.proc ∈ P' := hDR'_eq ▸ hevp; have hown' : A.owner r' ∈ P' := hDR'_eq ▸ hown
        change ev ∈ E' at hev; rw [hE'_split] at hev; rcases List.mem_append.1 hev with h1 | h2
        · rcases List.mem_append.1 h1 with h11 | h12
          · have hev' : ev ∈ projTrace S_pre E₀ := hTr_pre ▸ h11
            exact hinv.2.2.1 ev (List.mem_filter.1 hev').1 (Finset.sdiff_subset hevp') r' v hop
              (Finset.sdiff_subset hown')
          · obtain ⟨_, v', hop'⟩ := hwr_events ev h12; rw [hop'] at hop; cases hop
            exact (Finset.mem_sdiff.1 hown').2 hownX
        · exact hP'_nab hevp' (by
            rcases List.mem_cons.1 h2 with rfl | htl; simp [ev_a]; exact hlam_ev_ab ev (List.mem_cons_of_mem _ htl))
      · intro ev hev r' v hop hown
        change ev ∈ E' at hev; rw [hE'_split] at hev; rcases List.mem_append.1 hev with h1 | h2
        · rcases List.mem_append.1 h1 with h11 | h12
          · have hev' : ev ∈ projTrace S_pre E₀ := hTr_pre ▸ h11
            exact hinv.2.2.2 ev (List.mem_filter.1 hev').1 r' v hop (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hown).1).1
          · obtain ⟨_, _, hop'⟩ := hwr_events ev h12; rw [hop'] at hop; cases hop
        · rcases List.mem_cons.1 h2 with rfl | hev_lam
          · simp [ev_a] at hop
          · have hpP' : A.owner r' ∈ P' := hDR'_eq ▸ Finset.mem_union_right _ hown
            exact (Finset.mem_sdiff.1 hpP').2 (Finset.mem_union_left _ (Finset.mem_union_right _ (by
              simp only [Y, Finset.mem_filter, Finset.mem_sdiff, decide_eq_true_eq, YPred]
              refine ⟨⟨(Finset.mem_sdiff.1 hpP').1, hP'_nab hpP'⟩,
                ev, List.mem_append_right _ hev_lam, ?_, r', v, hop, Or.inl rfl⟩
              obtain ⟨act, ha_m, ha_p⟩ := A.mem_execTrace_proc_mem hev_lam
              rcases hlam act ha_m with rfl | rfl | rfl | rfl <;> simp [schedProc] at ha_p <;> simp [ha_p])))
    · intro p hp hm; rw [hDR'_eq] at hp; dsimp only [σ'] at hm
      rcases List.mem_append.1 hm with h1 | h2
      · rcases List.mem_append.1 h1 with h11 | h12
        · rcases List.mem_append.1 h11 with h111 | h112
          · exact hno_ab p (Finset.mem_sdiff.1 hp).1 (List.mem_filter.1 h111).1
          · obtain ⟨_, _, hc⟩ := hwr_step (.abort p) h112; cases hc
        · cases (List.mem_singleton.1 h12)
      · exact hP'_nab hp (by have := hlam_sub_ab (.abort p) h2; simpa [schedProc] using this)
    · intro p hpD' hpD
      exact hrmr_noPrem p (hDR'_eq ▸ Finset.mem_union_left _ hpD')
        (fun h => Finset.disjoint_left.1 hdisjDR hpD (hPr_sub (Finset.mem_sdiff.1 h).1))
    · intro p hpD' hpPr
      exact (Finset.mem_union.1 hpD').elim
        (fun h1 => absurd (hPr_sub hpPr) (Finset.disjoint_left.1 hdisjDR (Finset.mem_sdiff.1 h1).1)) (hrmr_Prem p)
    · intro p hpR'
      have hpP' : p ∈ P' := hDR'_eq ▸ Finset.mem_union_right _ hpR'
      have hpR := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hpR').1).1
      have hp_noPrem : p ∉ P_rem := fun h => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hpR').1).2 (Finset.mem_sdiff.1 h).1
      have hc'_eq : C'.proc p = C.proc p := by
        rw [hc'_other (hP'_nab hpP'), (hwr_other_eq hp_noPrem).1, (hPr_pre p (hP'_S hpP')).1]
      have hpo_C := (hRem_wr p hpR).1; have hwr_C := (hRem_wr p hpR).2
      have hpo' : PoisedRMR A E' C' p := by
        simp only [PoisedRMR, hc'_eq] at *; simp only [poisedWriteReg] at hwr_C
        cases hact : A.action p (C.proc p) <;> simp [hact] at hpo_C hwr_C ⊢; exact hpo_C
      have hwr' : (poisedWriteReg A C' p).isSome = true := by unfold poisedWriteReg at hwr_C ⊢; rwa [hc'_eq]
      exact ⟨hrmr_noPrem p hpP' hp_noPrem, hc'_eq, hpo', hwr'⟩

end PNP.EghbaliW18RoundStepCore

