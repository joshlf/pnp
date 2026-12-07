/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import PNP.Ko88SwitchingAndCollapseCodingCore

/-!
# Ko (1988) Exact `k`-Level Relativized Polynomial Hierarchy Theorems & Sharpness

This module completes the formalization of Ker-I Ko,
*"Relativized polynomial time hierarchies having exactly `k` levels"*
(STOC 1988, pp. 245–253, `doi:10.1145/62212.62235`):

1. **Multi-round simultaneous depth reduction & dual-coding fooling (Section 1):**
   Proves the base-case two-pass dual-coding non-interference lemma (`base_case_dual_coding_fooling`),
   iterates `simultaneous_reduction_round` across `k - 1` rounds on a compiled `Π_k` circuit,
   Ko's depth-`k` diagonalization tree `f_k`, and every active depth-`(k + 1)` `PSPACE` coding tree
   (`iterate_simultaneous_reduction`), and proves `ko88_depth_k_dual_coding_fooling` unconditionally
   for every `k ≥ 1`.
2. **Flagship Theorem 1 — Exact `K`-Level Collapse for Every `K : Nat` (Section 2):**
   Constructs the staged oracle `koOracle k` for every `k ≥ 1` (proving `ko88_exact_k_level_hierarchy`:
   `koDiagLang k (koOracle k) ∈ Σ_k \ Π_k`, `HasExactPHDepth (koOracle k) (k + 1)`, and
   `PSPACE^{koOracle k} = Σ_{k+1}^{P,koOracle k}`), together with the explicit `K = 0` oracle
   `koOracleZero` (`P^B = PH^B = PSPACE^B`) and `K = 1` oracle `koOracleOne`
   (`P^A ⊊ Σ_1^{P,A} = Π_1^{P,A} = PH^A = PSPACE^A`), uniting them into `ko88_all_exact_depths`
   (`∀ K : Nat, ∃ A, HasExactPHDepth A K ∧ ∀ L, InPSPACE A L ↔ InSigmaP K A L`) and the
   All-Levels Relativization Independence Corollary (`ko88_relativization_independence_all_levels`).
3. **Flagship Theorem 2 — Coding-Depth & Query-Budget Sharpness + Kernel Witnesses (Section 3):**
   Proves coding-depth sharpness (`coding_too_shallow_collapses_below`: placing `PSPACE` coding at
   depth `k` collapses `Σ_k = Π_k = PH = PSPACE` immediately), exponential query-budget sharpness
   (`exp_queries_break_fooling`: width-`m` CNF and depth-`m^k` DT compute `f_k` with zero error),
   and concrete small-`k`, small-`n` `decide`/`rfl` witnesses executing `evalKoTree`, `ExtBlockState`,
   coding-slice decoding, and depth-vs-query fooling directly inside the Lean kernel.
-/

set_option autoImplicit false

namespace PNP.Ko88

/-! ## Section 1: Base-Case Dual-Coding Fooling & `(k - 1)`-Round Depth Reduction -/

/-- **Base-Case Two-Pass Dual-Coding Non-Interference Lemma (`base_case_dual_coding_fooling`):**
At depth `0` (after `k - 1` simultaneous reduction rounds), given an `s`-CNF `C : AltCircuit Word 0 false`,
a surviving depth-1 `OR` of `m_d > s` diagonalization variables `diagVars`, and a list of active
queries `activeQs` sorted by non-decreasing length whose surviving depth-2 `AND`-of-`OR`s have
fan-ins `M0 q > s` and `M1 q > s` and live strictly above `|q|`, there exists an oracle `A_out`
agreeing with `A_base` off the surviving variables such that:
1. `evalDiag(A_out) ≠ AltCircuit.eval A_out 0 false C`, AND
2. for EVERY `q ∈ activeQs`, `evalCode_q(A_out) = univPSPACE A_out q`. -/
theorem base_case_dual_coding_fooling
    {s m_d : Nat} (A_base : Oracle) (C : AltCircuit Word 0 false)
    (hC_width : AltCircuit.maxWidth 0 false C ≤ s)
    (hmd : s < m_d) (diagVars : Fin m_d → Word) (hdiag_inj : Function.Injective diagVars)
    (activeQs : List Word) (hqs_nd : activeQs.Nodup)
    (hqs_sorted : activeQs.Pairwise (fun q₁ q₂ => q₁.length ≤ q₂.length))
    (M0 M1 : Word → Nat) (hM0 : ∀ q ∈ activeQs, s < M0 q) (hM1 : ∀ q ∈ activeQs, s < M1 q)
    (codeVars : (q : Word) → Fin (M0 q) → Fin (M1 q) → Word)
    (hcode_len : ∀ q ∈ activeQs, ∀ i j, q.length < (codeVars q i j).length)
    (hcode_disj_diag : ∀ q ∈ activeQs, ∀ i j i', codeVars q i j ≠ diagVars i')
    (hcode_inj : ∀ q₁ ∈ activeQs, ∀ q₂ ∈ activeQs, ∀ i₁ j₁ i₂ j₂,
      codeVars q₁ i₁ j₁ = codeVars q₂ i₂ j₂ →
        ∃ (hq : q₁ = q₂), (hq ▸ i₁) = i₂ ∧ (hq ▸ j₁) = j₂) :
    ∃ A_out : Oracle,
      (∀ w : Word, (∀ i, diagVars i ≠ w) → (∀ q ∈ activeQs, ∀ i j, codeVars q i j ≠ w) →
        A_out w = A_base w) ∧
      ((List.finRange m_d).any (fun i => A_out (diagVars i)) ≠ AltCircuit.eval A_out 0 false C) ∧
      (∀ q ∈ activeQs,
        (List.finRange (M0 q)).all (fun i =>
          (List.finRange (M1 q)).any (fun j => A_out (codeVars q i j))) = univPSPACE A_out q) := by
  classical
  have hfill_one : ∀ (q : Word), q ∈ activeQs → ∀ (A : Oracle) (frozen : Finset Word),
      frozen.card ≤ s → ∀ b : Bool,
      ∃ A' : Oracle,
        (∀ w : Word, (∀ i j, codeVars q i j ≠ w) → A' w = A w) ∧
        (∀ w ∈ frozen, A' w = A w) ∧
        ((List.finRange (M0 q)).all (fun i =>
          (List.finRange (M1 q)).any (fun j => A' (codeVars q i j))) = b) := by
    intro q hq A frozen hfr b
    have hM0q : s < M0 q := hM0 q hq
    have hM1q : s < M1 q := hM1 q hq
    cases b with
    | true =>
      let A' : Oracle := fun w => if w ∉ frozen ∧ ∃ i j, codeVars q i j = w then true else A w
      refine ⟨A', ?_, ?_, ?_⟩
      · intro w hnot; dsimp only [A']
        simp only [show ¬(w ∉ frozen ∧ ∃ i j, codeVars q i j = w) from fun ⟨_, i, j, h⟩ => hnot i j h,
          ↓reduceIte]
      · intro w hw; dsimp only [A']; simp [hw]
      · rw [List.all_eq_true]; intro i _; rw [List.any_eq_true]
        have hlt : (Finset.univ.filter (fun j : Fin (M1 q) => codeVars q i j ∈ frozen)).card <
            (Finset.univ : Finset (Fin (M1 q))).card := by
          have hinj_j : Function.Injective (fun j : Fin (M1 q) => codeVars q i j) := by
            intro j₁ j₂ heq
            obtain ⟨_, _, hj⟩ := hcode_inj q hq q hq i j₁ i j₂ heq
            exact hj
          have hle : (Finset.univ.filter (fun j : Fin (M1 q) => codeVars q i j ∈ frozen)).card ≤ frozen.card := by
            calc _ = ((Finset.univ.filter (fun j : Fin (M1 q) => codeVars q i j ∈ frozen)).image
                  (fun j => codeVars q i j)).card := (Finset.card_image_of_injective _ hinj_j).symm
              _ ≤ frozen.card := Finset.card_le_card (fun w hw => by
                  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
                  rcases hw with ⟨j, hj, rfl⟩; exact hj)
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨j, _, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjnot
        refine ⟨j, List.mem_finRange j, ?_⟩
        dsimp only [A']
        simp only [hjnot, not_false_eq_true, true_and,
          show ∃ i' j', codeVars q i' j' = codeVars q i j from ⟨i, j, rfl⟩, ↓reduceIte]
    | false =>
      let hitRows : Finset (Fin (M0 q)) :=
        Finset.univ.filter (fun i : Fin (M0 q) => ∃ j : Fin (M1 q), codeVars q i j ∈ frozen)
      have hhit_lt : hitRows.card < (Finset.univ : Finset (Fin (M0 q))).card := by
        have hle : hitRows.card ≤ frozen.card := by
          let pick : Fin (M0 q) → Word := fun i =>
            if h : ∃ j : Fin (M1 q), codeVars q i j ∈ frozen
            then codeVars q i (Classical.choose h) else []
          have hinj_on : Set.InjOn pick hitRows := by
            intro i₁ hi₁ i₂ hi₂ heq
            simp only [Finset.mem_coe, hitRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            simp only [pick, hi₁, hi₂, ↓reduceDIte] at heq
            obtain ⟨_, hi_eq, _⟩ := hcode_inj q hq q hq i₁ _ i₂ _ heq
            exact hi_eq
          calc hitRows.card = (hitRows.image pick).card := (Finset.card_image_of_injOn hinj_on).symm
            _ ≤ frozen.card := Finset.card_le_card (fun w hw => by
                simp only [Finset.mem_image, hitRows, Finset.mem_filter, Finset.mem_univ, true_and] at hw
                rcases hw with ⟨i, hi, rfl⟩
                simp only [pick, hi, ↓reduceDIte]
                exact Classical.choose_spec hi)
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hhit_lt
      simp only [hitRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
      push Not at hi₀
      let A' : Oracle := fun w => if ∃ j : Fin (M1 q), codeVars q i₀ j = w then false else A w
      refine ⟨A', ?_, ?_, ?_⟩
      · intro w hnot; dsimp only [A']
        simp only [show ¬∃ j, codeVars q i₀ j = w from fun ⟨j, hj⟩ => hnot i₀ j hj, ↓reduceIte]
      · intro w hw; dsimp only [A']
        simp only [show ¬∃ j, codeVars q i₀ j = w from fun ⟨j, hj⟩ => hi₀ j (hj.symm ▸ hw), ↓reduceIte]
      · rw [List.all_eq_false]; refine ⟨i₀, List.mem_finRange i₀, ?_⟩
        intro hany; rw [List.any_eq_true] at hany; rcases hany with ⟨j, _, hj⟩
        dsimp only [A'] at hj
        simp only [show ∃ j', codeVars q i₀ j' = codeVars q i₀ j from ⟨j, rfl⟩, ↓reduceIte] at hj
        exact Bool.noConfusion hj
  have hfill_list : ∀ (qs : List Word),
      (∀ q ∈ qs, q ∈ activeQs) → qs.Nodup → qs.Pairwise (fun q₁ q₂ => q₁.length ≤ q₂.length) →
      ∀ (A : Oracle) (frozen : Finset Word), frozen.card ≤ s →
      ∃ A' : Oracle,
        (∀ w : Word, (∀ q ∈ qs, ∀ i j, codeVars q i j ≠ w) → A' w = A w) ∧
        (∀ w ∈ frozen, A' w = A w) ∧
        (∀ q ∈ qs,
          (List.finRange (M0 q)).all (fun i =>
            (List.finRange (M1 q)).any (fun j => A' (codeVars q i j))) = univPSPACE A' q) := by
    intro qs; induction qs with
    | nil => intro _ _ _ A _ _; exact ⟨A, fun _ _ => rfl, fun _ _ => rfl, by simp⟩
    | cons q₀ qs ih =>
      intro hsub hnd hpw A frozen hfr
      simp only [List.nodup_cons] at hnd; simp only [List.pairwise_cons] at hpw
      have hq₀ : q₀ ∈ activeQs := hsub q₀ (List.mem_cons_self ..)
      obtain ⟨A₁, hA₁_out, hA₁_fr, hA₁_eval⟩ := hfill_one q₀ hq₀ A frozen hfr (univPSPACE A q₀)
      obtain ⟨A₂, hA₂_out, hA₂_fr, hA₂_eval⟩ := ih
        (fun q hq => hsub q (List.mem_cons_of_mem q₀ hq)) hnd.2 hpw.2 A₁ frozen hfr
      refine ⟨A₂, ?_, ?_, ?_⟩
      · intro w hnot
        rw [hA₂_out w (fun q hq => hnot q (List.mem_cons_of_mem q₀ hq)),
          hA₁_out w (hnot q₀ (List.mem_cons_self ..))]
      · intro w hw; rw [hA₂_fr w hw, hA₁_fr w hw]
      · intro q hq; simp only [List.mem_cons] at hq
        rcases hq with rfl | hmem
        · have htree_eq : ∀ i j, A₂ (codeVars q i j) = A₁ (codeVars q i j) := by
            intro i j; apply hA₂_out; intro q' hq' i' j' heq
            obtain ⟨hq_eq, _, _⟩ := hcode_inj q' (hsub q' (List.mem_cons_of_mem q hq')) q hq₀ i' j' i j heq
            exact hnd.1 (hq_eq ▸ hq')
          have hu_eq : univPSPACE A₂ q = univPSPACE A q := by
            apply univPSPACE_depends_only_le; intro w hw
            rw [hA₂_out w (fun q' hq' i' j' heq => by
              have hlt := hcode_len q' (hsub q' (List.mem_cons_of_mem q hq')) i' j'
              have hle := hpw.1 q' hq'; rw [heq] at hlt; omega),
              hA₁_out w (fun i' j' heq => by
              have hlt := hcode_len q hq₀ i' j'; rw [heq] at hlt; omega)]
          rw [hu_eq, ← hA₁_eval]; simp only [htree_eq]
        · exact hA₂_eval q hmem
  let A_0 : Oracle := fun w => if ∃ i : Fin m_d, diagVars i = w then false else A_base w
  obtain ⟨A_1, hA1_out, _, hA1_code⟩ := hfill_list activeQs (fun _ h => h) hqs_nd hqs_sorted A_0 ∅ (Nat.zero_le s)
  have hA1_diag : ∀ i : Fin m_d, A_1 (diagVars i) = false := by
    intro i; rw [hA1_out (diagVars i) (fun q hq i' j' => hcode_disj_diag q hq i' j' i)]
    dsimp only [A_0]; simp only [show ∃ i', diagVars i' = diagVars i from ⟨i, rfl⟩, ↓reduceIte]
  have hdiag1_false : (List.finRange m_d).any (fun i => A_1 (diagVars i)) = false := by
    rw [List.any_eq_false]; intro i _; simp [hA1_diag i]
  cases hC1 : AltCircuit.eval A_1 0 false C with
  | true =>
    refine ⟨A_1, ?_, by rw [hdiag1_false, hC1]; exact Bool.false_ne_true, hA1_code⟩
    intro w hnd hnc; rw [hA1_out w hnc]; dsimp only [A_0]
    simp only [show ¬∃ i, diagVars i = w from fun ⟨i, hi⟩ => hnd i hi, ↓reduceIte]
  | false =>
    simp only [AltCircuit.eval, List.all_eq_false] at hC1
    rcases hC1 with ⟨cl, hclC, hcl_false⟩
    have hcl_len : cl.length ≤ s := le_trans ((foldl_max_ge List.length C 0).2 cl hclC) hC_width
    let frozen : Finset Word := (cl.map Lit.var).toFinset
    have hfr_card : frozen.card ≤ s := by
      calc frozen.card ≤ (cl.map Lit.var).length := List.toFinset_card_le _
        _ = cl.length := List.length_map _
        _ ≤ s := hcl_len
    have hdiag_lt : (Finset.univ.filter (fun i : Fin m_d => diagVars i ∈ frozen)).card <
        (Finset.univ : Finset (Fin m_d)).card := by
      have hle : (Finset.univ.filter (fun i : Fin m_d => diagVars i ∈ frozen)).card ≤ frozen.card := by
        calc _ = ((Finset.univ.filter (fun i : Fin m_d => diagVars i ∈ frozen)).image diagVars).card :=
              (Finset.card_image_of_injective _ hdiag_inj).symm
          _ ≤ frozen.card := Finset.card_le_card (fun w hw => by
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              rcases hw with ⟨i, hi, rfl⟩; exact hi)
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i₀, _, hi₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hdiag_lt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀_not
    let A_2 : Oracle := fun w => if w = diagVars i₀ then true else A_1 w
    obtain ⟨A_3, hA3_out, hA3_fr, hA3_code⟩ := hfill_list activeQs (fun _ h => h) hqs_nd hqs_sorted
      A_2 frozen hfr_card
    refine ⟨A_3, ?_, ?_, hA3_code⟩
    · intro w hnd hnc; rw [hA3_out w hnc]; dsimp only [A_2]
      have hne0 : w ≠ diagVars i₀ := Ne.symm (hnd i₀)
      simp only [hne0, ↓reduceIte]
      rw [hA1_out w hnc]; dsimp only [A_0]
      simp only [show ¬∃ i, diagVars i = w from fun ⟨i, hi⟩ => hnd i hi, ↓reduceIte]
    · have hdiag3_true : (List.finRange m_d).any (fun i => A_3 (diagVars i)) = true := by
        rw [List.any_eq_true]; refine ⟨i₀, List.mem_finRange i₀, ?_⟩
        rw [hA3_out (diagVars i₀) (fun q hq i' j' => hcode_disj_diag q hq i' j' i₀)]
        simp [A_2]
      have hC3_false : AltCircuit.eval A_3 0 false C = false := by
        simp only [AltCircuit.eval, List.all_eq_false]; refine ⟨cl, hclC, ?_⟩
        intro hany; apply hcl_false; rw [List.any_eq_true] at hany ⊢
        rcases hany with ⟨l, hl, hlt⟩; refine ⟨l, hl, ?_⟩
        have hl_fr : l.var ∈ frozen := by
          simp only [frozen, List.mem_toFinset, List.mem_map]; exact ⟨l, hl, rfl⟩
        have hne_i0 : l.var ≠ diagVars i₀ := fun heq => hi₀_not (heq ▸ hl_fr)
        have hagree : A_3 l.var = A_1 l.var := by
          rw [hA3_fr l.var hl_fr]; dsimp only [A_2]; simp [hne_i0]
        simpa [Lit.eval, hagree] using hlt
      rw [hdiag3_true, hC3_false]; exact Bool.noConfusion

/-- Complete duplicate-free, length-sorted list of all binary words of length `≤ t`. -/
def wordsUpTo (t : Nat) : List Word :=
  ((List.range (t + 1)).map wordsOfLen).flatten

/-- Membership in `wordsUpTo t` holds iff `w.length ≤ t`. -/
theorem mem_wordsUpTo_iff (t : Nat) (w : Word) : w ∈ wordsUpTo t ↔ w.length ≤ t := by
  simp only [wordsUpTo, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, hw⟩
    rw [mem_wordsOfLen_iff] at hw; omega
  · intro hw
    exact ⟨wordsOfLen w.length, ⟨w.length, by omega, rfl⟩, (mem_wordsOfLen_iff _ _).mpr rfl⟩

/-- `wordsOfLen m` is duplicate-free. -/
theorem wordsOfLen_nodup (m : Nat) : (wordsOfLen m).Nodup := by
  induction m with
  | zero => simp [wordsOfLen]
  | succ m ih =>
    simp only [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2), ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, rfl⟩; simp at hab

/-- `wordsUpTo t` is duplicate-free, length-sorted, and has length `< 2 ^ (t + 1)`. -/
theorem wordsUpTo_props (t : Nat) :
    (wordsUpTo t).Nodup ∧
    (wordsUpTo t).Pairwise (fun w₁ w₂ => w₁.length ≤ w₂.length) ∧
    (wordsUpTo t).length < 2 ^ (t + 1) := by
  induction t with
  | zero => simp [wordsUpTo, wordsOfLen]
  | succ t ih =>
    have hsplit : wordsUpTo (t + 1) = wordsUpTo t ++ wordsOfLen (t + 1) := by
      simp [wordsUpTo, List.range_succ]
    rw [hsplit]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨ih.1, wordsOfLen_nodup (t + 1), fun a ha b hb hab => ?_⟩
      rw [mem_wordsUpTo_iff] at ha; rw [mem_wordsOfLen_iff] at hb; subst hab; omega
    · rw [List.pairwise_append]
      refine ⟨ih.2.1, ?_, fun a ha b hb => ?_⟩
      · apply List.pairwise_iff_getElem.mpr
        intro i j hi hj _
        have h1 := (mem_wordsOfLen_iff (t + 1) _).mp (List.getElem_mem hi)
        have h2 := (mem_wordsOfLen_iff (t + 1) _).mp (List.getElem_mem hj)
        omega
      · rw [mem_wordsUpTo_iff] at ha; rw [mem_wordsOfLen_iff] at hb; omega
    · rw [List.length_append, wordsOfLen_length, pow_succ']; omega

/-- Active coding queries at stage `(k, n, t)`: all words `q` with `diagAddrLen k n ≤ |q|` and
`codeAddrLen k |q| ≤ t`, in non-decreasing length order without duplicates. -/
def activeQueries (k n t : Nat) : List Word :=
  (wordsUpTo t).filter (fun q => decide (diagAddrLen k n ≤ q.length ∧ codeAddrLen k q.length ≤ t))

/-- Membership, `Nodup`, and length-sortedness of `activeQueries k n t`. -/
theorem activeQueries_props (k n t : Nat) :
    (∀ q, q ∈ activeQueries k n t ↔ diagAddrLen k n ≤ q.length ∧ codeAddrLen k q.length ≤ t) ∧
    (activeQueries k n t).Nodup ∧
    (activeQueries k n t).Pairwise (fun q₁ q₂ => q₁.length ≤ q₂.length) := by
  refine ⟨fun q => ?_, (wordsUpTo_props t).1.filter _, (wordsUpTo_props t).2.1.filter _⟩
  simp only [activeQueries, List.mem_filter, mem_wordsUpTo_iff, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨by have := codeAddrLen_gt k q.length; omega, h⟩⟩

/-- Exact identity for the sum of `diagWidth`s below level `m`:
`(∑_{j < m} diagWidth j u) + 2 * u = diagWidth m u`. -/
theorem sum_diagWidth_add_two (m u : Nat) :
    ((List.range m).map (fun j => diagWidth j u)).sum + 2 * u = diagWidth m u := by
  induction m with
  | zero => simp [diagWidth]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    have hpow : diagWidth (m + 1) u = diagWidth m u + diagWidth m u := by
      unfold diagWidth; rw [pow_succ']; ring
    omega

/-- Product of `2 ^ diagWidth j u` for `j < m` equals `2 ^ (∑_{j < m} diagWidth j u)`. -/
theorem prod_two_pow_diagWidth (m u : Nat) :
    ((List.range m).map (fun j => 2 ^ diagWidth j u)).prod * 2 ^ (2 * u) = 2 ^ diagWidth m u := by
  have hprod : ∀ l : List Nat, (l.map (fun a => 2 ^ a)).prod = 2 ^ l.sum := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
  have hm := hprod ((List.range m).map (fun j => diagWidth j u))
  rw [List.map_map] at hm
  change ((List.range m).map (fun j => 2 ^ diagWidth j u)).prod =
    2 ^ ((List.range m).map (fun j => diagWidth j u)).sum at hm
  rw [hm, ← pow_add, sum_diagWidth_add_two]

/-- Geometric series upper bound in `ℚ`: `∑_{i < d} (1 : ℚ) / 2 ^ (a + i) ≤ 2 / 2 ^ a`. -/
theorem rat_geom_sum_le (a d : Nat) :
    ∑ i ∈ Finset.range d, ((1 : ℚ) / ((2 ^ (a + i) : Nat) : ℚ)) ≤ (2 : ℚ) / ((2 ^ a : Nat) : ℚ) := by
  induction d generalizing a with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
  | succ d ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ i ∈ Finset.range d, ((1 : ℚ) / ((2 ^ (a + (i + 1)) : Nat) : ℚ)) =
        ∑ i ∈ Finset.range d, ((1 : ℚ) / ((2 ^ ((a + 1) + i) : Nat) : ℚ)) := by
      apply Finset.sum_congr rfl; intro i _
      have : a + (i + 1) = (a + 1) + i := by omega
      rw [this]
    rw [hshift]
    have h1 := ih (a + 1)
    have hpow : ((2 ^ (a + 1) : Nat) : ℚ) = 2 * ((2 ^ a : Nat) : ℚ) := by
      rw [pow_succ']; push_cast; rfl
    have hpos : (0 : ℚ) < ((2 ^ a : Nat) : ℚ) := by positivity
    rw [hpow] at h1
    have h2 : (2 : ℚ) / (2 * ((2 ^ a : Nat) : ℚ)) = (1 : ℚ) / ((2 ^ a : Nat) : ℚ) :=
      (div_eq_div_iff (by positivity) (ne_of_gt hpos)).mpr (by ring)
    rw [h2] at h1
    simp only [Nat.add_zero]
    have h3 : (1 : ℚ) / ((2 ^ a : Nat) : ℚ) + (1 : ℚ) / ((2 ^ a : Nat) : ℚ) =
        (2 : ℚ) / ((2 ^ a : Nat) : ℚ) := by ring
    linarith

/-- Integer-division reciprocal bound: if `1 ≤ L` and `L ≤ M`, then `M ≤ 2 * L * (M / L)`. -/
theorem nat_le_two_mul_div {M L : Nat} (hL : 1 ≤ L) (hLM : L ≤ M) : M ≤ 2 * L * (M / L) := by
  have h1 : 1 ≤ M / L := Nat.div_pos hLM (by omega)
  have hmod : M % L < L := Nat.mod_lt M (by omega)
  have hdiv := Nat.div_add_mod M L
  nlinarith

/-- Helper: `compileQuantCircuit` has `leafBudget ≤ (2 ^ w) ^ d`. -/
theorem compileQuantCircuit_leafBudget_le (w maxLen fuel : Nat) (prog : WordProg) (x : Word) :
    ∀ (d : Nat) (pol : Bool) (acc : List Word),
      AltCircuit.leafBudget d pol (compileQuantCircuit w maxLen fuel prog x d pol acc) ≤ (2 ^ w) ^ d
  | 0, _, _ => le_refl 1
  | d + 1, pol, acc => by
    simp only [compileQuantCircuit, AltCircuit.leafBudget, List.map_map, Function.comp_def]
    have hsum : ∀ l : List Word,
        (l.map (fun y => AltCircuit.leafBudget d (!pol)
          (compileQuantCircuit w maxLen fuel prog x d (!pol) (acc ++ [y])))).sum ≤
        l.length * (2 ^ w) ^ d := by
      intro l; induction l with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := compileQuantCircuit_leafBudget_le w maxLen fuel prog x d (!pol) (acc ++ [y])
        nlinarith
    have hpow_ge1 : 1 ≤ (2 ^ w) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    apply max_le hpow_ge1
    calc _ ≤ (wordsOfLen w).length * (2 ^ w) ^ d := hsum (wordsOfLen w)
      _ = (2 ^ w) ^ (d + 1) := by rw [wordsOfLen_length, pow_succ']

/-- Dimension schedule of tree `a : Fin (1 + qs.length)` after `r` rounds of simultaneous
reduction (`0 ≤ r ≤ k - 1`, `k ≥ 1`, stride `L`).
Tree `0` is `diagTree` (length `k - r`); tree `j + 1` is `codeTree qs[j]` (length `k + 1 - r`). -/
def roundDims (k n L r : Nat) (qs : List Word) (a : Fin (1 + qs.length)) : List Nat :=
  if h0 : a.val = 0 then
    (List.range (k - 1 - r)).map (fun j => 2 ^ diagWidth j n) ++
      [if r = 0 then 2 ^ diagWidth (k - 1) n else 2 ^ diagWidth (k - 1 - r) n / L]
  else
    let u := (qs[a.val - 1]'(by omega)).length
    (List.range (k - r)).map (fun j => 2 ^ diagWidth j u) ++
      [if r = 0 then 2 ^ diagWidth k u else 2 ^ diagWidth (k - r) u / L]

/-- Injectivity of dependent transport `h ▸ x` along any equality `h : a = b`. -/
theorem cast_inj {α : Type*} {P : α → Type*} {a b : α} (h : a = b) {x y : P a}
    (heq : (h ▸ x) = (h ▸ y)) : x = y := by
  subst h; exact heq

/-- Left-right round-trip identity for dependent transport `h ▸ x`. -/
theorem cast_lr {α : Type*} {P : α → Type*} {a b : α} (h : a = b) (x : P a) :
    h.symm ▸ (h ▸ x) = x := by
  subst h; rfl

/-- Right-left round-trip identity for dependent transport `h ▸ x`. -/
theorem cast_rl {α : Type*} {P : α → Type*} {a b : α} (h : a = b) (x : P b) :
    h ▸ (h.symm ▸ x) = x := by
  subst h; rfl

/-- Injectivity of transport along an equality of `TreeIdx` dimension lists. -/
theorem treeIdx_cast_inj {d₁ d₂ : List Nat} (h : d₁ = d₂) {x y : TreeIdx d₁}
    (heq : (h ▸ x) = (h ▸ y)) : x = y :=
  cast_inj h heq

/-- Transporting an `AltCircuit` across a depth equality preserves width, leaf budget, and eval. -/
theorem altCircuit_cast_props {V : Type*} {d₁ d₂ : Nat} (hd : d₁ = d₂) (p : Bool)
    (C : AltCircuit V d₁ p) :
    AltCircuit.maxWidth d₂ p (hd ▸ C) = AltCircuit.maxWidth d₁ p C ∧
    AltCircuit.leafBudget d₂ p (hd ▸ C) = AltCircuit.leafBudget d₁ p C ∧
    ∀ α, AltCircuit.eval α d₂ p (hd ▸ C) = AltCircuit.eval α d₁ p C := by
  subst hd; exact ⟨rfl, rfl, fun _ => rfl⟩

/-- Helper: `0 < 1 + m`. -/
theorem zero_lt_one_add (m : Nat) : 0 < 1 + m := by omega

/-- Helper: `j < m → j + 1 < 1 + m`. -/
theorem succ_lt_one_add {j m : Nat} (h : j < m) : j + 1 < 1 + m := by omega

/-- Splitting a rational sum over `Fin (1 + m)` into index `0` plus `j + 1` (`j : Fin m`). -/
theorem fin_sum_one_add (m : Nat) (f : Fin (1 + m) → ℚ) :
    ∑ a : Fin (1 + m), f a = f ⟨0, zero_lt_one_add m⟩ +
      ∑ j : Fin m, f ⟨j.val + 1, succ_lt_one_add j.isLt⟩ := by
  let g : Fin m → Fin (1 + m) := fun j => ⟨j.val + 1, succ_lt_one_add j.isLt⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [g] at this; omega)
  have hmem : (⟨0, zero_lt_one_add m⟩ : Fin (1 + m)) ∉ Finset.univ.image g := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj; have := congrArg Fin.val hj; dsimp only [g] at this; omega
  have huniv : (Finset.univ : Finset (Fin (1 + m))) =
      insert ⟨0, zero_lt_one_add m⟩ (Finset.univ.image g) := by
    ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    by_cases h0 : a.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr ⟨⟨a.val - 1, by omega⟩, Fin.ext (by dsimp only [g]; omega)⟩
  rw [huniv, Finset.sum_insert hmem, Finset.sum_image (fun x _ y _ h => hg_inj h)]

/-- Fiberwise geometric bound for the sum of `2 * L / 2 ^ (2 * |q|)` over any duplicate-free
list `qs` of words with lengths in `[2 * n, t]`. -/
theorem code_reciprocal_sum_le (L n t : Nat) (qs : List Word)
    (hnd : qs.Nodup) (hlen : ∀ j : Fin qs.length, 2 * n ≤ qs[j.val].length ∧ qs[j.val].length ≤ t) :
    ∑ j : Fin qs.length, ((2 * L : Nat) : ℚ) / ((2 ^ (2 * qs[j.val].length) : Nat) : ℚ) ≤
      ((4 * L : Nat) : ℚ) / ((2 ^ (2 * n) : Nat) : ℚ) := by
  have hfib_sum : ∑ j : Fin qs.length, ((2 * L : Nat) : ℚ) / ((2 ^ (2 * qs[j.val].length) : Nat) : ℚ) ≤
      ∑ d ∈ Finset.range (t + 1 - 2 * n),
        ((2 * L : Nat) : ℚ) / ((2 ^ (2 * n + d) : Nat) : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin qs.length => qs[j.val].length - 2 * n)
      (t := Finset.range (t + 1 - 2 * n)) (fun j _ => Finset.mem_range.mpr (by
        have := hlen j; omega))]
    have hle_s : ∀ (S0 : Finset Nat) (f g : Nat → ℚ), (∀ x ∈ S0, f x ≤ g x) →
        ∑ x ∈ S0, f x ≤ ∑ x ∈ S0, g x := by
      intro S0 f g hfg
      induction S0 using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact add_le_add (hfg a (Finset.mem_cons_self a s))
          (ih (fun x hx => hfg x (Finset.mem_cons_of_mem hx)))
    apply hle_s
    intro d _
    let fib := Finset.univ.filter (fun j : Fin qs.length => qs[j.val].length - 2 * n = d)
    have hfib_card : fib.card ≤ 2 ^ (2 * n + d) := by
      have hinj_q : Set.InjOn (fun j : Fin qs.length => qs[j.val]) fib := by
        intro j₁ _ j₂ _ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      calc fib.card = (fib.image (fun j : Fin qs.length => qs[j.val])).card :=
            (Finset.card_image_of_injOn hinj_q).symm
        _ ≤ (wordsOfLen (2 * n + d)).toFinset.card := Finset.card_le_card (fun w hw => by
            simp only [Finset.mem_image, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rcases hw with ⟨j, hj, rfl⟩
            rw [List.mem_toFinset, mem_wordsOfLen_iff]
            have := hlen j; omega)
        _ ≤ (wordsOfLen (2 * n + d)).length := List.toFinset_card_le _
        _ = 2 ^ (2 * n + d) := wordsOfLen_length _
    have hconst : ∑ j ∈ fib, ((2 * L : Nat) : ℚ) / ((2 ^ (2 * qs[j.val].length) : Nat) : ℚ) =
        (fib.card : ℚ) * (((2 * L : Nat) : ℚ) / ((2 ^ (2 * (2 * n + d)) : Nat) : ℚ)) := by
      have heq_f : ∀ j ∈ fib,
          ((2 * L : Nat) : ℚ) / ((2 ^ (2 * qs[j.val].length) : Nat) : ℚ) =
            ((2 * L : Nat) : ℚ) / ((2 ^ (2 * (2 * n + d)) : Nat) : ℚ) := by
        intro j hj
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlenj := hlen j
        have heq_l : qs[j.val].length = 2 * n + d := by omega
        rw [heq_l]
      rw [Finset.sum_congr rfl heq_f, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hpow2 : ((2 ^ (2 * (2 * n + d)) : Nat) : ℚ) =
        ((2 ^ (2 * n + d) : Nat) : ℚ) * ((2 ^ (2 * n + d) : Nat) : ℚ) := by
      rw [show 2 * (2 * n + d) = (2 * n + d) + (2 * n + d) by omega, pow_add]; push_cast; rfl
    have hfc : (fib.card : ℚ) ≤ ((2 ^ (2 * n + d) : Nat) : ℚ) := by exact_mod_cast hfib_card
    have hpos_d : (0 : ℚ) < ((2 ^ (2 * n + d) : Nat) : ℚ) := by positivity
    have hnonneg : (0 : ℚ) ≤ ((2 * L : Nat) : ℚ) / ((2 ^ (2 * (2 * n + d)) : Nat) : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (fib.card : ℚ) * (((2 * L : Nat) : ℚ) / ((2 ^ (2 * (2 * n + d)) : Nat) : ℚ))
        ≤ ((2 ^ (2 * n + d) : Nat) : ℚ) *
            (((2 * L : Nat) : ℚ) / ((2 ^ (2 * (2 * n + d)) : Nat) : ℚ)) :=
          mul_le_mul_of_nonneg_right hfc hnonneg
      _ = ((2 * L : Nat) : ℚ) / ((2 ^ (2 * n + d) : Nat) : ℚ) := by
          rw [hpow2, ← mul_div_assoc, mul_div_mul_left _ _ (ne_of_gt hpos_d)]
  have hgeom : ∑ d ∈ Finset.range (t + 1 - 2 * n),
      ((2 * L : Nat) : ℚ) / ((2 ^ (2 * n + d) : Nat) : ℚ) ≤
      ((4 * L : Nat) : ℚ) / ((2 ^ (2 * n) : Nat) : ℚ) := by
    have hmul_sum : ∀ (S0 : Finset Nat) (c : ℚ) (f : Nat → ℚ),
        c * ∑ x ∈ S0, f x = ∑ x ∈ S0, c * f x := by
      intro S0 c f
      induction S0 using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, mul_add, ih]
    have hpull : ∑ d ∈ Finset.range (t + 1 - 2 * n),
        ((2 * L : Nat) : ℚ) / ((2 ^ (2 * n + d) : Nat) : ℚ) =
        ((2 * L : Nat) : ℚ) * ∑ d ∈ Finset.range (t + 1 - 2 * n),
          ((1 : ℚ) / ((2 ^ (2 * n + d) : Nat) : ℚ)) := by
      rw [hmul_sum]; apply Finset.sum_congr rfl; intro d _; ring
    rw [hpull]
    have hg := rat_geom_sum_le (2 * n) (t + 1 - 2 * n)
    have h2L : (0 : ℚ) ≤ ((2 * L : Nat) : ℚ) := by positivity
    have hm := mul_le_mul_of_nonneg_left hg h2L
    have h4L : ((2 * L : Nat) : ℚ) * ((2 : ℚ) / ((2 ^ (2 * n) : Nat) : ℚ)) =
        ((4 * L : Nat) : ℚ) / ((2 ^ (2 * n) : Nat) : ℚ) := by push_cast; ring
    linarith
  exact le_trans hfib_sum hgeom

/-- Top polarity of tree `a : Fin (1 + qs.length)` (`true` = `OR` for `diagTree`,
`false` = `AND` for every `codeTree q`). -/
def roundTopPol (qs : List Word) (a : Fin (1 + qs.length)) : Bool :=
  a.val == 0

/-- **Multi-Round Simultaneous Depth Reduction (`iterate_simultaneous_reduction`):**
Iterates `simultaneous_reduction_round` for `r` rounds (`0 ≤ r ≤ k - 1`, `k ≥ 1`) starting from
an initial depth-`(k - 1)` top-`AND` circuit `C₀`, `diagTree`, and all `codeTree q` (`q ∈ qs`),
reducing the circuit depth from `k - 1` to `k - 1 - r` and every tree's depth by `r`. -/
theorem iterate_simultaneous_reduction
    {k n t S s B : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n) (ht : diagAddrLen k n ≤ t)
    (hs1 : 1 ≤ s) (hB1 : 1 ≤ B) (hBt : t + 3 ≤ B) (h4S : 4 * S < 4 ^ s)
    (hExp : (s + 12) * ((16 * s + 1) * B) < 2 ^ (2 * n))
    (A_pre : Oracle) (C₀ : AltCircuit Word (k - 1) false)
    (hS₀ : AltCircuit.leafBudget (k - 1) false C₀ ≤ S)
    (hw₀ : AltCircuit.maxWidth (k - 1) false C₀ ≤ s) :
    let L := (16 * s + 1) * B
    let qs := activeQueries k n t
    ∀ r : Nat, r ≤ k - 1 →
      ∃ (A_r : Oracle)
        (C_r : AltCircuit Word (k - 1 - r) false)
        (addr_r : (a : Fin (1 + qs.length)) → TreeIdx (roundDims k n L r qs a) → Word),
        (∀ w : Word,
          (∀ ys : List Word, ys.map List.length = diagWidths k n → diagAddr n ys ≠ w) →
          (∀ q ∈ qs, ∀ zs : List Word, zs.map List.length = codeWidths k q.length → codeAddr q zs ≠ w) →
          A_r w = A_pre w) ∧
        (∀ idx : TreeIdx (roundDims k n L r qs ⟨0, by omega⟩),
          ∃ ys : List Word, ys.map List.length = diagWidths k n ∧
            diagAddr n ys = addr_r ⟨0, by omega⟩ idx) ∧
        (∀ (j : Nat) (hj : j < qs.length) (idx : TreeIdx (roundDims k n L r qs ⟨j + 1, by omega⟩)),
          ∃ zs : List Word, zs.map List.length = codeWidths k (qs[j]'hj).length ∧
            codeAddr (qs[j]'hj) zs = addr_r ⟨j + 1, by omega⟩ idx) ∧
        Function.Injective (fun p : (a : Fin (1 + qs.length)) ×
          TreeIdx (roundDims k n L r qs a) => addr_r p.1 p.2) ∧
        AltCircuit.maxWidth (k - 1 - r) false C_r ≤ s ∧
        AltCircuit.leafBudget (k - 1 - r) false C_r ≤ S ∧
        ∀ A : Oracle,
          (∀ w : Word, (∀ a idx, addr_r a idx ≠ w) → A w = A_r w) →
          AltCircuit.eval A (k - 1 - r) false C_r = AltCircuit.eval A (k - 1) false C₀ ∧
          evalLayered A (roundDims k n L r qs ⟨0, by omega⟩) true (addr_r ⟨0, by omega⟩) =
            evalKoTree (diagWidths k n) true (fun ys => A (diagAddr n ys)) [] ∧
          ∀ (j : Nat) (hj : j < qs.length),
            evalLayered A (roundDims k n L r qs ⟨j + 1, by omega⟩) false (addr_r ⟨j + 1, by omega⟩) =
              evalCodeTree k A (qs[j]'hj) := by
  intro L qs r
  induction r with
  | zero =>
    intro _
    -- Identify `roundDims k n L 0 qs a` with `(diagWidths k n).map (2 ^ ·)` and `(codeWidths k u).map (2 ^ ·)`:
    have hdim0 : roundDims k n L 0 qs ⟨0, by omega⟩ = (diagWidths k n).map (2 ^ ·) := by
      simp only [roundDims, ↓reduceDIte, ↓reduceIte, Nat.sub_zero, diagWidths, List.map_map]
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      rfl
    have hdimS : ∀ (j : Nat) (hj : j < qs.length),
        roundDims k n L 0 qs ⟨j + 1, by omega⟩ = (codeWidths k (qs[j]'hj).length).map (2 ^ ·) := by
      intro j hj
      simp only [roundDims, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, ↓reduceIte,
        Nat.sub_zero, Nat.add_sub_cancel, codeWidths, List.map_map]
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      rfl
    let addr₀ : (a : Fin (1 + qs.length)) → TreeIdx (roundDims k n L 0 qs a) → Word := fun a idx =>
      if h0 : a.val = 0 then
        let ha : a = ⟨0, zero_lt_one_add qs.length⟩ := Fin.ext h0
        diagAddr n (treeIdxToWords (diagWidths k n) (hdim0 ▸ (ha ▸ idx)))
      else
        let hj : a.val - 1 < qs.length := by have := a.isLt; omega
        let ha : a = ⟨(a.val - 1) + 1, succ_lt_one_add hj⟩ := Fin.ext (by dsimp only; omega)
        codeAddr (qs[a.val - 1]'hj)
          (treeIdxToWords (codeWidths k (qs[a.val - 1]'hj).length) (hdimS (a.val - 1) hj ▸ (ha ▸ idx)))
    refine ⟨A_pre, C₀, addr₀, fun _ _ _ => rfl, ?_, ?_, ?_, hw₀, hS₀, ?_⟩
    · intro idx
      refine ⟨treeIdxToWords (diagWidths k n) (hdim0 ▸ idx), (treeIdxToWords_props _).1 _, ?_⟩
      simp [addr₀]
    · intro j hj idx
      refine ⟨treeIdxToWords (codeWidths k (qs[j]'hj).length) (hdimS j hj ▸ idx),
        (treeIdxToWords_props _).1 _, ?_⟩
      simp [addr₀]
    · rintro ⟨⟨v₁, hv₁⟩, idx₁⟩ ⟨⟨v₂, hv₂⟩, idx₂⟩ heq
      dsimp only [addr₀] at heq
      split_ifs at heq with h1 h2 h2
      · subst h1; subst h2
        have hys := (diagAddr_injective ((treeIdxToWords_props _).1 _) ((treeIdxToWords_props _).1 _) heq).2
        have hidx := (treeIdxToWords_props _).2 hys
        have hidx' : idx₁ = idx₂ := treeIdx_cast_inj rfl (treeIdx_cast_inj hdim0 hidx)
        subst hidx'; rfl
      · exact absurd heq (diagAddr_ne_codeAddr _ _ _ _)
      · exact absurd heq.symm (diagAddr_ne_codeAddr _ _ _ _)
      · have hj1 : v₁ - 1 < qs.length := by omega
        have hj2 : v₂ - 1 < qs.length := by omega
        obtain ⟨hq_eq, hzs_eq⟩ := codeAddr_injective
          ((treeIdxToWords_props _).1 _) ((treeIdxToWords_props _).1 _) heq
        have hj_eq : v₁ - 1 = v₂ - 1 :=
          (List.Nodup.getElem_inj_iff (activeQueries_props k n t).2.1).mp hq_eq
        have hv_eq : v₁ = v₂ := by omega
        subst hv_eq
        have hidx := (treeIdxToWords_props _).2 hzs_eq
        have hidx' : idx₁ = idx₂ :=
          cast_inj (P := fun a => TreeIdx (roundDims k n L 0 qs a))
              (Fin.ext (by dsimp only; omega : (⟨v₁, hv₁⟩ : Fin (1 + qs.length)).val =
                (⟨(v₁ - 1) + 1, succ_lt_one_add hj1⟩ : Fin (1 + qs.length)).val))
            (treeIdx_cast_inj (hdimS (v₁ - 1) hj1) hidx)
        subst hidx'; rfl
    · intro A _
      refine ⟨rfl, ?_, ?_⟩
      · rw [evalKoTree_eq_evalLayered]
        have hcast : ∀ (d₁ d₂ : List Nat) (hd : d₁ = d₂) (f : TreeIdx d₂ → Word),
            evalLayered A d₁ true (fun idx => f (hd ▸ idx)) = evalLayered A d₂ true f := by
          intro d₁ d₂ hd f; subst hd; rfl
        have haddr0 : ∀ idx, addr₀ ⟨0, by omega⟩ idx =
            diagAddr n (treeIdxToWords (diagWidths k n) (hdim0 ▸ idx)) := fun _ => by simp [addr₀]
        have hc0 := hcast _ _ hdim0 (fun idx => diagAddr n (treeIdxToWords (diagWidths k n) idx))
        rw [evalLayered_congr A A _ true _ (fun idx => diagAddr n (treeIdxToWords (diagWidths k n) (hdim0 ▸ idx)))
          (fun idx => congrArg A (haddr0 idx)), hc0]
        exact evalLayered_congr A (fun ys => A (diagAddr n ys)) _ true _ _ (fun _ => rfl)
      · intro j hj
        unfold evalCodeTree
        rw [evalKoTree_eq_evalLayered]
        have hcast : ∀ (d₁ d₂ : List Nat) (hd : d₁ = d₂) (f : TreeIdx d₂ → Word),
            evalLayered A d₁ false (fun idx => f (hd ▸ idx)) = evalLayered A d₂ false f := by
          intro d₁ d₂ hd f; subst hd; rfl
        have haddrj : ∀ idx, addr₀ ⟨j + 1, by omega⟩ idx =
            codeAddr (qs[j]'hj) (treeIdxToWords (codeWidths k (qs[j]'hj).length) (hdimS j hj ▸ idx)) :=
          fun _ => by simp [addr₀]
        have hcj := hcast _ _ (hdimS j hj)
          (fun idx => codeAddr (qs[j]'hj) (treeIdxToWords (codeWidths k (qs[j]'hj).length) idx))
        rw [evalLayered_congr A A _ false _
          (fun idx => codeAddr (qs[j]'hj) (treeIdxToWords (codeWidths k (qs[j]'hj).length) (hdimS j hj ▸ idx)))
          (fun idx => congrArg A (haddrj idx)), hcj]
        exact evalLayered_congr A (fun zs => A (codeAddr (qs[j]'hj) zs)) _ false _ _ (fun _ => rfl)
  | succ r ihr =>
    intro hr
    obtain ⟨A_r, C_r, addr_r, hAr_out, hAr_d, hAr_c, hinj_r, hw_r, hS_r, hev_r⟩ := ihr (by omega)
    -- Rewrite `k - 1 - r = (k - 1 - (r + 1)) + 1`:
    have hd_eq : k - 1 - r = (k - 1 - (r + 1)) + 1 := by omega
    let C_step : AltCircuit Word ((k - 1 - (r + 1)) + 1) false := hd_eq ▸ C_r
    -- Build the `LayeredFamily` splitting the bottom 2 levels of every `roundDims k n L r qs a`:
    let prefDims : Fin (1 + qs.length) → List Nat := fun a =>
      if h0 : a.val = 0 then (List.range (k - 1 - (r + 1))).map (fun j => 2 ^ diagWidth j n)
      else (List.range (k - (r + 1))).map (fun j => 2 ^ diagWidth j (qs[a.val - 1]'(by omega)).length)
    let parentDim : Fin (1 + qs.length) → Nat := fun a =>
      if h0 : a.val = 0 then 2 ^ diagWidth (k - 1 - (r + 1)) n
      else 2 ^ diagWidth (k - (r + 1)) (qs[a.val - 1]'(by omega)).length
    let botDim : Fin (1 + qs.length) → Nat := fun a =>
      if h0 : a.val = 0 then
        if r = 0 then 2 ^ diagWidth (k - 1) n else 2 ^ diagWidth (k - 1 - r) n / L
      else
        let u := (qs[a.val - 1]'(by omega)).length
        if r = 0 then 2 ^ diagWidth k u else 2 ^ diagWidth (k - r) u / L
    have hsplit_dim : ∀ a : Fin (1 + qs.length),
        prefDims a ++ [parentDim a, botDim a] = roundDims k n L r qs a := by
      intro a
      dsimp only [prefDims, parentDim, botDim, roundDims]
      split_ifs with h0 hr0 hr0
      · subst hr0
        have heq : k - 1 - 0 = (k - 1 - 1) + 1 := by omega
        rw [heq, List.range_succ, List.map_append, List.map_cons, List.map_nil]
        simp [List.append_assoc]
      · have heq : k - 1 - r = (k - 1 - (r + 1)) + 1 := by omega
        rw [heq, List.range_succ, List.map_append, List.map_cons, List.map_nil]
        simp [List.append_assoc]
      · subst hr0
        have heq : k - 0 = (k - 1) + 1 := by omega
        rw [heq, List.range_succ, List.map_append, List.map_cons, List.map_nil]
        simp [List.append_assoc]
      · have heq : k - r = (k - (r + 1)) + 1 := by omega
        rw [heq, List.range_succ, List.map_append, List.map_cons, List.map_nil]
        simp [List.append_assoc]
    have hnext_dim : ∀ a : Fin (1 + qs.length),
        prefDims a ++ [parentDim a / L] = roundDims k n L (r + 1) qs a := by
      intro a
      by_cases h0 : a.val = 0
      · simp only [prefDims, parentDim, roundDims, h0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte]
      · simp only [prefDims, parentDim, roundDims, h0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte]
    let fam : LayeredFamily :=
      ⟨1 + qs.length, prefDims, parentDim, botDim, roundTopPol qs,
        fun a idx => addr_r a (hsplit_dim a ▸ idx)⟩
    have hfam_disj : fam.DisjointLeaves := by
      rintro ⟨a₁, idx₁⟩ ⟨a₂, idx₂⟩ heq
      have hp := hinj_r (a₁ := ⟨a₁, hsplit_dim a₁ ▸ idx₁⟩) (a₂ := ⟨a₂, hsplit_dim a₂ ▸ idx₂⟩) heq
      have ha : a₁ = a₂ := congrArg Sigma.fst hp
      subst ha
      have hidx := eq_of_heq (Sigma.mk.inj hp).2
      have hidx' : idx₁ = idx₂ := treeIdx_cast_inj (hsplit_dim a₁) hidx
      subst hidx'; rfl
    have hfam_pol : ∀ a : Fin fam.count,
        levelPol (fam.topPol a) ((fam.prefDims a).length + 1) = levelPol true (k - 1 - r) := by
      intro a; dsimp only [fam, roundTopPol, prefDims]
      split_ifs with h0
      · simp only [h0, beq_self_eq_true, List.length_map, List.length_range]
        exact congrArg (levelPol true) (by omega)
      · have hne : (a.val == 0) = false := beq_false_of_ne h0
        simp only [hne, List.length_map, List.length_range]
        have hlen : k - (r + 1) + 1 = (k - 1 - r) + 1 := by omega
        rw [hlen, levelPol_succ]
        unfold levelPol; split_ifs <;> rfl
    have hL_lt_2n : L < 2 ^ (2 * n) := by
      have h1 : L ≤ (s + 12) * L := Nat.le_mul_of_pos_left L (by omega)
      dsimp only [L] at h1 ⊢; omega
    have hfam_m1 : ∀ a : Fin fam.count, 1 ≤ fam.botDim a := by
      intro a; dsimp only [fam, botDim]
      split_ifs with h0 hr0 hr0
      · exact Nat.one_le_pow _ _ (by omega)
      · apply Nat.div_pos _ (Nat.mul_pos (by omega) hB1)
        have hdw : 2 * n ≤ diagWidth (k - 1 - r) n := by
          unfold diagWidth
          have hp : 2 ≤ 2 ^ (k - 1 - r + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (k - 1 - r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
        exact le_trans (le_of_lt hL_lt_2n) (Nat.pow_le_pow_right (by omega) hdw)
      · exact Nat.one_le_pow _ _ (by omega)
      · apply Nat.div_pos _ (Nat.mul_pos (by omega) hB1)
        have ha_lt : a.val - 1 < qs.length := by have : a.val < 1 + qs.length := a.isLt; omega
        have hq := (activeQueries_props k n t).1 (qs[a.val - 1]'ha_lt) |>.mp (List.getElem_mem _)
        have h2n : 2 * n ≤ (qs[a.val - 1]'ha_lt).length :=
          le_trans (diagAddrLen_ge_two_mul hk n) hq.1
        have hdw : 2 * n ≤ diagWidth (k - r) (qs[a.val - 1]'ha_lt).length := by
          unfold diagWidth
          have hp : 2 ≤ 2 ^ (k - r + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (k - r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
        exact le_trans (le_of_lt hL_lt_2n) (Nat.pow_le_pow_right (by omega) hdw)
    -- Bound reciprocal sum `∑ a, ((prefDims a).prod * parentDim a : ℚ) / (botDim a : ℚ) ≤ 1 / 2`:
    have hterm_le : ∀ (u m : Nat) (bdim : Nat),
        2 * n ≤ 2 * u →
        (bdim = 2 ^ diagWidth m u ∨ bdim = 2 ^ diagWidth m u / L) →
        ((((List.range m).map (fun j => 2 ^ diagWidth j u)).prod : Nat) : ℚ) / (bdim : ℚ) ≤
          ((2 * L : Nat) : ℚ) / ((2 ^ (2 * u) : Nat) : ℚ) := by
      intro u m bdim h2u hbdim
      have hdw_ge : 2 * n ≤ diagWidth m u := by
        unfold diagWidth
        have hp : 2 ≤ 2 ^ (m + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have hL_le : L ≤ 2 ^ diagWidth m u :=
        le_trans (le_of_lt hL_lt_2n) (Nat.pow_le_pow_right (by omega) hdw_ge)
      have hb_ge : 2 ^ diagWidth m u ≤ 2 * L * bdim := by
        rcases hbdim with rfl | rfl
        · have h1 : 1 ≤ 2 * L := by have := Nat.mul_pos (by omega : 0 < 16 * s + 1) hB1; omega
          exact Nat.le_mul_of_pos_left _ h1
        · exact nat_le_two_mul_div (Nat.mul_pos (by omega) hB1) hL_le
      have hb_pos : 0 < bdim := by
        rcases hbdim with rfl | rfl
        · exact Nat.pow_pos (by omega)
        · exact Nat.div_pos hL_le (Nat.mul_pos (by omega) hB1)
      have hnat : ((List.range m).map (fun j => 2 ^ diagWidth j u)).prod * 2 ^ (2 * u) ≤
          2 * L * bdim := by
        rw [prod_two_pow_diagWidth]; exact hb_ge
      have hq : ((((List.range m).map (fun j => 2 ^ diagWidth j u)).prod : Nat) : ℚ) *
          ((2 ^ (2 * u) : Nat) : ℚ) ≤ ((2 * L : Nat) : ℚ) * (bdim : ℚ) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul]; exact Nat.cast_le.mpr hnat
      rw [div_le_div_iff₀ (by exact_mod_cast hb_pos) (by positivity)]
      linarith
    have hfam_sumQ : ∑ a : Fin fam.count,
        (((fam.prefDims a).prod * fam.parentDim a : Nat) : ℚ) / (fam.botDim a : ℚ) ≤ (1 : ℚ) / 2 := by
      -- Split `a = 0` (`diagTree`) and `a = j + 1` (`codeTree qs[j]`):
      rw [fin_sum_one_add qs.length]
      have h0_bound : (((fam.prefDims ⟨0, zero_lt_one_add _⟩).prod *
            fam.parentDim ⟨0, zero_lt_one_add _⟩ : Nat) : ℚ) /
            (fam.botDim ⟨0, zero_lt_one_add _⟩ : ℚ) ≤
          ((2 * L : Nat) : ℚ) / ((2 ^ (2 * n) : Nat) : ℚ) := by
        have hprod0 : (fam.prefDims ⟨0, zero_lt_one_add _⟩).prod *
            fam.parentDim ⟨0, zero_lt_one_add _⟩ =
            ((List.range (k - 1 - r)).map (fun j => 2 ^ diagWidth j n)).prod := by
          dsimp only [fam, prefDims, parentDim]
          have heq : k - 1 - r = (k - 1 - (r + 1)) + 1 := by omega
          conv_rhs => rw [heq, List.range_succ, List.map_append, List.map_cons, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one]
          simp
        rw [hprod0]
        apply hterm_le n (k - 1 - r) (fam.botDim ⟨0, zero_lt_one_add _⟩) (le_refl _)
        dsimp only [fam, botDim]
        by_cases hr0 : r = 0
        · subst hr0; exact Or.inl (by simp)
        · exact Or.inr (by simp [hr0])
      have hcode_each : ∀ j : Fin qs.length,
          (((fam.prefDims ⟨j.val + 1, succ_lt_one_add j.isLt⟩).prod *
              fam.parentDim ⟨j.val + 1, succ_lt_one_add j.isLt⟩ : Nat) : ℚ) /
              (fam.botDim ⟨j.val + 1, succ_lt_one_add j.isLt⟩ : ℚ) ≤
            ((2 * L : Nat) : ℚ) / ((2 ^ (2 * qs[j.val].length) : Nat) : ℚ) := by
        intro j
        have hprodj : (fam.prefDims ⟨j.val + 1, succ_lt_one_add j.isLt⟩).prod *
            fam.parentDim ⟨j.val + 1, succ_lt_one_add j.isLt⟩ =
            ((List.range (k - r)).map (fun i => 2 ^ diagWidth i qs[j.val].length)).prod := by
          dsimp only [fam, prefDims, parentDim]
          have heq : k - r = (k - (r + 1)) + 1 := by omega
          conv_rhs => rw [heq, List.range_succ, List.map_append, List.map_cons, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one]
          simp
        rw [hprodj]
        have hq := (activeQueries_props k n t).1 qs[j.val] |>.mp (List.getElem_mem _)
        have h2n : 2 * n ≤ qs[j.val].length := le_trans (diagAddrLen_ge_two_mul hk n) hq.1
        apply hterm_le qs[j.val].length (k - r) (fam.botDim ⟨j.val + 1, succ_lt_one_add j.isLt⟩) (by omega)
        dsimp only [fam, botDim]
        by_cases hr0 : r = 0
        · subst hr0; exact Or.inl (by simp)
        · exact Or.inr (by simp [hr0])
      have hcode_sum : ∑ j : Fin qs.length,
          (((fam.prefDims ⟨j.val + 1, succ_lt_one_add j.isLt⟩).prod *
              fam.parentDim ⟨j.val + 1, succ_lt_one_add j.isLt⟩ : Nat) : ℚ) /
              (fam.botDim ⟨j.val + 1, succ_lt_one_add j.isLt⟩ : ℚ) ≤
          ((4 * L : Nat) : ℚ) / ((2 ^ (2 * n) : Nat) : ℚ) := by
        have hstep1 : ∑ j : Fin qs.length,
            (((fam.prefDims ⟨j.val + 1, succ_lt_one_add j.isLt⟩).prod *
                fam.parentDim ⟨j.val + 1, succ_lt_one_add j.isLt⟩ : Nat) : ℚ) /
                (fam.botDim ⟨j.val + 1, succ_lt_one_add j.isLt⟩ : ℚ) ≤
            ∑ j : Fin qs.length, ((2 * L : Nat) : ℚ) / ((2 ^ (2 * qs[j.val].length) : Nat) : ℚ) := by
          have hle_sum : ∀ (S0 : Finset (Fin qs.length)) (f g : Fin qs.length → ℚ),
              (∀ x ∈ S0, f x ≤ g x) → ∑ x ∈ S0, f x ≤ ∑ x ∈ S0, g x := by
            intro S0 f g hfg
            induction S0 using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              exact add_le_add (hfg a (Finset.mem_cons_self a s))
                (ih (fun x hx => hfg x (Finset.mem_cons_of_mem hx)))
          exact hle_sum Finset.univ _ _ (fun j _ => hcode_each j)
        have hlen_in : ∀ j : Fin qs.length, 2 * n ≤ qs[j.val].length ∧ qs[j.val].length ≤ t := by
          intro j
          have hq := (activeQueries_props k n t).1 qs[j.val] |>.mp (List.getElem_mem _)
          exact ⟨le_trans (diagAddrLen_ge_two_mul hk n) hq.1,
            by have := codeAddrLen_gt k qs[j.val].length; omega⟩
        exact le_trans hstep1 (code_reciprocal_sum_le L n t qs (activeQueries_props k n t).2.1 hlen_in)
      have h12 : ((6 * L : Nat) : ℚ) / ((2 ^ (2 * n) : Nat) : ℚ) ≤ (1 : ℚ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h12n : 12 * L ≤ 2 ^ (2 * n) := by
          have h1 : 12 * L ≤ (s + 12) * L := Nat.mul_le_mul_right L (by omega)
          dsimp only [L] at h1 ⊢; omega
        have hq : ((12 * L : Nat) : ℚ) ≤ ((2 ^ (2 * n) : Nat) : ℚ) := by exact_mod_cast h12n
        push_cast at hq ⊢; linarith
      have hsum_eq : ((2 * L : Nat) : ℚ) / ((2 ^ (2 * n) : Nat) : ℚ) +
          ((4 * L : Nat) : ℚ) / ((2 ^ (2 * n) : Nat) : ℚ) =
          ((6 * L : Nat) : ℚ) / ((2 ^ (2 * n) : Nat) : ℚ) := by push_cast; ring
      linarith
    -- Bound sub-block count `2 * ∑ a, (prefDims a).prod * (parentDim a / L) < 2 ^ B` by injection into `wordsUpTo t`:
    have hfam_subB : 2 * (∑ a : Fin fam.count,
        (fam.prefDims a).prod * (fam.parentDim a / ((16 * s + 1) * B))) < 2 ^ B := by
      -- Every block `(a, pref, pIdx)` maps injectively into `wordsUpTo t` via `fam.leafAt b ⟨0, _⟩`:
      let toWord : fam.BlkId → Word := fun b => fam.leafAt b ⟨0, hfam_m1 b.1⟩
      have htoWord_inj : Function.Injective toWord := by
        intro b₁ b₂ heq
        exact congrArg Sigma.fst (fam.leafAt_inj hfam_disj
          (a₁ := ⟨b₁, ⟨0, hfam_m1 b₁.1⟩⟩) (a₂ := ⟨b₂, ⟨0, hfam_m1 b₂.1⟩⟩) heq)
      have htoWord_mem : ∀ b : fam.BlkId, toWord b ∈ (wordsUpTo t).toFinset := by
        rintro ⟨⟨v, hv⟩, pref, pIdx⟩
        rw [List.mem_toFinset, mem_wordsUpTo_iff]
        dsimp only [toWord, LayeredFamily.leafAt, fam] at hv ⊢
        cases v with
        | zero =>
          obtain ⟨ys, hys, heq⟩ := hAr_d _
          rw [← heq, diagAddr_length hys]; exact ht
        | succ j =>
          have hj : j < qs.length := by omega
          obtain ⟨zs, hzs, heq⟩ := hAr_c j hj _
          have hq := (activeQueries_props k n t).1 (qs[j]'hj) |>.mp (List.getElem_mem _)
          rw [← heq, codeAddr_length hzs]; exact hq.2
      have hblk_card : Fintype.card fam.BlkId < 2 ^ (t + 1) := by
        calc Fintype.card fam.BlkId
            = (Finset.univ.image toWord).card := by
                rw [Finset.card_image_of_injective _ htoWord_inj, Finset.card_univ]
          _ ≤ (wordsUpTo t).toFinset.card :=
              Finset.card_le_card (fun w hw => by
                simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
                rcases hw with ⟨b, rfl⟩; exact htoWord_mem b)
          _ ≤ (wordsUpTo t).length := List.toFinset_card_le _
          _ < 2 ^ (t + 1) := (wordsUpTo_props t).2.2
      have hsub_le_blk : ∑ a : Fin fam.count, (fam.prefDims a).prod * (fam.parentDim a / L) ≤
          Fintype.card fam.BlkId := by
        rw [Fintype.card_sigma]
        have hle_s : ∀ (S0 : Finset (Fin fam.count)) (f g : Fin fam.count → Nat),
            (∀ x ∈ S0, f x ≤ g x) → ∑ x ∈ S0, f x ≤ ∑ x ∈ S0, g x := by
          intro S0 f g hfg
          induction S0 using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact Nat.add_le_add (hfg a (Finset.mem_cons_self a s))
              (ih (fun x hx => hfg x (Finset.mem_cons_of_mem hx)))
        apply hle_s; intro a _
        rw [Fintype.card_prod, card_treeIdx, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      have h2B : 2 ^ (t + 2) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega)
      have h2t : 2 * 2 ^ (t + 1) = 2 ^ (t + 2) := (pow_succ' 2 (t + 1)).symm
      dsimp only [L] at hsub_le_blk; omega
    -- Apply `simultaneous_reduction_round`:
    have hC_step_props := altCircuit_cast_props hd_eq false C_r
    have hS_step : AltCircuit.leafBudget ((k - 1 - (r + 1)) + 1) false C_step ≤ S := by
      rw [hC_step_props.2.1]; exact hS_r
    have hw_step : AltCircuit.maxWidth ((k - 1 - (r + 1)) + 1) false C_step ≤ s := by
      rw [hC_step_props.1]; exact hw_r
    obtain ⟨A_next, C_next, addr_next, hAnext_out, hnext_orig, hnext_inj, hw_next, hS_next, hnext_ev⟩ :=
      simultaneous_reduction_round (levelPol true (k - 1 - r)) false A_r C_step hS_step hw_step
        hs1 (le_refl s) hB1 h4S fam hfam_disj hfam_pol hfam_m1 hfam_sumQ hfam_subB
    let addr_r1 : (a : Fin (1 + qs.length)) → TreeIdx (roundDims k n L (r + 1) qs a) → Word :=
      fun a idx => addr_next a ((hnext_dim a).symm ▸ idx)
    refine ⟨A_next, C_next, addr_r1, ?_, ?_, ?_, ?_, hw_next, hS_next, ?_⟩
    · intro w hnd hnc
      have hnot_leaf : ¬fam.HasLeaf w := by
        rintro ⟨⟨v, hv⟩, idx, hw⟩
        dsimp only [fam] at hv hw
        cases v with
        | zero =>
          obtain ⟨ys, hys, heq⟩ := hAr_d _
          exact hnd ys hys (heq.trans hw)
        | succ j =>
          have hj : j < qs.length := by omega
          obtain ⟨zs, hzs, heq⟩ := hAr_c j hj _
          exact hnc (qs[j]'hj) (List.getElem_mem _) zs hzs (heq.trans hw)
      rw [hAnext_out w hnot_leaf, hAr_out w hnd hnc]
    · intro idx
      obtain ⟨orig, horig⟩ := hnext_orig ⟨0, zero_lt_one_add _⟩ ((hnext_dim ⟨0, zero_lt_one_add _⟩).symm ▸ idx)
      obtain ⟨ys, hys, heq⟩ := hAr_d (hsplit_dim ⟨0, zero_lt_one_add _⟩ ▸ orig)
      exact ⟨ys, hys, heq.trans horig⟩
    · intro j hj idx
      obtain ⟨orig, horig⟩ :=
        hnext_orig ⟨j + 1, succ_lt_one_add hj⟩ ((hnext_dim ⟨j + 1, succ_lt_one_add hj⟩).symm ▸ idx)
      obtain ⟨zs, hzs, heq⟩ := hAr_c j hj (hsplit_dim ⟨j + 1, succ_lt_one_add hj⟩ ▸ orig)
      exact ⟨zs, hzs, heq.trans horig⟩
    · rintro ⟨a₁, idx₁⟩ ⟨a₂, idx₂⟩ heq
      have hp := hnext_inj (a₁ := ⟨a₁, (hnext_dim a₁).symm ▸ idx₁⟩)
        (a₂ := ⟨a₂, (hnext_dim a₂).symm ▸ idx₂⟩) heq
      have ha : a₁ = a₂ := congrArg Sigma.fst hp
      subst ha
      have hidx := eq_of_heq (Sigma.mk.inj hp).2
      have hidx' : idx₁ = idx₂ := treeIdx_cast_inj (hnext_dim a₁).symm hidx
      subst hidx'; rfl
    · intro A hA
      have hA_next : ∀ w : Word, (∀ a idx, addr_next a idx ≠ w) → A w = A_next w := by
        intro w hnot
        apply hA w; intro a idx
        exact hnot a ((hnext_dim a).symm ▸ idx)
      obtain ⟨hC_ev, htree_ev⟩ := hnext_ev A hA_next
      have hA_r : ∀ w : Word, (∀ a idx, addr_r a idx ≠ w) → A w = A_r w := by
        intro w hnot
        have hnot_next : ∀ a idx, addr_next a idx ≠ w := by
          intro a idx heq
          obtain ⟨orig, horig⟩ := hnext_orig a idx
          exact hnot a (hsplit_dim a ▸ orig) (horig.trans heq)
        have hnot_leaf : ¬fam.HasLeaf w := by
          rintro ⟨a, orig, hw⟩
          exact hnot a (hsplit_dim a ▸ orig) hw
        rw [hA_next w hnot_next, hAnext_out w hnot_leaf]
      obtain ⟨hCr_ev, hdiag_ev, hcode_ev⟩ := hev_r A hA_r
      have hC_step_eq : AltCircuit.eval A ((k - 1 - (r + 1)) + 1) false C_step =
          AltCircuit.eval A (k - 1 - r) false C_r := hC_step_props.2.2 A
      have hcast_ev : ∀ (d₁ d₂ : List Nat) (hd : d₁ = d₂) (pol : Bool) (f : TreeIdx d₂ → Word),
          evalLayered A d₁ pol (fun idx => f (hd ▸ idx)) = evalLayered A d₂ pol f := by
        intro d₁ d₂ hd pol f; subst hd; rfl
      refine ⟨hC_ev.trans (hC_step_eq.trans hCr_ev), ?_, ?_⟩
      · have h0 := htree_ev ⟨0, zero_lt_one_add _⟩
        have h0' : evalLayered A (roundDims k n L (r + 1) qs ⟨0, zero_lt_one_add _⟩) true
              (addr_r1 ⟨0, zero_lt_one_add _⟩) =
            evalLayered A (fam.prefDims ⟨0, zero_lt_one_add _⟩ ++
                [fam.parentDim ⟨0, zero_lt_one_add _⟩ / L]) true
              (addr_next ⟨0, zero_lt_one_add _⟩) :=
          hcast_ev _ _ (hnext_dim ⟨0, zero_lt_one_add _⟩).symm true (addr_next ⟨0, zero_lt_one_add _⟩)
        have h0'' : evalLayered A (fam.prefDims ⟨0, zero_lt_one_add _⟩ ++
              [fam.parentDim ⟨0, zero_lt_one_add _⟩, fam.botDim ⟨0, zero_lt_one_add _⟩]) true
              (fam.addr ⟨0, zero_lt_one_add _⟩) =
            evalLayered A (roundDims k n L r qs ⟨0, zero_lt_one_add _⟩) true (addr_r ⟨0, zero_lt_one_add _⟩) :=
          hcast_ev _ _ (hsplit_dim ⟨0, zero_lt_one_add _⟩) true (addr_r ⟨0, zero_lt_one_add _⟩)
        exact h0'.trans (h0.trans (h0''.trans hdiag_ev))
      · intro j hj
        have hj_ev := htree_ev ⟨j + 1, succ_lt_one_add hj⟩
        have hj' : evalLayered A (roundDims k n L (r + 1) qs ⟨j + 1, succ_lt_one_add hj⟩) false
              (addr_r1 ⟨j + 1, succ_lt_one_add hj⟩) =
            evalLayered A (fam.prefDims ⟨j + 1, succ_lt_one_add hj⟩ ++
                [fam.parentDim ⟨j + 1, succ_lt_one_add hj⟩ / L])
              false (addr_next ⟨j + 1, succ_lt_one_add hj⟩) :=
          hcast_ev _ _ (hnext_dim ⟨j + 1, succ_lt_one_add hj⟩).symm false
            (addr_next ⟨j + 1, succ_lt_one_add hj⟩)
        have hj'' : evalLayered A (fam.prefDims ⟨j + 1, succ_lt_one_add hj⟩ ++
              [fam.parentDim ⟨j + 1, succ_lt_one_add hj⟩, fam.botDim ⟨j + 1, succ_lt_one_add hj⟩]) false
              (fam.addr ⟨j + 1, succ_lt_one_add hj⟩) =
            evalLayered A (roundDims k n L r qs ⟨j + 1, succ_lt_one_add hj⟩) false
              (addr_r ⟨j + 1, succ_lt_one_add hj⟩) :=
          hcast_ev _ _ (hsplit_dim ⟨j + 1, succ_lt_one_add hj⟩) false
            (addr_r ⟨j + 1, succ_lt_one_add hj⟩)
        exact hj'.trans (hj_ev.trans (hj''.trans (hcode_ev j hj)))

/-- **Ko (1988) Arbitrary-Depth-`k` Dual-Coding Fooling Theorem (`ko88_depth_k_dual_coding_fooling`):**
For EVERY `k ≥ 1`, every `Π_k` oracle machine `M`, every threshold `L_prev`, and every prefix
oracle `A_prev` satisfying `PrefixCodingConsistent k A_prev L_prev`, there exist a witness length
`n > L_prev`, a query-length cutoff `t ≥ max (M.bound.eval n) (diagAddrLen k n)`, and an oracle
`A_next` agreeing with `A_prev` on ALL words of length `≤ L_prev` such that:
1. `PrefixCodingConsistent k A_next (max t (codeAddrLen k (diagAddrLen k n)) + 1)`, AND
2. `¬(koDiagLang k A_next (List.replicate n true) = true ↔ M.acceptsAlt k false A_next (List.replicate n true))`! -/
theorem ko88_depth_k_dual_coding_fooling {k : Nat} (hk : 1 ≤ k) (M : OracleMachine)
    (L_prev : Nat) (A_prev : Oracle) (hpre : PrefixCodingConsistent k A_prev L_prev) :
    ∃ (n L_next : Nat) (A_next : Oracle),
      L_prev < n ∧
      max (M.bound.eval n) (diagAddrLen k n) < L_next ∧
      L_prev < L_next ∧
      (∀ w : Word, w.length ≤ L_prev → A_next w = A_prev w) ∧
      PrefixCodingConsistent k A_next L_next ∧
      ¬(koDiagLang k A_next (List.replicate n true) = true ↔
        M.acceptsAlt k false A_next (List.replicate n true)) := by
  -- Construct a single `PolyBound` dominating `(s + 12) * ((16 * s + 1) * B)` in `n`:
  obtain ⟨hdt_mono, P_dt, hdt_le⟩ := WordProg.dtDepthBound_props M.prog
  let P_diag : PolyBound := PolyBound.linear (2 ^ (k + 1) + 2) 4
  let P_t : PolyBound := M.bound.add P_diag
  let P_w0 : PolyBound := P_dt.comp M.bound
  let P_s : PolyBound := P_w0.add ((PolyBound.const (k + 2)).mul P_t |>.add (PolyBound.const 8))
  let P_B : PolyBound := P_t.add (PolyBound.const 4)
  let P_L : PolyBound := ((PolyBound.const 17).mul P_s |>.add (PolyBound.const 2)).mul P_B
  let P_tot : PolyBound := (P_s.add (PolyBound.const 12)).mul P_L
  obtain ⟨N₀, hN₀⟩ := exists_exp_gt_poly P_tot
  let n := max N₀ (L_prev + 2)
  have hn_ge : L_prev + 2 ≤ n := le_max_right _ _
  have hn_exp : P_tot.eval n < 2 ^ n := hN₀ n (le_max_left _ _)
  have hn1 : 1 ≤ n := by omega
  set t0 := M.bound.eval n
  set t := max t0 (diagAddrLen k n)
  set w0 := M.prog.dtDepthBound t0
  set s := max w0 ((k + 1) * t + 4)
  set B := t + 3
  set L := (16 * s + 1) * B
  -- Verify `(s + 12) * L < 2 ^ (2 * n)` from `P_tot.eval n < 2 ^ n`:
  have hdiag_le : diagAddrLen k n ≤ P_diag.eval n := by
    have h1 := PolyBound.linear_ge (2 ^ (k + 1) + 2) 4 n
    have h2 := sum_diagWidths_le k n
    unfold diagAddrLen
    change (2 ^ (k + 1) + 2) * n + 4 ≤ P_diag.eval n at h1
    nlinarith
  have ht_le : t ≤ P_t.eval n := by
    have hadd := PolyBound.add_ge_sum M.bound P_diag n
    dsimp only [t, t0, P_t] at hadd ⊢; omega
  have hw0_le : w0 ≤ P_w0.eval n :=
    le_trans (hdt_le t0) (PolyBound.comp_ge P_dt M.bound n)
  have hs_le : s ≤ P_s.eval n := by
    have h1 := PolyBound.add_ge_sum P_w0 ((PolyBound.const (k + 2)).mul P_t |>.add (PolyBound.const 8)) n
    have h2 := PolyBound.add_ge_sum ((PolyBound.const (k + 2)).mul P_t) (PolyBound.const 8) n
    have h3 := PolyBound.mul_ge_prod (PolyBound.const (k + 2)) P_t n
    have hc1 : (PolyBound.const (k + 2)).eval n = 2 * (k + 2) := by simp [PolyBound.const, PolyBound.eval]; omega
    have hc2 : (PolyBound.const 8).eval n = 16 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [s, P_s] at h1 h2 h3 ⊢
    rw [hc1] at h3; rw [hc2] at h2
    have hmul : (k + 1) * t ≤ 2 * (k + 2) * P_t.eval n := Nat.mul_le_mul (by omega) ht_le
    omega
  have hB_le : B ≤ P_B.eval n := by
    have h1 := PolyBound.add_ge_sum P_t (PolyBound.const 4) n
    have hc : (PolyBound.const 4).eval n = 8 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [B, P_B] at h1 ⊢; rw [hc] at h1; omega
  have hL_le : L ≤ P_L.eval n := by
    have h1 := PolyBound.mul_ge_prod ((PolyBound.const 17).mul P_s |>.add (PolyBound.const 2)) P_B n
    have h2 := PolyBound.add_ge_sum ((PolyBound.const 17).mul P_s) (PolyBound.const 2) n
    have h3 := PolyBound.mul_ge_prod (PolyBound.const 17) P_s n
    have hc1 : (PolyBound.const 17).eval n = 34 := by simp [PolyBound.const, PolyBound.eval]
    have hc2 : (PolyBound.const 2).eval n = 4 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [L, P_L] at h1 h2 h3 ⊢
    rw [hc1] at h3; rw [hc2] at h2
    have hq : 16 * s + 1 ≤ ((PolyBound.const 17).mul P_s |>.add (PolyBound.const 2)).eval n := by omega
    exact le_trans (Nat.mul_le_mul hq hB_le) h1
  have hExp : (s + 12) * L < 2 ^ (2 * n) := by
    have h1 := PolyBound.mul_ge_prod (P_s.add (PolyBound.const 12)) P_L n
    have h2 := PolyBound.add_ge_sum P_s (PolyBound.const 12) n
    have hc : (PolyBound.const 12).eval n = 24 := by simp [PolyBound.const, PolyBound.eval]
    change (P_s.add (PolyBound.const 12)).eval n * P_L.eval n ≤ P_tot.eval n at h1
    rw [hc] at h2
    have hprod : (s + 12) * L ≤ P_tot.eval n :=
      le_trans (Nat.mul_le_mul (by omega) hL_le) h1
    have h2n : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_le_of_lt hprod (lt_of_lt_of_le hn_exp h2n)
  -- Step 1: extend `A_prev` to `A_pre` covering all queries `q` with `q.length < diagAddrLen k n`:
  let A_pre := extendCodingUpTo k L_prev (diagAddrLen k n) A_prev
  have hApre_keep : ∀ w : Word, w.length ≤ L_prev → A_pre w = A_prev w :=
    fun w hw => extendCodingUpTo_preserves k L_prev (diagAddrLen k n) A_prev w (Or.inl hw)
  have hApre_cod : ∀ q : Word, q.length < diagAddrLen k n ∨ codeAddrLen k q.length ≤ L_prev →
      evalCodeTree k A_pre q = univPSPACE A_pre q :=
    extendCodingUpTo_consistent k L_prev (diagAddrLen k n) A_prev hpre
  -- Step 2: compile `M` at `x = List.replicate n true` into `C₀ : AltCircuit Word (k - 1) false`:
  let x := List.replicate n true
  have hx_len : x.length = n := List.length_replicate
  have hcomp := piK_compiles_to_altCircuit hk M x
  let C₀ := compileQuantCircuit t0 t0 t0 M.prog x (k - 1) false []
  have hC₀_spec := compileQuantCircuit_spec t0 t0 t0 M.prog x (k - 1) false []
  have hC₀_eval : ∀ A : Oracle, AltCircuit.eval A (k - 1) false C₀ = true ↔ M.acceptsAlt k false A x := by
    intro A
    have h1 := hC₀_spec.1 A
    have hk' : (k - 1) + 1 = k := by omega
    simpa [OracleMachine.acceptsAlt, hk', t0, hx_len] using h1
  have hC₀_S : AltCircuit.leafBudget (k - 1) false C₀ ≤ (2 ^ t0) ^ (k - 1) :=
    compileQuantCircuit_leafBudget_le t0 t0 t0 M.prog x (k - 1) false []
  have hC₀_w : AltCircuit.maxWidth (k - 1) false C₀ ≤ s := le_trans hC₀_spec.2.2.1 (le_max_left _ _)
  have h4S : 4 * (2 ^ t0) ^ (k - 1) < 4 ^ s := by
    have h1 : 4 * (2 ^ t0) ^ (k - 1) = 2 ^ (2 + t0 * (k - 1)) := by
      rw [← pow_mul, show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_add]
    have h2 : 4 ^ s = 2 ^ (2 * s) := by
      rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h1, h2]
    apply Nat.pow_lt_pow_right (by omega)
    have hle : t0 * (k - 1) ≤ (k + 1) * t := by
      rw [mul_comm]; exact Nat.mul_le_mul (by omega) (le_max_left _ _)
    have hs_ge : (k + 1) * t + 4 ≤ s := le_max_right _ _
    omega
  -- Step 3: iterate `k - 1` rounds of simultaneous depth reduction!
  set qs := activeQueries k n t
  obtain ⟨A_r, C_r, addr_r, hAr_out, hAr_d, hAr_c, hinj_r, hw_r, _, hev_r⟩ :=
    iterate_simultaneous_reduction hk hn1 (le_max_right _ _) (by omega : 1 ≤ s) (by omega : 1 ≤ B)
      (le_refl B) h4S hExp A_pre C₀ hC₀_S hC₀_w (k - 1) (le_refl _)
  -- Step 4: unpack `r = k - 1` dimensions (`diagTree` has depth 1, each `codeTree q` has depth 2):
  change Function.Injective (fun p : (a : Fin (1 + qs.length)) ×
      TreeIdx (roundDims k n L (k - 1) qs a) => addr_r p.1 p.2) at hinj_r
  have hC_zero_eq : k - 1 - (k - 1) = 0 := Nat.sub_self _
  let C_base : AltCircuit Word 0 false := hC_zero_eq ▸ C_r
  have hC_base_props := altCircuit_cast_props hC_zero_eq false C_r
  have hw_base : AltCircuit.maxWidth 0 false C_base ≤ s := by
    rw [hC_base_props.1]; exact hw_r
  let m_d : Nat := if k - 1 = 0 then 2 ^ diagWidth 0 n else 2 ^ diagWidth 0 n / L
  have hdim_d : roundDims k n L (k - 1) qs ⟨0, zero_lt_one_add _⟩ = [m_d] := by
    by_cases hk1 : k - 1 = 0
    · simp [roundDims, m_d, hk1]
    · simp [roundDims, m_d, hk1]
  let diagVars : Fin m_d → Word := fun i => addr_r ⟨0, zero_lt_one_add _⟩ (hdim_d.symm ▸ (i, ()))
  have hLpos : 0 < L := Nat.mul_pos (by omega) (by omega)
  have hmd_gt : s < m_d := by
    dsimp only [m_d, diagWidth]; split_ifs
    · have hsL : s < (s + 12) * L := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hLpos)
      simp only [Nat.zero_add, pow_one]; omega
    · simp only [Nat.zero_add, pow_one]
      have h1 : (s + 1) * L < 2 ^ (2 * n) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right L (by omega : s + 1 ≤ s + 12)) hExp
      exact Nat.lt_of_mul_lt_mul_right (a := L) (by
        have hdiv := Nat.div_add_mod (2 ^ (2 * n)) L
        have hmod := Nat.mod_lt (2 ^ (2 * n)) hLpos
        linarith)
  have hdiag_inj : Function.Injective diagVars := by
    intro i₁ i₂ heq
    have hp := hinj_r (a₁ := ⟨⟨0, zero_lt_one_add _⟩, hdim_d.symm ▸ (i₁, ())⟩)
      (a₂ := ⟨⟨0, zero_lt_one_add _⟩, hdim_d.symm ▸ (i₂, ())⟩) heq
    have hidx := eq_of_heq (Sigma.mk.inj hp).2
    have hpair : (i₁, ()) = (i₂, ()) := treeIdx_cast_inj hdim_d.symm hidx
    exact (Prod.mk.inj hpair).1
  let M0 (q : Word) : Nat := 2 ^ diagWidth 0 q.length
  let M1 (q : Word) : Nat :=
    if k - 1 = 0 then 2 ^ diagWidth 1 q.length else 2 ^ diagWidth 1 q.length / L
  have hdim_q : ∀ (j : Nat) (hj : j < qs.length),
      roundDims k n L (k - 1) qs ⟨j + 1, succ_lt_one_add hj⟩ = [M0 (qs[j]'hj), M1 (qs[j]'hj)] := by
    intro j hj
    have hk_sub : k - (k - 1) = 1 := by omega
    by_cases hk1 : k - 1 = 0
    · have hk_eq1 : k = 1 := by omega
      unfold roundDims; simp [M0, M1, hk_eq1]
    · simp [roundDims, M0, M1, hk1, hk_sub]
  let codeVars : (q : Word) → Fin (M0 q) → Fin (M1 q) → Word := fun q i j =>
    if hq : q ∈ qs then
      let idxQ := qs.idxOf q
      let hlt : idxQ < qs.length := List.idxOf_lt_length_iff.mpr hq
      let heqQ : qs[idxQ]'hlt = q := List.getElem_idxOf hlt
      addr_r ⟨idxQ + 1, succ_lt_one_add hlt⟩
        ((hdim_q idxQ hlt).symm ▸ (heqQ.symm ▸ i, heqQ.symm ▸ j, ()))
    else []
  have hM0_gt : ∀ q ∈ qs, s < M0 q := by
    intro q hq
    have hq' := (activeQueries_props k n t).1 q |>.mp hq
    have h2n : 2 * n ≤ q.length := le_trans (diagAddrLen_ge_two_mul hk n) hq'.1
    have hpow : 2 ^ (2 * n) ≤ 2 ^ diagWidth 0 q.length :=
      Nat.pow_le_pow_right (by omega) (by unfold diagWidth; omega)
    have hsL : s < (s + 12) * L := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hLpos)
    dsimp only [M0]; omega
  have hM1_gt : ∀ q ∈ qs, s < M1 q := by
    intro q hq
    have hq' := (activeQueries_props k n t).1 q |>.mp hq
    have h2n : 2 * n ≤ q.length := le_trans (diagAddrLen_ge_two_mul hk n) hq'.1
    have hpow : 2 ^ (2 * n) ≤ 2 ^ diagWidth 1 q.length :=
      Nat.pow_le_pow_right (by omega) (by unfold diagWidth; omega)
    dsimp only [M1]; split_ifs
    · have hsL : s < (s + 12) * L := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hLpos)
      omega
    · have h1 : (s + 1) * L < 2 ^ diagWidth 1 q.length :=
        lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right L (by omega : s + 1 ≤ s + 12)) hExp) hpow
      exact Nat.lt_of_mul_lt_mul_right (a := L) (by
        have hdiv := Nat.div_add_mod (2 ^ diagWidth 1 q.length) L
        have hmod := Nat.mod_lt (2 ^ diagWidth 1 q.length) hLpos
        linarith)
  have hcode_len : ∀ q ∈ qs, ∀ i j, q.length < (codeVars q i j).length := by
    intro q hq i j
    dsimp only [codeVars]; simp only [hq, ↓reduceDIte]
    have hlt : qs.idxOf q < qs.length := List.idxOf_lt_length_iff.mpr hq
    have heqQ : qs[qs.idxOf q]'hlt = q := List.getElem_idxOf hlt
    obtain ⟨zs, hzs, heq⟩ := hAr_c (qs.idxOf q) hlt
      ((hdim_q (qs.idxOf q) hlt).symm ▸ (heqQ.symm ▸ i, heqQ.symm ▸ j, ()))
    rw [← heq, codeAddr_length hzs, heqQ]
    exact codeAddrLen_gt k q.length
  have hcode_disj_diag : ∀ q ∈ qs, ∀ i j i', codeVars q i j ≠ diagVars i' := by
    intro q hq i j i' heq
    dsimp only [codeVars, diagVars] at heq
    simp only [hq, ↓reduceDIte] at heq
    have hlt := List.idxOf_lt_length_iff.mpr hq
    have hp := hinj_r (a₁ := ⟨⟨qs.idxOf q + 1, succ_lt_one_add hlt⟩, _⟩)
      (a₂ := ⟨⟨0, zero_lt_one_add _⟩, _⟩) heq
    have h0 := congrArg (fun x => x.1.val) hp
    simp at h0
  have hcode_inj : ∀ q₁ ∈ qs, ∀ q₂ ∈ qs, ∀ i₁ j₁ i₂ j₂,
      codeVars q₁ i₁ j₁ = codeVars q₂ i₂ j₂ →
        ∃ (hq : q₁ = q₂), (hq ▸ i₁) = i₂ ∧ (hq ▸ j₁) = j₂ := by
    intro q₁ hq1 q₂ hq2 i₁ j₁ i₂ j₂ heq
    dsimp only [codeVars] at heq
    simp only [hq1, hq2, ↓reduceDIte] at heq
    have hlt1 : qs.idxOf q₁ < qs.length := List.idxOf_lt_length_iff.mpr hq1
    have hlt2 : qs.idxOf q₂ < qs.length := List.idxOf_lt_length_iff.mpr hq2
    have hp := hinj_r (a₁ := ⟨⟨qs.idxOf q₁ + 1, succ_lt_one_add hlt1⟩, _⟩)
      (a₂ := ⟨⟨qs.idxOf q₂ + 1, succ_lt_one_add hlt2⟩, _⟩) heq
    have hidx_eq : qs.idxOf q₁ = qs.idxOf q₂ := by
      have := congrArg (fun x => x.1.val) hp; dsimp only at this; omega
    have hq_eq : q₁ = q₂ := by
      rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
      congr 1
    subst hq_eq
    have hpair_raw := eq_of_heq (Sigma.mk.inj hp).2
    have h3 := treeIdx_cast_inj (hdim_q (qs.idxOf q₁) hlt1).symm hpair_raw
    rcases Prod.mk.inj h3 with ⟨hi, htail⟩
    rcases Prod.mk.inj htail with ⟨hj, _⟩
    have hi' : i₁ = i₂ := cast_inj (P := fun q => Fin (M0 q)) (List.getElem_idxOf hlt1).symm hi
    have hj' : j₁ = j₂ := cast_inj (P := fun q => Fin (M1 q)) (List.getElem_idxOf hlt1).symm hj
    subst hi'; subst hj'
    exact ⟨rfl, rfl, rfl⟩
  -- Step 5: run `base_case_dual_coding_fooling`!
  obtain ⟨A_mid, hAmid_out, hAmid_fool, hAmid_code⟩ :=
    base_case_dual_coding_fooling A_r C_base hw_base hmd_gt diagVars hdiag_inj qs
      (activeQueries_props k n t).2.1 (activeQueries_props k n t).2.2
      M0 M1 hM0_gt hM1_gt codeVars hcode_len hcode_disj_diag hcode_inj
  -- Verify `A_mid` agrees with `A_r` off surviving leaves of `addr_r`:
  have hAmid_off_r : ∀ w : Word, (∀ a idx, addr_r a idx ≠ w) → A_mid w = A_r w := by
    intro w hnot
    apply hAmid_out w
    · intro i; exact hnot ⟨0, zero_lt_one_add _⟩ (hdim_d.symm ▸ (i, ()))
    · intro q hq i j
      dsimp only [codeVars]; simp only [hq, ↓reduceDIte]
      have hlt := List.idxOf_lt_length_iff.mpr hq
      exact hnot ⟨qs.idxOf q + 1, succ_lt_one_add hlt⟩ _
  obtain ⟨hC_mid, hdiag_mid, hcode_mid⟩ := hev_r A_mid hAmid_off_r
  -- Verify `A_mid` agrees with `A_pre` outside `{diagAddr n ys} ∪ {codeAddr q zs | q ∈ qs}`:
  have hAmid_off_all : ∀ w : Word,
      (∀ ys : List Word, ys.map List.length = diagWidths k n → diagAddr n ys ≠ w) →
      (∀ q ∈ qs, ∀ zs : List Word, zs.map List.length = codeWidths k q.length → codeAddr q zs ≠ w) →
      A_mid w = A_pre w := by
    intro w hnd hnc
    have hnot_r : ∀ a idx, addr_r a idx ≠ w := by
      rintro ⟨v, hv⟩ idx heq
      cases v with
      | zero =>
        obtain ⟨ys, hys, hy_eq⟩ := hAr_d idx
        exact hnd ys hys (hy_eq.trans heq)
      | succ j =>
        change j + 1 < 1 + qs.length at hv
        have hj : j < qs.length := by omega
        obtain ⟨zs, hzs, hz_eq⟩ := hAr_c j hj idx
        exact hnc (qs[j]'hj) (List.getElem_mem _) zs hzs (hz_eq.trans heq)
    rw [hAmid_off_r w hnot_r, hAr_out w hnd hnc]
  -- Verify `A_mid` is prefix-coding-consistent up to `t`!
  have hAmid_cod_t : PrefixCodingConsistent k A_mid t := by
    intro q hqt
    by_cases hq_act : diagAddrLen k n ≤ q.length
    · have hq_mem : q ∈ qs := (activeQueries_props k n t).1 q |>.mpr ⟨hq_act, hqt⟩
      set idxQ := qs.idxOf q
      have hlt : idxQ < qs.length := List.idxOf_lt_length_iff.mpr hq_mem
      have heqQ : qs[idxQ]'hlt = q := List.getElem_idxOf hlt
      have h1 : evalLayered A_mid (roundDims k n L (k - 1) qs ⟨idxQ + 1, succ_lt_one_add hlt⟩)
          false (addr_r ⟨idxQ + 1, succ_lt_one_add hlt⟩) = evalCodeTree k A_mid (qs[idxQ]'hlt) :=
        hcode_mid idxQ hlt
      have h2 := hAmid_code q hq_mem
      have h1' : evalLayered A_mid (roundDims k n L (k - 1) qs ⟨idxQ + 1, succ_lt_one_add hlt⟩)
          false (addr_r ⟨idxQ + 1, succ_lt_one_add hlt⟩) = evalCodeTree k A_mid q := by
        rwa [heqQ] at h1
      rw [← h1', ← h2]
      have hcast : ∀ (d₁ d₂ : List Nat) (hd : d₁ = d₂) (f : TreeIdx d₁ → Word),
          evalLayered A_mid d₁ false f = evalLayered A_mid d₂ false (fun idx => f (hd.symm ▸ idx)) := by
        intro d₁ d₂ hd f; subst hd; rfl
      rw [hcast _ _ (hdim_q idxQ hlt) (addr_r ⟨idxQ + 1, succ_lt_one_add hlt⟩)]
      simp only [evalLayered]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange]
      have hcode_eq : ∀ (i : Fin (M0 (qs[idxQ]'hlt))) (j : Fin (M1 (qs[idxQ]'hlt))),
          addr_r ⟨idxQ + 1, succ_lt_one_add hlt⟩ ((hdim_q idxQ hlt).symm ▸ (i, j, ())) =
            codeVars q (heqQ ▸ i) (heqQ ▸ j) := by
        intro i j
        dsimp only [codeVars]; simp only [hq_mem, ↓reduceDIte]
        have hi : (heqQ.symm ▸ (heqQ ▸ i) : Fin (M0 (qs[idxQ]'hlt))) = i :=
          cast_lr (P := fun q => Fin (M0 q)) heqQ i
        have hj : (heqQ.symm ▸ (heqQ ▸ j) : Fin (M1 (qs[idxQ]'hlt))) = j :=
          cast_lr (P := fun q => Fin (M1 q)) heqQ j
        rw [hi, hj]
      refine ⟨fun hall i _ => ?_, fun hall i _ => ?_⟩
      · obtain ⟨j, _, hj⟩ := hall (heqQ.symm ▸ i) trivial
        refine ⟨heqQ ▸ j, trivial, ?_⟩
        have he := hcode_eq (heqQ.symm ▸ i) j
        rw [cast_rl (P := fun q => Fin (M0 q)) heqQ i] at he
        rw [← he]; exact hj
      · obtain ⟨j, _, hj⟩ := hall (heqQ ▸ i) trivial
        refine ⟨heqQ.symm ▸ j, trivial, ?_⟩
        have he := hcode_eq i (heqQ.symm ▸ j)
        rw [cast_rl (P := fun q => Fin (M1 q)) heqQ j] at he
        rw [he]; exact hj
    · -- `q.length < diagAddrLen k n`: both `evalCodeTree` and `univPSPACE` match `A_pre`!
      have hq_lt : q.length < diagAddrLen k n := by omega
      have hev_eq : evalCodeTree k A_mid q = evalCodeTree k A_pre q := by
        apply evalCodeTree_congr; intro zs hzs
        apply hAmid_off_all
        · intro ys _; exact diagAddr_ne_codeAddr _ _ _ _
        · intro q' hq' zs' hzs' heq
          obtain ⟨rfl, _⟩ := codeAddr_injective hzs' hzs heq
          have := (activeQueries_props k n t).1 q' |>.mp hq'; omega
      have hu_eq : univPSPACE A_mid q = univPSPACE A_pre q := by
        apply univPSPACE_depends_only_le; intro w hw
        apply hAmid_off_all
        · intro ys hys heq; rw [← heq, diagAddr_length hys] at hw; omega
        · intro q' hq' zs' hzs' heq
          have hq'' := (activeQueries_props k n t).1 q' |>.mp hq'
          have hgt := codeAddrLen_gt k q'.length
          rw [← heq, codeAddr_length hzs'] at hw; omega
      rw [hev_eq, hu_eq, hApre_cod q (Or.inl hq_lt)]
  -- Step 6: extend coding consistency up to `L_next := max t (codeAddrLen k (diagAddrLen k n)) + 1`:
  let L_next := max t (codeAddrLen k (diagAddrLen k n)) + 1
  let A_next := extendCodingUpTo k t L_next A_mid
  have hAnext_le_t : ∀ w : Word, w.length ≤ t → A_next w = A_mid w :=
    fun w hw => extendCodingUpTo_preserves k t L_next A_mid w (Or.inl hw)
  have hAnext_cod : PrefixCodingConsistent k A_next L_next := by
    intro q hqL
    have hq_lt : q.length < L_next := lt_of_lt_of_le (codeAddrLen_gt k q.length) hqL
    exact extendCodingUpTo_consistent k t L_next A_mid hAmid_cod_t q (Or.inl hq_lt)
  have hAnext_keep : ∀ w : Word, w.length ≤ L_prev → A_next w = A_prev w := by
    intro w hw
    have hwt : w.length ≤ t := by
      have : L_prev < diagAddrLen k n := by
        have := diagAddrLen_ge_two_mul hk n; omega
      have : diagAddrLen k n ≤ t := le_max_right _ _
      omega
    rw [hAnext_le_t w hwt]
    have hmid_pre : A_mid w = A_pre w := by
      apply hAmid_off_all
      · intro ys hys heq
        have := diagAddrLen_ge_two_mul hk n
        rw [← heq, diagAddr_length hys] at hw; omega
      · intro q' hq' zs' hzs' heq
        have hq'' := (activeQueries_props k n t).1 q' |>.mp hq'
        have hgt := codeAddrLen_gt k q'.length
        have := diagAddrLen_ge_two_mul hk n
        rw [← heq, codeAddr_length hzs'] at hw; omega
    rw [hmid_pre, hApre_keep w hw]
  -- Verify `koDiagLang k A_next x ≠ M.acceptsAlt k false A_next x`:
  have hfool : ¬(koDiagLang k A_next x = true ↔ M.acceptsAlt k false A_next x) := by
    have hdiag_next : koDiagLang k A_next x =
        (List.finRange m_d).any (fun i => A_mid (diagVars i)) := by
      unfold koDiagLang
      have hall_x : x.all (· == true) = true := by simp [x]
      rw [hall_x, Bool.true_and, hx_len]
      have h1 : evalKoTree (diagWidths k n) true (fun ys => A_next (diagAddr n ys)) [] =
          evalKoTree (diagWidths k n) true (fun ys => A_mid (diagAddr n ys)) [] :=
        evalDiagTree_congr_len (fun w hw => hAnext_le_t w (by rw [hw]; exact le_max_right _ _))
      change evalKoTree (diagWidths k n) true (fun ys => A_next (diagAddr n ys)) [] = _
      rw [h1, ← hdiag_mid]
      have hcast : ∀ (d₁ d₂ : List Nat) (hd : d₁ = d₂) (f : TreeIdx d₁ → Word),
          evalLayered A_mid d₁ true f = evalLayered A_mid d₂ true (fun idx => f (hd.symm ▸ idx)) := by
        intro d₁ d₂ hd f; subst hd; rfl
      have hdm : evalLayered A_mid (roundDims k n L (k - 1) qs ⟨0, zero_lt_one_add _⟩) true
          (addr_r ⟨0, zero_lt_one_add _⟩) =
          evalLayered A_mid [m_d] true (fun idx => addr_r ⟨0, zero_lt_one_add _⟩ (hdim_d.symm ▸ idx)) :=
        hcast _ _ hdim_d (addr_r ⟨0, zero_lt_one_add _⟩)
      exact hdm
    have hM_next : M.acceptsAlt k false A_next x ↔ AltCircuit.eval A_mid 0 false C_base = true := by
      rw [← hC₀_eval A_next]
      have hC_agree : AltCircuit.eval A_next (k - 1) false C₀ = AltCircuit.eval A_mid (k - 1) false C₀ := by
        have hcongr : ∀ {d : Nat} {p : Bool} (C : AltCircuit Word d p),
            AltCircuit.allVars (fun w => w.length ≤ t) d p C →
            AltCircuit.eval A_next d p C = AltCircuit.eval A_mid d p C := by
          intro d; induction d with
          | zero =>
            intro p cs hall
            cases p with
            | true =>
              simp only [AltCircuit.eval]
              apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.all_eq_true]
              exact exists_congr (fun c => and_congr_right (fun hc =>
                forall_congr' (fun l => imp_congr_right (fun hl => by
                  simp [Lit.eval, hAnext_le_t l.var (hall c hc l hl)]))))
            | false =>
              simp only [AltCircuit.eval]
              apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.any_eq_true]
              exact forall_congr' (fun c => imp_congr_right (fun hc =>
                exists_congr (fun l => and_congr_right (fun hl => by
                  simp [Lit.eval, hAnext_le_t l.var (hall c hc l hl)]))))
          | succ d ihd =>
            intro p cs hall
            cases p with
            | true =>
              simp only [AltCircuit.eval]
              apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
              exact exists_congr (fun c => and_congr_right (fun hc => by rw [@ihd false c (hall c hc)]))
            | false =>
              simp only [AltCircuit.eval]
              apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
              exact forall_congr' (fun c => imp_congr_right (fun hc => by rw [@ihd true c (hall c hc)]))
        apply hcongr C₀
        have hweak : ∀ {d : Nat} {p : Bool} (C : AltCircuit Word d p),
            AltCircuit.allVars (fun w => w.length ≤ t0) d p C →
            AltCircuit.allVars (fun w => w.length ≤ t) d p C := by
          intro d; induction d with
          | zero => intro p cs h c hc l hl; exact le_trans (h c hc l hl) (le_max_left _ _)
          | succ d ihd => intro p cs h c hc; exact ihd c (h c hc)
        exact hweak C₀ hC₀_spec.2.2.2
      have hCb_eq : AltCircuit.eval A_mid 0 false C_base = AltCircuit.eval A_mid (k - 1 - (k - 1)) false C_r :=
        hC_base_props.2.2 A_mid
      rw [hC_agree, ← hC_mid, ← hCb_eq]
    intro hiff
    rw [hdiag_next, hM_next] at hiff
    exact hAmid_fool (Bool.eq_iff_iff.mpr hiff)
  refine ⟨n, L_next, A_next, by omega, by dsimp only [L_next, t, t0]; omega,
    by have := diagAddrLen_ge_two_mul hk n; dsimp only [L_next, t]; omega,
    hAnext_keep, hAnext_cod, hfool⟩


/-! ## Section 2: Flagship Theorem 1 — Exact-Depth-`K` Relativized `PH` (All `K : Nat`) -/

/-- Oracle congruence for `OracleMachine.acceptsAlt`: agreement on words of length
`≤ M.bound.eval x.length` preserves alternating acceptance at every depth and polarity. -/
theorem OracleMachine.acceptsAlt_oracle_congr (M : OracleMachine) (k : Nat) (pol : Bool)
    {A B : Oracle} {x : Word}
    (hAB : ∀ w : Word, w.length ≤ M.bound.eval x.length → A w = B w) :
    M.acceptsAlt k pol A x ↔ M.acceptsAlt k pol B x := by
  unfold OracleMachine.acceptsAlt
  apply evalQuant_congr (M.bound.eval x.length) k pol []
  intro ys _ _
  exact evalProgBool_oracle_congr hAB (M.bound.eval x.length) M.prog (x :: ys)

/-- State of Ko's staged oracle diagonalization at level `k ≥ 1`: a finalized length prefix `L`,
a partial oracle `A`, and prefix coding consistency `PrefixCodingConsistent k A L`. -/
structure StageState (k : Nat) where
  -- Length threshold up to which `A` is permanently frozen and coding-consistent.
  L : Nat
  -- Current stage oracle.
  A : Oracle
  -- Coding consistency for every query `q` with `codeAddrLen k |q| ≤ L`.
  hcod : PrefixCodingConsistent k A L

/-- Advances Ko's staged construction by one diagonalization step against `decodeOracleMachine e`. -/
noncomputable def stageStep {k : Nat} (hk : 1 ≤ k) (e : Nat) (st : StageState k) :
    StageState k :=
  let h := ko88_depth_k_dual_coding_fooling hk (decodeOracleMachine e) st.L st.A st.hcod
  let h1 := Classical.choose_spec h
  let L_next := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let A_next := Classical.choose h2
  let hspec := Classical.choose_spec h2
  ⟨L_next, A_next, hspec.2.2.2.2.1⟩

/-- Stage `e` of Ko's level-`k` staged oracle construction (`k ≥ 1`). -/
noncomputable def stage {k : Nat} (hk : 1 ≤ k) : Nat → StageState k
  | 0 => ⟨0, fun _ => false, fun q hq => by have := codeAddrLen_gt k q.length; omega⟩
  | e + 1 => stageStep hk e (stage hk e)

/-- One-step specification of `stage hk (e + 1)` against `decodeOracleMachine e`. -/
theorem stage_succ_spec {k : Nat} (hk : 1 ≤ k) (e : Nat) :
    let st := stage hk e
    let st' := stage hk (e + 1)
    ∃ n : Nat,
      st.L < st'.L ∧
      (decodeOracleMachine e).bound.eval n ≤ st'.L ∧
      diagAddrLen k n ≤ st'.L ∧
      (∀ w : Word, w.length ≤ st.L → st'.A w = st.A w) ∧
      ¬ (koDiagLang k st'.A (List.replicate n true) = true ↔
          (decodeOracleMachine e).acceptsAlt k false st'.A (List.replicate n true)) := by
  dsimp only [stage, stageStep]
  set h := ko88_depth_k_dual_coding_fooling hk (decodeOracleMachine e) (stage hk e).L
    (stage hk e).A (stage hk e).hcod
  set n := Classical.choose h
  set h1 := Classical.choose_spec h
  set h2 := Classical.choose_spec h1
  set hspec := Classical.choose_spec h2
  exact ⟨n, hspec.2.2.1, le_of_lt (lt_of_le_of_lt (le_max_left _ _) hspec.2.1),
    le_of_lt (lt_of_le_of_lt (le_max_right _ _) hspec.2.1), hspec.2.2.2.1, hspec.2.2.2.2.2⟩

/-- The finalized prefix length `(stage hk e).L` grows strictly at every stage. -/
theorem stage_L_strictMono {k : Nat} (hk : 1 ≤ k) (e : Nat) :
    (stage hk e).L < (stage hk (e + 1)).L := by
  obtain ⟨_, hlt, _⟩ := stage_succ_spec hk e; exact hlt

/-- Lower bound `e ≤ (stage hk e).L` for every stage `e`. -/
theorem stage_L_ge {k : Nat} (hk : 1 ≤ k) : ∀ e : Nat, e ≤ (stage hk e).L
  | 0 => le_refl 0
  | e + 1 => by
    have h1 := stage_L_ge hk e
    have h2 := stage_L_strictMono hk e
    omega

/-- Monotonicity of `(stage hk e).L` in the stage index `e`. -/
theorem stage_L_mono {k : Nat} (hk : 1 ≤ k) {e₁ e₂ : Nat} (h : e₁ ≤ e₂) :
    (stage hk e₁).L ≤ (stage hk e₂).L := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (le_of_lt (stage_L_strictMono hk _))

/-- Prefix freezing across stages: `(stage hk e₂).A` agrees with `(stage hk e₁).A` on all words
of length `≤ (stage hk e₁).L` whenever `e₁ ≤ e₂`. -/
theorem stage_A_agree {k : Nat} (hk : 1 ≤ k) {e₁ e₂ : Nat} (h : e₁ ≤ e₂) :
    ∀ w : Word, w.length ≤ (stage hk e₁).L → (stage hk e₂).A w = (stage hk e₁).A w := by
  induction h with
  | refl => intro _ _; rfl
  | step hle ih =>
    intro w hw
    obtain ⟨_, _, _, _, hkeep, _⟩ := stage_succ_spec hk _
    have hleL : w.length ≤ (stage hk _).L := le_trans hw (stage_L_mono hk hle)
    rw [hkeep w hleL, ih w hw]

/-- Ko's limit oracle `A_k` (`k ≥ 1`) witnessing `Σ_k ≠ Π_k` and `PH = Σ_{k+1} = PSPACE`. -/
noncomputable def koOracle {k : Nat} (hk : 1 ≤ k) : Oracle :=
  fun w => (stage hk w.length).A w

/-- `koOracle hk` agrees with `(stage hk e).A` on all words of length `≤ (stage hk e).L`. -/
theorem koOracle_eq_stage {k : Nat} (hk : 1 ≤ k) (e : Nat) :
    ∀ w : Word, w.length ≤ (stage hk e).L → koOracle hk w = (stage hk e).A w := by
  intro w hw
  unfold koOracle
  by_cases hle : w.length ≤ e
  · exact (stage_A_agree hk hle w (stage_L_ge hk w.length)).symm
  · exact stage_A_agree hk (by omega : e ≤ w.length) w hw

/-- Global coding consistency `CodingConsistent k (koOracle hk)` for Ko's limit oracle. -/
theorem koOracle_codingConsistent {k : Nat} (hk : 1 ≤ k) :
    CodingConsistent k (koOracle hk) := by
  intro q
  set e := codeAddrLen k q.length
  have hLe : codeAddrLen k q.length ≤ (stage hk e).L := stage_L_ge hk e
  have hev : evalCodeTree k (koOracle hk) q = evalCodeTree k (stage hk e).A q := by
    apply evalCodeTree_congr
    intro zs hzs
    exact koOracle_eq_stage hk e (codeAddr q zs) (by rw [codeAddr_length hzs]; exact hLe)
  have hu : univPSPACE (koOracle hk) q = univPSPACE (stage hk e).A q := by
    apply univPSPACE_depends_only_le
    intro w hw
    have hgt := codeAddrLen_gt k q.length
    exact koOracle_eq_stage hk e w (by omega)
  rw [hev, hu]
  exact (stage hk e).hcod q hLe

/-- Diagonalization separation: `koDiagLang k (koOracle hk) ∉ Π_k^{P, koOracle hk}` for all `k ≥ 1`. -/
theorem koDiagLang_not_inPiP {k : Nat} (hk : 1 ≤ k) :
    ¬ InPiP k (koOracle hk) (koDiagLang k (koOracle hk)) := by
  rintro ⟨M, hM⟩
  set e := encodeOracleMachine M
  obtain ⟨n, _, hMn, hdn, _, hfool⟩ := stage_succ_spec hk e
  have hdec : decodeOracleMachine e = M := decodeOracleMachine_encodeOracleMachine M
  rw [hdec] at hMn hfool
  let x := List.replicate n true
  have hx_len : x.length = n := List.length_replicate
  have hdiag_eq : koDiagLang k (koOracle hk) x = koDiagLang k (stage hk (e + 1)).A x := by
    unfold koDiagLang
    congr 1
    rw [hx_len]
    exact evalDiagTree_congr_len (fun w hw => koOracle_eq_stage hk (e + 1) w (by rw [hw]; exact hdn))
  have hM_eq : M.acceptsAlt k false (koOracle hk) x ↔
      M.acceptsAlt k false (stage hk (e + 1)).A x :=
    M.acceptsAlt_oracle_congr k false (fun w hw =>
      koOracle_eq_stage hk (e + 1) w (by rw [hx_len] at hw; exact le_trans hw hMn))
  have hiff : koDiagLang k (stage hk (e + 1)).A x = true ↔
      M.acceptsAlt k false (stage hk (e + 1)).A x := by
    rw [← hdiag_eq, ← hM_eq]
    exact hM x
  exact hfool hiff

/-- **Flagship Theorem 1 (Ko 1988, Arbitrary `k ≥ 1`):**
For every `k ≥ 1`, there exists a relativized oracle `A` such that:
1. `koDiagLang k A ∈ Σ_k^{P,A} \ Π_k^{P,A}` (strict separation at level `k`);
2. `HasExactPHDepth A (k + 1)` (`P^A = Σ_0 ⊊ Σ_1 ⊊ ... ⊊ Σ_k ⊊ Σ_{k+1} = Π_{k+1} = PH^A`); and
3. `PSPACE^A = Σ_{k+1}^{P,A}` (`∀ L, InPSPACE A L ↔ InSigmaP (k + 1) A L`). -/
theorem ko88_exact_k_level_hierarchy {k : Nat} (hk : 1 ≤ k) :
    ∃ A : Oracle,
      InSigmaP k A (koDiagLang k A) ∧
      ¬ InPiP k A (koDiagLang k A) ∧
      HasExactPHDepth A (k + 1) ∧
      (∀ L : Word → Bool, InPSPACE A L ↔ InSigmaP (k + 1) A L) := by
  refine ⟨koOracle hk, koDiagLang_mem_sigmaP k (koOracle hk), koDiagLang_not_inPiP hk, ?_⟩
  exact hasExactPHDepth_of_frontier hk (koOracle hk)
    ⟨koDiagLang k (koOracle hk), koDiagLang_mem_sigmaP k (koOracle hk), koDiagLang_not_inPiP hk⟩
    (codingConsistent_implies_pspace_subset_sigmaP_succ (koOracle_codingConsistent hk))

/-- Level-`0` `PSPACE`-collapsing oracle `koOracleZero` defined by well-founded length recursion:
answers `univPSPACE koOracleZero q` at every tagged address `true :: q`. -/
noncomputable def koOracleZero (w : Word) : Bool :=
  match w with
  | true :: q =>
    univPSPACE (fun u => if _ : u.length < (true :: q).length then koOracleZero u else false) q
  | _ => false
termination_by w.length

/-- Exact fixed-point equation for `koOracleZero`: `koOracleZero (true :: q) = univPSPACE koOracleZero q`. -/
theorem koOracleZero_spec (q : Word) :
    koOracleZero (true :: q) = univPSPACE koOracleZero q := by
  conv_lhs => unfold koOracleZero
  apply univPSPACE_depends_only_le
  intro w hw
  have hlt : w.length < (true :: q).length := by simp; omega
  simp only [hlt, ↓reduceDIte]

/-- Every `L ∈ PSPACE^{koOracleZero}` is decided in deterministic polynomial time `P^{koOracleZero}`. -/
theorem koOracleZero_pspace_subset_p (L : Word → Bool) (hL : InPSPACE koOracleZero L) :
    InP koOracleZero L := by
  obtain ⟨M, eWord, hred⟩ := inPSPACE_reduces_to_univPSPACE koOracleZero L hL
  let zeroPad : WordProg :=
    .iter (.polyUnary M.bound (.arg 0)) (.const []) (.append (.const [false]) (.arg 0))
  let qProg : WordProg := .pair (.const eWord) (.pair (.arg 0) zeroPad)
  let pProg : WordProg := .query (.append (.const [true]) qProg)
  let pBound : PolyBound :=
    (PolyBound.const (2 * eWord.length + 12)).add ((PolyBound.linear 2 4).add
      ((PolyBound.const 2).mul M.bound))
  refine ⟨⟨pProg, pBound⟩, fun x => ?_⟩
  set s := M.bound.eval x.length
  set q := pairWord eWord (pairWord x (List.replicate s false))
  set W := pBound.eval x.length
  have hq_len : q.length = 2 * eWord.length + (2 * x.length + s + 1) + 1 := by
    dsimp only [q]; rw [pairWord_length, pairWord_length, List.length_replicate]
  have hW_ge : q.length + 1 ≤ W ∧ s + 10 ≤ W := by
    have h1 := PolyBound.add_ge_sum (PolyBound.const (2 * eWord.length + 12))
      ((PolyBound.linear 2 4).add ((PolyBound.const 2).mul M.bound)) x.length
    have h2 := PolyBound.add_ge_sum (PolyBound.linear 2 4) ((PolyBound.const 2).mul M.bound) x.length
    have h3 := PolyBound.linear_ge 2 4 x.length
    have h4 := PolyBound.mul_ge_prod (PolyBound.const 2) M.bound x.length
    have hc1 : (PolyBound.const (2 * eWord.length + 12)).eval x.length =
        2 * (2 * eWord.length + 12) := by simp [PolyBound.const, PolyBound.eval]; omega
    have hc2 : (PolyBound.const 2).eval x.length = 4 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [W, pBound, s] at h1 h2 h3 h4 ⊢
    rw [hc1] at h1; rw [hc2] at h4
    constructor <;> omega
  have hzero : ∀ f : Nat, s + 4 ≤ f →
      evalProgFuel koOracleZero W f zeroPad [x] = some (List.replicate s false) := by
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 3 := ⟨f - 3, by omega⟩
    have hloop : ∀ (rem g : Nat) (acc : Word), rem + 2 ≤ g →
        evalProgFuel.loop koOracleZero W [x] (.append (.const [false]) (.arg 0)) rem g acc =
          some (List.replicate rem false ++ acc) := by
      intro rem
      induction rem with
      | zero => intro g acc _; simp [evalProgFuel.loop]
      | succ rem ih =>
        intro g acc hg
        obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
        simp only [evalProgFuel.loop, evalProgFuel, List.getD_cons_zero, List.singleton_append]
        rw [ih (g' + 2) (false :: acc) (by omega)]; simp [List.replicate_succ']
    dsimp only [zeroPad]
    simp only [evalProgFuel, List.getD_cons_zero, Option.map_some, List.length_replicate, s]
    simpa [List.append_nil] using hloop s (f' + 2) [] (by omega)
  obtain ⟨f, hfeq⟩ : ∃ f, W = f + s + 10 := ⟨W - (s + 10), by omega⟩
  have hq_ev : evalProgFuel koOracleZero W (f + s + 8) qProg [x] = some q := by
    dsimp only [qProg]
    simp only [evalProgFuel, List.getD_cons_zero, hzero (f + s + 6) (by omega), q]
  have haddr_ev : evalProgFuel koOracleZero W (f + s + 9) (.append (.const [true]) qProg) [x] =
      some (true :: q) := by
    simp only [evalProgFuel, hq_ev]; rfl
  rw [hred x, ← koOracleZero_spec q]
  unfold OracleMachine.acceptsAlt evalQuant evalProgBool
  dsimp only
  rw [show evalProgFuel koOracleZero W W pProg [x] =
      evalProgFuel koOracleZero W ((f + s + 9) + 1) pProg [x] by
    exact congrArg (fun u => evalProgFuel koOracleZero W u pProg [x]) (by omega)]
  dsimp only [pProg]
  have hlen_tq : (true :: q).length ≤ W := by simp; omega
  simp only [evalProgFuel, haddr_ev, hlen_tq, ↓reduceIte]
  cases koOracleZero (true :: q) <;> simp

/-- **Exact Depth-`0` Collapse Theorem (`ko88_level_zero_collapse`):**
There exists an oracle `B` such that `HasExactPHDepth B 0` and `P^B = PH^B = PSPACE^B`. -/
theorem ko88_level_zero_collapse :
    ∃ B : Oracle,
      HasExactPHDepth B 0 ∧
      (∀ L : Word → Bool, InPSPACE B L ↔ InP B L) := by
  have hpspace_iff : ∀ L : Word → Bool, InPSPACE koOracleZero L ↔ InP koOracleZero L :=
    fun L => ⟨koOracleZero_pspace_subset_p L, inSigmaP_subset_pspace 0 koOracleZero L⟩
  have hcol0 : ∀ L : Word → Bool, InSigmaP 1 koOracleZero L → InSigmaP 0 koOracleZero L :=
    fun L hL => koOracleZero_pspace_subset_p L (inSigmaP_subset_pspace 1 koOracleZero L hL)
  have hup := sigma_eq_succ_implies_collapse 0 koOracleZero hcol0
  refine ⟨koOracleZero, ⟨fun j hj => by omega, fun j _ hj => by omega, hup.2.1, hup.2.2⟩,
    hpspace_iff⟩

/-- List of oracle queries made by `dt : ValDT α` along its execution path under oracle `A`. -/
def ValDT.pathQueries {α : Type*} (A : Oracle) : ValDT α → List Word
  | .leaf _ => []
  | .branch q lo hi => q :: (if A q then hi.pathQueries A else lo.pathQueries A)

/-- The number of queries along any `ValDT` execution path is bounded by `dt.depth`. -/
theorem ValDT.pathQueries_length_le {α : Type*} (A : Oracle) :
    ∀ dt : ValDT α, (dt.pathQueries A).length ≤ dt.depth
  | .leaf _ => le_refl 0
  | .branch q lo hi => by
    simp only [ValDT.pathQueries, ValDT.depth, List.length_cons]
    cases A q with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := ValDT.pathQueries_length_le A lo; omega
    | true =>
      simp only [↓reduceIte]
      have := ValDT.pathQueries_length_le A hi; omega

/-- If two oracles agree on every word in `dt.pathQueries A`, then `dt` produces the exact same
output on both oracles. -/
theorem ValDT.eval_eq_of_agree_pathQueries {α : Type*} {A B : Oracle} :
    ∀ (dt : ValDT α), (∀ w ∈ dt.pathQueries A, B w = A w) → dt.eval B = dt.eval A
  | .leaf _, _ => rfl
  | .branch q lo hi, h => by
    have hq : B q = A q := h q (List.mem_cons_self ..)
    simp only [ValDT.eval, hq]
    cases hAq : A q with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply ValDT.eval_eq_of_agree_pathQueries lo
      intro w hw; apply h w
      simp [ValDT.pathQueries, hAq, hw]
    | true =>
      simp only [↓reduceIte]
      apply ValDT.eval_eq_of_agree_pathQueries hi
      intro w hw; apply h w
      simp [ValDT.pathQueries, hAq, hw]

/-- **Level-`1` Single-Stage Dual-Coding Fooling (`ko88_level_one_fooling`):**
Given any deterministic polynomial-time oracle machine `M` (`P^A = Σ_0^{P,A}`) and any
level-`0` (`Π_1`) prefix-consistent oracle `(L_prev, A_prev)`, extends `A_prev` to `(L_next, A_next)`
preserving `≤ L_prev`, maintaining `PrefixCodingConsistent 0 A_next L_next`, and fooling `M`
against `koDiagLang 1 A_next` on `1^n`. -/
theorem ko88_level_one_fooling (M : OracleMachine) (L_prev : Nat) (A_prev : Oracle)
    (hpre : PrefixCodingConsistent 0 A_prev L_prev) :
    ∃ (n L_next : Nat) (A_next : Oracle),
      L_prev < L_next ∧
      M.bound.eval n ≤ L_next ∧
      diagAddrLen 1 n ≤ L_next ∧
      (∀ w : Word, w.length ≤ L_prev → A_next w = A_prev w) ∧
      PrefixCodingConsistent 0 A_next L_next ∧
      ¬ (koDiagLang 1 A_next (List.replicate n true) = true ↔
          M.acceptsAlt 0 true A_next (List.replicate n true)) := by
  obtain ⟨P_dt, hdt_le⟩ := M.prog.dtDepthBound_props.2
  let P_tot : PolyBound := (P_dt.comp M.bound).add (PolyBound.const 2)
  obtain ⟨N₀, hN₀⟩ := exists_exp_gt_poly P_tot
  let n := max N₀ (L_prev + 2)
  have hn_ge : L_prev + 2 ≤ n := le_max_right _ _
  set t0 := M.bound.eval n
  set t := max t0 (diagAddrLen 1 n)
  have hdt_lt : M.prog.dtDepthBound t0 < 2 ^ (2 * n) := by
    have h1 := le_trans (hdt_le t0) (PolyBound.comp_ge P_dt M.bound n)
    have h2 := PolyBound.add_ge_sum (P_dt.comp M.bound) (PolyBound.const 2) n
    have h3 : P_tot.eval n < 2 ^ n := hN₀ n (le_max_left _ _)
    have h4 : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [P_tot] at h3; omega
  let A_pre := extendCodingUpTo 0 L_prev (diagAddrLen 1 n) A_prev
  have hApre_keep : ∀ w : Word, w.length ≤ L_prev → A_pre w = A_prev w :=
    fun w hw => extendCodingUpTo_preserves 0 L_prev (diagAddrLen 1 n) A_prev w (Or.inl hw)
  have hApre_cod : ∀ q : Word, q.length < diagAddrLen 1 n ∨ codeAddrLen 0 q.length ≤ L_prev →
      evalCodeTree 0 A_pre q = univPSPACE A_pre q :=
    extendCodingUpTo_consistent 0 L_prev (diagAddrLen 1 n) A_prev hpre
  let x := List.replicate n true
  have hx_len : x.length = n := List.length_replicate
  -- Compile `M` on `x` to a `ValDT (Option Word)` of depth `≤ M.prog.dtDepthBound t0`:
  let dt := compileProgDT t0 t0 M.prog [x]
  have hdt_spec := compileProgDT_spec t0 t0 M.prog [x]
  -- Active coding queries `q` with `diagAddrLen 1 n ≤ |q|` and `codeAddrLen 0 |q| ≤ t`:
  let qs : List Word := (wordsUpTo t).filter (fun q =>
    decide (diagAddrLen 1 n ≤ q.length ∧ codeAddrLen 0 q.length ≤ t))
  have hqs_mem : ∀ q, q ∈ qs ↔ diagAddrLen 1 n ≤ q.length ∧ codeAddrLen 0 q.length ≤ t := by
    intro q; simp only [qs, List.mem_filter, mem_wordsUpTo_iff, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨le_trans (le_of_lt (codeAddrLen_gt 0 q.length)) h.2, h⟩⟩
  have hqs_nd : qs.Nodup := (wordsUpTo_props t).1.filter _
  have hqs_sorted : qs.Pairwise (fun q₁ q₂ => q₁.length ≤ q₂.length) :=
    (wordsUpTo_props t).2.1.filter _
  -- Default oracle `A_run`: `false` on `diagAddr n [y]`, `true` on `codeAddr q [z]` (`q ∈ qs`):
  let isDiagW (w : Word) : Bool := (wordsOfLen (2 * n)).any (fun y => diagAddr n [y] == w)
  let isActCodeW (w : Word) : Bool := qs.any (fun q => isCodeSliceWord 0 q w)
  let A_run : Oracle := fun w =>
    if isDiagW w then false else if isActCodeW w then true else A_pre w
  let frozen : Finset Word := (dt.pathQueries A_run).toFinset
  have hfr_card : frozen.card < 2 ^ (2 * n) := by
    calc frozen.card ≤ (dt.pathQueries A_run).length := List.toFinset_card_le _
      _ ≤ dt.depth := ValDT.pathQueries_length_le A_run dt
      _ ≤ M.prog.dtDepthBound t0 := hdt_spec.2.1
      _ < 2 ^ (2 * n) := hdt_lt
  have hout_bool : ∀ A : Oracle, M.acceptsAlt 0 true A x ↔
      (match dt.eval A with | some (_ :: _) => true | _ => false) = true := by
    intro A
    unfold OracleMachine.acceptsAlt evalQuant evalProgBool
    dsimp only; rw [hx_len, ← hdt_spec.1 A]; exact Iff.rfl
  -- Choose `A_diag`: flip one unqueried `diagAddr n [y₀]` to `true` iff `dt.eval A_run` is false:
  let outRun : Bool := match dt.eval A_run with | some (_ :: _) => true | _ => false
  have hdiag_exists : ∃ y₀ ∈ wordsOfLen (2 * n), diagAddr n [y₀] ∉ frozen := by
    by_contra hnone; push Not at hnone
    have hcard : (wordsOfLen (2 * n)).toFinset.card ≤ frozen.card := by
      have hinj : Set.InjOn (fun y => diagAddr n [y]) (wordsOfLen (2 * n)).toFinset := by
        intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_coe, List.mem_toFinset, mem_wordsOfLen_iff] at hy₁ hy₂
        have h1 : [y₁].map List.length = diagWidths 1 n := by simp [diagWidths, diagWidth, hy₁]
        have h2 : [y₂].map List.length = diagWidths 1 n := by simp [diagWidths, diagWidth, hy₂]
        have he := (diagAddr_injective h1 h2 heq).2
        exact (List.cons.inj he).1
      calc (wordsOfLen (2 * n)).toFinset.card
          = ((wordsOfLen (2 * n)).toFinset.image (fun y => diagAddr n [y])).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ frozen.card := Finset.card_le_card (fun w hw => by
            simp only [Finset.mem_image, List.mem_toFinset] at hw
            rcases hw with ⟨y, hy, rfl⟩; exact hnone y hy)
    have hlen : (wordsOfLen (2 * n)).toFinset.card = 2 ^ (2 * n) := by
      rw [List.toFinset_card_of_nodup (wordsOfLen_nodup _), wordsOfLen_length]
    omega
  obtain ⟨y₀, hy₀_mem, hy₀_notfr⟩ := hdiag_exists
  let A_diag : Oracle := fun w => if !outRun && decide (w = diagAddr n [y₀]) then true else A_run w
  have hAdiag_fr : ∀ w ∈ frozen, A_diag w = A_run w := by
    intro w hw; dsimp only [A_diag]
    have hne : w ≠ diagAddr n [y₀] := fun heq => hy₀_notfr (heq ▸ hw)
    simp [hne]
  have hAdiag_diag : evalKoTree (diagWidths 1 n) true (fun ys => A_diag (diagAddr n ys)) [] = !outRun := by
    simp only [diagWidths, List.range_one, List.map_cons, List.map_nil, evalKoTree, List.nil_append,
      diagWidth, Nat.zero_add, pow_one]
    cases hout : outRun with
    | false =>
      simp only [Bool.not_false, List.any_eq_true]
      refine ⟨y₀, hy₀_mem, ?_⟩; simp [A_diag, hout]
    | true =>
      simp only [Bool.not_true, List.any_eq_false]
      intro y hy
      have hid : isDiagW (diagAddr n [y]) = true := by
        dsimp only [isDiagW]; rw [List.any_eq_true]
        exact ⟨y, hy, beq_self_eq_true _⟩
      simp [A_diag, hout, A_run, hid]
  -- Now fill each active `q ∈ qs` in nondecreasing order of `|q|` without touching `frozen`:
  have hfill : ∀ (l : List Word), (∀ q ∈ l, q ∈ qs) → l.Nodup →
      l.Pairwise (fun q₁ q₂ => q₁.length ≤ q₂.length) →
      ∀ A_cur : Oracle,
        (∀ q ∈ l, ∀ z ∈ wordsOfLen (2 * q.length), A_cur (codeAddr q [z]) = true) →
        ∃ A_fin : Oracle,
          (∀ w : Word, (∀ q ∈ l, isCodeSliceWord 0 q w = false) → A_fin w = A_cur w) ∧
          (∀ w ∈ frozen, A_fin w = A_cur w) ∧
          (∀ q ∈ l, evalCodeTree 0 A_fin q = univPSPACE A_fin q) := by
    intro l
    induction l with
    | nil => intro _ _ _ A_cur _; exact ⟨A_cur, fun _ _ => rfl, fun _ _ => rfl, fun _ h => by simp at h⟩
    | cons q₀ rest ih =>
      intro hsub hnd hsort A_cur hcur_true
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hsort
      have hq₀_qs : q₀ ∈ qs := hsub q₀ (List.mem_cons_self ..)
      have hq₀_ge : 2 * n ≤ q₀.length := by
        have h1 := ((hqs_mem q₀).mp hq₀_qs).1
        have h2 := diagAddrLen_ge_two_mul (le_refl 1) n; omega
      have hz_exists : ∃ z₀ ∈ wordsOfLen (2 * q₀.length), codeAddr q₀ [z₀] ∉ frozen := by
        by_contra hnone; push Not at hnone
        have hinj : Set.InjOn (fun z => codeAddr q₀ [z]) (wordsOfLen (2 * q₀.length)).toFinset := by
          intro z₁ hz₁ z₂ hz₂ heq
          simp only [Finset.mem_coe, List.mem_toFinset, mem_wordsOfLen_iff] at hz₁ hz₂
          have h1 : [z₁].map List.length = codeWidths 0 q₀.length := by
            simp [codeWidths, diagWidth, hz₁]
          have h2 : [z₂].map List.length = codeWidths 0 q₀.length := by
            simp [codeWidths, diagWidth, hz₂]
          exact (List.cons.inj (codeAddr_injective h1 h2 heq).2).1
        have hcard : (wordsOfLen (2 * q₀.length)).toFinset.card ≤ frozen.card := by
          calc (wordsOfLen (2 * q₀.length)).toFinset.card
              = ((wordsOfLen (2 * q₀.length)).toFinset.image (fun z => codeAddr q₀ [z])).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ frozen.card := Finset.card_le_card (fun w hw => by
                simp only [Finset.mem_image, List.mem_toFinset] at hw
                rcases hw with ⟨z, hz, rfl⟩; exact hnone z hz)
        have hlen : (wordsOfLen (2 * q₀.length)).toFinset.card = 2 ^ (2 * q₀.length) := by
          rw [List.toFinset_card_of_nodup (wordsOfLen_nodup _), wordsOfLen_length]
        have hpow : 2 ^ (2 * n) ≤ 2 ^ (2 * q₀.length) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      obtain ⟨z₀, hz₀_mem, hz₀_notfr⟩ := hz_exists
      let target := univPSPACE A_cur q₀
      let A₁ : Oracle := fun w => if !target && decide (w = codeAddr q₀ [z₀]) then false else A_cur w
      have hA₁_out : ∀ w, isCodeSliceWord 0 q₀ w = false → A₁ w = A_cur w := by
        intro w hw; dsimp only [A₁]
        have hne : w ≠ codeAddr q₀ [z₀] := by
          intro heq; subst heq
          have hz_len : [z₀].map List.length = codeWidths 0 q₀.length := by
            simp [codeWidths, diagWidth, (mem_wordsOfLen_iff (2 * q₀.length) z₀).mp hz₀_mem]
          rw [isCodeSliceWord_codeAddr hz_len] at hw; exact Bool.noConfusion hw
        simp [hne]
      have hA₁_fr : ∀ w ∈ frozen, A₁ w = A_cur w := by
        intro w hw; dsimp only [A₁]
        have hne : w ≠ codeAddr q₀ [z₀] := fun heq => hz₀_notfr (heq ▸ hw)
        simp [hne]
      have hA₁_rest : ∀ q ∈ rest, ∀ z ∈ wordsOfLen (2 * q.length), A₁ (codeAddr q [z]) = true := by
        intro q hq z hz
        have hne : q ≠ q₀ := fun heq => hnd.1 (heq ▸ hq)
        have hz_len : [z].map List.length = codeWidths 0 q.length := by
          simp [codeWidths, diagWidth, (mem_wordsOfLen_iff (2 * q.length) z).mp hz]
        have hnot0 : isCodeSliceWord 0 q₀ (codeAddr q [z]) = false :=
          (isCodeSliceWord_props (isCodeSliceWord_codeAddr hz_len)).2.2 q₀ hne.symm
        rw [hA₁_out _ hnot0, hcur_true q (List.mem_cons_of_mem _ hq) z hz]
      obtain ⟨A_fin, hAfin_out, hAfin_fr, hAfin_rest⟩ :=
        ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) hnd.2 hsort.2 A₁ hA₁_rest
      refine ⟨A_fin, fun w hw => ?_, fun w hw => by rw [hAfin_fr w hw, hA₁_fr w hw], fun q hq => ?_⟩
      · rw [hAfin_out w (fun q hq => hw q (List.mem_cons_of_mem _ hq)),
          hA₁_out w (hw q₀ (List.mem_cons_self ..))]
      · rw [List.mem_cons] at hq
        rcases hq with hqq | hq
        · rw [hqq]
          have hev0 : evalCodeTree 0 A_fin q₀ = evalCodeTree 0 A₁ q₀ := by
            apply evalCodeTree_congr; intro zs hzs
            apply hAfin_out; intro q' hq'
            have hne : q' ≠ q₀ := fun heq => hnd.1 (heq ▸ hq')
            exact (isCodeSliceWord_props (isCodeSliceWord_codeAddr hzs)).2.2 q' hne
          have hu0 : univPSPACE A_fin q₀ = univPSPACE A_cur q₀ := by
            apply univPSPACE_depends_only_le; intro w hw
            have hnot_rest : ∀ q' ∈ rest, isCodeSliceWord 0 q' w = false := by
              intro q' hq'
              by_contra hc; simp only [Bool.not_eq_false] at hc
              have hlen := (isCodeSliceWord_props hc).1
              have hgt := codeAddrLen_gt 0 q'.length
              have hle := hsort.1 q' hq'
              omega
            have hnot0 : isCodeSliceWord 0 q₀ w = false := by
              by_contra hc; simp only [Bool.not_eq_false] at hc
              have hlen := (isCodeSliceWord_props hc).1
              have hgt := codeAddrLen_gt 0 q₀.length; omega
            rw [hAfin_out w hnot_rest, hA₁_out w hnot0]
          rw [hev0, hu0]
          unfold evalCodeTree
          simp only [codeWidths, List.range_one, List.map_cons, List.map_nil, evalKoTree,
            List.nil_append, diagWidth, Nat.zero_add, pow_one]
          change _ = target
          cases ht0 : target with
          | true =>
            simp only [List.all_eq_true]
            intro z hz; simp [A₁, ht0, hcur_true q₀ (List.mem_cons_self ..) z hz]
          | false =>
            simp only [List.all_eq_false]
            exact ⟨z₀, hz₀_mem, by simp [A₁, ht0]⟩
        · exact hAfin_rest q hq
  have hAdiag_code_true : ∀ q ∈ qs, ∀ z ∈ wordsOfLen (2 * q.length), A_diag (codeAddr q [z]) = true := by
    intro q hq z hz
    have hne_d : codeAddr q [z] ≠ diagAddr n [y₀] := (diagAddr_ne_codeAddr n [y₀] q [z]).symm
    have hnd : isDiagW (codeAddr q [z]) = false := by
      dsimp only [isDiagW]; rw [List.any_eq_false]
      intro y _; simp only [beq_iff_eq]; exact diagAddr_ne_codeAddr n [y] q [z]
    have hz_len : [z].map List.length = codeWidths 0 q.length := by
      simp [codeWidths, diagWidth, (mem_wordsOfLen_iff (2 * q.length) z).mp hz]
    have hac : isActCodeW (codeAddr q [z]) = true := by
      dsimp only [isActCodeW]; rw [List.any_eq_true]
      exact ⟨q, hq, isCodeSliceWord_codeAddr hz_len⟩
    simp [A_diag, hne_d, A_run, hnd, hac]
  obtain ⟨A_mid, hAmid_out, hAmid_fr, hAmid_code⟩ := hfill qs (fun _ h => h) hqs_nd hqs_sorted A_diag hAdiag_code_true
  -- Verify `A_mid` is prefix-coding-consistent up to `t`:
  have hAmid_cod_t : PrefixCodingConsistent 0 A_mid t := by
    intro q hqt
    by_cases hq_act : diagAddrLen 1 n ≤ q.length
    · exact hAmid_code q ((hqs_mem q).mpr ⟨hq_act, hqt⟩)
    · have hq_lt : q.length < diagAddrLen 1 n := by omega
      have hnot_qs : ∀ w : Word, w.length ≤ codeAddrLen 0 q.length →
          (∀ q' ∈ qs, isCodeSliceWord 0 q' w = false) := by
        intro w hw q' hq'
        by_contra hc; simp only [Bool.not_eq_false] at hc
        have hlen := (isCodeSliceWord_props hc).1
        have h1 := ((hqs_mem q').mp hq').1
        have hsm := codeAddrLen_strictMono 0 (by omega : q.length < q'.length)
        omega
      have hev_eq : evalCodeTree 0 A_mid q = evalCodeTree 0 A_pre q := by
        apply evalCodeTree_congr; intro zs hzs
        have hw_len : (codeAddr q zs).length ≤ codeAddrLen 0 q.length := by rw [codeAddr_length hzs]
        rw [hAmid_out _ (hnot_qs _ hw_len)]
        have hne_d : codeAddr q zs ≠ diagAddr n [y₀] := (diagAddr_ne_codeAddr _ _ _ _).symm
        have hnd : isDiagW (codeAddr q zs) = false := by
          dsimp only [isDiagW]; rw [List.any_eq_false]
          intro y _; simp only [beq_iff_eq]; exact diagAddr_ne_codeAddr _ _ _ _
        have hna : isActCodeW (codeAddr q zs) = false := by
          dsimp only [isActCodeW]; rw [List.any_eq_false]
          intro q' hq'; rw [hnot_qs _ hw_len q' hq']; exact Bool.false_ne_true
        simp [A_diag, hne_d, A_run, hnd, hna]
      have hu_eq : univPSPACE A_mid q = univPSPACE A_pre q := by
        apply univPSPACE_depends_only_le; intro w hw
        have hw_le : w.length ≤ codeAddrLen 0 q.length := le_trans hw (le_of_lt (codeAddrLen_gt 0 q.length))
        rw [hAmid_out _ (hnot_qs _ hw_le)]
        have hne_d : w ≠ diagAddr n [y₀] := by
          intro heq; subst heq
          have hy_len : [y₀].map List.length = diagWidths 1 n := by
            simp [diagWidths, diagWidth, (mem_wordsOfLen_iff (2 * n) y₀).mp hy₀_mem]
          rw [diagAddr_length hy_len] at hw; omega
        have hnd : isDiagW w = false := by
          dsimp only [isDiagW]; rw [List.any_eq_false]
          intro y hy; simp only [beq_iff_eq]; intro heq; subst heq
          have hy_len : [y].map List.length = diagWidths 1 n := by
            simp [diagWidths, diagWidth, (mem_wordsOfLen_iff (2 * n) y).mp hy]
          rw [diagAddr_length hy_len] at hw; omega
        have hna : isActCodeW w = false := by
          dsimp only [isActCodeW]; rw [List.any_eq_false]
          intro q' hq'; rw [hnot_qs _ hw_le q' hq']; exact Bool.false_ne_true
        simp [A_diag, hne_d, A_run, hnd, hna]
      rw [hev_eq, hu_eq, hApre_cod q (Or.inl hq_lt)]
  -- Extend coding up to `L_next := max t (codeAddrLen 0 (diagAddrLen 1 n)) + 1`:
  let L_next := max t (codeAddrLen 0 (diagAddrLen 1 n)) + 1
  let A_next := extendCodingUpTo 0 t L_next A_mid
  have hAnext_le_t : ∀ w : Word, w.length ≤ t → A_next w = A_mid w :=
    fun w hw => extendCodingUpTo_preserves 0 t L_next A_mid w (Or.inl hw)
  have hAnext_cod : PrefixCodingConsistent 0 A_next L_next := fun q hqL =>
    extendCodingUpTo_consistent 0 t L_next A_mid hAmid_cod_t q
      (Or.inl (lt_of_lt_of_le (codeAddrLen_gt 0 q.length) hqL))
  have hAnext_keep : ∀ w : Word, w.length ≤ L_prev → A_next w = A_prev w := by
    intro w hw
    have hdn : L_prev < diagAddrLen 1 n := by
      have := diagAddrLen_ge_two_mul (le_refl 1) n; omega
    have hwt : w.length ≤ t := le_trans hw (le_trans (le_of_lt hdn) (le_max_right _ _))
    rw [hAnext_le_t w hwt]
    have hnot_qs : ∀ q' ∈ qs, isCodeSliceWord 0 q' w = false := by
      intro q' hq'; by_contra hc; simp only [Bool.not_eq_false] at hc
      have hlen := (isCodeSliceWord_props hc).1
      have h1 := ((hqs_mem q').mp hq').1
      have hgt := codeAddrLen_gt 0 q'.length; omega
    have hne_d : w ≠ diagAddr n [y₀] := by
      intro heq; subst heq
      have hy_len : [y₀].map List.length = diagWidths 1 n := by
        simp [diagWidths, diagWidth, (mem_wordsOfLen_iff (2 * n) y₀).mp hy₀_mem]
      rw [diagAddr_length hy_len] at hw; omega
    have hnd : isDiagW w = false := by
      dsimp only [isDiagW]; rw [List.any_eq_false]
      intro y hy; simp only [beq_iff_eq]; intro heq; subst heq
      have hy_len : [y].map List.length = diagWidths 1 n := by
        simp [diagWidths, diagWidth, (mem_wordsOfLen_iff (2 * n) y).mp hy]
      rw [diagAddr_length hy_len] at hw; omega
    have hna : isActCodeW w = false := by
      dsimp only [isActCodeW]; rw [List.any_eq_false]
      intro q' hq'; rw [hnot_qs q' hq']; exact Bool.false_ne_true
    rw [hAmid_out w hnot_qs]
    simp only [A_diag, hne_d, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      A_run, hnd, hna]
    exact hApre_keep w hw
  have hfool : ¬ (koDiagLang 1 A_next x = true ↔ M.acceptsAlt 0 true A_next x) := by
    have hdt_eq : dt.eval A_next = dt.eval A_run := by
      apply ValDT.eval_eq_of_agree_pathQueries dt
      intro w hw
      have hw_len : w.length ≤ t0 := by
        have hall : ∀ (tr : ValDT (Option Word)) (P : Word → Prop),
            tr.allQueries P → ∀ u ∈ tr.pathQueries A_run, P u := by
          intro tr P; induction tr with
          | leaf _ => intro _ _ hu; simp [ValDT.pathQueries] at hu
          | branch q lo hi ihlo ihhi =>
            intro hP u hu; simp only [ValDT.pathQueries, List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact hP.1
            · cases hAq : A_run q <;> simp only [hAq, ↓reduceIte, Bool.false_eq_true] at hu
              · exact ihlo hP.2.1 u hu
              · exact ihhi hP.2.2 u hu
        have hdt_all : dt.allQueries (fun u => u.length ≤ t0) := hdt_spec.2.2
        exact hall dt (fun u => u.length ≤ t0) hdt_all w hw
      have hfr : w ∈ frozen := List.mem_toFinset.mpr hw
      rw [hAnext_le_t w (le_trans hw_len (le_max_left _ _)), hAmid_fr w hfr, hAdiag_fr w hfr]
    have hdiag_next : koDiagLang 1 A_next x = !outRun := by
      unfold koDiagLang
      have hall_x : x.all (· == true) = true := by simp [x]
      rw [hall_x, Bool.true_and, hx_len]
      have h1 : evalKoTree (diagWidths 1 n) true (fun ys => A_next (diagAddr n ys)) [] =
          evalKoTree (diagWidths 1 n) true (fun ys => A_diag (diagAddr n ys)) [] := by
        apply evalKoTree_congr; intro ys hys; simp only [List.nil_append]
        have hlen : (diagAddr n ys).length ≤ t := by rw [diagAddr_length hys]; exact le_max_right _ _
        rw [hAnext_le_t _ hlen, hAmid_out _ (fun q' _ => by
          by_contra hc; simp only [Bool.not_eq_false] at hc
          have hh := (isCodeSliceWord_props hc).2.1
          simp [diagAddr] at hh)]
      change evalKoTree (diagWidths 1 n) true (fun ys => A_next (diagAddr n ys)) [] = !outRun
      rw [h1, hAdiag_diag]
    rw [hout_bool A_next, hdt_eq, hdiag_next]
    change ¬ ((!outRun) = true ↔ outRun = true)
    cases outRun <;> simp
  refine ⟨n, L_next, A_next,
    by have := diagAddrLen_ge_two_mul (le_refl 1) n; dsimp only [L_next, t]; omega,
    by dsimp only [L_next, t, t0]; omega,
    by dsimp only [L_next, t]; omega,
    hAnext_keep, hAnext_cod, hfool⟩

/-- Stage `e` of Ko's level-`1` staged oracle construction (`P ≠ NP = PH = PSPACE`). -/
noncomputable def stageOne : Nat → StageState 0
  | 0 => ⟨0, fun _ => false, fun q hq => by have := codeAddrLen_gt 0 q.length; omega⟩
  | e + 1 =>
    let st := stageOne e
    let h := ko88_level_one_fooling (decodeOracleMachine e) st.L st.A st.hcod
    let h1 := Classical.choose_spec h
    let L_next := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let A_next := Classical.choose h2
    let hspec := Classical.choose_spec h2
    ⟨L_next, A_next, hspec.2.2.2.2.1⟩

/-- One-step specification of `stageOne (e + 1)` against `decodeOracleMachine e`. -/
theorem stageOne_succ_spec (e : Nat) :
    let st := stageOne e
    let st' := stageOne (e + 1)
    ∃ n : Nat,
      st.L < st'.L ∧
      (decodeOracleMachine e).bound.eval n ≤ st'.L ∧
      diagAddrLen 1 n ≤ st'.L ∧
      (∀ w : Word, w.length ≤ st.L → st'.A w = st.A w) ∧
      ¬ (koDiagLang 1 st'.A (List.replicate n true) = true ↔
          (decodeOracleMachine e).acceptsAlt 0 true st'.A (List.replicate n true)) := by
  dsimp only [stageOne]
  set h := ko88_level_one_fooling (decodeOracleMachine e) (stageOne e).L
    (stageOne e).A (stageOne e).hcod
  set n := Classical.choose h
  set h1 := Classical.choose_spec h
  set L_next := Classical.choose h1
  set h2 := Classical.choose_spec h1
  set A_next := Classical.choose h2
  set hspec := Classical.choose_spec h2
  exact ⟨n, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.2⟩

/-- Level-`1` limit oracle `koOracleOne` witnessing `P ⊊ NP = coNP = PH = PSPACE`. -/
noncomputable def koOracleOne : Oracle :=
  fun w => (stageOne w.length).A w

/-- Prefix agreement between `koOracleOne` and `(stageOne e).A`. -/
theorem koOracleOne_eq_stageOne (e : Nat) :
    ∀ w : Word, w.length ≤ (stageOne e).L → koOracleOne w = (stageOne e).A w := by
  have hstrict : ∀ i, (stageOne i).L < (stageOne (i + 1)).L := fun i =>
    let ⟨_, hlt, _⟩ := stageOne_succ_spec i; hlt
  have hge : ∀ i, i ≤ (stageOne i).L := by
    intro i; induction i with | zero => exact le_refl 0 | succ i ih => have := hstrict i; omega
  have hmono : ∀ {a b}, a ≤ b → (stageOne a).L ≤ (stageOne b).L := by
    intro a b hab; induction hab with | refl => exact le_refl _ | step _ ih => exact le_trans ih (le_of_lt (hstrict _))
  have hagree : ∀ {a b}, a ≤ b → ∀ w, w.length ≤ (stageOne a).L → (stageOne b).A w = (stageOne a).A w := by
    intro a b hab
    induction hab with
    | refl => intro _ _; rfl
    | step hle ih =>
      intro w hw; obtain ⟨_, _, _, _, hkeep, _⟩ := stageOne_succ_spec _
      rw [hkeep w (le_trans hw (hmono hle)), ih w hw]
  intro w hw; unfold koOracleOne
  by_cases hle : w.length ≤ e
  · exact (hagree hle w (hge w.length)).symm
  · exact hagree (by omega : e ≤ w.length) w hw

/-- **Exact Depth-`1` Collapse Theorem (`ko88_level_one_collapse`):**
There exists an oracle `A` such that `P^A ⊊ NP^A = coNP^A = PH^A = PSPACE^A`
(`HasExactPHDepth A 1`). -/
theorem ko88_level_one_collapse :
    ∃ A : Oracle,
      InSigmaP 1 A (koDiagLang 1 A) ∧
      ¬ InP A (koDiagLang 1 A) ∧
      HasExactPHDepth A 1 ∧
      (∀ L : Word → Bool, InPSPACE A L ↔ InSigmaP 1 A L) := by
  have hstrict : ∀ i, (stageOne i).L < (stageOne (i + 1)).L := fun i =>
    let ⟨_, hlt, _⟩ := stageOne_succ_spec i; hlt
  have hge : ∀ i, i ≤ (stageOne i).L := by
    intro i; induction i with | zero => exact le_refl 0 | succ i ih => have := hstrict i; omega
  have hcod : CodingConsistent 0 koOracleOne := by
    intro q; set e := codeAddrLen 0 q.length
    have hLe : codeAddrLen 0 q.length ≤ (stageOne e).L := hge e
    have hev : evalCodeTree 0 koOracleOne q = evalCodeTree 0 (stageOne e).A q :=
      evalCodeTree_congr (fun zs hzs => koOracleOne_eq_stageOne e _ (by rw [codeAddr_length hzs]; exact hLe))
    have hu : univPSPACE koOracleOne q = univPSPACE (stageOne e).A q :=
      univPSPACE_depends_only_le (fun w hw => koOracleOne_eq_stageOne e w (by
        have := codeAddrLen_gt 0 q.length; omega))
    rw [hev, hu]; exact (stageOne e).hcod q hLe
  have hnotP : ¬ InP koOracleOne (koDiagLang 1 koOracleOne) := by
    rintro ⟨M, hM⟩
    set e := encodeOracleMachine M
    obtain ⟨n, _, hMn, hdn, _, hfool⟩ := stageOne_succ_spec e
    have hdec : decodeOracleMachine e = M := decodeOracleMachine_encodeOracleMachine M
    rw [hdec] at hMn hfool
    let x := List.replicate n true
    have hx_len : x.length = n := List.length_replicate
    have hdiag_eq : koDiagLang 1 koOracleOne x = koDiagLang 1 (stageOne (e + 1)).A x := by
      unfold koDiagLang; congr 1; rw [hx_len]
      exact evalDiagTree_congr_len (fun w hw => koOracleOne_eq_stageOne (e + 1) w (by rw [hw]; exact hdn))
    have hM_eq : M.acceptsAlt 0 true koOracleOne x ↔ M.acceptsAlt 0 true (stageOne (e + 1)).A x :=
      M.acceptsAlt_oracle_congr 0 true (fun w hw =>
        koOracleOne_eq_stageOne (e + 1) w (by rw [hx_len] at hw; exact le_trans hw hMn))
    exact hfool (by rw [← hdiag_eq, ← hM_eq]; exact hM x)
  have hpspace : ∀ L : Word → Bool, InPSPACE koOracleOne L ↔ InSigmaP 1 koOracleOne L :=
    fun L => ⟨codingConsistent_implies_pspace_subset_sigmaP_succ hcod L,
      inSigmaP_subset_pspace 1 koOracleOne L⟩
  have hpi1 : ∀ L : Word → Bool, InPiP 1 koOracleOne L → InSigmaP 1 koOracleOne L := by
    intro L hL
    have hc := inSigmaP_subset_pspace 1 koOracleOne (fun x => !L x) ((inPiP_iff_compl_inSigmaP 1 _ L).mp hL)
    exact (hpspace L).mp (by simpa using inPSPACE_compl koOracleOne _ hc)
  have hup := sigma_eq_pi_implies_upward_collapse (k := 1) (le_refl 1) koOracleOne hpi1
  refine ⟨koOracleOne, koDiagLang_mem_sigmaP 1 koOracleOne, hnotP,
    ⟨fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; exact ⟨koDiagLang 1 koOracleOne, koDiagLang_mem_sigmaP 1 koOracleOne, hnotP⟩,
     fun j hj1 hj => by omega, hup.1, hup.2⟩, hpspace⟩

/-- **Complete Exact-Depth Theorem (`ko88_all_exact_depths`):**
For EVERY natural number `K : Nat` (`K = 0, 1, 2, 3, ...`), there exists an oracle `A` such that
`PH^A` has **exact collapse depth `K`** and `PSPACE^A = Σ_K^{P,A}`! -/
theorem ko88_all_exact_depths (K : Nat) :
    ∃ A : Oracle,
      HasExactPHDepth A K ∧
      (∀ L : Word → Bool, InPSPACE A L ↔ InSigmaP K A L) := by
  cases K with
  | zero => exact ko88_level_zero_collapse
  | succ K' =>
    cases K' with
    | zero =>
      obtain ⟨A, _, _, hdep, hps⟩ := ko88_level_one_collapse
      exact ⟨A, hdep, hps⟩
    | succ k =>
      obtain ⟨A, _, _, hdep, hps⟩ := ko88_exact_k_level_hierarchy (k := k + 1) (by omega)
      exact ⟨A, hdep, hps⟩

/-- **All-Levels Relativization Independence Corollary (`ko88_relativization_independence_all_levels`):**
For EVERY `K : Nat`, the question of whether `PH` collapses to level `K` is independent of
relativizing proof techniques: there exist explicit oracles `A_col` collapsing `PH` at exact
depth `K` (`PH = Σ_K = PSPACE`) and `A_sep` strictly separating `Σ_K ⊊ Σ_{K+1}` (and `Σ_K ≠ Π_K`
for `K ≥ 1`) while collapsing at `K + 1`. -/
theorem ko88_relativization_independence_all_levels (K : Nat) :
    ∃ A_col A_sep : Oracle,
      HasExactPHDepth A_col K ∧
      (∀ L : Word → Bool, InPSPACE A_col L ↔ InSigmaP K A_col L) ∧
      HasExactPHDepth A_sep (K + 1) ∧
      (∃ L : Word → Bool, InSigmaP (K + 1) A_sep L ∧ ¬ InSigmaP K A_sep L) ∧
      (1 ≤ K → ∃ L : Word → Bool, InSigmaP K A_sep L ∧ ¬ InPiP K A_sep L) := by
  obtain ⟨A_col, hcol, hps_col⟩ := ko88_all_exact_depths K
  obtain ⟨A_sep, hsep, _⟩ := ko88_all_exact_depths (K + 1)
  exact ⟨A_col, A_sep, hcol, hps_col, hsep, hsep.1 K (Nat.lt_succ_self K),
    fun hK => hsep.2.1 K hK (Nat.lt_succ_self K)⟩


/-! ## Section 3: Flagship Theorem 2 — Sharpness & Concrete Kernel-Checked Witnesses -/

/-- **Coding-Depth Sharpness (`coding_too_shallow_collapses_level_k`):**
Placing Ko's `PSPACE` coding tree at depth `k` instead of `k + 1` (i.e., `CodingConsistent (k - 1) A`
for `k ≥ 1`) immediately collapses `PSPACE^A = Σ_k^{P,A} = Π_k^{P,A} = PH^A`, making any
`Σ_k^{P,A} ≠ Π_k^{P,A}` separation impossible. -/
theorem coding_too_shallow_collapses_level_k {k : Nat} (hk : 1 ≤ k) (A : Oracle)
    (hcod : CodingConsistent (k - 1) A) :
    (∀ L : Word → Bool, InPSPACE A L ↔ InSigmaP k A L) ∧
    (∀ L : Word → Bool, InSigmaP k A L ↔ InPiP k A L) ∧
    (∀ L : Word → Bool, InPH A L ↔ InSigmaP k A L) := by
  have hk_eq : (k - 1) + 1 = k := by omega
  have hsub : ∀ L : Word → Bool, InPSPACE A L → InSigmaP k A L := fun L hL => by
    rw [← hk_eq]; exact codingConsistent_implies_pspace_subset_sigmaP_succ hcod L hL
  have hpi : ∀ L : Word → Bool, InPiP k A L → InSigmaP k A L := fun L hL => by
    have hc := inSigmaP_subset_pspace k A (fun x => !L x) ((inPiP_iff_compl_inSigmaP k A L).mp hL)
    exact hsub L (by simpa using inPSPACE_compl A _ hc)
  have hup := sigma_eq_pi_implies_upward_collapse hk A hpi
  exact ⟨fun L => ⟨hsub L, inSigmaP_subset_pspace k A L⟩,
    fun L => ((hup.1 k (le_refl k)).2 L).symm, hup.2⟩

/-- Explicit single-clause CNF of exact width `m` computing `OR_m` on `Fin m → Bool`. -/
def fullOrCNF (m : Nat) : AltCircuit (Fin m) 0 false :=
  [(List.finRange m).map (fun i => ⟨i, true⟩)]

/-- Width-`m` CNF exactness: `fullOrCNF m` has `maxWidth = m` and agrees with `OR_m` on every
assignment `α : Fin m → Bool` (showing that `s < m_d` in `base_case_dual_coding_fooling` is sharp). -/
theorem fullOrCNF_sharpness (m : Nat) :
    AltCircuit.maxWidth 0 false (fullOrCNF m) = m ∧
    ∀ α : Fin m → Bool,
      AltCircuit.eval α 0 false (fullOrCNF m) = (List.finRange m).any α := by
  refine ⟨?_, fun α => ?_⟩
  · simp [fullOrCNF, AltCircuit.maxWidth]
  · simp only [fullOrCNF, AltCircuit.eval, List.all_cons, List.all_nil, Bool.and_true,
      List.any_map, Function.comp_def]
    congr 1; funext i; simp [Lit.eval]

/-- Helper: lifts a `Bool` binary operator into sequential composition of `ValDT Bool`. -/
def ValDT.combineList (isOr : Bool) : List (ValDT Bool) → ValDT Bool
  | [] => .leaf (!isOr)
  | t :: ts =>
    t.bind fun b =>
      if b == isOr then .leaf isOr else ValDT.combineList isOr ts

/-- Soundness and additive depth bound for `ValDT.combineList`. -/
theorem ValDT.combineList_spec (isOr : Bool) :
    ∀ ts : List (ValDT Bool),
      (∀ A : Oracle, (ValDT.combineList isOr ts).eval A =
        if isOr then ts.any (fun t => t.eval A) else ts.all (fun t => t.eval A)) ∧
      (ValDT.combineList isOr ts).depth ≤ (ts.map ValDT.depth).sum
  | [] => ⟨fun _ => by cases isOr <;> rfl, le_refl 0⟩
  | t :: ts => by
    obtain ⟨hev, hdep⟩ := ValDT.combineList_spec isOr ts
    refine ⟨fun A => ?_, ?_⟩
    · simp only [ValDT.combineList, ValDT.eval_bind]
      cases isOr <;> cases h : t.eval A <;> simp [h, hev A, ValDT.eval]
    · simp only [ValDT.combineList, List.map_cons, List.sum_cons]
      have h1 := ValDT.depth_bind_le t
        (fun b => if b == isOr then .leaf isOr else ValDT.combineList isOr ts)
        (d := (ts.map ValDT.depth).sum) (fun b => by
          by_cases hb : (b == isOr) = true
          · simp [hb, ValDT.depth]
          · simp [hb, hdep])
      exact h1

/-- Explicit exponential-depth adaptive `ValDT Bool` computing `evalKoTree ws pol (A ∘ addr) acc`
with zero error on every oracle `A`. -/
def koTreeDT : List Nat → Bool → (List Word → Word) → List Word → ValDT Bool
  | [], _, addr, acc => .branch (addr acc) (.leaf false) (.leaf true)
  | w :: ws, pol, addr, acc =>
    ValDT.combineList pol ((wordsOfLen w).map (fun y => koTreeDT ws (!pol) addr (acc ++ [y])))

/-- **Query-Budget Sharpness (`exp_queries_break_fooling`):**
With exponential query budget `(ws.map (2 ^ ·)).prod`, `koTreeDT` computes `evalKoTree`
identically for every oracle `A` with zero error (showing sub-exponential query bounds are
necessary for depth-`k` fooling). -/
theorem exp_queries_break_fooling :
    ∀ (ws : List Nat) (pol : Bool) (addr : List Word → Word) (acc : List Word),
      (∀ A : Oracle, (koTreeDT ws pol addr acc).eval A =
        evalKoTree ws pol (fun ys => A (addr ys)) acc) ∧
      (koTreeDT ws pol addr acc).depth ≤ (ws.map (2 ^ ·)).prod
  | [], _, addr, acc =>
    ⟨fun A => by simp [koTreeDT, ValDT.eval, evalKoTree], le_refl 1⟩
  | w :: ws, pol, addr, acc => by
    have hspec := ValDT.combineList_spec pol
      ((wordsOfLen w).map (fun y => koTreeDT ws (!pol) addr (acc ++ [y])))
    refine ⟨fun A => ?_, ?_⟩
    · rw [koTreeDT, hspec.1 A]
      cases pol with
      | true =>
        simp only [↓reduceIte, Bool.not_true, evalKoTree, List.any_map, Function.comp_def]
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
        exact exists_congr (fun y => and_congr_right (fun _ => by
          rw [(exp_queries_break_fooling ws false addr (acc ++ [y])).1 A]))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, evalKoTree, List.all_map,
          Function.comp_def]
        apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
        exact forall_congr' (fun y => imp_congr_right (fun _ => by
          rw [(exp_queries_break_fooling ws true addr (acc ++ [y])).1 A]))
    · simp only [koTreeDT, List.map_cons, List.prod_cons]
      have hsum : ∀ l : List Word,
          (l.map (fun y => (koTreeDT ws (!pol) addr (acc ++ [y])).depth)).sum ≤
            l.length * (ws.map (2 ^ ·)).prod := by
        intro l
        induction l with
        | nil => simp
        | cons y ys ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := (exp_queries_break_fooling ws (!pol) addr (acc ++ [y])).2
          nlinarith
      have hmap : (((wordsOfLen w).map (fun y => koTreeDT ws (!pol) addr (acc ++ [y]))).map
          ValDT.depth).sum ≤ 2 ^ w * (ws.map (2 ^ ·)).prod := by
        rw [List.map_map, Function.comp_def]
        simpa [wordsOfLen_length] using hsum (wordsOfLen w)
      exact le_trans hspec.2 hmap

/-- Kernel-checked `decide` witness: `diagAddr` and `codeAddr` are disjoint and match their
exact length formulas at `(k, n) = (1, 2), (2, 2), (2, 3)`. -/
theorem witness_addr_disjoint_and_lengths :
    diagAddr 2 [[false, true, false, true]] ≠ codeAddr [true, false] [[false, true, false, true]] ∧
    (diagAddr 2 [[false, true, false, true]]).length = diagAddrLen 1 2 ∧
    diagAddrLen 2 2 = 16 ∧
    diagAddrLen 2 3 = 23 ∧
    codeAddrLen 1 2 = 18 ∧
    codeAddrLen 2 2 = 34 := by
  decide

/-- Kernel-checked `decide` witness: concrete depth-1 (`k = 1`, `n = 1`) and depth-2 (`k = 2`,
`n = 1`) `koDiagLang` alternating-tree evaluation separating constant-`false` and planted-witness
oracles. -/
theorem witness_koDiagLang_eval :
    koDiagLang 1 (fun _ => false) [true] = false ∧
    koDiagLang 1 (fun w => decide (w = diagAddr 1 [[false, true]])) [true] = true ∧
    koDiagLang 2 (fun w => decide (w = diagAddr 1 [[false, true], [true, true, true, true]])) [true] =
      false ∧
    koDiagLang 2 (fun w => decide (w.head? = some false)) [true] = true := by
  decide

/-- Kernel-checked `decide` witness: coding-slice recognition `isCodeSliceWord` and constant
setting `setCodeSliceConst` accurately decode `evalCodeTree` at `k = 1`, `q = [true]` (`|q| = 1`). -/
theorem witness_codeSlice_decode :
    let q : Word := [true]
    let zs : List Word := [[false, true], [true, false, true, false]]
    isCodeSliceWord 1 q (codeAddr q zs) = true ∧
    isCodeSliceWord 1 [false] (codeAddr q zs) = false ∧
    evalCodeTree 1 (setCodeSliceConst 1 q true (fun _ => false)) q = true ∧
    evalCodeTree 1 (setCodeSliceConst 1 q false (fun _ => true)) q = false := by
  decide

/-- Kernel-checked `decide` witness: heterogeneous block-restriction `extendStar` projects a
2-block restriction (`m = ![2, 3]`, `Q = 3`) faithfully onto starred and killed coordinates. -/
theorem witness_block_restriction_eval :
    let m : Fin 2 → Nat := fun i => if i = ⟨0, by omega⟩ then 2 else 3
    let ω : Omega m 3 := fun i =>
      if h : i = ⟨0, by omega⟩ then
        .star ⟨1, by simp only [m, h, ↓reduceIte]; decide⟩
      else
        .kill ⟨2, by simp only [m, h, ↓reduceIte]; decide⟩ ⟨0, by omega⟩
    let α : Fin 2 → Bool := fun _ => true
    extendStar false ω α ⟨⟨0, by omega⟩, ⟨0, by simp [m]⟩⟩ = true ∧
    extendStar false ω α ⟨⟨0, by omega⟩, ⟨1, by simp [m]⟩⟩ = true ∧
    extendStar false ω α ⟨⟨1, by omega⟩, ⟨2, by simp [m]⟩⟩ = false ∧
    extendStar false ω α ⟨⟨1, by omega⟩, ⟨0, by simp [m]⟩⟩ = true := by
  decide

/-- Kernel-checked `decide` witness: every width-1 CNF (`maxWidth ≤ 1`) fails to compute `OR_2`
on `Fin 2 → Bool`, whereas the width-2 CNF `fullOrCNF 2` computes `OR_2` on all 4 inputs. -/
theorem witness_width_sharpness_or2 :
    (∀ c : List (Lit (Fin 2)), c.length ≤ 1 →
      ∃ α : Fin 2 → Bool, AltCircuit.eval α 0 false [c] ≠ (List.finRange 2).any α) ∧
    (∀ α : Fin 2 → Bool,
      AltCircuit.eval α 0 false (fullOrCNF 2) = (List.finRange 2).any α) := by
  refine ⟨fun c hc => ?_, (fullOrCNF_sharpness 2).2⟩
  cases c with
  | nil => exact ⟨fun _ => true, by decide⟩
  | cons l rest =>
    cases rest with
    | nil =>
      rcases l with ⟨i, pos⟩
      have hi : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
        rcases i with ⟨v, hv⟩
        cases v with
        | zero => exact Or.inl rfl
        | succ v' =>
          have hv0 : v' = 0 := by omega
          subst hv0; exact Or.inr rfl
      rcases hi with rfl | rfl <;> cases pos
      · exact ⟨fun _ => false, by decide⟩
      · exact ⟨fun j => decide (j.val = 1), by decide⟩
      · exact ⟨fun _ => false, by decide⟩
      · exact ⟨fun j => decide (j.val = 0), by decide⟩
    | cons _ _ => simp at hc

/-- **Flagship Theorem 2 (Sharpness & Concrete Witnesses Bundle):**
Packages coding-depth sharpness (`coding_too_shallow_collapses_level_k`), CNF width sharpness
(`fullOrCNF_sharpness`), exponential query-budget sharpness (`exp_queries_break_fooling`), and
kernel-checked `decide` witnesses for `k = 1, 2`. -/
theorem ko88_sharpness_and_witnesses :
    (∀ {k : Nat}, 1 ≤ k → ∀ A : Oracle, CodingConsistent (k - 1) A →
      (∀ L, InPSPACE A L ↔ InSigmaP k A L) ∧
      (∀ L, InSigmaP k A L ↔ InPiP k A L) ∧
      (∀ L, InPH A L ↔ InSigmaP k A L)) ∧
    (∀ m : Nat, AltCircuit.maxWidth 0 false (fullOrCNF m) = m ∧
      ∀ α : Fin m → Bool, AltCircuit.eval α 0 false (fullOrCNF m) = (List.finRange m).any α) ∧
    (∀ (ws : List Nat) (pol : Bool) (addr : List Word → Word) (acc : List Word),
      (∀ A : Oracle, (koTreeDT ws pol addr acc).eval A =
        evalKoTree ws pol (fun ys => A (addr ys)) acc) ∧
      (koTreeDT ws pol addr acc).depth ≤ (ws.map (2 ^ ·)).prod) :=
  ⟨fun hk A hcod => coding_too_shallow_collapses_level_k hk A hcod,
   fullOrCNF_sharpness, exp_queries_break_fooling⟩

end PNP.Ko88
