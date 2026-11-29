/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFProofComplexityCore
import PNP.AC0ParityLowerBound

/-!
# QBF `AC⁰` Strategy Compilation, `Σ_3` Capacity Bounds, & `QParity` Lower Bounds (`PNP.QBFStrategyLowerBounds`)

This module compiles extracted `Q-Res` decision-list strategies into constant-depth `AC⁰` circuits,
establishes general `Σ_3` strategy-range capacity lower bounds for both `Q-Res` and `∀Exp+Res`, and
proves unconditional exponential lower bounds on the Beyersdorff–Chew–Janota `QParity_n` and
multi-universal `QPrefixParity_n` families:

1. **Constant-Depth `AC⁰` Strategy Compilation (`decisionListToAC0`):**
   - Compiles any `DecisionList n` of `M` conjunction rules into a well-formed unbounded fan-in
     `AC0Circuit` of constant depth `≤ 3` and gate count `2 * n + 2 * M + 2`
     (`decisionListToAC0_spec`, `qres_extracts_ac0_strategy`).

2. **General `Σ_3` Strategy-Range Capacity Lower Bounds:**
   - Proves `qres_sigma3_capacity_lower_bound` and `forallExpRes_sigma3_capacity_lower_bound`:
     any `Σ_3` PCNF forcing `K` pairwise distinct universal responses requires proof size `≥ K`
     in both `Q-Res` and general DAG `∀Exp+Res`.

3. **Theorem 2 — Unconditional Exponential Lower Bounds on `QParity_n` & `QPrefixParity_n`:**
   - Constructs `qparityPCNF n` (`qparity_false`, `qparity_unique_winning_strategy`), combines
     `qres_extracts_ac0_strategy` with `AC0ParityLowerBound` to prove `Q-Res` requires
     `2^{Ω(n^{1/6})}` size (`qres_qparity_exp_lower_bound`, `qres_qparity_superpoly_lower_bound`),
     and constructs an explicit `≤ 18 * n + 4` `∀Exp+Res` refutation (`forallExpRes_qparity_poly_refutation`).
   - Constructs `qprefixParityPCNF n` (`qprefixParity_false`) requiring `≥ 2 ^ n` steps in both
     `∀Exp+Res` and `Q-Res` (`forallExpRes_qparity_exp_lower_bound`, `qres_qprefixParity_exp_lower_bound`).
-/

namespace PNP.QBFStrategyLowerBounds

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF
open PNP.QBFProofComplexityCore

private theorem exists_min_true_nat : ∀ (p : Nat → Bool) (k : Nat), p k = true →
    ∃ m ≤ k, p m = true ∧ ∀ j < m, p j = false
  | _, 0, h0 => ⟨0, Nat.le_refl 0, h0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | p, k + 1, hk1 => by
      cases hp0 : p 0
      · obtain ⟨m, hm_le, hpm, hmin⟩ := exists_min_true_nat (fun i => p (i + 1)) k hk1
        refine ⟨m + 1, Nat.succ_le_succ hm_le, hpm, fun j hj => ?_⟩
        cases j with
        | zero => exact hp0
        | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj)
      · exact ⟨0, Nat.zero_le _, hp0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩

/-- `l.all p = false` holds iff some element `x ∈ l` satisfies `p x = false`. -/
theorem list_all_eq_false_iff {α : Type} {l : List α} {p : α → Bool} :
    l.all p = false ↔ ∃ x ∈ l, p x = false := by
  induction l with
  | nil => simp only [List.all_nil, Bool.true_eq_false, List.not_mem_nil, false_and, exists_false]
  | cons a ls ih =>
      simp only [List.all_cons, Bool.and_eq_false_iff, ih, List.mem_cons]
      exact ⟨fun h => h.elim (fun ha => ⟨a, Or.inl rfl, ha⟩) (fun ⟨x, hx, hpx⟩ => ⟨x, Or.inr hx, hpx⟩),
        fun ⟨x, hx, hpx⟩ => hx.elim (fun heq => Or.inl (heq ▸ hpx)) (fun hm => Or.inr ⟨x, hm, hpx⟩)⟩

private theorem nodup_filter_bool {α : Type} {l : List α} (p : α → Bool) (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a ls ih =>
      obtain ⟨ha_nin, hls_nd⟩ := List.nodup_cons.mp hnd
      cases hpa : p a
      · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]; exact ih hls_nd
      · simp only [List.filter_cons, hpa, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨fun hm => ha_nin (List.mem_of_mem_filter hm), ih hls_nd⟩

private theorem nodup_lt_bound_length_le :
    ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < N) → l.length ≤ N
  | 0, l, _, hlt => by
      cases l with
      | nil => exact Nat.le_refl 0
      | cons a _ => exact False.elim (Nat.not_lt_zero a (hlt a List.mem_cons_self))
  | N + 1, l, hnd, hlt => by
      by_cases hmem : N ∈ l
      · let l' := l.filter fun x => decide (x ≠ N)
        have hlen_eq : l'.length + 1 = l.length := by
          dsimp only [l']
          clear * - hnd hmem
          induction l with
          | nil => cases hmem
          | cons a ls ih =>
              obtain ⟨ha_nin, hls_nd⟩ := List.nodup_cons.mp hnd
              by_cases haN : a = N
              · subst haN
                have hsame : ls.filter (fun x => decide (x ≠ a)) = ls := by
                  clear * - ha_nin
                  induction ls with
                  | nil => rfl
                  | cons b bs ihb =>
                      have hb : b ≠ a := fun h => ha_nin (h ▸ List.mem_cons_self)
                      simp only [List.filter_cons, decide_eq_true hb, ↓reduceIte]
                      exact congrArg (b :: ·) (ihb fun hm => ha_nin (List.mem_cons_of_mem _ hm))
                simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                  Bool.false_eq_true, ↓reduceIte, hsame, List.length_cons]
              · have hm_ls : N ∈ ls := (List.mem_cons.mp hmem).resolve_left (Ne.symm haN)
                simp only [List.filter_cons, decide_eq_true haN, ↓reduceIte, List.length_cons]
                have := ih hls_nd hm_ls; omega
        have hl'_lt : ∀ x ∈ l', x < N := by
          intro x hx
          obtain ⟨hx_in, hx_ne⟩ := List.mem_filter.mp hx
          have h1 := hlt x hx_in
          have h2 := of_decide_eq_true hx_ne
          omega
        have := nodup_lt_bound_length_le N l' (nodup_filter_bool _ hnd) hl'_lt
        omega
      · exact Nat.le_trans (nodup_lt_bound_length_le N l hnd fun x hx => by
          have h1 := hlt x hx
          have h2 : x ≠ N := fun heq => hmem (heq ▸ hx)
          omega) (Nat.le_succ N)

/-- Mapping an injective function over a duplicate-free list preserves `Nodup`. -/
theorem nodup_map_of_inj {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ a b : α, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a ls ih =>
      obtain ⟨ha_nin, hls_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hls_nd⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
      exact ha_nin (hinj a b hfb.symm ▸ hb)

/-- Any injective map `Fin m → Nat` bounded strictly below `N` forces `m ≤ N`. -/
theorem inj_fin_le {m N : Nat} (f : Fin m → Nat)
    (hbound : ∀ i : Fin m, f i < N)
    (hinj : ∀ i j : Fin m, f i = f j → i = j) : m ≤ N := by
  let imgs := (List.finRange m).map f
  have hnd : imgs.Nodup := nodup_map_of_inj (List.nodup_finRange m) hinj
  have hlen : imgs.length = m := by simp only [imgs, List.length_map, List.length_finRange]
  rw [← hlen]
  exact nodup_lt_bound_length_le N imgs hnd fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hbound i

/-! ### Constant-Depth `AC⁰` Compilation of `DecisionList` (`depth ≤ 3`) -/

private def dlLitIdx {n : Nat} (p : Fin n × Bool) : Nat :=
  if p.2 then p.1.val else n + p.1.val

private def dlNegLitIdx {n : Nat} (p : Fin n × Bool) : Nat :=
  if p.2 then n + p.1.val else p.1.val

/-- Compile a `DecisionList n` of `M` conjunction rules into a well-formed constant-depth
(`depth ≤ 3`) unbounded fan-in `AC0Circuit` of exact gate count `2 * n + 2 * M + 2`. -/
def decisionListToAC0 {n : Nat} (dl : DecisionList n) : AC0Circuit where
  varCount := n
  gates :=
    (List.range n).map .input ++
    (List.range n).map .neg ++
    dl.rules.map (fun r => .orGate (r.1.map dlNegLitIdx)) ++
    ((List.range dl.rules.length).map (fun r =>
      if (dl.rules.getD r ([], false)).2 then
        .andGate (((List.range r).map fun j => 2 * n + j) ++
          (dl.rules.getD r ([], false)).1.map dlLitIdx)
      else .const false) ++
      [if dl.defaultOut then
        .andGate ((List.range dl.rules.length).map fun j => 2 * n + j)
      else .const false]) ++
    [.orGate ((List.range (dl.rules.length + 1)).map fun r => 2 * n + dl.rules.length + r)]
  output := 2 * n + 2 * dl.rules.length + 1

/-- Pointwise equality of predicates on elements of `l` preserves `l.all`. -/
theorem list_all_congr_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
      simp only [List.all_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem list_any_congr_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
      simp only [List.any_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem lookup_append_left {l₁ l₂ : List Bool} {i : Nat} (hi : i < l₁.length) :
    OracleCircuit.lookup (l₁ ++ l₂) i = OracleCircuit.lookup l₁ i := by
  simp only [OracleCircuit.lookup, List.getElem?_append_left hi]

private theorem lookup_append_right {l₁ l₂ : List Bool} {i : Nat} (hi : l₁.length ≤ i) :
    OracleCircuit.lookup (l₁ ++ l₂) i = OracleCircuit.lookup l₂ (i - l₁.length) := by
  simp only [OracleCircuit.lookup, List.getElem?_append_right hi]

private theorem ac0GateOp_valid_mono {vc b₁ b₂ : Nat} (hle : b₁ ≤ b₂) {g : AC0GateOp}
    (hv : g.valid vc b₁ = true) : g.valid vc b₂ = true := by
  cases g with
  | const _ | input _ => exact hv
  | neg s => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hv) hle)
  | andGate srcs | orGate srcs | mod3 srcs =>
      exact List.all_eq_true.mpr fun s hs =>
        decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp hv s hs)) hle)

private theorem ac0Gate_eval_append_of_valid {x : OracleCircuit.Word} {vc : Nat}
    {prev extra : List Bool} {g : AC0GateOp} (hv : g.valid vc prev.length = true) :
    g.eval x (prev ++ extra) = g.eval x prev := by
  cases g with
  | const _ | input _ => rfl
  | neg s => simp only [AC0GateOp.eval, lookup_append_left (of_decide_eq_true hv)]
  | andGate srcs =>
      exact list_all_congr_mem fun s hs =>
        lookup_append_left (of_decide_eq_true (List.all_eq_true.mp hv s hs))
  | orGate srcs =>
      exact list_any_congr_mem fun s hs =>
        lookup_append_left (of_decide_eq_true (List.all_eq_true.mp hv s hs))
  | mod3 srcs =>
      have hf : srcs.filter (OracleCircuit.lookup (prev ++ extra)) =
          srcs.filter (OracleCircuit.lookup prev) := by
        induction srcs with
        | nil => rfl
        | cons s ss ih =>
            have hs_eq := lookup_append_left (l₂ := extra)
              (of_decide_eq_true (List.all_eq_true.mp hv s List.mem_cons_self))
            simp only [List.filter_cons, hs_eq,
              ih (List.all_eq_true.mpr fun s' hs' =>
                List.all_eq_true.mp hv s' (List.mem_cons_of_mem _ hs'))]
      simp only [AC0GateOp.eval, hf]

private theorem ac0EvalGates_pure (x : OracleCircuit.Word) (vc : Nat)
    (gs : List AC0GateOp) (prev : List Bool) (hv : ∀ g ∈ gs, g.valid vc prev.length = true) :
    ac0EvalGates x gs prev = prev ++ gs.map (fun g => g.eval x prev) := by
  suffices h : ∀ (l : List AC0GateOp) (extra : List Bool),
      (∀ g ∈ l, g.valid vc prev.length = true) →
      ac0EvalGates x l (prev ++ extra) = prev ++ extra ++ l.map (fun g => g.eval x prev) by
    simpa only [List.append_nil] using h gs [] hv
  intro l; induction l with
  | nil => intro extra _; simp only [ac0EvalGates, List.foldl_nil, List.map_nil, List.append_nil]
  | cons g ls ih =>
      intro extra hl
      have hg := ac0Gate_eval_append_of_valid (x := x) (extra := extra) (hl g List.mem_cons_self)
      dsimp only [ac0EvalGates, List.foldl_cons]; rw [hg]
      have hrec := ih (extra ++ [g.eval x prev]) (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))
      simpa only [ac0EvalGates, List.append_assoc, List.singleton_append, List.map_cons] using hrec

private def isZeroStepGate : AC0GateOp → Bool
  | .const _ | .input _ | .neg _ => true
  | _ => false

private def ac0PrefixOK (vc dMax : Nat) (gs : List AC0GateOp) : Prop :=
  (∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).valid vc i = true) ∧
  (∀ d ∈ ac0Depths gs, d ≤ dMax)

private theorem ac0Depths_length (gs : List AC0GateOp) : (ac0Depths gs).length = gs.length := by
  unfold ac0Depths
  suffices h : ∀ (l : List AC0GateOp) (acc : List Nat),
      (l.foldl (fun a op => a ++ [ac0GateDepth a op]) acc).length = acc.length + l.length by
    simpa using h gs []
  intro l; induction l with
  | nil => intro acc; simp
  | cons _ tl iht => intro acc; rw [List.foldl_cons, iht]; simp; omega

private theorem ac0PrefixOK_append {vc dMax dNext : Nat} {gs₁ gs₂ : List AC0GateOp}
    (h1 : ac0PrefixOK vc dMax gs₁) (hd_mono : dMax ≤ dNext)
    (hv2 : ∀ g ∈ gs₂, g.valid vc gs₁.length = true)
    (hd2 : ∀ g ∈ gs₂, (if isZeroStepGate g then dMax else dMax + 1) ≤ dNext) :
    ac0PrefixOK vc dNext (gs₁ ++ gs₂) := by
  suffices h : ∀ (rest done : List AC0GateOp),
      ac0PrefixOK vc dNext (gs₁ ++ done) →
      (∀ s < gs₁.length, (ac0Depths (gs₁ ++ done)).getD s 0 ≤ dMax) →
      (∀ g ∈ rest, g.valid vc gs₁.length = true) →
      (∀ g ∈ rest, (if isZeroStepGate g then dMax else dMax + 1) ≤ dNext) →
      ac0PrefixOK vc dNext (gs₁ ++ (done ++ rest)) by
    simpa only [List.nil_append] using h gs₂ []
      (by rw [List.append_nil]; exact ⟨h1.1, fun d hd => Nat.le_trans (h1.2 d hd) hd_mono⟩)
      (fun s hs => by
        rw [List.append_nil]
        have hs' : s < (ac0Depths gs₁).length := (ac0Depths_length gs₁).symm ▸ hs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs', Option.getD_some]
        exact h1.2 _ (List.getElem_mem hs'))
      hv2 hd2
  intro rest; induction rest with
  | nil => intro done hok _ _ _; rwa [List.append_nil]
  | cons g ls ih =>
      intro done hok hlow hv_r hd_r
      let cur := gs₁ ++ done
      have hvg0 : g.valid vc gs₁.length = true := hv_r g List.mem_cons_self
      have hgate_le : ac0GateDepth (ac0Depths cur) g ≤
          if isZeroStepGate g then dMax else dMax + 1 := by
        have hfold : ∀ (srcs : List Nat) (acc : Nat), acc ≤ dMax →
            (∀ s ∈ srcs, s < gs₁.length) →
            srcs.foldl (fun a s => max a ((ac0Depths cur).getD s 0)) acc ≤ dMax := by
          intro srcs; induction srcs with
          | nil => intro acc ha _; exact ha
          | cons s ss ihs =>
              intro acc ha hall
              exact ihs _ (Nat.max_le.mpr ⟨ha, hlow s (hall s List.mem_cons_self)⟩)
                (fun s' hs' => hall s' (List.mem_cons_of_mem _ hs'))
        cases g with
        | const _ | input _ => simp only [ac0GateDepth, isZeroStepGate, ↓reduceIte, Nat.zero_le]
        | neg s => exact hlow s (of_decide_eq_true hvg0)
        | andGate srcs | orGate srcs | mod3 srcs =>
            simp only [ac0GateDepth, isZeroStepGate, Bool.false_eq_true, ↓reduceIte]
            have := hfold srcs 0 (Nat.zero_le _) fun s hs =>
              of_decide_eq_true (List.all_eq_true.mp hvg0 s hs)
            omega
      have hsnoc : ac0Depths (cur ++ [g]) = ac0Depths cur ++ [ac0GateDepth (ac0Depths cur) g] := by
        simp only [ac0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hstep : ac0PrefixOK vc dNext (gs₁ ++ (done ++ [g])) := by
        have hcur_eq : gs₁ ++ (done ++ [g]) = cur ++ [g] := (List.append_assoc gs₁ done [g]).symm
        rw [hcur_eq]
        refine ⟨fun i hi => ?_, fun d hd => ?_⟩
        · simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < cur.length
          · rw [List.getElem_append_left hlt]; exact hok.1 i hlt
          · have hieq : i = cur.length := by omega
            subst hieq
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
            exact ac0GateOp_valid_mono (by simp only [cur, List.length_append]; omega) hvg0
        · rw [hsnoc] at hd
          rcases List.mem_append.mp hd with hd1 | hd2'
          · exact hok.2 d hd1
          · obtain rfl := List.mem_singleton.mp hd2'
            exact Nat.le_trans hgate_le (hd_r g List.mem_cons_self)
      have hlow' : ∀ s < gs₁.length, (ac0Depths (gs₁ ++ (done ++ [g]))).getD s 0 ≤ dMax := by
        intro s hs
        have hcur_eq : gs₁ ++ (done ++ [g]) = cur ++ [g] := (List.append_assoc gs₁ done [g]).symm
        have hs_cur : s < (ac0Depths cur).length := by
          rw [ac0Depths_length]; simp only [cur, List.length_append]; omega
        rw [hcur_eq, hsnoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hs_cur,
          ← List.getD_eq_getElem?_getD]
        exact hlow s hs
      have hrec := ih (done ++ [g]) hstep hlow'
        (fun g' hg' => hv_r g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => hd_r g' (List.mem_cons_of_mem _ hg'))
      simpa only [List.append_assoc, List.singleton_append] using hrec

private theorem range_succ_cons : ∀ k : Nat, List.range (k + 1) = 0 :: (List.range k).map (· + 1)
  | 0 => rfl
  | k + 1 => by
      conv_lhs => rw [List.range_succ, range_succ_cons k, List.cons_append]
      conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]

private theorem decisionList_eval_eq_getD_range {n : Nat}
    (rules : List (List (Fin n × Bool) × Bool)) (d : Bool) (x : OracleCircuit.Word) :
    DecisionList.eval { rules := rules, defaultOut := d } x =
      ((List.range rules.length).any (fun r =>
        (rules.getD r ([], false)).2 &&
          ((List.range r).all (fun j => !evalRuleConj (rules.getD j ([], false)).1 x) &&
            evalRuleConj (rules.getD r ([], false)).1 x)) ||
      (d && (List.range rules.length).all (fun j => !evalRuleConj (rules.getD j ([], false)).1 x))) := by
  induction rules with
  | nil =>
      simp only [DecisionList.eval, List.find?, List.length_nil, List.range_zero, List.any_nil,
        List.all_nil, Bool.false_or, Bool.and_true]
  | cons a ls ih =>
      rcases a with ⟨af, ab⟩
      simp only [DecisionList.eval, List.find?, List.length_cons, range_succ_cons ls.length,
        List.any_cons, List.all_cons, List.getD_cons_zero, List.range_zero, List.all_nil,
        Bool.true_and, List.any_map, List.all_map]
      cases hpa : evalRuleConj af x
      · simp only [Bool.and_false, Bool.false_or, Bool.not_false, Bool.true_and]
        dsimp only [DecisionList.eval] at ih
        rw [ih]
        congr 1
        refine list_any_congr_mem fun r _ => ?_
        simp only [Function.comp_def, List.getD_cons_succ, range_succ_cons r, List.all_cons,
          List.getD_cons_zero, hpa, Bool.not_false, Bool.true_and, List.all_map]
      · simp only [Bool.and_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false]
        cases ab
        · simp only [Bool.false_or]
          refine (List.any_eq_false.mpr fun r _ => ?_).symm
          simp only [Function.comp_def, range_succ_cons r, List.all_cons, List.getD_cons_zero, hpa,
            Bool.not_true, Bool.false_and, Bool.and_false]
          exact Bool.false_ne_true
        · simp only [Bool.true_or]

private theorem decisionListToAC0_wf_depth {n : Nat} (dl : DecisionList n) :
    let C := decisionListToAC0 dl
    let M := dl.rules.length
    C.WellFormed ∧ C.depth ≤ 3 ∧ C.gates.length = 2 * n + 2 * M + 2 ∧
    (∀ g ∈ (List.range n).map AC0GateOp.input, g.valid n 0 = true) ∧
    (∀ g ∈ (List.range n).map AC0GateOp.neg, g.valid n n = true) ∧
    (∀ g ∈ dl.rules.map (fun r => AC0GateOp.orGate (r.1.map dlNegLitIdx)), g.valid n (2 * n) = true) ∧
    (∀ g ∈ (List.range M).map (fun r =>
        if (dl.rules.getD r ([], false)).2 then
          AC0GateOp.andGate (((List.range r).map fun j => 2 * n + j) ++
            (dl.rules.getD r ([], false)).1.map dlLitIdx)
        else .const false) ++
      [if dl.defaultOut then .andGate ((List.range M).map fun j => 2 * n + j) else .const false],
      g.valid n (2 * n + M) = true) ∧
    (∀ g ∈ [AC0GateOp.orGate ((List.range (M + 1)).map fun r => 2 * n + M + r)],
      g.valid n (2 * n + 2 * M + 1) = true) := by
  intro C M
  let gsIn : List AC0GateOp := (List.range n).map .input
  let gsNeg : List AC0GateOp := (List.range n).map .neg
  let gsNFire : List AC0GateOp := dl.rules.map fun r => .orGate (r.1.map dlNegLitIdx)
  let gsBr : List AC0GateOp :=
    (List.range M).map (fun r =>
      if (dl.rules.getD r ([], false)).2 then
        .andGate (((List.range r).map fun j => 2 * n + j) ++
          (dl.rules.getD r ([], false)).1.map dlLitIdx)
      else .const false) ++
    [if dl.defaultOut then .andGate ((List.range M).map fun j => 2 * n + j) else .const false]
  let gsOut : List AC0GateOp := [.orGate ((List.range (M + 1)).map fun r => 2 * n + M + r)]
  have hvIn : ∀ g ∈ gsIn, g.valid n 0 = true := by
    intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; exact decide_eq_true (List.mem_range.mp hi)
  have hvNeg : ∀ g ∈ gsNeg, g.valid n n = true := by
    intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; exact decide_eq_true (List.mem_range.mp hi)
  have hvNFire : ∀ g ∈ gsNFire, g.valid n (2 * n) = true := by
    intro g hg; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg
    refine List.all_eq_true.mpr fun s hs => ?_
    obtain ⟨⟨v, b⟩, _, rfl⟩ := List.mem_map.mp hs
    cases b <;> exact decide_eq_true (by
      dsimp only [dlNegLitIdx]; simp only [Bool.false_eq_true, ↓reduceIte]; have := v.isLt; omega)
  have hvBr : ∀ g ∈ gsBr, g.valid n (2 * n + M) = true := by
    intro g hg; rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      have hr_lt := List.mem_range.mp hr
      cases hb : (dl.rules.getD r ([], false)).2
      · rfl
      · simp only [↓reduceIte]; refine List.all_eq_true.mpr fun s hs => ?_
        rcases List.mem_append.mp hs with hs1 | hs2
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs1
          exact decide_eq_true (by have := List.mem_range.mp hj; omega)
        · obtain ⟨⟨v, b⟩, _, rfl⟩ := List.mem_map.mp hs2
          cases b <;> exact decide_eq_true (by
            dsimp only [dlLitIdx]; simp only [Bool.false_eq_true, ↓reduceIte]; have := v.isLt; omega)
    · obtain rfl := List.mem_singleton.mp h2
      cases dl.defaultOut
      · rfl
      · simp only [↓reduceIte]; refine List.all_eq_true.mpr fun s hs => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
        exact decide_eq_true (by have := List.mem_range.mp hj; omega)
  have hvOut : ∀ g ∈ gsOut, g.valid n (2 * n + 2 * M + 1) = true := by
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    refine List.all_eq_true.mpr fun s hs => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact decide_eq_true (by have := List.mem_range.mp hr; omega)
  have hok0 : ac0PrefixOK n 0 [] := ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => by cases h⟩
  have hok1 : ac0PrefixOK n 0 gsIn := by
    simpa using ac0PrefixOK_append hok0 (Nat.le_refl 0) hvIn fun g hg => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
  have hok2 : ac0PrefixOK n 0 (gsIn ++ gsNeg) :=
    ac0PrefixOK_append hok1 (Nat.le_refl 0) (by simpa [gsIn] using hvNeg) fun g hg => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
  have hok3 : ac0PrefixOK n 1 (gsIn ++ gsNeg ++ gsNFire) :=
    ac0PrefixOK_append hok2 (Nat.zero_le 1)
      (by simp only [List.length_append, gsIn, gsNeg, List.length_map, List.length_range, ← Nat.two_mul]
          exact hvNFire)
      fun g _ => by cases isZeroStepGate g <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hok4 : ac0PrefixOK n 2 (gsIn ++ gsNeg ++ gsNFire ++ gsBr) :=
    ac0PrefixOK_append hok3 (Nat.le_succ 1)
      (by simp only [List.length_append, gsIn, gsNeg, gsNFire, List.length_map, List.length_range, ← Nat.two_mul]
          exact hvBr)
      fun g _ => by cases isZeroStepGate g <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hCgates : C.gates = gsIn ++ gsNeg ++ gsNFire ++ gsBr ++ gsOut := rfl
  have hok5 : ac0PrefixOK n 3 C.gates := by
    rw [hCgates]
    exact ac0PrefixOK_append hok4 (Nat.le_succ 2)
      (by
        have hlen4 : (gsIn ++ gsNeg ++ gsNFire ++ gsBr).length = 2 * n + 2 * M + 1 := by
          simp only [List.length_append, gsIn, gsNeg, gsNFire, gsBr, List.length_map,
            List.length_range, List.length_singleton, M]; omega
        rwa [hlen4])
      fun g _ => by cases isZeroStepGate g <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hClen : C.gates.length = 2 * n + 2 * M + 2 := by
    rw [hCgates]; simp only [List.length_append, gsIn, gsNeg, gsNFire, gsBr, gsOut, List.length_map,
      List.length_range, List.length_singleton, M]; omega
  have hdepth : C.depth ≤ 3 := by
    dsimp only [AC0Circuit.depth]
    suffices h : ∀ (l : List Nat) (acc : Nat), acc ≤ 3 → (∀ d ∈ l, d ≤ 3) → l.foldl max acc ≤ 3 from
      h _ 0 (Nat.zero_le 3) hok5.2
    intro l; induction l with
    | nil => intro acc ha _; exact ha
    | cons d ds ih =>
        intro acc ha hd
        exact ih _ (Nat.max_le.mpr ⟨ha, hd d List.mem_cons_self⟩) fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')
  exact ⟨⟨by rw [hClen]; dsimp only [C, decisionListToAC0, M]; omega, fun i => hok5.1 i.val i.isLt⟩,
    hdepth, hClen, hvIn, hvNeg, hvNFire, hvBr, hvOut⟩

/-- `decisionListToAC0 dl` is well-formed, has `varCount = n`, constant depth `≤ 3`, gate count
`2 * n + 2 * dl.rules.length + 2`, and computes `dl.eval x` on every input word `x`. -/
theorem decisionListToAC0_spec {n : Nat} (dl : DecisionList n) :
    let C := decisionListToAC0 dl
    C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ 3 ∧
    C.gates.length = 2 * n + 2 * dl.rules.length + 2 ∧
    ∀ x : OracleCircuit.Word, C.eval x = dl.eval x := by
  obtain ⟨hwf, hdepth, hClen, hvIn, hvNeg, hvNFire, hvBr, hvOut⟩ := decisionListToAC0_wf_depth dl
  refine ⟨hwf, rfl, hdepth, hClen, fun x => ?_⟩
  let M := dl.rules.length
  let gsIn : List AC0GateOp := (List.range n).map .input
  let gsNeg : List AC0GateOp := (List.range n).map .neg
  let gsNFire : List AC0GateOp := dl.rules.map fun r => .orGate (r.1.map dlNegLitIdx)
  let gsBr : List AC0GateOp :=
    (List.range M).map (fun r =>
      if (dl.rules.getD r ([], false)).2 then
        .andGate (((List.range r).map fun j => 2 * n + j) ++
          (dl.rules.getD r ([], false)).1.map dlLitIdx)
      else .const false) ++
    [if dl.defaultOut then .andGate ((List.range M).map fun j => 2 * n + j) else .const false]
  let gsOut : List AC0GateOp := [.orGate ((List.range (M + 1)).map fun r => 2 * n + M + r)]
  change OracleCircuit.lookup (ac0EvalGates x (gsIn ++ gsNeg ++ gsNFire ++ gsBr ++ gsOut) [])
    (2 * n + 2 * M + 1) = dl.eval x
  let v1 := gsIn.map fun g => g.eval x []
  let v2 := v1 ++ gsNeg.map fun g => g.eval x v1
  let v3 := v2 ++ gsNFire.map fun g => g.eval x v2
  let v4 := v3 ++ gsBr.map fun g => g.eval x v3
  have hlv1 : v1.length = n := by simp [v1, gsIn]
  have hlv2 : v2.length = 2 * n := by simp [v2, hlv1, gsNeg]; omega
  have hlv3 : v3.length = 2 * n + M := by simp [v3, hlv2, gsNFire, M]
  have hlv4 : v4.length = 2 * n + 2 * M + 1 := by simp [v4, hlv3, gsBr]; omega
  have hev_all : ac0EvalGates x (gsIn ++ gsNeg ++ gsNFire ++ gsBr ++ gsOut) [] =
      v4 ++ gsOut.map (fun g => g.eval x v4) := by
    have ha (a b : List AC0GateOp) (prev : List Bool) :
        ac0EvalGates x (a ++ b) prev = ac0EvalGates x b (ac0EvalGates x a prev) := List.foldl_append
    rw [ha (gsIn ++ gsNeg ++ gsNFire ++ gsBr) gsOut,
      ha (gsIn ++ gsNeg ++ gsNFire) gsBr,
      ha (gsIn ++ gsNeg) gsNFire,
      ha gsIn gsNeg,
      show ac0EvalGates x gsIn [] = v1 from by simpa [v1] using ac0EvalGates_pure x n gsIn [] hvIn,
      show ac0EvalGates x gsNeg v1 = v2 from ac0EvalGates_pure x n gsNeg v1 (by rwa [hlv1]),
      show ac0EvalGates x gsNFire v2 = v3 from ac0EvalGates_pure x n gsNFire v2 (by rwa [hlv2]),
      show ac0EvalGates x gsBr v3 = v4 from ac0EvalGates_pure x n gsBr v3 (by rwa [hlv3]),
      ac0EvalGates_pure x n gsOut v4 (by rwa [hlv4])]
  rw [hev_all, lookup_append_right (by omega), show 2 * n + 2 * M + 1 - v4.length = 0 from by omega]
  simp only [gsOut, List.map_singleton, OracleCircuit.lookup, List.getElem?_cons_zero, Option.getD_some,
    AC0GateOp.eval, List.any_map]
  have hv2_lit : ∀ p : Fin n × Bool,
      OracleCircuit.lookup v2 (dlLitIdx p) = (OracleCircuit.lookup x p.1.val == p.2) ∧
      OracleCircuit.lookup v2 (dlNegLitIdx p) = !(OracleCircuit.lookup x p.1.val == p.2) := by
    rintro ⟨⟨i, hi⟩, b⟩
    have hv1_i : OracleCircuit.lookup v1 i = OracleCircuit.lookup x i := by
      have hm1 : v1 = (List.range n).map (OracleCircuit.lookup x) := by
        simp only [v1, gsIn, List.map_map, Function.comp_def, AC0GateOp.eval]
      rw [hm1]
      simp only [OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
    have hv2_ni : OracleCircuit.lookup v2 (n + i) = !(OracleCircuit.lookup x i) := by
      rw [lookup_append_right (by omega), show n + i - v1.length = i from by omega]
      have hm2 : gsNeg.map (fun g => g.eval x v1) =
          (List.range n).map (fun s => !(OracleCircuit.lookup v1 s)) := by
        simp only [gsNeg, List.map_map, Function.comp_def, AC0GateOp.eval]
      rw [hm2]
      simp only [OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
      exact congrArg (!·) hv1_i
    have hv2_i : OracleCircuit.lookup v2 i = OracleCircuit.lookup x i := by
      rw [lookup_append_left (by omega), hv1_i]
    dsimp only [dlLitIdx, dlNegLitIdx]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hv2_ni, hv2_i]
      cases OracleCircuit.lookup x i <;> decide
    · simp only [↓reduceIte, hv2_i, hv2_ni]
      cases OracleCircuit.lookup x i <;> decide
  have hv3_nf : ∀ j (hj : j < M),
      OracleCircuit.lookup v3 (2 * n + j) = !evalRuleConj (dl.rules.getD j ([], false)).1 x := by
    intro j hj
    have hj_dl : j < dl.rules.length := hj
    rw [lookup_append_right (by omega), show 2 * n + j - v2.length = j from by omega]
    have hmap_nf : gsNFire.map (fun g => g.eval x v2) =
        dl.rules.map (fun r => (r.1.map dlNegLitIdx).any (OracleCircuit.lookup v2)) := by
      simp only [gsNFire, List.map_map, Function.comp_def, AC0GateOp.eval]
    rw [hmap_nf]
    simp only [OracleCircuit.lookup, List.getElem?_map, List.getElem?_eq_getElem hj_dl,
      Option.map_some, Option.getD_some, List.any_map, Function.comp_def,
      List.getD_eq_getElem?_getD, evalRuleConj, List.all_eq_not_any_not, Bool.not_not]
    exact list_any_congr_mem fun p _ => (hv2_lit p).2
  have hv4_br : ∀ r (hr : r < M),
      OracleCircuit.lookup v4 (2 * n + M + r) =
        ((dl.rules.getD r ([], false)).2 &&
          ((List.range r).all (fun j => !evalRuleConj (dl.rules.getD j ([], false)).1 x) &&
            evalRuleConj (dl.rules.getD r ([], false)).1 x)) := by
    intro r hr
    rw [lookup_append_right (by omega), show 2 * n + M + r - v3.length = r from by omega]
    have hlt_br : r < (gsBr.map fun g => g.eval x v3).length := by simp [gsBr]; omega
    simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hlt_br, List.getElem_map, Option.getD_some]
    dsimp only [gsBr]
    rw [List.getElem_append_left (by simp; exact hr), List.getElem_map, List.getElem_range]
    cases hb : (dl.rules.getD r ([], false)).2
    · simp only [Bool.false_eq_true, ↓reduceIte, AC0GateOp.eval, Bool.false_and]
    · simp only [↓reduceIte, AC0GateOp.eval, List.all_append, List.all_map, Bool.true_and]
      congr 1
      · refine list_all_congr_mem fun j hj => ?_
        simp only [Function.comp_def]; exact hv3_nf j (Nat.lt_trans (List.mem_range.mp hj) hr)
      · simp only [evalRuleConj]
        refine list_all_congr_mem fun p _ => ?_
        have hp_lt : dlLitIdx p < v2.length := by
          rcases p with ⟨⟨i, hi⟩, b⟩
          cases b <;> (dsimp only [dlLitIdx]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        dsimp only [Function.comp_def, v3]
        rw [lookup_append_left hp_lt, (hv2_lit p).1]
  have hv4_def : OracleCircuit.lookup v4 (2 * n + M + M) =
      (dl.defaultOut && (List.range M).all (fun j => !evalRuleConj (dl.rules.getD j ([], false)).1 x)) := by
    rw [lookup_append_right (by omega), show 2 * n + M + M - v3.length = M from by omega]
    have hlt_br : M < (gsBr.map fun g => g.eval x v3).length := by simp [gsBr]
    simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hlt_br, List.getElem_map, Option.getD_some]
    dsimp only [gsBr]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
    cases dl.defaultOut
    · simp only [Bool.false_eq_true, ↓reduceIte, AC0GateOp.eval, Bool.false_and]
    · simp only [↓reduceIte, AC0GateOp.eval, List.all_map, Bool.true_and]
      exact list_all_congr_mem fun j hj => hv3_nf j (List.mem_range.mp hj)
  rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  rcases dl with ⟨rules, dOut⟩
  rw [decisionList_eval_eq_getD_range rules dOut x]
  dsimp only [Function.comp_def, M]
  rw [hv4_def]
  congr 1
  exact list_any_congr_mem fun r hr => hv4_br r (List.mem_range.mp hr)

/-- **Constant-Depth `AC⁰` Universal Strategy Extraction for `Q-Res`:**
From any `π : QResProof Φ` with `Φ.qprefix = embedExistentialPrefix n ++ (.univ, zVar) :: rest`,
constructively extracts a well-formed `AC0Circuit` of `varCount = n`, constant depth `≤ 3`, and
gate count `≤ 2 * n + 2 * π.size + 2` computing `(extractQResStrategy π).resp zVar`. -/
theorem qres_extracts_ac0_strategy {Φ : PCNF} {n zVar : Nat} {rest : Prefix}
    (hpre : Φ.qprefix = embedExistentialPrefix n ++ (.univ, zVar) :: rest)
    (π : QResProof Φ) :
    let S := extractQResStrategy π
    let C := decisionListToAC0 (extractQResDecisionList n zVar π)
    S.falsifies ∧ C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ 3 ∧
    C.gates.length ≤ 2 * n + 2 * π.size + 2 ∧
    ∀ (x : OracleCircuit.Word) (e : QAssign),
      (∀ i < n, e i = OracleCircuit.lookup x i) → S.resp zVar e = C.eval x := by
  obtain ⟨hfals, hdl⟩ := qres_extracts_poly_strategy π
  obtain ⟨hlen_dl, heval_dl⟩ := hdl n zVar rest hpre
  obtain ⟨hwf, hvc, hdepth, hClen, hCeval⟩ :=
    decisionListToAC0_spec (extractQResDecisionList n zVar π)
  refine ⟨hfals, hwf, hvc, hdepth, by omega, fun x e hxe => ?_⟩
  rw [heval_dl x e hxe, hCeval x]

/-! ### General `Σ_3` Strategy-Range Capacity Lower Bounds (`Q-Res` & `∀Exp+Res`) -/

/-- Structured `Σ_3` (`∃ X ∀ U ∃ T`) prefix decomposition of a `PCNF` `Φ`. -/
structure Sigma3Split (Φ : PCNF) where
  varsX : List Nat
  varsU : List Nat
  varsT : List Nat
  qprefix_eq : Φ.qprefix =
    varsX.map (Quant.exist, ·) ++ varsU.map (Quant.univ, ·) ++ varsT.map (Quant.exist, ·)

/-- Combine an outer `X`-assignment `e`, a middle `U`-assignment `α`, and an inner `T`-witness `w`
into a single `QAssign` on a `Sigma3Split`. -/
def combineSigma3 (varsU varsT : List Nat) (e α w : QAssign) : QAssign :=
  fun v => if decide (v ∈ varsU) then α v else if decide (v ∈ varsT) then w v else e v

/-- Restrict `α : QAssign` to `varsU`, defaulting to `false` outside `varsU`. -/
def cleanUAssign (varsU : List Nat) (α : QAssign) : QAssign :=
  fun u => if decide (u ∈ varsU) then α u else false

private theorem sigma3_nodup_blocks {Φ : PCNF} (sp : Sigma3Split Φ) :
    (sp.varsX ++ sp.varsU ++ sp.varsT).Nodup := by
  have hnd := Φ.wf_prefix
  rw [sp.qprefix_eq] at hnd
  have hmap : ((sp.varsX.map (Quant.exist, ·) ++ sp.varsU.map (Quant.univ, ·) ++
      sp.varsT.map (Quant.exist, ·)).map Prod.snd) = sp.varsX ++ sp.varsU ++ sp.varsT := by
    simp only [List.map_append, List.map_map]
    congr 2 <;> exact List.map_id'' (fun _ => rfl) _
  rwa [hmap] at hnd

/-- Pairwise disjointness and `varsU` duplicate-freeness of a `Sigma3Split`. -/
theorem sigma3_disjoint {Φ : PCNF} (sp : Sigma3Split Φ) :
    (∀ v, v ∈ sp.varsX → v ∉ sp.varsU) ∧
    (∀ v, v ∈ sp.varsX → v ∉ sp.varsT) ∧
    (∀ v, v ∈ sp.varsU → v ∉ sp.varsT) ∧
    sp.varsU.Nodup := by
  have hnd := sigma3_nodup_blocks sp
  obtain ⟨hxu_nd, _, hxu_t⟩ := List.nodup_append.mp hnd
  obtain ⟨_, hu_nd, hx_u⟩ := List.nodup_append.mp hxu_nd
  exact ⟨fun v hx hu => hx_u v hx v hu rfl,
    fun v hx ht => hxu_t v (List.mem_append_left _ hx) v ht rfl,
    fun v hu ht => hxu_t v (List.mem_append_right _ hu) v ht rfl,
    hu_nd⟩

/-- `quantOf` on a uniform-quantifier prefix block returns `some q` for every member variable. -/
theorem quantOf_map_const (q : Quant) (vs : List Nat) {v : Nat} (hv : v ∈ vs) :
    quantOf (vs.map (q, ·)) v = some q := by
  induction vs with
  | nil => cases hv
  | cons w ws ih =>
      simp only [List.map_cons, quantOf]
      by_cases hvw : v = w
      · simp only [hvw, ↓reduceIte]
      · simp only [hvw, ↓reduceIte]; exact ih ((List.mem_cons.mp hv).resolve_left hvw)

private theorem prefixVars_map_const (q : Quant) (vs : List Nat) :
    prefixVars (vs.map (q, ·)) = vs := by
  simp only [prefixVars, List.map_map]; exact List.map_id'' (fun _ => rfl) vs

/-- Quantifier and prefix-level ordering properties of `X`, `U`, and `T` in a `Sigma3Split`. -/
theorem sigma3_var_props {Φ : PCNF} (sp : Sigma3Split Φ) :
    (∀ v ∈ prefixVars Φ.qprefix, v ∈ sp.varsX ∨ v ∈ sp.varsU ∨ v ∈ sp.varsT) ∧
    (∀ x ∈ sp.varsX, quantOf Φ.qprefix x = some .exist) ∧
    (∀ u ∈ sp.varsU, quantOf Φ.qprefix u = some .univ ∧
      ∀ t ∈ sp.varsT, levelOf Φ.qprefix u < levelOf Φ.qprefix t) ∧
    (∀ t ∈ sp.varsT, quantOf Φ.qprefix t = some .exist) ∧
    (∀ u, quantOf Φ.qprefix u = some .univ → u ∈ sp.varsU) := by
  obtain ⟨hdis_xu, hdis_xt, hdis_ut, _⟩ := sigma3_disjoint sp
  let PX := sp.varsX.map (Quant.exist, ·)
  let PU := sp.varsU.map (Quant.univ, ·)
  let PT := sp.varsT.map (Quant.exist, ·)
  have hPX : prefixVars PX = sp.varsX := prefixVars_map_const .exist sp.varsX
  have hPU : prefixVars PU = sp.varsU := prefixVars_map_const .univ sp.varsU
  have hPT : prefixVars PT = sp.varsT := prefixVars_map_const .exist sp.varsT
  have hP_eq : Φ.qprefix = (PX ++ PU) ++ PT := sp.qprefix_eq
  have hPXU : prefixVars (PX ++ PU) = sp.varsX ++ sp.varsU := by
    simp only [prefixVars, List.map_append]; exact congrArg₂ (· ++ ·) hPX hPU
  have hmem : ∀ v ∈ prefixVars Φ.qprefix, v ∈ sp.varsX ∨ v ∈ sp.varsU ∨ v ∈ sp.varsT := by
    intro v hv
    rw [hP_eq] at hv
    simp only [prefixVars, List.map_append] at hv
    rcases List.mem_append.mp hv with h1 | h2
    · rcases List.mem_append.mp h1 with hx | hu
      · exact Or.inl (hPX ▸ hx)
      · exact Or.inr (Or.inl (hPU ▸ hu))
    · exact Or.inr (Or.inr (hPT ▸ h2))
  have hqX : ∀ x ∈ sp.varsX, quantOf Φ.qprefix x = some .exist := by
    intro x hx
    rw [hP_eq, quantOf_append_left (by rw [hPXU]; exact List.mem_append_left _ hx),
      quantOf_append_left (by rwa [hPX])]
    exact quantOf_map_const .exist sp.varsX hx
  have hqT : ∀ t ∈ sp.varsT, quantOf Φ.qprefix t = some .exist := by
    intro t ht
    have hnin : t ∉ prefixVars (PX ++ PU) := by
      rw [hPXU]; intro hm
      rcases List.mem_append.mp hm with hx | hu
      · exact hdis_xt t hx ht
      · exact hdis_ut t hu ht
    rw [hP_eq, quantOf_append_right hnin]
    exact quantOf_map_const .exist sp.varsT ht
  have hqU : ∀ u ∈ sp.varsU, quantOf Φ.qprefix u = some .univ ∧
      ∀ t ∈ sp.varsT, levelOf Φ.qprefix u < levelOf Φ.qprefix t := by
    intro u hu
    have hninX : u ∉ prefixVars PX := by rw [hPX]; exact fun hx => hdis_xu u hx hu
    have hinXU : u ∈ prefixVars (PX ++ PU) := by rw [hPXU]; exact List.mem_append_right _ hu
    have hqu : quantOf Φ.qprefix u = some .univ := by
      rw [hP_eq, quantOf_append_left hinXU, quantOf_append_right hninX]
      exact quantOf_map_const .univ sp.varsU hu
    refine ⟨hqu, fun t ht => ?_⟩
    have hninT : t ∉ prefixVars (PX ++ PU) := by
      rw [hPXU]; intro hm
      rcases List.mem_append.mp hm with hx | hu'
      · exact hdis_xt t hx ht
      · exact hdis_ut t hu' ht
    have hlu : levelOf Φ.qprefix u < (PX ++ PU).length := by
      rw [hP_eq, levelOf_append_left hinXU]
      exact levelOf_lt_length_iff_mem_vars.mpr hinXU
    have hlt : (PX ++ PU).length ≤ levelOf Φ.qprefix t := by
      rw [hP_eq, levelOf_append_right hninT]; omega
    omega
  refine ⟨hmem, hqX, hqU, hqT, fun u hqu => ?_⟩
  rcases hmem u (mem_vars_of_quantOf_eq_some hqu) with hx | hu | ht
  · rw [hqX u hx] at hqu; cases hqu
  · exact hu
  · rw [hqT u ht] at hqu; cases hqu

/-- Step-by-step validity, non-tautology, and variable-scope invariant across `qbfStepsValid`. -/
theorem qbfStepsValid_indexed {allow : Bool} {Φ : PCNF} {steps : List QBFResStep} :
    ∀ {prev : List QClause},
      (∀ d ∈ prev, isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix) →
      qbfStepsValid allow Φ prev steps = true →
      ∀ (k : Nat) (hk : k < steps.length),
        let allPrev := prev ++ (steps.take k).map QBFResStep.clause
        (steps[k]'hk).isValid allow Φ allPrev = true ∧
        isNonTaut (steps[k]'hk).clause = true ∧
        ∀ l ∈ (steps[k]'hk).clause, l.var ∈ prefixVars Φ.qprefix := by
  induction steps with
  | nil => intro _ _ _ _ hk; exact False.elim (Nat.not_lt_zero _ hk)
  | cons s ss ih =>
      intro prev hwf hv k hk
      simp only [qbfStepsValid, Bool.and_eq_true] at hv
      have hs_wf : isNonTaut s.clause = true ∧ ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix := by
        cases s with
        | axiomClause c =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
            obtain ⟨hm, hnt⟩ := Bool.and_eq_true_iff.mp hv.1
            exact ⟨hnt, Φ.wf_matrix c (of_decide_eq_true hm)⟩
        | univRed u idx c =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
            rcases hget : prev[idx]? with _ | c₀ <;> rw [hget] at hv
            · cases hv.1
            · simp only [Bool.and_eq_true, List.all_eq_true] at hv
              obtain ⟨⟨⟨⟨_, _⟩, _⟩, hcsub⟩, hnt⟩ := hv.1
              have hc₀ := hwf c₀ (List.mem_of_getElem? hget)
              exact ⟨hnt, fun l hl => hc₀.2 l (of_decide_eq_true (hcsub l hl).1)⟩
        | resolve pivot iL iR c =>
            dsimp only [QBFResStep.isValid, QBFResStep.clause] at hv ⊢
            rcases hL : prev[iL]? with _ | cL <;> rw [hL] at hv
            · cases hv.1
            · rcases hR : prev[iR]? with _ | cR <;> rw [hR] at hv
              · cases hv.1
              · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hv
                obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hcsub⟩, hnt⟩ := hv.1
                have hLw := hwf cL (List.mem_of_getElem? hL)
                have hRw := hwf cR (List.mem_of_getElem? hR)
                refine ⟨hnt, fun l hl => ?_⟩
                rcases hcsub l hl with h1 | h2
                · exact hLw.2 l (of_decide_eq_true h1.1)
                · exact hRw.2 l (of_decide_eq_true h2.1)
      cases k with
      | zero =>
          simp only [List.take_zero, List.map_nil, List.append_nil, List.getElem_cons_zero]
          exact ⟨hv.1, hs_wf.1, hs_wf.2⟩
      | succ k' =>
          have hwf' : ∀ d ∈ prev ++ [s.clause],
              isNonTaut d = true ∧ ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix := by
            intro d hd; rcases List.mem_append.mp hd with h1 | h2
            · exact hwf d h1
            · obtain rfl := List.mem_singleton.mp h2; exact hs_wf
          have hrec := ih hwf' hv.2 k' (Nat.lt_of_succ_lt_succ hk)
          simpa only [List.take_succ_cons, List.map_cons, List.append_assoc,
            List.singleton_append, List.getElem_cons_succ] using hrec

/-- **`Σ_3` Strategy-Range Capacity Lower Bound for `Q-Res`:**
If a `Σ_3` PCNF `Φ` has `inputs.length` outer existential assignments forcing pairwise distinct
universal responses `winU e` on `sp.varsU` (certified by inner witnesses `witT e α` satisfying
`Φ.matrix` whenever `α` disagrees with `winU e` on `sp.varsU`), then every `π : QResProof Φ`
has size `π.size ≥ inputs.length`. -/
theorem qres_sigma3_capacity_lower_bound {Φ : PCNF} (sp : Sigma3Split Φ)
    (inputs : List QAssign) (winU : QAssign → QAssign) (witT : QAssign → QAssign → QAssign)
    (hwit : ∀ e ∈ inputs, ∀ α : QAssign, (∃ u ∈ sp.varsU, α u ≠ winU e u) →
      evalMatrix Φ.matrix (combineSigma3 sp.varsU sp.varsT e α (witT e α)) = true)
    (hdist : ∀ i j : Fin inputs.length, i ≠ j →
      ∃ u ∈ sp.varsU, winU (inputs[i.val]'i.isLt) u ≠ winU (inputs[j.val]'j.isLt) u)
    (π : QResProof Φ) : inputs.length ≤ π.size := by
  obtain ⟨hdis_xu, hdis_xt, hdis_ut, _⟩ := sigma3_disjoint sp
  obtain ⟨hmem_all, hqX, hqU, hqT, huniv_in_U⟩ := sigma3_var_props sp
  have hsteps := qbfStepsValid_indexed (prev := []) (fun _ h => by cases h) π.valid
  simp only [List.nil_append] at hsteps
  let isTFreeXFalse (e : QAssign) (c : QClause) : Bool :=
    c.all fun l => !decide (l.var ∈ sp.varsT) &&
      (if decide (l.var ∈ sp.varsX) then !l.eval e else true)
  let stepCl (m : Nat) : QClause := (π.steps.map QBFResStep.clause).getD m []
  have hstepCl : ∀ (m : Nat) (hm : m < π.steps.length), stepCl m = (π.steps[m]'hm).clause := by
    intro m hm
    simp only [stepCl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hm,
      Option.map_some, Option.getD_some]
  have hex_step : ∀ e ∈ inputs, ∃ m < π.steps.length,
      ∀ u ∈ sp.varsU, (!decide (({ var := u, sign := true } : QLit) ∈ stepCl m)) = winU e u := by
    intro e he_in
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlast_lt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
    have hlast_tf : isTFreeXFalse e (π.steps[π.steps.length - 1]'hlast_lt).clause = true := by
      have hnil : (π.steps[π.steps.length - 1]'hlast_lt).clause = [] := by
        rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_nil
      rw [hnil]; rfl
    obtain ⟨m, hm_le, hm_tf, hm_min⟩ := exists_min_true_nat
      (fun k => if hk : k < π.steps.length then isTFreeXFalse e (π.steps[k]'hk).clause else false)
      (π.steps.length - 1) (by simp only [hlast_lt, ↓reduceDIte, hlast_tf])
    have hm_lt : m < π.steps.length := by omega
    simp only [hm_lt, ↓reduceDIte] at hm_tf
    refine ⟨m, hm_lt, ?_⟩
    rw [hstepCl m hm_lt]
    let αm : QAssign := fun u => !decide (({ var := u, sign := true } : QLit) ∈ (π.steps[m]'hm_lt).clause)
    suffices hno_diff : ∀ u ∈ sp.varsU, αm u = winU e u from hno_diff
    intro u₀ hu₀
    cases hdiff : (αm u₀ == winU e u₀) with
    | true => exact eq_of_beq hdiff
    | false =>
        exfalso
        have hne : αm u₀ ≠ winU e u₀ := fun h => by rw [h, beq_self_eq_true] at hdiff; cases hdiff
        let Am := combineSigma3 sp.varsU sp.varsT e αm (witT e αm)
        have hmat : evalMatrix Φ.matrix Am = true := hwit e he_in αm ⟨u₀, hu₀, hne⟩
        have hall_sat : ∀ j (hj_le : j ≤ m),
            QClause.eval (π.steps[j]'(Nat.lt_of_le_of_lt hj_le hm_lt)).clause Am = true := by
          intro j
          induction j using Nat.strongRecOn with
          | ind j ih =>
              intro hj_le
              have hj_lt : j < π.steps.length := Nat.lt_of_le_of_lt hj_le hm_lt
              obtain ⟨hvj, _, _⟩ := hsteps j hj_lt
              let prevJ := (π.steps.take j).map QBFResStep.clause
              change (π.steps[j]'hj_lt).isValid false Φ prevJ = true at hvj
              cases hsj : π.steps[j]'hj_lt with
              | axiomClause c =>
                  rw [hsj] at hvj; dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvj ⊢
                  exact (evalMatrix_eq_true_iff Φ.matrix Am).mp hmat c
                    (of_decide_eq_true (Bool.and_eq_true_iff.mp hvj).1)
              | resolve pivot iL iR c =>
                  rw [hsj] at hvj; dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvj ⊢
                  rcases hL : prevJ[iL]? with _ | cL <;> rw [hL] at hvj
                  · cases hvj
                  · rcases hR : prevJ[iR]? with _ | cR <;> rw [hR] at hvj
                    · cases hvj
                    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                        List.all_eq_true, Bool.or_eq_true] at hvj
                      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hsL⟩, hsR⟩, _⟩, _⟩ := hvj
                      have hiL_lt : iL < j := by
                        have := (List.getElem?_eq_some_iff.mp hL).1
                        simp only [prevJ, List.length_map, List.length_take] at this; omega
                      have hiR_lt : iR < j := by
                        have := (List.getElem?_eq_some_iff.mp hR).1
                        simp only [prevJ, List.length_map, List.length_take] at this; omega
                      have hcL_eq : (π.steps[iL]'(by omega)).clause = cL := by
                        have h := (List.getElem?_eq_some_iff.mp hL).2
                        simpa only [prevJ, List.getElem_map, List.getElem_take] using h
                      have hcR_eq : (π.steps[iR]'(by omega)).clause = cR := by
                        have h := (List.getElem?_eq_some_iff.mp hR).2
                        simpa only [prevJ, List.getElem_map, List.getElem_take] using h
                      have hsatL : QClause.eval cL Am = true := hcL_eq ▸ ih iL hiL_lt (by omega)
                      have hsatR : QClause.eval cR Am = true := hcR_eq ▸ ih iR hiR_lt (by omega)
                      cases hpiv : Am pivot
                      · obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff cL Am).mp hsatL
                        rcases hsL l hl with rfl | hinc
                        · simp only [QLit.eval, hpiv] at hev; cases hev
                        · exact (QClause.eval_eq_true_iff c Am).mpr ⟨l, hinc, hev⟩
                      · obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff cR Am).mp hsatR
                        rcases hsR l hl with rfl | hinc
                        · simp only [QLit.eval, hpiv] at hev; cases hev
                        · exact (QClause.eval_eq_true_iff c Am).mpr ⟨l, hinc, hev⟩
              | univRed uRed idx c =>
                  rw [hsj] at hvj; dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvj ⊢
                  rcases hget : prevJ[idx]? with _ | c₀ <;> rw [hget] at hvj
                  · cases hvj
                  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
                      Bool.not_eq_true', decide_eq_true_eq] at hvj
                    obtain ⟨⟨⟨⟨hu_univ, hlev_c₀⟩, hc₀_sub⟩, _⟩, _⟩ := hvj
                    have hidx_lt : idx < j := by
                      have := (List.getElem?_eq_some_iff.mp hget).1
                      simp only [prevJ, List.length_map, List.length_take] at this; omega
                    have hc₀_eq : (π.steps[idx]'(by omega)).clause = c₀ := by
                      have h := (List.getElem?_eq_some_iff.mp hget).2
                      simpa only [prevJ, List.getElem_map, List.getElem_take] using h
                    have hu_in_U : uRed ∈ sp.varsU := huniv_in_U uRed hu_univ
                    have hc₀_noT : ∀ l ∈ c₀, l.var ∉ sp.varsT := by
                      intro l hl ht
                      have hqt := hqT l.var ht
                      have hlu := (hqU uRed hu_in_U).2 l.var ht
                      rcases hlev_c₀ l hl with hnot | hlt_lev
                      · rw [hqt] at hnot; cases hnot
                      · omega
                    have hmin_idx := hm_min idx (by omega)
                    simp only [show idx < π.steps.length from by omega, ↓reduceDIte, hc₀_eq] at hmin_idx
                    obtain ⟨l, hl_c₀, hl_bad⟩ := list_all_eq_false_iff.mp hmin_idx
                    have hl_noT : (!decide (l.var ∈ sp.varsT)) = true := by
                      simp only [decide_eq_false (hc₀_noT l hl_c₀), Bool.not_false]
                    rw [hl_noT, Bool.true_and] at hl_bad
                    by_cases hlX : l.var ∈ sp.varsX
                    · simp only [decide_eq_true hlX, ↓reduceIte, Bool.not_eq_false'] at hl_bad
                      have hlu_ne : l.var ≠ uRed := fun heq => hdis_xu l.var hlX (heq ▸ hu_in_U)
                      have hl_in_c : l ∈ c := (hc₀_sub l hl_c₀).resolve_left hlu_ne
                      refine (QClause.eval_eq_true_iff c Am).mpr ⟨l, hl_in_c, ?_⟩
                      dsimp only [QLit.eval, Am, combineSigma3]
                      simp only [decide_eq_false (hdis_xu l.var hlX), decide_eq_false (hdis_xt l.var hlX),
                        Bool.false_eq_true, ↓reduceIte]
                      exact hl_bad
                    · simp only [decide_eq_false hlX, Bool.false_eq_true, ↓reduceIte] at hl_bad
                      cases hl_bad
        have hsat_m := hall_sat m (Nat.le_refl m)
        obtain ⟨l, hl_m, hl_ev⟩ := (QClause.eval_eq_true_iff _ Am).mp hsat_m
        obtain ⟨_, hnt_m, hwf_m⟩ := hsteps m hm_lt
        have htf_l := List.all_eq_true.mp hm_tf l hl_m
        obtain ⟨hl_noT_b, hl_X_f⟩ := Bool.and_eq_true_iff.mp htf_l
        have hl_noT : l.var ∉ sp.varsT := by
          intro ht; simp only [decide_eq_true ht, Bool.not_true] at hl_noT_b; cases hl_noT_b
        rcases hmem_all l.var (hwf_m l hl_m) with hlX | hlU | hlT
        · simp only [decide_eq_true hlX, ↓reduceIte, Bool.not_eq_true'] at hl_X_f
          dsimp only [QLit.eval, Am, combineSigma3] at hl_ev hl_X_f
          simp only [decide_eq_false (hdis_xu l.var hlX), decide_eq_false (hdis_xt l.var hlX),
            Bool.false_eq_true, ↓reduceIte] at hl_ev
          rw [hl_ev] at hl_X_f; cases hl_X_f
        · dsimp only [QLit.eval, Am, combineSigma3] at hl_ev
          simp only [decide_eq_true hlU, ↓reduceIte] at hl_ev
          dsimp only [αm] at hl_ev
          rcases l with ⟨lv, ls⟩
          cases ls
          · have hnot_pos : ({ var := lv, sign := true } : QLit) ∉ (π.steps[m]'hm_lt).clause :=
              fun hp => nonTaut_no_complementary hnt_m hp hl_m
            simp only [decide_eq_false hnot_pos] at hl_ev; cases hl_ev
          · simp only [decide_eq_true hl_m] at hl_ev; cases hl_ev
        · exact hl_noT hlT
  let matchStep (i : Fin inputs.length) (m : Nat) : Bool :=
    sp.varsU.all fun u =>
      (!decide (({ var := u, sign := true } : QLit) ∈ stepCl m)) == winU (inputs[i.val]'i.isLt) u
  let pickStep (i : Fin inputs.length) : Nat :=
    ((List.range π.steps.length).find? (matchStep i)).getD 0
  have hpick : ∀ i : Fin inputs.length,
      pickStep i < π.steps.length ∧
      ∀ u ∈ sp.varsU,
        (!decide (({ var := u, sign := true } : QLit) ∈ stepCl (pickStep i))) =
          winU (inputs[i.val]'i.isLt) u := by
    intro i
    obtain ⟨m₀, hm₀_lt, hm₀_eq⟩ := hex_step (inputs[i.val]'i.isLt) (List.getElem_mem i.isLt)
    rcases hf : (List.range π.steps.length).find? (matchStep i) with _ | mFound
    · exfalso
      refine (List.find?_eq_none.mp hf) m₀ (List.mem_range.mpr hm₀_lt) ?_
      exact List.all_eq_true.mpr fun u hu => beq_iff_eq.mpr (hm₀_eq u hu)
    · have hp_eq : pickStep i = mFound := by dsimp only [pickStep]; rw [hf]; rfl
      rw [hp_eq]
      have hmF_lt : mFound < π.steps.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hmF_ok := List.find?_some (p := matchStep i) hf
      exact ⟨hmF_lt, fun u hu => eq_of_beq (List.all_eq_true.mp hmF_ok u hu)⟩
  refine inj_fin_le pickStep (fun i => (hpick i).1) fun i j hij => ?_
  by_cases hne : i = j
  · exact hne
  · obtain ⟨u, hu, hune⟩ := hdist i j hne
    exfalso; apply hune
    rw [← (hpick i).2 u hu, ← (hpick j).2 u hu, hij]

/-- Looking up `u ∈ us` in a duplicate-free graph `us.map (fun w => (w, f w))` recovers `f u`. -/
theorem lookupUAssign_map_nodup' {us : List Nat} (_hnd : us.Nodup) (f : Nat → Bool)
    {u : Nat} (hu : u ∈ us) : lookupUAssign (us.map fun w => (w, f w)) u = f u := by
  clear _hnd
  induction us with
  | nil => cases hu
  | cons w ws ih =>
      dsimp only [List.map, lookupUAssign, List.find?]
      cases hbeq : (w == u) <;> dsimp only
      · rcases List.mem_cons.mp hu with rfl | hws
        · rw [beq_self_eq_true] at hbeq; cases hbeq
        · exact ih hws
      · exact congrArg f (eq_of_beq hbeq)

/-- Filtering a list whose `f`-projection is `Nodup` preserves `Nodup` of the `f`-projection. -/
theorem nodup_map_filter' {α β : Type} {l : List α} (p : α → Bool) (f : α → β)
    (hnd : (l.map f).Nodup) : ((l.filter p).map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a ls ih =>
      obtain ⟨ha_nin, hls_nd⟩ := List.nodup_cons.mp hnd
      cases hpa : p a
      · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]; exact ih hls_nd
      · simp only [List.filter_cons, hpa, ↓reduceIte, List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hls_nd⟩
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
        exact ha_nin (hfb ▸ List.mem_map_of_mem (List.mem_of_mem_filter hb))

/-- `quantOf P v = some q` implies `(q, v) ∈ P`. -/
theorem mem_prefix_of_quantOf {P : Prefix} {v : Nat} {q : Quant}
    (hq : quantOf P v = some q) : (q, v) ∈ P := by
  induction P with
  | nil => cases hq
  | cons hd rest ih =>
      rcases hd with ⟨q', w⟩
      simp only [quantOf] at hq
      by_cases hvw : v = w
      · subst hvw; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq; exact List.mem_cons_self
      · simp only [hvw, ↓reduceIte] at hq; exact List.mem_cons_of_mem _ (ih hq)

private theorem lookupUAssign_annotOf_sigma3 {Φ : PCNF} (sp : Sigma3Split Φ)
    {t : Nat} (ht : t ∈ sp.varsT) (uMap : List (Nat × Bool)) :
    cleanUAssign sp.varsU (lookupUAssign (annotOf Φ.qprefix t uMap).annot) =
      cleanUAssign sp.varsU (lookupUAssign uMap) := by
  obtain ⟨_, _, hqU, _, _⟩ := sigma3_var_props sp
  funext u
  dsimp only [cleanUAssign]
  by_cases hu : u ∈ sp.varsU
  · simp only [decide_eq_true hu, ↓reduceIte, annotOf]
    have hu_prec : u ∈ precUnivVars Φ.qprefix t := by
      dsimp only [precUnivVars]
      exact List.mem_map.mpr ⟨(.univ, u),
        List.mem_filter.mpr ⟨mem_prefix_of_quantOf (hqU u hu).1,
          Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true ((hqU u hu).2 t ht)⟩⟩, rfl⟩
    have hnd_prec : (precUnivVars Φ.qprefix t).Nodup :=
      nodup_map_filter' _ Prod.snd Φ.wf_prefix
    exact lookupUAssign_map_nodup' hnd_prec (lookupUAssign uMap) hu_prec
  · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]

/-- An expanded existential clause evaluates to `true` when an existential literal matches `σ`. -/
theorem expandExistLits_eval_true_local {P : Prefix}
    {annVars : List AnnVar} {c : QClause} {uMap : List (Nat × Bool)}
    {ec : PigeonholeTreeResolution.Clause annVars.length}
    (hexp : expandExistLits P annVars c uMap = some ec)
    {l : QLit} (hl : l ∈ c) (hq : quantOf P l.var = some .exist)
    {σ : Assignment annVars.length}
    (hσ : ∀ (k : Fin annVars.length), annVars[k.val] = annotOf P l.var uMap →
      (σ k == l.sign) = true) :
    PigeonholeTreeResolution.Clause.eval ec σ = true := by
  induction c generalizing ec with
  | nil => cases hl
  | cons hd ls ih =>
      dsimp only [expandExistLits] at hexp
      rcases List.mem_cons.mp hl with rfl | hls
      · simp only [hq, beq_self_eq_true, ↓reduceIte] at hexp
        rcases hidx : indexOfAnnVar? annVars (annotOf P l.var uMap) with _ | idx <;> rw [hidx] at hexp
        · cases hexp
        · rcases hrest : expandExistLits P annVars ls uMap with _ | rest <;> rw [hrest] at hexp
          · cases hexp
          · simp only [Option.some.injEq] at hexp; subst hexp
            simp only [PigeonholeTreeResolution.Clause.eval_cons, PigeonholeTreeResolution.Lit.eval,
              hσ idx (indexOfAnnVar?_getElem hidx), Bool.true_or]
      · cases hq_hd : (quantOf P hd.var == some .exist) <;> rw [hq_hd] at hexp
        · simp only [Bool.false_eq_true, ↓reduceIte] at hexp; exact ih hexp hls
        · simp only [↓reduceIte] at hexp
          rcases hidx : indexOfAnnVar? annVars (annotOf P hd.var uMap) with _ | idx <;> rw [hidx] at hexp
          · cases hexp
          · rcases hrest : expandExistLits P annVars ls uMap with _ | rest <;> rw [hrest] at hexp
            · cases hexp
            · simp only [Option.some.injEq] at hexp; subst hexp
              simp only [PigeonholeTreeResolution.Clause.eval_cons, ih hrest hls, Bool.or_true]

/-- **`Σ_3` Strategy-Range Capacity Lower Bound for `∀Exp+Res`:**
If a `Σ_3` PCNF `Φ` has `inputs.length` outer existential assignments forcing pairwise distinct
universal responses `winU e` on `sp.varsU` (certified by inner witnesses `witT e α` satisfying
`Φ.matrix` whenever `α` disagrees with `winU e` on `sp.varsU`), then every general DAG
`π : ForallExpResProof Φ` has size `π.size ≥ inputs.length`. -/
theorem forallExpRes_sigma3_capacity_lower_bound {Φ : PCNF} (sp : Sigma3Split Φ)
    (inputs : List QAssign) (winU : QAssign → QAssign) (witT : QAssign → QAssign → QAssign)
    (hwit : ∀ e ∈ inputs, ∀ α : QAssign, (∃ u ∈ sp.varsU, α u ≠ winU e u) →
      evalMatrix Φ.matrix (combineSigma3 sp.varsU sp.varsT e α (witT e α)) = true)
    (hdist : ∀ i j : Fin inputs.length, i ≠ j →
      ∃ u ∈ sp.varsU, winU (inputs[i.val]'i.isLt) u ≠ winU (inputs[j.val]'j.isLt) u)
    (π : ForallExpResProof Φ) : inputs.length ≤ π.size := by
  obtain ⟨hdis_xu, hdis_xt, hdis_ut, _⟩ := sigma3_disjoint sp
  obtain ⟨hmem_all, hqX, hqU, hqT, _⟩ := sigma3_var_props sp
  obtain ⟨hlen_act, _, hact_valid⟩ := forallExpRes_active_instantiations_valid π
  let act := extractActiveInstantiations π
  let actMap (m : Nat) : List (Nat × Bool) := (act.getD m ([], [])).2
  have hactMap : ∀ (m : Nat) (hm : m < act.length), actMap m = (act[m]'hm).2 := by
    intro m hm
    simp only [actMap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  have hex_inst : ∀ e ∈ inputs, ∃ m < act.length,
      ∀ u ∈ sp.varsU, lookupUAssign (actMap m) u = winU e u := by
    intro e he_in
    by_cases hex : (List.range act.length).any (fun m =>
        sp.varsU.all fun u => lookupUAssign (actMap m) u == winU e u) = true
    · obtain ⟨m, hm_r, hm_ok⟩ := List.any_eq_true.mp hex
      exact ⟨m, List.mem_range.mp hm_r, fun u hu => eq_of_beq (List.all_eq_true.mp hm_ok u hu)⟩
    · exfalso
      let σ : Assignment π.annVars.length := fun k =>
        let av := π.annVars[k.val]
        if decide (av.var ∈ sp.varsX) then e av.var
        else witT e (cleanUAssign sp.varsU (lookupUAssign av.annot)) av.var
      have hsat_exp : PigeonholeTreeResolution.CNF.eval (expandedCNF Φ π.annVars act) σ = true := by
        refine (PigeonholeTreeResolution.CNF.eval_eq_true_iff _ σ).mpr fun ec hec => ?_
        obtain ⟨⟨c, uMap⟩, hinst_in, hexp⟩ := List.mem_filterMap.mp hec
        dsimp only [expandAxiom] at hexp
        cases hcond : (decide (c ∈ Φ.matrix) && univLitsFalsified Φ.qprefix c uMap)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hexp; cases hexp
        · simp only [hcond, ↓reduceIte] at hexp
          obtain ⟨hc_b, huf⟩ := Bool.and_eq_true_iff.mp hcond
          have hc_in : c ∈ Φ.matrix := of_decide_eq_true hc_b
          obtain ⟨m₀, hm₀_lt, hm₀_eq⟩ := List.mem_iff_getElem.mp hinst_in
          have hnot_all : sp.varsU.all (fun u => lookupUAssign uMap u == winU e u) = false := by
            cases ha : sp.varsU.all (fun u => lookupUAssign uMap u == winU e u) with
            | false => rfl
            | true =>
                exfalso; apply hex
                refine List.any_eq_true.mpr ⟨m₀, List.mem_range.mpr hm₀_lt, ?_⟩
                rw [hactMap m₀ hm₀_lt, hm₀_eq]; exact ha
          obtain ⟨u₀, hu₀, hneq_b⟩ := list_all_eq_false_iff.mp hnot_all
          let α₀ := cleanUAssign sp.varsU (lookupUAssign uMap)
          have hne_u₀ : α₀ u₀ ≠ winU e u₀ := by
            dsimp only [α₀, cleanUAssign]
            simp only [decide_eq_true hu₀, ↓reduceIte]
            intro heq; rw [heq, beq_self_eq_true] at hneq_b; cases hneq_b
          let A₀ := combineSigma3 sp.varsU sp.varsT e α₀ (witT e α₀)
          have hmat := hwit e he_in α₀ ⟨u₀, hu₀, hne_u₀⟩
          obtain ⟨l, hl_c, hl_ev⟩ := (QClause.eval_eq_true_iff c A₀).mp
            ((evalMatrix_eq_true_iff Φ.matrix A₀).mp hmat c hc_in)
          rcases hmem_all l.var (Φ.wf_matrix c hc_in l hl_c) with hlX | hlU | hlT
          · refine expandExistLits_eval_true_local hexp hl_c (hqX l.var hlX) fun k hk => ?_
            have hvar : (π.annVars[k.val]).var = l.var := congrArg AnnVar.var hk
            have hσk : σ k = e l.var := by
              dsimp only [σ]; simp only [hvar, decide_eq_true hlX, ↓reduceIte]
            have hAk : A₀ l.var = e l.var := by
              dsimp only [A₀, combineSigma3]
              simp only [decide_eq_false (hdis_xu l.var hlX), decide_eq_false (hdis_xt l.var hlX),
                Bool.false_eq_true, ↓reduceIte]
            dsimp only [QLit.eval] at hl_ev; rwa [hσk, ← hAk]
          · exfalso
            have hqu := (hqU l.var hlU).1
            have huf_l := List.all_eq_true.mp huf l hl_c
            simp only [hqu, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at huf_l
            have hAk : A₀ l.var = lookupUAssign uMap l.var := by
              dsimp only [A₀, combineSigma3, α₀, cleanUAssign]
              simp only [decide_eq_true hlU, ↓reduceIte]
            dsimp only [QLit.eval] at hl_ev; rw [hAk, huf_l] at hl_ev; cases hl_ev
          · refine expandExistLits_eval_true_local hexp hl_c (hqT l.var hlT) fun k hk => ?_
            have hvar : (π.annVars[k.val]).var = l.var := congrArg AnnVar.var hk
            have hclean_eq : cleanUAssign sp.varsU (lookupUAssign (π.annVars[k.val]).annot) = α₀ := by
              rw [hk]; exact lookupUAssign_annotOf_sigma3 sp hlT uMap
            have hnotX : l.var ∉ sp.varsX := fun hx => hdis_xt l.var hx hlT
            have hσk : σ k = witT e α₀ l.var := by
              dsimp only [σ]; simp only [hvar, decide_eq_false hnotX, Bool.false_eq_true, ↓reduceIte, hclean_eq]
            have hAk : A₀ l.var = witT e α₀ l.var := by
              dsimp only [A₀, combineSigma3]
              simp only [decide_eq_false (fun hu => hdis_ut l.var hu hlT), decide_eq_true hlT,
                Bool.false_eq_true, ↓reduceIte]
            dsimp only [QLit.eval] at hl_ev; rwa [hσk, ← hAk]
      have hdπ : DAGResProof (expandedCNF Φ π.annVars act) :=
        ⟨π.dagProof.steps, hact_valid, π.dagProof.nonempty, π.dagProof.last_nil⟩
      have hunsat := dagRes_sound hdπ σ
      rw [hsat_exp] at hunsat; cases hunsat
  let matchInst (i : Fin inputs.length) (m : Nat) : Bool :=
    sp.varsU.all fun u => lookupUAssign (actMap m) u == winU (inputs[i.val]'i.isLt) u
  let pickInst (i : Fin inputs.length) : Nat :=
    ((List.range act.length).find? (matchInst i)).getD 0
  have hpick : ∀ i : Fin inputs.length,
      pickInst i < act.length ∧
      ∀ u ∈ sp.varsU, lookupUAssign (actMap (pickInst i)) u = winU (inputs[i.val]'i.isLt) u := by
    intro i
    obtain ⟨m₀, hm₀_lt, hm₀_eq⟩ := hex_inst (inputs[i.val]'i.isLt) (List.getElem_mem i.isLt)
    dsimp only [pickInst]
    rcases hf : (List.range act.length).find? (matchInst i) with _ | mFound
    · exfalso
      refine (List.find?_eq_none.mp hf) m₀ (List.mem_range.mpr hm₀_lt) ?_
      exact List.all_eq_true.mpr fun u hu => beq_iff_eq.mpr (hm₀_eq u hu)
    · have hmF_lt : mFound < act.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hmF_ok := List.find?_some (p := matchInst i) hf
      exact ⟨hmF_lt, fun u hu => eq_of_beq (List.all_eq_true.mp hmF_ok u hu)⟩
  have hle_act : inputs.length ≤ act.length := by
    refine inj_fin_le pickInst (fun i => (hpick i).1) fun i j hij => ?_
    by_cases hne : i = j
    · exact hne
    · obtain ⟨u, hu, hune⟩ := hdist i j hne
      exfalso; apply hune
      rw [← (hpick i).2 u hu, ← (hpick j).2 u hu, hij]
  exact Nat.le_trans hle_act hlen_act

/-! ## Section 2: Theorem 2 — `QParity_n` & `QPrefixParity_n` Exponential Lower Bounds -/

/-- Interpret a binary word `x` as a `QAssign` via `OracleCircuit.lookup x`. -/
def wordToQAssign (x : OracleCircuit.Word) : QAssign :=
  fun i => OracleCircuit.lookup x i

private theorem map_wordToQAssign_take {n : Nat} {x : OracleCircuit.Word}
    (hx : x ∈ wordsOfLen n) : ∀ m ≤ n, (List.range m).map (wordToQAssign x) = x.take m := by
  have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
      have hm_lt : m < x.length := by omega
      rw [List.range_succ, List.map_append, List.map_singleton, ih (by omega), List.take_add_one]
      simp only [wordToQAssign, OracleCircuit.lookup, List.getElem?_eq_getElem hm_lt,
        Option.getD_some, Option.toList_some]

/-- Mapping `wordToQAssign x` across `List.range n` reconstructs `x ∈ wordsOfLen n`. -/
theorem map_wordToQAssign_full {n : Nat} {x : OracleCircuit.Word}
    (hx : x ∈ wordsOfLen n) : (List.range n).map (wordToQAssign x) = x := by
  rw [map_wordToQAssign_take hx n (Nat.le_refl n),
    List.take_of_length_le (Nat.le_of_eq ((mem_wordsOfLen_iff n x).mp hx))]

/-- Two binary clauses enforcing `a v2 = a v1`. -/
def eqGateClauses (v1 v2 : Nat) : List QClause :=
  [[⟨v1, false⟩, ⟨v2, true⟩], [⟨v1, true⟩, ⟨v2, false⟩]]

/-- Two binary clauses enforcing `a v2 = !a v1`. -/
def neqGateClauses (v1 v2 : Nat) : List QClause :=
  [[⟨v1, true⟩, ⟨v2, true⟩], [⟨v1, false⟩, ⟨v2, false⟩]]

/-- Four ternary clauses enforcing `a curT = xor (a prevT) (a curX)`. -/
def xorGateClauses (prevT curX curT : Nat) : List QClause :=
  [ [⟨prevT, true⟩, ⟨curX, true⟩, ⟨curT, false⟩],
    [⟨prevT, true⟩, ⟨curX, false⟩, ⟨curT, true⟩],
    [⟨prevT, false⟩, ⟨curX, true⟩, ⟨curT, true⟩],
    [⟨prevT, false⟩, ⟨curX, false⟩, ⟨curT, false⟩] ]

/-- Running prefix-parity Tseitin clauses over `baseT .. baseT + (n - 1)` from inputs `0 .. n - 1`. -/
def xorChainClauses (baseT n : Nat) : List QClause :=
  if n == 0 then []
  else eqGateClauses 0 baseT ++
    (List.range (n - 1)).flatMap fun k => xorGateClauses (baseT + k) (k + 1) (baseT + k + 1)

/-- Matrix evaluation distributes across `++` via `&&`. -/
theorem evalMatrix_append (m₁ m₂ : List QClause) (a : QAssign) :
    evalMatrix (m₁ ++ m₂) a = (evalMatrix m₁ a && evalMatrix m₂ a) :=
  List.all_append

private theorem evalMatrix_eqGateClauses (v1 v2 : Nat) (a : QAssign) :
    evalMatrix (eqGateClauses v1 v2) a = true ↔ a v2 = a v1 := by
  simp only [evalMatrix, eqGateClauses, QClause.eval, QLit.eval,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
  cases a v1 <;> cases a v2 <;> decide

private theorem evalMatrix_neqGateClauses (v1 v2 : Nat) (a : QAssign) :
    evalMatrix (neqGateClauses v1 v2) a = true ↔ a v2 = !a v1 := by
  simp only [evalMatrix, neqGateClauses, QClause.eval, QLit.eval,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
  cases a v1 <;> cases a v2 <;> decide

private theorem evalMatrix_xorGateClauses (prevT curX curT : Nat) (a : QAssign) :
    evalMatrix (xorGateClauses prevT curX curT) a = true ↔ a curT = xor (a prevT) (a curX) := by
  simp only [evalMatrix, xorGateClauses, QClause.eval, QLit.eval,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
  cases a prevT <;> cases a curX <;> cases a curT <;> decide

/-- `evalMatrix (xs.flatMap f) a = true` holds iff `evalMatrix (f x) a = true` for all `x ∈ xs`. -/
theorem evalMatrix_flatMap_eq_true {α : Type} {xs : List α} {f : α → List QClause}
    {a : QAssign} :
    evalMatrix (xs.flatMap f) a = true ↔ ∀ x ∈ xs, evalMatrix (f x) a = true := by
  simp only [evalMatrix, List.all_flatMap, List.all_eq_true]

private theorem parityWord_range_succ (a : QAssign) (k : Nat) :
    parityWord ((List.range (k + 1)).map a) =
      xor (parityWord ((List.range k).map a)) (a k) := by
  rw [List.range_succ, List.map_append, List.map_singleton, parityWord_append,
    parityWord_cons, parityWord_nil, Bool.xor_false]

private theorem evalMatrix_xorChainClauses {baseT n : Nat} (hn : 1 ≤ n) (a : QAssign) :
    evalMatrix (xorChainClauses baseT n) a = true ↔
      ∀ m < n, a (baseT + m) = parityWord ((List.range (m + 1)).map a) := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [xorChainClauses, hn0, Bool.false_eq_true, ↓reduceIte, evalMatrix_append,
    Bool.and_eq_true, evalMatrix_eqGateClauses, evalMatrix_flatMap_eq_true, List.mem_range,
    evalMatrix_xorGateClauses]
  constructor
  · rintro ⟨h0, hstep⟩ m hm
    induction m with
    | zero =>
        rw [Nat.add_zero, h0, List.range_one, List.map_singleton,
          parityWord_cons, parityWord_nil, Bool.xor_false]
    | succ k ih =>
        rw [show baseT + (k + 1) = baseT + k + 1 from by omega,
          hstep k (by omega), ih (by omega), ← parityWord_range_succ a (k + 1)]
  · intro hall
    refine ⟨?_, fun k hk => ?_⟩
    · have h := hall 0 hn
      rwa [Nat.add_zero, List.range_one, List.map_singleton,
        parityWord_cons, parityWord_nil, Bool.xor_false] at h
    · have hk1 := hall (k + 1) (by omega)
      have hk0 := hall k (by omega)
      rw [show baseT + (k + 1) = baseT + k + 1 from by omega,
        parityWord_range_succ a (k + 1), ← hk0] at hk1
      exact hk1

/-- Quantifier prefix `∃ 0..n-1 ∀ n ∃ n+1..2n` of `qparityPCNF n`. -/
def qparityPrefix (n : Nat) : Prefix :=
  embedExistentialPrefix n ++ (.univ, n) :: (List.range n).map fun i => (.exist, n + 1 + i)

/-- Matrix of `qparityPCNF n`: running XOR Tseitin definitions `t_0..t_{n-1}` and `t_{n-1} ↔ ¬z`. -/
def qparityMatrix (n : Nat) : List QClause :=
  if n == 0 then [[⟨0, true⟩], [⟨0, false⟩]]
  else xorChainClauses (n + 1) n ++ neqGateClauses n (n + 1 + (n - 1))

private theorem nodup_range_local_nat (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
      rw [List.range_succ]
      refine List.nodup_append.mpr ⟨ih, List.nodup_singleton k, fun a ha b hb heq => ?_⟩
      obtain rfl := List.mem_singleton.mp hb; subst heq
      exact Nat.lt_irrefl a (List.mem_range.mp ha)

/-- **Beyersdorff–Chew–Janota (2015) `QParity_n` PCNF:**
Variables `0 .. n - 1` (`∃ x_i`), `n` (`∀ z`), and `n + 1 .. 2 * n` (`∃ t_i`), encoding
`t_i = x_0 ⊕ ⋯ ⊕ x_i` and `t_{n-1} ≠ z`. -/
def qparityPCNF (n : Nat) : PCNF where
  qprefix := qparityPrefix n
  matrix := qparityMatrix n
  wf_prefix := by
    have hvars : (qparityPrefix n).map Prod.snd =
        List.range n ++ (n :: (List.range n).map (n + 1 + ·)) := by
      simp only [qparityPrefix, embedExistentialPrefix, List.map_append, List.map_cons, List.map_map]
      exact congrArg₂ (· ++ ·) (List.map_id'' (fun _ => rfl) _) (congrArg (n :: ·) rfl)
    rw [hvars]
    have hnd1 := nodup_range_local_nat n
    have hnd2 : ((List.range n).map (n + 1 + ·)).Nodup :=
      nodup_map_of_inj hnd1 fun a b h => by omega
    refine List.nodup_append.mpr ⟨hnd1, List.nodup_cons.mpr ⟨?_, hnd2⟩, ?_⟩
    · intro hm; obtain ⟨i, _, hi⟩ := List.mem_map.mp hm; omega
    · intro a ha b hb heq
      have ha_lt := List.mem_range.mp ha
      rcases List.mem_cons.mp hb with rfl | hb_map
      · omega
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb_map; omega
  wf_matrix := by
    intro c hc l hl
    have hmem_var : ∀ v ≤ 2 * n, v ∈ (qparityPrefix n).map Prod.snd := by
      intro v hv
      simp only [qparityPrefix, List.map_append, List.map_cons, List.map_map]
      rw [show (embedExistentialPrefix n).map Prod.snd = List.range n from
        prefixVars_embedExistentialPrefix n]
      by_cases hlt : v < n
      · exact List.mem_append_left _ (List.mem_range.mpr hlt)
      · apply List.mem_append_right
        by_cases heq : v = n
        · subst heq; exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v - (n + 1), List.mem_range.mpr (by omega), ?_⟩)
          dsimp only [Function.comp_def]; omega
    apply hmem_var
    dsimp only [qparityMatrix] at hc
    cases hn0 : (n == 0)
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hc
      have hn : 1 ≤ n := by cases n with | zero => cases hn0 | succ k => omega
      rcases List.mem_append.mp hc with hchain | hneq
      · simp only [xorChainClauses, hn0, Bool.false_eq_true, ↓reduceIte] at hchain
        rcases List.mem_append.mp hchain with heq0 | hrest
        · simp only [eqGateClauses, List.mem_cons, List.not_mem_nil, or_false] at heq0
          rcases heq0 with rfl | rfl <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
             rcases hl with rfl | rfl <;> dsimp only <;> omega)
        · obtain ⟨k, hk_r, hk_c⟩ := List.mem_flatMap.mp hrest
          have hk_lt := List.mem_range.mp hk_r
          simp only [xorGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hk_c
          rcases hk_c with rfl | rfl | rfl | rfl <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
             rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega)
      · simp only [neqGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hneq
        rcases hneq with rfl | rfl <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
           rcases hl with rfl | rfl <;> dsimp only <;> omega)
    · have hnz : n = 0 := eq_of_beq hn0; subst hnz
      change c ∈ [[⟨0, true⟩], [⟨0, false⟩]] at hc
      rcases List.mem_cons.mp hc with rfl | hc2
      · obtain rfl := List.mem_singleton.mp hl; dsimp only; omega
      · obtain rfl := List.mem_singleton.mp hc2
        obtain rfl := List.mem_singleton.mp hl; dsimp only; omega

private theorem qparity_quantOf_vars (n : Nat) :
    (∀ i < n, quantOf (qparityPrefix n) i = some .exist ∧ levelOf (qparityPrefix n) i = i) ∧
    (quantOf (qparityPrefix n) n = some .univ ∧ levelOf (qparityPrefix n) n = n) ∧
    (∀ i < n, quantOf (qparityPrefix n) (n + 1 + i) = some .exist ∧
      n < levelOf (qparityPrefix n) (n + 1 + i)) := by
  have hPX : prefixVars (embedExistentialPrefix n) = List.range n := prefixVars_embedExistentialPrefix n
  have hlenX : (embedExistentialPrefix n).length = n := by simp [embedExistentialPrefix]
  have hq_emb : ∀ i < n, quantOf (embedExistentialPrefix n) i = some .exist ∧
      levelOf (embedExistentialPrefix n) i = i := by
    intro i hi
    clear * - hi
    induction n with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ k ih =>
        have hexp : embedExistentialPrefix (k + 1) = embedExistentialPrefix k ++ [(.exist, k)] := by
          simp only [embedExistentialPrefix, List.range_succ, List.map_append, List.map_singleton]
        rw [hexp]
        by_cases hik : i < k
        · have hin : i ∈ prefixVars (embedExistentialPrefix k) := by
            rw [prefixVars_embedExistentialPrefix]; exact List.mem_range.mpr hik
          rw [quantOf_append_left hin, levelOf_append_left hin]; exact ih hik
        · have hieq : i = k := by omega
          subst hieq
          have hnin : i ∉ prefixVars (embedExistentialPrefix i) := by
            rw [prefixVars_embedExistentialPrefix]; intro hm; exact Nat.lt_irrefl i (List.mem_range.mp hm)
          rw [quantOf_append_right hnin, levelOf_append_right hnin]
          simp only [embedExistentialPrefix, List.length_map, List.length_range, quantOf, levelOf,
            ↓reduceIte, Nat.add_zero, and_self]
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
  · have hin : i ∈ prefixVars (embedExistentialPrefix n) := by rw [hPX]; exact List.mem_range.mpr hi
    dsimp only [qparityPrefix]
    rw [quantOf_append_left hin, levelOf_append_left hin]
    exact hq_emb i hi
  · have hnin : n ∉ prefixVars (embedExistentialPrefix n) := by
      rw [hPX]; intro hm; exact Nat.lt_irrefl n (List.mem_range.mp hm)
    dsimp only [qparityPrefix]
    rw [quantOf_append_right hnin, levelOf_append_right hnin, hlenX]
    simp only [quantOf, levelOf, ↓reduceIte, Nat.add_zero, and_self]
  · have hnin : n + 1 + i ∉ prefixVars (embedExistentialPrefix n) := by
      rw [hPX]; intro hm; have := List.mem_range.mp hm; omega
    dsimp only [qparityPrefix]
    rw [quantOf_append_right hnin, levelOf_append_right hnin, hlenX]
    have hne : n + 1 + i ≠ n := by omega
    simp only [quantOf, levelOf, hne, ↓reduceIte]
    have hmap_eq : (List.range n).map (fun j => (Quant.exist, n + 1 + j)) =
        ((List.range n).map (n + 1 + ·)).map (Quant.exist, ·) := by
      simp only [List.map_map, Function.comp_def]
    refine ⟨?_, by omega⟩
    rw [hmap_eq]
    exact quantOf_map_const .exist _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- Canonical winning universal countermodel strategy `z ↦ parityWord (x_0 .. x_{n-1})` for `qparityPCNF n`. -/
def qparityStrategy (n : Nat) : UnivStrategy (qparityPCNF n) where
  resp := fun _ e => if n == 0 then false else parityWord ((List.range n).map e)
  respects_prefix := by
    intro u hu a₁ a₂ hag
    dsimp only [qparityPCNF] at hu hag
    cases hn0 : (n == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨hqX, hqZ, hqT⟩ := qparity_quantOf_vars n
      have huz : u = n := by
        have hmem : u ∈ (qparityPrefix n).map Prod.snd := mem_vars_of_quantOf_eq_some hu
        simp only [qparityPrefix, List.map_append, List.map_cons, List.map_map] at hmem
        rw [show (embedExistentialPrefix n).map Prod.snd = List.range n from
          prefixVars_embedExistentialPrefix n] at hmem
        rcases List.mem_append.mp hmem with hx | hrest
        · rw [(hqX u (List.mem_range.mp hx)).1] at hu; cases hu
        · rcases List.mem_cons.mp hrest with rfl | ht
          · rfl
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
            dsimp only [Function.comp_def] at hu
            rw [(hqT j (List.mem_range.mp hj)).1] at hu; cases hu
      subst huz
      congr 1
      refine List.map_congr_left fun i hi => ?_
      have hi_lt := List.mem_range.mp hi
      exact hag i (hqX i hi_lt).1 (by rw [(hqX i hi_lt).2, hqZ.2]; exact hi_lt)
    · simp only [↓reduceIte]

/-- `qparityPCNF n` is false for every `n : Nat` (`qparityStrategy n` falsifies `qparityPCNF n`). -/
theorem qparity_false (n : Nat) : evalPCNF (qparityPCNF n) = false := by
  refine (evalPCNF_eq_false_iff_exists_strategy (qparityPCNF n)).mpr ⟨qparityStrategy n, fun e => ?_⟩
  have ⟨hqX, hqZ, hqT⟩ := qparity_quantOf_vars n
  cases n with
  | zero =>
      dsimp only [qparityPCNF, qparityMatrix, evalMatrix]
      cases (qparityStrategy 0).playAssign e 0 <;> rfl
  | succ k =>
      let m := k + 1
      have hm : 1 ≤ m := Nat.succ_pos k
      cases hev : evalMatrix (qparityPCNF m).matrix ((qparityStrategy m).playAssign e) with
      | false => rfl
      | true =>
          exfalso
          have hm0 : (m == 0) = false := rfl
          have hmat_eq : (qparityPCNF m).matrix = qparityMatrix m := rfl
          rw [hmat_eq] at hev
          dsimp only [qparityMatrix] at hev
          simp only [hm0, Bool.false_eq_true, ↓reduceIte, evalMatrix_append, Bool.and_eq_true,
            evalMatrix_xorChainClauses hm, evalMatrix_neqGateClauses] at hev
          let A := (qparityStrategy m).playAssign e
          have hlast := hev.1 (m - 1) (by omega)
          have hA_X : (List.range m).map ((qparityStrategy m).playAssign e) = (List.range m).map e := by
            refine List.map_congr_left fun i hi => ?_
            dsimp only [UnivStrategy.playAssign, qparityPCNF]
            rw [(hqX i (List.mem_range.mp hi)).1]
            rfl
          have hA_Z : A m = parityWord ((List.range m).map e) := by
            dsimp only [A, UnivStrategy.playAssign, qparityPCNF]
            rw [hqZ.1]
            simp only [beq_self_eq_true, ↓reduceIte, qparityStrategy, hm0, Bool.false_eq_true]
          rw [show m - 1 + 1 = m from by omega, hA_X] at hlast
          dsimp only [A] at hA_Z
          have hneq := hev.2
          rw [hlast, hA_Z] at hneq
          cases hb : parityWord ((List.range m).map e) <;> rw [hb] at hneq <;> cases hneq

/-- **Uniqueness of the `QParity_n` Winning Universal Strategy (`[propext, Quot.sound]`):**
For `1 ≤ n`, every winning universal strategy `S : UnivStrategy (qparityPCNF n)` must compute
`S.resp n (wordToQAssign x) = parityWord x` on all `n`-bit inputs `x ∈ wordsOfLen n`. -/
theorem qparity_unique_winning_strategy {n : Nat} (hn : 1 ≤ n)
    (S : UnivStrategy (qparityPCNF n)) (hfals : S.falsifies) :
    ∀ x ∈ wordsOfLen n, S.resp n (wordToQAssign x) = parityWord x := by
  intro x hx
  have ⟨hqX, hqZ, hqT⟩ := qparity_quantOf_vars n
  let e₀ : QAssign := fun v =>
    if v < n then OracleCircuit.lookup x v
    else parityWord ((List.range (v - (n + 1) + 1)).map (wordToQAssign x))
  have hresp_eq : S.resp n e₀ = S.resp n (wordToQAssign x) := by
    apply S.respects_prefix n hqZ.1
    intro v hv_ex hv_lt
    dsimp only [qparityPCNF] at hv_ex hv_lt
    have hv_n : v < n := by
      have hmem : v ∈ (qparityPrefix n).map Prod.snd := mem_vars_of_quantOf_eq_some hv_ex
      simp only [qparityPrefix, List.map_append, List.map_cons, List.map_map] at hmem
      rw [show (embedExistentialPrefix n).map Prod.snd = List.range n from
        prefixVars_embedExistentialPrefix n] at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_range.mp h1
      · rcases List.mem_cons.mp h2 with rfl | ht
        · omega
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
          dsimp only [Function.comp_def] at hv_lt
          have := (hqT j (List.mem_range.mp hj)).2
          have hz := hqZ.2
          omega
    dsimp only [e₀, wordToQAssign]; simp only [hv_n, ↓reduceIte]
  cases heq : (S.resp n (wordToQAssign x) == parityWord x) with
  | true => exact eq_of_beq heq
  | false =>
      exfalso
      have hnot : parityWord x = !S.resp n (wordToQAssign x) := by
        cases hb1 : S.resp n (wordToQAssign x) <;> cases hb2 : parityWord x <;>
          rw [hb1, hb2] at heq <;> first | rfl | cases heq
      have hsat : evalMatrix (qparityPCNF n).matrix (S.playAssign e₀) = true := by
        have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
        have hmat_eq : (qparityPCNF n).matrix = qparityMatrix n := rfl
        rw [hmat_eq]
        dsimp only [qparityMatrix]
        simp only [hn0, Bool.false_eq_true, ↓reduceIte, evalMatrix_append, Bool.and_eq_true,
          evalMatrix_xorChainClauses hn, evalMatrix_neqGateClauses]
        have hplay_X : ∀ j < n, S.playAssign e₀ j = wordToQAssign x j := by
          intro j hj
          dsimp only [UnivStrategy.playAssign, qparityPCNF]
          rw [(hqX j hj).1]
          simp only [show (some Quant.exist == some Quant.univ) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, e₀, hj, wordToQAssign]
        have hplay_T : ∀ m < n, S.playAssign e₀ (n + 1 + m) =
            parityWord ((List.range (m + 1)).map (wordToQAssign x)) := by
          intro m hm
          dsimp only [UnivStrategy.playAssign, qparityPCNF]
          rw [(hqT m hm).1]
          simp only [show (some Quant.exist == some Quant.univ) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, e₀, show ¬(n + 1 + m < n) from by omega,
            show n + 1 + m - (n + 1) = m from by omega]
        refine ⟨fun m hm => ?_, ?_⟩
        · rw [hplay_T m hm]
          congr 1
          exact (List.map_congr_left fun j hj => hplay_X j (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hm)).symm
        · rw [hplay_T (n - 1) (by omega), show n - 1 + 1 = n from by omega,
            map_wordToQAssign_full hx]
          have hplay_Z : S.playAssign e₀ n = S.resp n (wordToQAssign x) := by
            dsimp only [UnivStrategy.playAssign, qparityPCNF]
            rw [hqZ.1]; simp only [beq_self_eq_true, ↓reduceIte, hresp_eq]
          rw [hplay_Z, hnot]
      rw [hfals e₀] at hsat; cases hsat

/-- **Theorem 2A — Unconditional Exponential Lower Bound for `Q-Res` on `QParity_n`:**
Combines `qres_extracts_ac0_strategy` (`depth ≤ 3`, size `≤ 2n + 2|π| + 2`) with
`qparity_unique_winning_strategy` and `AC0ParityLowerBound.parity_ac0_lower_bound`:
whenever `1 ≤ n`, `1 ≤ ℓ`, and `16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1`, every `Q-Res` refutation `π`
of `qparityPCNF n` satisfies `3 ^ ℓ ≤ 4 * (2 * n + 2 * π.size + 2)` (`π.size = 2^{Ω(n^{1/6})}`). -/
theorem qres_qparity_exp_lower_bound {n ℓ : Nat} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hdeg : 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1)
    (π : QResProof (qparityPCNF n)) :
    3 ^ ℓ ≤ 4 * (2 * n + 2 * π.size + 2) := by
  obtain ⟨hfals, hwf, hvc, hdepth, hsz, heval⟩ :=
    qres_extracts_ac0_strategy (Φ := qparityPCNF n) (n := n) (zVar := n)
      (rest := (List.range n).map fun i => (.exist, n + 1 + i)) rfl π
  let C := decisionListToAC0 (extractQResDecisionList n n π)
  have hcomp : ∀ x ∈ wordsOfLen n, C.eval x = parityWord x := by
    intro x hx
    rw [← heval x (wordToQAssign x) (fun _ _ => rfl)]
    exact qparity_unique_winning_strategy hn (extractQResStrategy π) hfals x hx
  have hdegC : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 := by
    have hp : (2 * ℓ) ^ C.depth ≤ (2 * ℓ) ^ 3 :=
      Nat.pow_le_pow_right (by omega) hdepth
    have h1 : (2 * ℓ) ^ C.depth + 1 ≤ (2 * ℓ) ^ 3 + 1 := by omega
    have h2 : ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ ((2 * ℓ) ^ 3 + 1) ^ 2 := by
      simp only [Nat.pow_two]; exact Nat.mul_le_mul h1 h1
    omega
  have hlb := parity_ac0_lower_bound n ℓ hℓ C hwf hvc hcomp hdegC
  dsimp only [C] at hlb
  omega

/-- **Super-Polynomial `Q-Res` Lower Bound on `QParity_n`:**
No family of `Q-Res` refutations of `qparityPCNF n` has polynomial size `≤ A * (n + 2) ^ k`. -/
theorem qres_qparity_superpoly_lower_bound (A k : Nat)
    (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)) :
    ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k) := by
  intro hpoly
  let C (n : Nat) : AC0Circuit :=
    match n with
    | 0 => { varCount := 0, gates := [.const false], output := 0 }
    | m + 1 => decisionListToAC0 (extractQResDecisionList (m + 1) (m + 1) (π (m + 1) (Nat.succ_pos m)))
  have hwf : ∀ n, (C n).WellFormed := by
    intro n; cases n with
    | zero =>
        refine ⟨Nat.zero_lt_one, fun i => ?_⟩
        rcases i with ⟨iv, hi⟩
        have hiv : iv = 0 := by change iv < 1 at hi; omega
        subst hiv; rfl
    | succ m => exact (decisionListToAC0_spec _).1
  have hvc : ∀ n, (C n).varCount = n := by
    intro n; cases n <;> rfl
  have hdepth : ∀ n, (C n).depth ≤ 3 := by
    intro n; cases n with
    | zero => exact Nat.zero_le 3
    | succ m => exact (decisionListToAC0_spec _).2.2.1
  have hsize : ∀ n, (C n).gates.length ≤ (2 * A + 2) * (n + 2) ^ (k + 1) := by
    intro n; cases n with
    | zero =>
        change 1 ≤ (2 * A + 2) * 2 ^ (k + 1)
        have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        exact Nat.le_trans hpos (Nat.le_mul_of_pos_left _ (by omega))
    | succ m =>
        let N := m + 1
        obtain ⟨_, _, _, _, hsz, _⟩ :=
          qres_extracts_ac0_strategy (Φ := qparityPCNF N) (n := N) (zVar := N)
            (rest := (List.range N).map fun i => (.exist, N + 1 + i)) rfl (π N (Nat.succ_pos m))
        have hp := hpoly N (Nat.succ_pos m)
        have h2A : 2 * (π N (Nat.succ_pos m)).size ≤ 2 * A * (N + 2) ^ k := by
          have := Nat.mul_le_mul_left 2 hp; rwa [← Nat.mul_assoc] at this
        have hpow_ge1 : 1 ≤ (N + 2) ^ k := Nat.pow_pos (by omega)
        have hlin : 2 * N + 2 ≤ 2 * (N + 2) := by omega
        calc
          (C N).gates.length ≤ 2 * N + 2 * (π N (Nat.succ_pos m)).size + 2 := hsz
          _ ≤ 2 * (N + 2) * (N + 2) ^ k + 2 * A * (N + 2) ^ (k + 1) := by
                have h1 : 2 * N + 2 ≤ 2 * (N + 2) * (N + 2) ^ k :=
                  Nat.le_trans hlin (Nat.le_mul_of_pos_right _ hpow_ge1)
                have h2 : 2 * A * (N + 2) ^ k ≤ 2 * A * (N + 2) ^ (k + 1) := by
                  rw [Nat.pow_succ]
                  exact Nat.mul_le_mul_left (2 * A) (Nat.le_mul_of_pos_right _ (by omega))
                omega
          _ ≤ 2 * (N + 2) ^ (k + 1) + 2 * A * (N + 2) ^ (k + 1) := by
                have h3 : 2 * (N + 2) * (N + 2) ^ k = 2 * (N + 2) ^ (k + 1) := by
                  rw [Nat.pow_succ, Nat.mul_comm ((N + 2) ^ k) (N + 2), ← Nat.mul_assoc]
                omega
          _ = (2 * A + 2) * (N + 2) ^ (k + 1) := by rw [Nat.add_comm, ← Nat.add_mul]
  apply parity_not_in_AC0 3 (2 * A + 2) (k + 1) C hwf hvc hdepth hsize
  intro n x hx
  cases n with
  | zero =>
      obtain rfl : x = [] := (mem_wordsOfLen_iff 0 x).mp hx |> List.eq_nil_of_length_eq_zero
      rfl
  | succ m =>
      let N := m + 1
      obtain ⟨hfals, _, _, _, _, heval⟩ :=
        qres_extracts_ac0_strategy (Φ := qparityPCNF N) (n := N) (zVar := N)
          (rest := (List.range N).map fun i => (.exist, N + 1 + i)) rfl (π N (Nat.succ_pos m))
      rw [← heval x (wordToQAssign x) (fun _ _ => rfl)]
      exact qparity_unique_winning_strategy (Nat.succ_pos m) _ hfals x hx

/-! ### Explicit `O(n)` `∀Exp+Res` Refutation of `qparityPCNF n` -/

/-- Annotated variable table of length `3 * n` for `qparityPCNF n`:
`x_i^{[]}` (`0 .. n-1`), `t_i^{[z=0]}` (`n .. 2n-1`), and `t_i^{[z=1]}` (`2n .. 3n-1`). -/
def qparityAnnVars (n : Nat) : List AnnVar :=
  (List.range n).map (fun i => ⟨i, []⟩) ++
  (List.range n).map (fun i => ⟨n + 1 + i, [(n, false)]⟩) ++
  (List.range n).map (fun i => ⟨n + 1 + i, [(n, true)]⟩)

/-- Full universal expansion table of `qparityMatrix n` across `z = false` and `z = true`. -/
def qparityInsts (n : Nat) : List (QClause × List (Nat × Bool)) :=
  (qparityMatrix n).map (·, [(n, false)]) ++ (qparityMatrix n).map (·, [(n, true)])

private theorem indexOfAnnVar?_of_nodup_getElem {annVars : List AnnVar} (hnd : annVars.Nodup)
    (k : Fin annVars.length) : indexOfAnnVar? annVars (annVars[k.val]'k.isLt) = some k := by
  rcases k with ⟨i, hi⟩
  induction annVars generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons w ws ih =>
      obtain ⟨hw_nin, hws_nd⟩ := List.nodup_cons.mp hnd
      cases i with
      | zero => simp only [List.getElem_cons_zero, indexOfAnnVar?, ↓reduceIte]
      | succ i' =>
          have hi' : i' < ws.length := Nat.lt_of_succ_lt_succ hi
          have hne : w ≠ ws[i']'hi' := fun heq => hw_nin (heq ▸ List.getElem_mem hi')
          simp only [List.getElem_cons_succ, indexOfAnnVar?, hne, ↓reduceIte,
            ih hws_nd i' hi', Option.map_some]

private theorem qparityAnnVars_nodup (n : Nat) : (qparityAnnVars n).Nodup := by
  have hr := nodup_range_local_nat n
  have h1 : ((List.range n).map (fun i => (⟨i, []⟩ : AnnVar))).Nodup :=
    nodup_map_of_inj hr fun a b h => congrArg AnnVar.var h
  have h2 : ((List.range n).map (fun i => (⟨n + 1 + i, [(n, false)]⟩ : AnnVar))).Nodup :=
    nodup_map_of_inj hr fun a b h => by have hv := congrArg AnnVar.var h; dsimp only at hv; omega
  have h3 : ((List.range n).map (fun i => (⟨n + 1 + i, [(n, true)]⟩ : AnnVar))).Nodup :=
    nodup_map_of_inj hr fun a b h => by have hv := congrArg AnnVar.var h; dsimp only at hv; omega
  have h12 : ((List.range n).map (fun i => (⟨i, []⟩ : AnnVar)) ++
      (List.range n).map (fun i => (⟨n + 1 + i, [(n, false)]⟩ : AnnVar))).Nodup := by
    refine List.nodup_append.mpr ⟨h1, h2, fun a ha b hb heq => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    cases congrArg AnnVar.annot heq
  refine List.nodup_append.mpr ⟨h12, h3, fun a ha b hb heq => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  rcases List.mem_append.mp ha with ha1 | ha2
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha1; cases congrArg AnnVar.annot heq
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha2; cases congrArg AnnVar.annot heq

private def qpVarX (n i : Nat) (hi : i < n) : Fin (qparityAnnVars n).length :=
  ⟨i, by simp only [qparityAnnVars, List.length_append, List.length_map, List.length_range]; omega⟩

private def qpVarT (n : Nat) (b : Bool) (i : Nat) (hi : i < n) : Fin (qparityAnnVars n).length :=
  ⟨(if b then 2 * n else n) + i,
    by cases b <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, qparityAnnVars, List.length_append,
        List.length_map, List.length_range]; omega)⟩

private theorem qparity_precUnivVars (n v : Nat) :
    precUnivVars (qparityPrefix n) v =
      if decide (n < levelOf (qparityPrefix n) v) then [n] else [] := by
  have ⟨_, hqZ, _⟩ := qparity_quantOf_vars n
  let p := fun q : Quant × Nat =>
    (q.1 == Quant.univ) && decide (levelOf (qparityPrefix n) q.2 < levelOf (qparityPrefix n) v)
  have hf_nil : ∀ (xs : List Nat) (g : Nat → Nat),
      ((xs.map fun j => (Quant.exist, g j)).filter p) = [] := by
    intro xs g; induction xs with
    | nil => rfl
    | cons _ tl ih =>
        simp only [List.map_cons, List.filter_cons, p,
          show (Quant.exist == Quant.univ) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih
  change ((qparityPrefix n).filter p).map Prod.snd = _
  have hpre : qparityPrefix n =
      (List.range n).map (fun j => (Quant.exist, j)) ++
        (Quant.univ, n) :: (List.range n).map (fun j => (Quant.exist, n + 1 + j)) := rfl
  conv_lhs =>
    rw [hpre, List.filter_append, hf_nil (List.range n) (fun j => j), List.nil_append,
      List.filter_cons, hf_nil (List.range n) (n + 1 + ·)]
  dsimp only [p]
  simp only [hqZ.2, beq_self_eq_true, Bool.true_and]
  cases decide (n < levelOf (qparityPrefix n) v) <;> rfl

private theorem qparity_indexOf_X {n i : Nat} (hi : i < n) (uMap : List (Nat × Bool)) :
    indexOfAnnVar? (qparityAnnVars n) (annotOf (qparityPrefix n) i uMap) = some (qpVarX n i hi) := by
  have ⟨hqX, _, _⟩ := qparity_quantOf_vars n
  have hnot : ¬(n < levelOf (qparityPrefix n) i) := by rw [(hqX i hi).2]; omega
  have hann : annotOf (qparityPrefix n) i uMap = ⟨i, []⟩ := by
    simp only [annotOf, qparity_precUnivVars, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, List.map_nil]
  let ann := qparityAnnVars n
  have hget? : ann[i]? = some ⟨i, []⟩ := by
    dsimp only [ann, qparityAnnVars]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; exact hi),
      List.getElem?_map, List.getElem?_range hi, Option.map_some]
  have hget : ann[(qpVarX n i hi).val] = ⟨i, []⟩ :=
    Option.some.inj ((List.getElem?_eq_getElem (qpVarX n i hi).isLt).symm.trans hget?)
  rw [hann, ← hget]
  exact indexOfAnnVar?_of_nodup_getElem (qparityAnnVars_nodup n) (qpVarX n i hi)

private theorem qparity_indexOf_T {n i : Nat} (hi : i < n) (b : Bool) :
    indexOfAnnVar? (qparityAnnVars n) (annotOf (qparityPrefix n) (n + 1 + i) [(n, b)]) =
      some (qpVarT n b i hi) := by
  have ⟨_, _, hqT⟩ := qparity_quantOf_vars n
  have hlt : n < levelOf (qparityPrefix n) (n + 1 + i) := (hqT i hi).2
  have hann : annotOf (qparityPrefix n) (n + 1 + i) [(n, b)] = ⟨n + 1 + i, [(n, b)]⟩ := by
    simp only [annotOf, qparity_precUnivVars, decide_eq_true hlt, ↓reduceIte, List.map_singleton,
      lookupUAssign, List.find?, beq_self_eq_true]
  let ann := qparityAnnVars n
  have hget : ann[(qpVarT n b i hi).val] = ⟨n + 1 + i, [(n, b)]⟩ := by
    dsimp only [ann, qparityAnnVars, qpVarT]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
        List.getElem_map]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem_range]
    · simp only [↓reduceIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_map]
      have hsub : 2 * n + i - ((List.range n).length + (List.range n).length) = i := by simp; omega
      simp only [List.length_append, List.length_map, hsub, List.getElem_range]
  rw [hann, ← hget]
  exact indexOfAnnVar?_of_nodup_getElem (qparityAnnVars_nodup n) (qpVarT n b i hi)

private theorem dagStepsValid_append {m : Nat} {F : PigeonholeTreeResolution.CNF m}
    {prev : List (PigeonholeTreeResolution.Clause m)} {s₁ s₂ : List (DAGResStep m)}
    (h1 : dagStepsValid F prev s₁ = true)
    (h2 : dagStepsValid F (prev ++ s₁.map DAGResStep.clause) s₂ = true) :
    dagStepsValid F prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h2
  | cons s ss ih =>
      simp only [dagStepsValid, Bool.and_eq_true, List.cons_append] at h1 ⊢
      refine ⟨h1.1, ih h1.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2

private theorem dagResolve_valid_of_mem {m : Nat} {F : PigeonholeTreeResolution.CNF m}
    {prev : List (PigeonholeTreeResolution.Clause m)}
    {v : Fin m} {iL iR : Nat} {cL cR c : PigeonholeTreeResolution.Clause m}
    (hL : prev[iL]? = some cL) (hR : prev[iR]? = some cR)
    (hvL : (⟨v, true⟩ : PigeonholeTreeResolution.Lit m) ∈ cL)
    (hvR : (⟨v, false⟩ : PigeonholeTreeResolution.Lit m) ∈ cR)
    (hsL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c) :
    (DAGResStep.resolve v iL iR c).isValid F prev = true := by
  simp only [DAGResStep.isValid, hL, hR, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true]
  exact ⟨⟨⟨hvL, hvR⟩, hsL⟩, hsR⟩

private def qpLayerSteps (n k : Nat) (hk : k + 1 < n) (L iPos iNeg : Nat) :
    List (DAGResStep (qparityAnnVars n).length) :=
  let X := qpVarX n (k + 1) (by omega)
  let A0 := qpVarT n false k (by omega)
  let A1 := qpVarT n true k (by omega)
  let B0 := qpVarT n false (k + 1) hk
  let B1 := qpVarT n true (k + 1) hk
  [ .axiomClause [⟨A0, true⟩, ⟨X, true⟩, ⟨B0, false⟩],    -- L + 0: c0_00
    .axiomClause [⟨A0, true⟩, ⟨X, false⟩, ⟨B0, true⟩],    -- L + 1: c0_01
    .axiomClause [⟨A0, false⟩, ⟨X, true⟩, ⟨B0, true⟩],    -- L + 2: c0_10
    .axiomClause [⟨A0, false⟩, ⟨X, false⟩, ⟨B0, false⟩],  -- L + 3: c0_11
    .axiomClause [⟨A1, true⟩, ⟨X, true⟩, ⟨B1, false⟩],    -- L + 4: c1_00
    .axiomClause [⟨A1, true⟩, ⟨X, false⟩, ⟨B1, true⟩],    -- L + 5: c1_01
    .axiomClause [⟨A1, false⟩, ⟨X, true⟩, ⟨B1, true⟩],    -- L + 6: c1_10
    .axiomClause [⟨A1, false⟩, ⟨X, false⟩, ⟨B1, false⟩],  -- L + 7: c1_11
    .resolve A1 (L + 5) iNeg [⟨A0, true⟩, ⟨X, false⟩, ⟨B1, true⟩],    -- L + 8: d1
    .resolve A0 (L + 8) (L + 3) [⟨X, false⟩, ⟨B0, false⟩, ⟨B1, true⟩], -- L + 9: e_negX
    .resolve A1 iPos (L + 6) [⟨A0, false⟩, ⟨X, true⟩, ⟨B1, true⟩],     -- L + 10: d2
    .resolve A0 (L + 0) (L + 10) [⟨X, true⟩, ⟨B0, false⟩, ⟨B1, true⟩], -- L + 11: e_posX
    .resolve X (L + 11) (L + 9) [⟨B0, false⟩, ⟨B1, true⟩],             -- L + 12: [¬B0, B1]
    .resolve A1 (L + 4) iNeg [⟨A0, true⟩, ⟨X, true⟩, ⟨B1, false⟩],     -- L + 13: f1
    .resolve A0 (L + 13) (L + 2) [⟨X, true⟩, ⟨B0, true⟩, ⟨B1, false⟩], -- L + 14: g_posX
    .resolve A1 iPos (L + 7) [⟨A0, false⟩, ⟨X, false⟩, ⟨B1, false⟩],   -- L + 15: f2
    .resolve A0 (L + 1) (L + 15) [⟨X, false⟩, ⟨B0, true⟩, ⟨B1, false⟩], -- L + 16: g_negX
    .resolve X (L + 14) (L + 16) [⟨B0, true⟩, ⟨B1, false⟩] ]           -- L + 17: [B0, ¬B1]

private theorem mem_qparityInsts (n : Nat) {c : QClause} (hc : c ∈ qparityMatrix n) (b : Bool) :
    (c, [(n, b)]) ∈ qparityInsts n := by
  dsimp only [qparityInsts]
  cases b
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

private theorem expand_xor_clause {n k : Nat} (hk : k + 1 < n) (b : Bool)
    (sA sX sB : Bool)
    (hc : [⟨n + 1 + k, sA⟩, ⟨k + 1, sX⟩, ⟨n + 1 + k + 1, sB⟩] ∈
      xorGateClauses (n + 1 + k) (k + 1) (n + 1 + k + 1)) :
    [⟨qpVarT n b k (by omega), sA⟩, ⟨qpVarX n (k + 1) hk, sX⟩, ⟨qpVarT n b (k + 1) hk, sB⟩] ∈
      expandedCNF (qparityPCNF n) (qparityAnnVars n) (qparityInsts n) := by
  have ⟨hqX, _, hqT⟩ := qparity_quantOf_vars n
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  have hc_mat : [⟨n + 1 + k, sA⟩, ⟨k + 1, sX⟩, ⟨n + 1 + k + 1, sB⟩] ∈ qparityMatrix n := by
    simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte]
    apply List.mem_append_left
    simp only [xorChainClauses, hn0, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), hc⟩)
  refine List.mem_filterMap.mpr ⟨(_, [(n, b)]), mem_qparityInsts n hc_mat b, ?_⟩
  have hqa : quantOf (qparityPrefix n) (n + 1 + k) = some .exist := (hqT k (by omega)).1
  have hqx : quantOf (qparityPrefix n) (k + 1) = some .exist := (hqX (k + 1) hk).1
  have hqb : quantOf (qparityPrefix n) (n + 1 + (k + 1)) = some .exist := (hqT (k + 1) hk).1
  have hadd : n + 1 + k + 1 = n + 1 + (k + 1) := by omega
  dsimp only [expandAxiom, qparityPCNF]
  rw [hadd]
  have huf : univLitsFalsified (qparityPrefix n)
      [⟨n + 1 + k, sA⟩, ⟨k + 1, sX⟩, ⟨n + 1 + (k + 1), sB⟩] [(n, b)] = true := by
    simp only [univLitsFalsified, List.all_cons, List.all_nil, hqa, hqx, hqb,
      show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
  have hcm_eq : [⟨n + 1 + k, sA⟩, ⟨k + 1, sX⟩, ⟨n + 1 + (k + 1), sB⟩] ∈ qparityMatrix n := hadd ▸ hc_mat
  simp only [decide_eq_true hcm_eq, huf, Bool.and_self, ↓reduceIte, expandExistLits,
    hqa, hqx, hqb, beq_self_eq_true, qparity_indexOf_T (n := n) (i := k) (by omega) b,
    qparity_indexOf_X hk, qparity_indexOf_T (n := n) (i := k + 1) hk b]

private theorem qparity_base_steps {n : Nat} (hn : 1 ≤ n) :
    let F := expandedCNF (qparityPCNF n) (qparityAnnVars n) (qparityInsts n)
    ∃ steps : List (DAGResStep (qparityAnnVars n).length),
      let cls := steps.map DAGResStep.clause
      dagStepsValid F [] steps = true ∧
      steps.length = 6 ∧
      cls[4]? = some [⟨qpVarT n false 0 hn, false⟩, ⟨qpVarT n true 0 hn, true⟩] ∧
      cls[5]? = some [⟨qpVarT n false 0 hn, true⟩, ⟨qpVarT n true 0 hn, false⟩] := by
  intro F
  have ⟨hqX, _, hqT⟩ := qparity_quantOf_vars n
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  let X0 := qpVarX n 0 hn
  let T0_0 := qpVarT n false 0 hn
  let T1_0 := qpVarT n true 0 hn
  have hbase_mem : ∀ (b : Bool) (sX sT : Bool),
      [⟨0, sX⟩, ⟨n + 1, sT⟩] ∈ eqGateClauses 0 (n + 1) →
      [⟨X0, sX⟩, ⟨qpVarT n b 0 hn, sT⟩] ∈ F := by
    intro b sX sT heq
    have hc_mat : [⟨0, sX⟩, ⟨n + 1, sT⟩] ∈ qparityMatrix n := by
      simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte]
      apply List.mem_append_left
      simp only [xorChainClauses, hn0, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_left _ heq
    refine List.mem_filterMap.mpr ⟨(_, [(n, b)]), mem_qparityInsts n hc_mat b, ?_⟩
    have hq0 := (hqX 0 hn).1
    have hqt0 : quantOf (qparityPrefix n) (n + 1) = some .exist := by
      simpa only [Nat.add_zero] using (hqT 0 hn).1
    have huf : univLitsFalsified (qparityPrefix n) [⟨0, sX⟩, ⟨n + 1, sT⟩] [(n, b)] = true := by
      simp only [univLitsFalsified, List.all_cons, List.all_nil, hq0, hqt0,
        show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
    have hidxT : indexOfAnnVar? (qparityAnnVars n) (annotOf (qparityPrefix n) (n + 1) [(n, b)]) =
        some (qpVarT n b 0 hn) := by simpa only [Nat.add_zero] using qparity_indexOf_T (i := 0) hn b
    dsimp only [expandAxiom, qparityPCNF]
    simp only [decide_eq_true hc_mat, huf, Bool.and_self, ↓reduceIte, expandExistLits,
      hq0, hqt0, beq_self_eq_true, qparity_indexOf_X hn, hidxT, X0]
  let baseSteps : List (DAGResStep (qparityAnnVars n).length) :=
    [ .axiomClause [⟨X0, false⟩, ⟨T0_0, true⟩],
      .axiomClause [⟨X0, true⟩, ⟨T0_0, false⟩],
      .axiomClause [⟨X0, false⟩, ⟨T1_0, true⟩],
      .axiomClause [⟨X0, true⟩, ⟨T1_0, false⟩],
      .resolve X0 1 2 [⟨T0_0, false⟩, ⟨T1_0, true⟩],
      .resolve X0 3 0 [⟨T0_0, true⟩, ⟨T1_0, false⟩] ]
  refine ⟨baseSteps, ?_, rfl, rfl, rfl⟩
  have hm0 := hbase_mem false false true (by simp [eqGateClauses])
  have hm1 := hbase_mem false true false (by simp [eqGateClauses])
  have hm2 := hbase_mem true false true (by simp [eqGateClauses])
  have hm3 := hbase_mem true true false (by simp [eqGateClauses])
  dsimp only [baseSteps, dagStepsValid, DAGResStep.clause, T0_0, T1_0]
  simp only [List.nil_append, List.cons_append, Bool.and_eq_true]
  refine ⟨decide_eq_true hm0, decide_eq_true hm1, decide_eq_true hm2, decide_eq_true hm3, ?_, ?_, trivial⟩
  · exact dagResolve_valid_of_mem rfl rfl List.mem_cons_self List.mem_cons_self
      (fun lt hm => (List.mem_cons.mp hm).elim Or.inl
        fun h2 => Or.inr (List.mem_singleton.mp h2 ▸ List.mem_cons_self))
      (fun lt hm => (List.mem_cons.mp hm).elim Or.inl
        fun h2 => Or.inr (List.mem_singleton.mp h2 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  · exact dagResolve_valid_of_mem rfl rfl List.mem_cons_self List.mem_cons_self
      (fun lt hm => (List.mem_cons.mp hm).elim Or.inl
        fun h2 => Or.inr (List.mem_singleton.mp h2 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      (fun lt hm => (List.mem_cons.mp hm).elim Or.inl
        fun h2 => Or.inr (List.mem_singleton.mp h2 ▸ List.mem_cons_self))

private theorem qparity_chain_steps {n : Nat} (hn : 1 ≤ n) :
    let F := expandedCNF (qparityPCNF n) (qparityAnnVars n) (qparityInsts n)
    ∀ m (hm : m < n),
      ∃ (steps : List (DAGResStep (qparityAnnVars n).length)) (iPos iNeg : Nat),
        let cls := steps.map DAGResStep.clause
        dagStepsValid F [] steps = true ∧
        steps.length = 6 + 18 * m ∧
        cls[iPos]? = some [⟨qpVarT n false m hm, false⟩, ⟨qpVarT n true m hm, true⟩] ∧
        cls[iNeg]? = some [⟨qpVarT n false m hm, true⟩, ⟨qpVarT n true m hm, false⟩] := by
  intro F m
  induction m with
  | zero =>
      intro _
      obtain ⟨bs, hv, hl, hp, hng⟩ := qparity_base_steps hn
      exact ⟨bs, 4, 5, hv, hl, hp, hng⟩
  | succ k ih =>
      intro hk
      obtain ⟨prevS, iPos, iNeg, hprevV, hprevL, hPos, hNeg⟩ := ih (by omega)
      let prevCls := prevS.map DAGResStep.clause
      let L := prevCls.length
      let lay := qpLayerSteps n k hk L iPos iNeg
      have hlay_valid : dagStepsValid F prevCls lay = true := by
        have ha0 := expand_xor_clause hk false true true false (by simp [xorGateClauses])
        have ha1 := expand_xor_clause hk false true false true (by simp [xorGateClauses])
        have ha2 := expand_xor_clause hk false false true true (by simp [xorGateClauses])
        have ha3 := expand_xor_clause hk false false false false (by simp [xorGateClauses])
        have ha4 := expand_xor_clause hk true true true false (by simp [xorGateClauses])
        have ha5 := expand_xor_clause hk true true false true (by simp [xorGateClauses])
        have ha6 := expand_xor_clause hk true false true true (by simp [xorGateClauses])
        have ha7 := expand_xor_clause hk true false false false (by simp [xorGateClauses])
        have hiPos_lt : iPos < prevCls.length := (List.getElem?_eq_some_iff.mp hPos).1
        have hiNeg_lt : iNeg < prevCls.length := (List.getElem?_eq_some_iff.mp hNeg).1
        have hs_12 : ∀ {m : Nat} (a b c d : PigeonholeTreeResolution.Lit m),
            ∀ lt ∈ [a, b, c], lt = a ∨ lt ∈ [b, c, d] := fun a b c d lt h =>
          (List.mem_cons.mp h).elim Or.inl fun h2 =>
            (List.mem_cons.mp h2).elim (fun hlt => hlt ▸ Or.inr List.mem_cons_self) fun h3 =>
              Or.inr (List.mem_singleton.mp h3 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hs_13 : ∀ {m : Nat} (a b c d : PigeonholeTreeResolution.Lit m),
            ∀ lt ∈ [a, b, c], lt = a ∨ lt ∈ [b, d, c] := fun a b c d lt h =>
          (List.mem_cons.mp h).elim Or.inl fun h2 =>
            (List.mem_cons.mp h2).elim (fun hlt => hlt ▸ Or.inr List.mem_cons_self) fun h3 =>
              Or.inr (List.mem_singleton.mp h3 ▸
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hs_23 : ∀ {m : Nat} (a b c d : PigeonholeTreeResolution.Lit m),
            ∀ lt ∈ [a, b, c], lt = a ∨ lt ∈ [d, b, c] := fun a b c d lt h =>
          (List.mem_cons.mp h).elim Or.inl fun h2 =>
            (List.mem_cons.mp h2).elim (fun hlt => hlt ▸ Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
              fun h3 => Or.inr (List.mem_singleton.mp h3 ▸
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hs_bin : ∀ {m : Nat} (a b c d : PigeonholeTreeResolution.Lit m),
            ∀ lt ∈ [a, b], lt = b ∨ lt ∈ [a, c, d] := fun a b c d lt h =>
          (List.mem_cons.mp h).elim (fun hlt => hlt ▸ Or.inr List.mem_cons_self) fun h2 =>
            Or.inl (List.mem_singleton.mp h2)
        have hs_mrg : ∀ {m : Nat} (a b c : PigeonholeTreeResolution.Lit m),
            ∀ lt ∈ [a, b, c], lt = a ∨ lt ∈ [b, c] := fun a b c lt h =>
          (List.mem_cons.mp h).elim Or.inl Or.inr
        have hoff : ∀ (tl : List (PigeonholeTreeResolution.Clause (qparityAnnVars n).length)) (j : Nat),
            (let a := prevCls ++ tl; a[prevCls.length + j]?) = tl[j]? := fun tl j => by
          dsimp only; rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        have hposG : ∀ tl, (let a := prevCls ++ tl; a[iPos]?) = some _ := fun tl => by
          dsimp only; rw [List.getElem?_append_left hiPos_lt, hPos]
        have hnegG : ∀ tl, (let a := prevCls ++ tl; a[iNeg]?) = some _ := fun tl => by
          dsimp only; rw [List.getElem?_append_left hiNeg_lt, hNeg]
        dsimp only [lay, qpLayerSteps, dagStepsValid, DAGResStep.clause, L]
        simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
        refine ⟨decide_eq_true ha0, decide_eq_true ha1, decide_eq_true ha2, decide_eq_true ha3,
          decide_eq_true ha4, decide_eq_true ha5, decide_eq_true ha6, decide_eq_true ha7,
          dagResolve_valid_of_mem (hoff _ 5) (hnegG _) List.mem_cons_self
            (List.mem_cons_of_mem _ List.mem_cons_self) (hs_23 _ _ _ _) (hs_bin _ _ _ _),
          dagResolve_valid_of_mem (hoff _ 8) (hoff _ 3) List.mem_cons_self List.mem_cons_self
            (hs_13 _ _ _ _) (hs_12 _ _ _ _),
          dagResolve_valid_of_mem (hposG _) (hoff _ 6) (List.mem_cons_of_mem _ List.mem_cons_self)
            List.mem_cons_self (hs_bin _ _ _ _) (hs_23 _ _ _ _),
          dagResolve_valid_of_mem (hoff _ 0) (hoff _ 10) List.mem_cons_self List.mem_cons_self
            (hs_12 _ _ _ _) (hs_13 _ _ _ _),
          dagResolve_valid_of_mem (hoff _ 11) (hoff _ 9) List.mem_cons_self List.mem_cons_self
            (hs_mrg _ _ _) (hs_mrg _ _ _),
          dagResolve_valid_of_mem (hoff _ 4) (hnegG _) List.mem_cons_self
            (List.mem_cons_of_mem _ List.mem_cons_self) (hs_23 _ _ _ _) (hs_bin _ _ _ _),
          dagResolve_valid_of_mem (hoff _ 13) (hoff _ 2) List.mem_cons_self List.mem_cons_self
            (hs_13 _ _ _ _) (hs_12 _ _ _ _),
          dagResolve_valid_of_mem (hposG _) (hoff _ 7) (List.mem_cons_of_mem _ List.mem_cons_self)
            List.mem_cons_self (hs_bin _ _ _ _) (hs_23 _ _ _ _),
          dagResolve_valid_of_mem (hoff _ 1) (hoff _ 15) List.mem_cons_self List.mem_cons_self
            (hs_12 _ _ _ _) (hs_13 _ _ _ _),
          dagResolve_valid_of_mem (hoff _ 14) (hoff _ 16) List.mem_cons_self List.mem_cons_self
            (hs_mrg _ _ _) (hs_mrg _ _ _),
          trivial⟩
      refine ⟨prevS ++ lay, L + 12, L + 17,
        dagStepsValid_append (by simpa [prevCls] using hprevV) hlay_valid,
        by simp only [List.length_append, hprevL, lay, qpLayerSteps, List.length_cons, List.length_nil]; omega,
        ?_, ?_⟩
      · rw [List.map_append, List.getElem?_append_right (Nat.le_add_right L 12), Nat.add_sub_cancel_left]; rfl
      · rw [List.map_append, List.getElem?_append_right (Nat.le_add_right L 17), Nat.add_sub_cancel_left]; rfl

/-- **Polynomial `O(n)` `∀Exp+Res` Refutation of `qparityPCNF n`:**
For every `1 ≤ n`, `qparityPCNF n` has an explicit `ForallExpResProof` of size `≤ 18 * n + 4`
(demonstrating `Q-Res ≰_p ∀Exp+Res` when combined with `qres_qparity_superpoly_lower_bound`). -/
theorem forallExpRes_qparity_poly_refutation {n : Nat} (hn : 1 ≤ n) :
    ∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4 := by
  let F := expandedCNF (qparityPCNF n) (qparityAnnVars n) (qparityInsts n)
  have ⟨_, hqZ, hqT⟩ := qparity_quantOf_vars n
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  have hlast_lt : n - 1 < n := by omega
  obtain ⟨chainS, iPosLast, _, hchainV, hchainL, hPosLast, _⟩ := qparity_chain_steps hn (n - 1) hlast_lt
  let TL0 := qpVarT n false (n - 1) hlast_lt
  let TL1 := qpVarT n true (n - 1) hlast_lt
  have hout0 : [⟨TL0, true⟩] ∈ F := by
    have hc_mat : [⟨n, true⟩, ⟨n + 1 + (n - 1), true⟩] ∈ qparityMatrix n := by
      simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_right _ (by simp [neqGateClauses])
    refine List.mem_filterMap.mpr ⟨(_, [(n, false)]), mem_qparityInsts n hc_mat false, ?_⟩
    have hqtl := (hqT (n - 1) hlast_lt).1
    have huf : univLitsFalsified (qparityPrefix n) [⟨n, true⟩, ⟨n + 1 + (n - 1), true⟩] [(n, false)] = true := by
      simp only [univLitsFalsified, List.all_cons, List.all_nil, hqZ.1, hqtl, beq_self_eq_true,
        show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        lookupUAssign, List.find?]
      rfl
    have hidx0 := qparity_indexOf_T (n := n) (i := n - 1) hlast_lt false
    dsimp only [expandAxiom, qparityPCNF]
    simp only [decide_eq_true hc_mat, huf, Bool.and_self, ↓reduceIte, expandExistLits, hqZ.1, hqtl,
      show (some Quant.univ == some Quant.exist) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, hidx0, TL0]
  have hout1 : [⟨TL1, false⟩] ∈ F := by
    have hc_mat : [⟨n, false⟩, ⟨n + 1 + (n - 1), false⟩] ∈ qparityMatrix n := by
      simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_right _ (by simp [neqGateClauses])
    refine List.mem_filterMap.mpr ⟨(_, [(n, true)]), mem_qparityInsts n hc_mat true, ?_⟩
    have hqtl := (hqT (n - 1) hlast_lt).1
    have huf : univLitsFalsified (qparityPrefix n) [⟨n, false⟩, ⟨n + 1 + (n - 1), false⟩] [(n, true)] = true := by
      simp only [univLitsFalsified, List.all_cons, List.all_nil, hqZ.1, hqtl, beq_self_eq_true,
        show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        lookupUAssign, List.find?]
      rfl
    have hidx1 := qparity_indexOf_T (n := n) (i := n - 1) hlast_lt true
    dsimp only [expandAxiom, qparityPCNF]
    simp only [decide_eq_true hc_mat, huf, Bool.and_self, ↓reduceIte, expandExistLits, hqZ.1, hqtl,
      show (some Quant.univ == some Quant.exist) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, hidx1, TL1]
  let chainCls := chainS.map DAGResStep.clause
  let M := chainCls.length
  have hiPosLast_lt : iPosLast < M := (List.getElem?_eq_some_iff.mp hPosLast).1
  let endSteps : List (DAGResStep (qparityAnnVars n).length) :=
    [ .axiomClause [⟨TL0, true⟩],
      .axiomClause [⟨TL1, false⟩],
      .resolve TL0 M iPosLast [⟨TL1, true⟩],
      .resolve TL1 (M + 2) (M + 1) [] ]
  have hendV : dagStepsValid F chainCls endSteps = true := by
    dsimp only [endSteps, dagStepsValid, DAGResStep.clause]
    simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
    refine ⟨decide_eq_true hout0, decide_eq_true hout1, ?_, ?_, trivial⟩
    · refine dagResolve_valid_of_mem
        (by rw [List.getElem?_append_right (Nat.le_refl M), Nat.sub_self, List.getElem?_cons_zero])
        (by rw [List.getElem?_append_left hiPosLast_lt, hPosLast])
        List.mem_cons_self List.mem_cons_self
        (fun lt h => Or.inl (List.mem_singleton.mp h))
        (fun lt h => (List.mem_cons.mp h).elim Or.inl
          fun h2 => Or.inr (List.mem_singleton.mp h2 ▸ List.mem_cons_self))
    · refine dagResolve_valid_of_mem
        (by rw [List.getElem?_append_right (Nat.le_add_right M 2), Nat.add_sub_cancel_left]; rfl)
        (by rw [List.getElem?_append_right (Nat.le_add_right M 1), Nat.add_sub_cancel_left]; rfl)
        List.mem_cons_self List.mem_cons_self
        (fun lt h => Or.inl (List.mem_singleton.mp h))
        (fun lt h => Or.inl (List.mem_singleton.mp h))
  let allSteps := chainS ++ endSteps
  have hne : allSteps ≠ [] := by simp [allSteps, endSteps]
  have hlast : (allSteps.getLast hne).clause = [] := by
    simp only [allSteps, endSteps]
    rw [List.getLast_append_of_ne_nil _ (by simp)]
    rfl
  refine ⟨⟨qparityAnnVars n, qparityInsts n,
      ⟨allSteps, dagStepsValid_append (by simpa using hchainV) hendV, hne, hlast⟩⟩, ?_⟩
  simp only [ForallExpResProof.size, DAGResProof.size, allSteps, List.length_append, hchainL,
    endSteps, List.length_cons, List.length_nil]
  omega

/-! ### Multi-Universal `QPrefixParity_n` & `2 ^ n` Lower Bound for `∀Exp+Res` and `Q-Res` -/

/-- Matrix of `qprefixParityPCNF n`: running prefix-parity `t_i = x_0 ⊕ ⋯ ⊕ x_i`, mismatch guards
`s_i → (t_i ≠ z_i)`, and `s_0 ∨ ⋯ ∨ s_{n-1}`. -/
def qprefixParityMatrix (n : Nat) : List QClause :=
  xorChainClauses (2 * n) n ++
  (List.range n).flatMap (fun i =>
    [ [⟨n + i, true⟩, ⟨2 * n + i, true⟩, ⟨3 * n + i, false⟩],
      [⟨n + i, false⟩, ⟨2 * n + i, false⟩, ⟨3 * n + i, false⟩] ]) ++
  [(List.range n).map fun i => ⟨3 * n + i, true⟩]

/-- **Multi-Universal Prefix-Parity `QPrefixParity_n` PCNF:**
`∃ x_0..x_{n-1} ∀ z_0..z_{n-1} ∃ t_0..t_{n-1}, s_0..s_{n-1}` whose unique winning universal
strategy computes `z_i = x_0 ⊕ ⋯ ⊕ x_i` (`z_{n-1} = parityWord x`). -/
def qprefixParityPCNF (n : Nat) : PCNF where
  qprefix :=
    (List.range n).map (Quant.exist, ·) ++
    ((List.range n).map (n + ·)).map (Quant.univ, ·) ++
    ((List.range (2 * n)).map (2 * n + ·)).map (Quant.exist, ·)
  matrix := qprefixParityMatrix n
  wf_prefix := by
    have hr : ∀ a b : Nat, List.range a ++ (List.range b).map (a + ·) = List.range (a + b) := by
      intro a b; induction b with
      | zero => simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero]
      | succ k ih => rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc, ih,
          Nat.add_succ, List.range_succ]
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_id']
    rw [hr n n, show n + n = 2 * n from by omega, hr (2 * n) (2 * n)]
    exact List.nodup_range
  wf_matrix := by
    intro c hc l hl
    have hr : ∀ a b : Nat, List.range a ++ (List.range b).map (a + ·) = List.range (a + b) := by
      intro a b; induction b with
      | zero => simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero]
      | succ k ih => rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc, ih,
          Nat.add_succ, List.range_succ]
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_id']
    rw [hr n n, show n + n = 2 * n from by omega, hr (2 * n) (2 * n),
      show 2 * n + 2 * n = 4 * n from by omega, List.mem_range]
    dsimp only [qprefixParityMatrix] at hc
    rcases List.mem_append.mp hc with h12 | hgoal
    · rcases List.mem_append.mp h12 with hxor | hmis
      · dsimp only [xorChainClauses] at hxor
        cases hn0 : (n == 0)
        · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hxor
          have hn : 1 ≤ n := by cases n with | zero => cases hn0 | succ k => omega
          rcases List.mem_append.mp hxor with heq0 | hrest
          · simp only [eqGateClauses, List.mem_cons, List.not_mem_nil, or_false] at heq0
            rcases heq0 with rfl | rfl <;>
              (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
               rcases hl with rfl | rfl <;> dsimp only <;> omega)
          · obtain ⟨k, hk_r, hk_c⟩ := List.mem_flatMap.mp hrest
            have hk_lt := List.mem_range.mp hk_r
            simp only [xorGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hk_c
            rcases hk_c with rfl | rfl | rfl | rfl <;>
              (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
               rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega)
        · simp only [hn0, ↓reduceIte, List.not_mem_nil] at hxor
      · obtain ⟨i, hi_r, hi_c⟩ := List.mem_flatMap.mp hmis
        have hi_lt := List.mem_range.mp hi_r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
        rcases hi_c with rfl | rfl <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
           rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega)
    · obtain rfl := List.mem_singleton.mp hgoal
      obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hl
      have := List.mem_range.mp hi_r; dsimp only; omega

/-- Canonical `Sigma3Split` of `qprefixParityPCNF n`. -/
def qprefixParitySplit (n : Nat) : Sigma3Split (qprefixParityPCNF n) where
  varsX := List.range n
  varsU := (List.range n).map (n + ·)
  varsT := (List.range (2 * n)).map (2 * n + ·)
  qprefix_eq := rfl

private theorem qprefixParity_sigma3_witness (n : Nat) :
    let sp := qprefixParitySplit n
    let inputs := (wordsOfLen n).map wordToQAssign
    let winU : QAssign → QAssign := fun e u => parityWord ((List.range (u - n + 1)).map e)
    let witT : QAssign → QAssign → QAssign := fun e α v =>
      if v < 3 * n then parityWord ((List.range (v - 2 * n + 1)).map e)
      else !(α (v - 2 * n) == parityWord ((List.range (v - 3 * n + 1)).map e))
    (∀ e ∈ inputs, ∀ α : QAssign, (∃ u ∈ sp.varsU, α u ≠ winU e u) →
      evalMatrix (qprefixParityPCNF n).matrix (combineSigma3 sp.varsU sp.varsT e α (witT e α)) = true) ∧
    (∀ i j : Fin inputs.length, i ≠ j →
      ∃ u ∈ sp.varsU, winU (inputs[i.val]'i.isLt) u ≠ winU (inputs[j.val]'j.isLt) u) := by
  intro sp inputs winU witT
  obtain ⟨hdis_xu, hdis_xt, hdis_ut, _⟩ := sigma3_disjoint sp
  refine ⟨fun e he_in α ⟨u₀, hu₀, hne_u₀⟩ => ?_, fun i j hij_ne => ?_⟩
  · obtain ⟨i₀, hi₀_r, rfl⟩ := List.mem_map.mp hu₀
    have hi₀_lt : i₀ < n := List.mem_range.mp hi₀_r
    have hn : 1 ≤ n := by omega
    let A := combineSigma3 sp.varsU sp.varsT e α (witT e α)
    have hA_X : ∀ i < n, A i = e i := by
      intro i hi
      have hx : i ∈ sp.varsX := List.mem_range.mpr hi
      dsimp only [A, combineSigma3]
      simp only [decide_eq_false (hdis_xu i hx), decide_eq_false (hdis_xt i hx), Bool.false_eq_true, ↓reduceIte]
    have hA_U : ∀ i < n, A (n + i) = α (n + i) := by
      intro i hi
      have hu : n + i ∈ sp.varsU := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      dsimp only [A, combineSigma3]; simp only [decide_eq_true hu, ↓reduceIte]
    have hA_T : ∀ i < n, A (2 * n + i) = parityWord ((List.range (i + 1)).map e) := by
      intro i hi
      have ht : 2 * n + i ∈ sp.varsT := List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
      dsimp only [A, combineSigma3]
      simp only [decide_eq_false (fun hu => hdis_ut _ hu ht), decide_eq_true ht, Bool.false_eq_true, ↓reduceIte]
      dsimp only [witT]
      simp only [show 2 * n + i < 3 * n from by omega, ↓reduceIte, show 2 * n + i - 2 * n = i from by omega]
    have hA_S : ∀ i < n, A (3 * n + i) = !(α (n + i) == parityWord ((List.range (i + 1)).map e)) := by
      intro i hi
      have ht : 3 * n + i ∈ sp.varsT := List.mem_map.mpr ⟨n + i, List.mem_range.mpr (by omega), by omega⟩
      dsimp only [A, combineSigma3]
      simp only [decide_eq_false (fun hu => hdis_ut _ hu ht), decide_eq_true ht, Bool.false_eq_true, ↓reduceIte]
      dsimp only [witT]
      simp only [show ¬(3 * n + i < 3 * n) from by omega, ↓reduceIte,
        show 3 * n + i - 2 * n = n + i from by omega, show 3 * n + i - 3 * n = i from by omega]
    dsimp only [qprefixParityPCNF, qprefixParityMatrix]
    simp only [evalMatrix_append, Bool.and_eq_true, evalMatrix_xorChainClauses hn, evalMatrix_flatMap_eq_true,
      List.mem_range]
    refine ⟨⟨fun m hm => ?_, fun i hi => ?_⟩, ?_⟩
    · dsimp only [A] at hA_T hA_X
      rw [hA_T m hm]
      congr 1
      exact (List.map_congr_left fun j hj => hA_X j (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hm)).symm
    · dsimp only [A] at hA_U hA_T hA_S
      simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hA_U i hi, hA_T i hi, hA_S i hi]
      cases α (n + i) <;> cases parityWord ((List.range (i + 1)).map e) <;> decide
    · dsimp only [evalMatrix]; simp only [List.all_cons, List.all_nil, Bool.and_true]
      refine (QClause.eval_eq_true_iff _ A).mpr ⟨⟨3 * n + i₀, true⟩,
        List.mem_map.mpr ⟨i₀, List.mem_range.mpr hi₀_lt, rfl⟩, ?_⟩
      dsimp only [QLit.eval]
      rw [hA_S i₀ hi₀_lt]
      dsimp only [winU] at hne_u₀
      rw [show n + i₀ - n = i₀ from by omega] at hne_u₀
      cases h1 : α (n + i₀) <;> cases h2 : parityWord ((List.range (i₀ + 1)).map e)
      · exact False.elim (hne_u₀ (h1.trans h2.symm))
      · rfl
      · rfl
      · exact False.elim (hne_u₀ (h1.trans h2.symm))
  · -- Injectivity of prefix parities on `wordsOfLen n`.
    let ws := wordsOfLen n
    have hi_w : i.val < ws.length := by simpa [ws, inputs] using i.isLt
    have hj_w : j.val < ws.length := by simpa [ws, inputs] using j.isLt
    let wi := ws[i.val]'hi_w
    let wj := ws[j.val]'hj_w
    have hwi_mem : wi ∈ wordsOfLen n := List.getElem_mem hi_w
    have hwj_mem : wj ∈ wordsOfLen n := List.getElem_mem hj_w
    have hwi_ne : wi ≠ wj := fun heq => hij_ne (Fin.ext (by
      exact (List.Nodup.getElem_inj_iff (wordsOfLen_nodup n)).mp heq))
    -- If all prefix parities matched, every bit `k < n` would match, forcing `wi = wj`.
    by_cases hdiff : (List.range n).any (fun k =>
        winU (wordToQAssign wi) (n + k) != winU (wordToQAssign wj) (n + k)) = true
    · obtain ⟨k, hk_r, hk_neq⟩ := List.any_eq_true.mp hdiff
      refine ⟨n + k, List.mem_map.mpr ⟨k, hk_r, rfl⟩, ?_⟩
      simp only [inputs, List.getElem_map]
      intro heq
      dsimp only [wi, wj] at hk_neq
      rw [heq, bne_self_eq_false] at hk_neq; cases hk_neq
    · exfalso; apply hwi_ne
      have hall_eq : ∀ k < n, parityWord ((List.range (k + 1)).map (wordToQAssign wi)) =
          parityWord ((List.range (k + 1)).map (wordToQAssign wj)) := by
        intro k hk
        cases hb : (winU (wordToQAssign wi) (n + k) != winU (wordToQAssign wj) (n + k))
        · dsimp only [winU] at hb
          rw [show n + k - n = k from by omega] at hb
          cases h1 : parityWord ((List.range (k + 1)).map (wordToQAssign wi)) <;>
            cases h2 : parityWord ((List.range (k + 1)).map (wordToQAssign wj)) <;>
            rw [h1, h2] at hb <;> first | rfl | cases hb
        · exact False.elim (hdiff (List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, hb⟩))
      have hbit_eq : ∀ k < n, wordToQAssign wi k = wordToQAssign wj k := by
        intro k hk
        cases k with
        | zero =>
            have h0 := hall_eq 0 hk
            simpa only [Nat.zero_add, List.range_one, List.map_singleton, parityWord_cons,
              parityWord_nil, Bool.xor_false] using h0
        | succ m =>
            have hm1 := hall_eq (m + 1) hk
            have hm0 := hall_eq m (by omega)
            rw [parityWord_range_succ (wordToQAssign wi) (m + 1),
              parityWord_range_succ (wordToQAssign wj) (m + 1), hm0] at hm1
            cases hp : parityWord ((List.range (m + 1)).map (wordToQAssign wj)) <;>
              cases hb1 : wordToQAssign wi (m + 1) <;> cases hb2 : wordToQAssign wj (m + 1) <;>
              rw [hp, hb1, hb2] at hm1 <;> first | rfl | cases hm1
      rw [← map_wordToQAssign_full hwi_mem, ← map_wordToQAssign_full hwj_mem]
      exact List.map_congr_left fun k hk => hbit_eq k (List.mem_range.mp hk)

/-- `qprefixParityPCNF n` is false for every `n : Nat`. -/
theorem qprefixParity_false (n : Nat) : evalPCNF (qprefixParityPCNF n) = false := by
  have ⟨_, hqX, hqU, _, huniv_in_U⟩ := sigma3_var_props (qprefixParitySplit n)
  let S : UnivStrategy (qprefixParityPCNF n) := {
    resp := fun u e => if n == 0 then false else parityWord ((List.range (u - n + 1)).map e)
    respects_prefix := by
      intro u hu a₁ a₂ hag
      cases hn0 : (n == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp (huniv_in_U u hu)
        have hi_lt := List.mem_range.mp hi_r
        rw [show n + i - n = i from by omega]
        congr 1
        refine List.map_congr_left fun j hj => ?_
        have hj_lt : j < n := Nat.lt_of_lt_of_le (List.mem_range.mp hj) hi_lt
        have hj_in : j ∈ (qprefixParitySplit n).varsX := List.mem_range.mpr hj_lt
        apply hag j (hqX j hj_in)
        let PX := (List.range n).map (Quant.exist, ·)
        have hPX : prefixVars PX = List.range n := prefixVars_map_const .exist _
        have hnin : n + i ∉ prefixVars PX := by rw [hPX]; intro hm; have := List.mem_range.mp hm; omega
        have hin : j ∈ prefixVars PX := by rw [hPX]; exact List.mem_range.mpr hj_lt
        dsimp only [qprefixParityPCNF]
        rw [List.append_assoc, levelOf_append_left hin, levelOf_append_right hnin]
        have hlt_len : levelOf PX j < PX.length := levelOf_lt_length_iff_mem_vars.mpr hin
        omega
      · simp only [↓reduceIte]
  }
  refine (evalPCNF_eq_false_iff_exists_strategy (qprefixParityPCNF n)).mpr ⟨S, fun e => ?_⟩
  by_cases hn : 1 ≤ n
  · cases hev : evalMatrix (qprefixParityPCNF n).matrix (S.playAssign e) with
    | false => rfl
    | true =>
        exfalso
        have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
        have hmat_eq : (qprefixParityPCNF n).matrix = qprefixParityMatrix n := rfl
        rw [hmat_eq] at hev
        dsimp only [qprefixParityMatrix] at hev
        rw [evalMatrix_append, evalMatrix_append, Bool.and_eq_true, Bool.and_eq_true] at hev
        obtain ⟨⟨hxor0, hmis0⟩, hgoal⟩ := hev
        have hxor := (evalMatrix_xorChainClauses hn (S.playAssign e)).mp hxor0
        have hmis : ∀ i < n, evalMatrix
            [ [⟨n + i, true⟩, ⟨2 * n + i, true⟩, ⟨3 * n + i, false⟩],
              [⟨n + i, false⟩, ⟨2 * n + i, false⟩, ⟨3 * n + i, false⟩] ] (S.playAssign e) = true :=
          fun i hi => evalMatrix_flatMap_eq_true.mp hmis0 i (List.mem_range.mpr hi)
        have hA_X : ∀ i < n, S.playAssign e i = e i := by
          intro i hi
          dsimp only [UnivStrategy.playAssign]
          rw [hqX i (List.mem_range.mpr hi)]; rfl
        have hA_S_false : ∀ i < n, S.playAssign e (3 * n + i) = false := by
          intro i hi
          have ht_eq := hxor i hi
          have hmap_eq : (List.range (i + 1)).map (S.playAssign e) = (List.range (i + 1)).map e :=
            List.map_congr_left fun j hj => hA_X j (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hi)
          rw [hmap_eq] at ht_eq
          have hu_eq : S.playAssign e (n + i) = parityWord ((List.range (i + 1)).map e) := by
            have hu_in : n + i ∈ (qprefixParitySplit n).varsU :=
              List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
            dsimp only [UnivStrategy.playAssign]
            rw [(hqU (n + i) hu_in).1]
            simp only [beq_self_eq_true, ↓reduceIte, S, hn0, Bool.false_eq_true,
              show n + i - n = i from by omega]
          have hm_i := hmis i hi
          simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
            List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, ht_eq, hu_eq] at hm_i
          cases hbS : S.playAssign e (3 * n + i) <;>
            cases hp : parityWord ((List.range (i + 1)).map e) <;>
            rw [hbS, hp] at hm_i <;> first | rfl | cases hm_i
        dsimp only [evalMatrix] at hgoal
        simp only [List.all_cons, List.all_nil, Bool.and_true] at hgoal
        obtain ⟨l, hl, hl_ev⟩ := (QClause.eval_eq_true_iff _ (S.playAssign e)).mp hgoal
        obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hl
        dsimp only [QLit.eval] at hl_ev
        rw [hA_S_false i (List.mem_range.mp hi_r)] at hl_ev; cases hl_ev
  · have hnz : n = 0 := by omega
    subst hnz; rfl

/-- **Theorem 2B — Unconditional `2 ^ n` Lower Bound for `∀Exp+Res` on `QPrefixParity_n`:**
Every general DAG `ForallExpResProof (qprefixParityPCNF n)` requires at least `2 ^ n` steps. -/
theorem forallExpRes_qparity_exp_lower_bound (n : Nat)
    (π : ForallExpResProof (qprefixParityPCNF n)) : 2 ^ n ≤ π.size := by
  obtain ⟨hwit, hdist⟩ := qprefixParity_sigma3_witness n
  have hlb := forallExpRes_sigma3_capacity_lower_bound (qprefixParitySplit n)
    ((wordsOfLen n).map wordToQAssign) _ _ hwit hdist π
  simpa only [List.length_map, wordsOfLen_length] using hlb

/-- **Unconditional `2 ^ n` Lower Bound for `Q-Res` on `QPrefixParity_n`:**
Every `QResProof (qprefixParityPCNF n)` requires at least `2 ^ n` steps. -/
theorem qres_qprefixParity_exp_lower_bound (n : Nat)
    (π : QResProof (qprefixParityPCNF n)) : 2 ^ n ≤ π.size := by
  obtain ⟨hwit, hdist⟩ := qprefixParity_sigma3_witness n
  have hlb := qres_sigma3_capacity_lower_bound (qprefixParitySplit n)
    ((wordsOfLen n).map wordToQAssign) _ _ hwit hdist π
  simpa only [List.length_map, wordsOfLen_length] using hlb


end PNP.QBFStrategyLowerBounds
