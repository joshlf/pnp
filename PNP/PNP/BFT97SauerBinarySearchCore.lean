/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFT97SixHypothesesAndSauerCore

/-!
# Compositional Clocked Execution, Sinz Counters, and Weight-Guided Binary Search for BFT (1997)

This module provides the compositional execution combinators, polynomial `OracleCNF` encoding
bounds, exact Sinz sequential-counter and selector-gated subset-satisfiability theorems, and
logarithmic weight-guided binary search convergence proofs supporting the forward implication web
of Harry Buhrman, Lance Fortnow, and Leen Torenvliet, *"Six Hypotheses in Search of a Theorem"*
(*Proceedings of the Twelfth Annual IEEE Conference on Computational Complexity (CCC '97)*,
pp. 2–12, `doi:10.1109/ccc.1997.612295`).

## Contents

1. **Compositional Execution Combinators and Polynomial/Logarithmic Bounds (`Section 1`):**
   Output-length bounds, determinism, budget-additive stepping lemmas for all `OracleProg`
   constructors (`prim`, `seq`, `pair`, `ite`, `mapList`), `runAdaptiveNP` length/append
   invariants, and polynomial size bounds on encoded `OracleCNF` constructions (`substVar`,
   `censusCNF`, `subsetSatCNF`).
2. **Exactness of Sinz Sequential Counters and Selector-Gated Subset-SAT (`Section 2`):**
   Well-formedness, soundness, and completeness of `censusCNF` and `subsetSatCNF`, together with
   the weight-uniqueness theorem showing that restricting candidates to exact Hamming weight `w*`
   turns subset-satisfiability into exact membership testing for the true satisfiability vector.
3. **Sauer–Shelah Pushforward and Weight-Guided Binary Search Convergence (`Section 3`):**
   No-duplication of `increasingTuples`, exactness of `lookupExclTable`, slicing lemmas for
   `sliceByLens`, and logarithmic convergence of `replayRange` and `replayCands`.
-/

set_option autoImplicit false

namespace PNP.BFT97SauerBinarySearchCore

open scoped BigOperators
open PNP.BFT97SixHypothesesAndSauerCore

/-! ## Section 1: Compositional Execution Combinators and Polynomial/Logarithmic Bounds -/

/-- Every halting `OracleProg` execution produces an output whose length is bounded by the
initial fuel budget. -/
theorem OracleProg.run_output_length_le (p : OracleProg) (A : Oracle) (x : Word) (fuel : Nat)
    (r : RunOut) (h : p.run A x fuel = some r) :
    r.output.length ≤ fuel := by
  induction p generalizing x fuel r with
  | prim op =>
      simp only [OracleProg.run] at h
      split at h
      · rename_i hle; simp only [Option.some.injEq] at h; subst h; dsimp only; unfold primCost at hle; omega
      · cases h
  | oracleQuery =>
      simp only [OracleProg.run] at h
      split at h
      · rename_i hle; simp only [Option.some.injEq] at h; subst h; simp only [List.length_singleton]; omega
      · cases h
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [OracleProg.run] at h
      cases h1 : p₁.run A x fuel with
      | none => rw [h1] at h; cases h
      | some r1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : p₂.run A r1.output r1.remFuel with
          | none => rw [h2] at h; cases h
          | some r2 =>
              rw [h2] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h; dsimp only
              exact le_trans (ih₂ r1.output r1.remFuel r2 h2) (p₁.run_bounds A x fuel r1 h1).1
  | pair p₁ p₂ ih₁ ih₂ =>
      simp only [OracleProg.run] at h
      cases h1 : p₁.run A x fuel with
      | none => rw [h1] at h; cases h
      | some r1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : p₂.run A x r1.remFuel with
          | none => rw [h2] at h; cases h
          | some r2 =>
              rw [h2] at h; dsimp only at h
              split at h
              · rename_i hcost; simp only [Option.some.injEq] at h; subst h
                have h1b := (p₁.run_bounds A x fuel r1 h1).1
                have h2b := (p₂.run_bounds A x r1.remFuel r2 h2).1
                dsimp only; omega
              · cases h
  | ite c t f ihc iht ihf =>
      simp only [OracleProg.run] at h
      cases hc : c.run A x fuel with
      | none => rw [hc] at h; cases h
      | some rc =>
          rw [hc] at h; dsimp only at h
          have hcb := (c.run_bounds A x fuel rc hc).1
          split at h
          · cases hb : t.run A x rc.remFuel with
            | none => rw [hb] at h; cases h
            | some rb =>
                rw [hb] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h; dsimp only
                exact le_trans (iht x rc.remFuel rb hb) hcb
          · cases hb : f.run A x rc.remFuel with
            | none => rw [hb] at h; cases h
            | some rb =>
                rw [hb] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h; dsimp only
                exact le_trans (ihf x rc.remFuel rb hb) hcb
  | mapList body ih =>
      simp only [OracleProg.run] at h
      split at h
      · rename_i hov
        cases hlist : runList (fun w fl => body.run A w fl) (decodeWordList x)
            (fuel - (x.length + 1)) with
        | none => rw [hlist] at h; cases h
        | some p =>
            rw [hlist] at h; dsimp only at h; rcases p with ⟨outs, rem, qs⟩
            have hrem : rem ≤ fuel - (x.length + 1) := by
              have haux : ∀ (ws : List Word) (fl : Nat) (os : List Word) (rm : Nat) (q : List Word),
                  runList (fun w f => body.run A w f) ws fl = some (os, rm, q) → rm ≤ fl := by
                intro ws; induction ws with
                | nil =>
                    intro fl os rm q hr
                    simp only [runList, Option.some.injEq, Prod.mk.injEq] at hr
                    rcases hr with ⟨_, rfl, _⟩; exact le_rfl
                | cons w ws ihws =>
                    intro fl os rm q hr; cases fl with
                    | zero => simp [runList] at hr
                    | succ fl' =>
                        simp only [runList] at hr
                        cases h1 : body.run A w fl' <;> rw [h1] at hr
                        · cases hr
                        · dsimp only at hr
                          cases h2 : runList (fun w f => body.run A w f) ws _ <;> rw [h2] at hr
                          · cases hr
                          · dsimp only at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr
                            rcases hr with ⟨_, rfl, _⟩
                            have hb1 := (body.run_bounds A w fl' _ h1).1
                            have hb2 := ihws _ _ _ _ h2; omega
              exact haux _ _ outs rem qs hlist
            split at h
            · rename_i henc; dsimp only at henc; simp only [Option.some.injEq] at h; subst h; dsimp only; omega
            · cases h
      · cases h
  | iterBounded body ih =>
      simp only [OracleProg.run] at h
      cases hunp : unpairWord x with
      | none => rw [hunp] at h; cases h
      | some pr =>
          rw [hunp] at h; dsimp only at h; rcases pr with ⟨nW, st⟩
          have hst_le : st.length < x.length := by have := decodePrefixed_length_eq x nW st hunp; omega
          split at h
          · rename_i hov
            have hri : ∀ (n : Nat) (s : Word) (fl : Nat) (out : RunOut),
                s.length ≤ fuel → fl ≤ fuel →
                runIter (fun w f => body.run A w f) n s fl = some out →
                out.output.length ≤ fuel := by
              intro n; induction n with
              | zero => intro s fl out hs _ hr; simp only [runIter, Option.some.injEq] at hr; subst hr; exact hs
              | succ n ihn =>
                  intro s fl out _ hfl hr; cases fl with
                  | zero => simp [runIter] at hr
                  | succ fl' =>
                      simp only [runIter] at hr
                      cases h1 : body.run A s fl' with
                      | none => rw [h1] at hr; cases hr
                      | some r1 =>
                          rw [h1] at hr; dsimp only at hr
                          cases h2 : runIter (fun w f => body.run A w f) n r1.output r1.remFuel with
                          | none => rw [h2] at hr; cases hr
                          | some r2 =>
                              rw [h2] at hr; dsimp only at hr; simp only [Option.some.injEq] at hr
                              subst hr; dsimp only
                              have hb1 := (body.run_bounds A s fl' r1 h1).1
                              have ho1 := ih s fl' r1 h1
                              exact ihn r1.output r1.remFuel r2 (by omega) (by omega) h2
            exact hri (decodeNat nW) st (fuel - (x.length + 1)) r (by omega) (by omega) h
          · cases h

/-- Determinism of `OracleProg.run`: two halting runs on the same oracle and input produce the
exact same output and query trace regardless of fuel budgets. -/
theorem OracleProg.run_det {p : OracleProg} {A : Oracle} {x : Word} {f₁ f₂ : Nat} {r₁ r₂ : RunOut}
    (h1 : p.run A x f₁ = some r₁) (h2 : p.run A x f₂ = some r₂) :
    r₁.output = r₂.output ∧ r₁.queries = r₂.queries := by
  rcases le_total f₁ f₂ with hle | hle
  · obtain ⟨r', hr', ho, hq⟩ := OracleProg.run_fuel_mono hle h1
    rw [h2] at hr'; simp only [Option.some.injEq] at hr'; subst hr'
    exact ⟨ho.symm, hq.symm⟩
  · obtain ⟨r', hr', ho, hq⟩ := OracleProg.run_fuel_mono hle h2
    rw [h1] at hr'; simp only [Option.some.injEq] at hr'; subst hr'
    exact ⟨ho, hq⟩

/-- Budget-relaxed stepping lemma for `.prim op`. -/
theorem OracleProg.run_prim_of_le (op : PrimWordOp) (A : Oracle) (x : Word) {fuel : Nat}
    (h : primCost op x ≤ fuel) :
    ∃ r : RunOut, (OracleProg.prim op).run A x fuel = some r ∧ r.output = evalPrim op x :=
  ⟨_, OracleProg.run_prim op A x fuel h, rfl⟩

/-- Budget-additive stepping lemma for `.seq p₁ p₂`. -/
theorem OracleProg.run_seq_of_le {p₁ p₂ : OracleProg} {A : Oracle} {x : Word}
    {f₁ f₂ fuel : Nat} {r₁ r₂ : RunOut}
    (h1 : p₁.run A x f₁ = some r₁) (h2 : p₂.run A r₁.output f₂ = some r₂)
    (hle : f₁ + f₂ ≤ fuel) :
    ∃ r : RunOut, (p₁.seq p₂).run A x fuel = some r ∧ r.output = r₂.output := by
  have h1' := p₁.run_fuel_add A x f₁ (fuel - f₁) r₁ h1
  rw [show f₁ + (fuel - f₁) = fuel by omega] at h1'
  have h2' := p₂.run_fuel_add A r₁.output f₂ (r₁.remFuel + (fuel - f₁) - f₂) r₂ h2
  rw [show f₂ + (r₁.remFuel + (fuel - f₁) - f₂) = r₁.remFuel + (fuel - f₁) by omega] at h2'
  exact ⟨_, OracleProg.run_seq h1' h2', rfl⟩

/-- Budget-additive stepping lemma for `.pair p₁ p₂`. -/
theorem OracleProg.run_pair_of_le {p₁ p₂ : OracleProg} {A : Oracle} {x : Word}
    {f₁ f₂ fuel : Nat} {r₁ r₂ : RunOut}
    (h1 : p₁.run A x f₁ = some r₁) (h2 : p₂.run A x f₂ = some r₂)
    (hle : f₁ + f₂ + (pairWord r₁.output r₂.output).length + 1 ≤ fuel) :
    ∃ r : RunOut, (p₁.pair p₂).run A x fuel = some r ∧ r.output = pairWord r₁.output r₂.output := by
  have h1' := p₁.run_fuel_add A x f₁ (fuel - f₁) r₁ h1
  rw [show f₁ + (fuel - f₁) = fuel by omega] at h1'
  have h2' := p₂.run_fuel_add A x f₂ (r₁.remFuel + (fuel - f₁) - f₂) r₂ h2
  rw [show f₂ + (r₁.remFuel + (fuel - f₁) - f₂) = r₁.remFuel + (fuel - f₁) by omega] at h2'
  have hc : (pairWord r₁.output r₂.output).length + 1 ≤
      r₂.remFuel + (r₁.remFuel + (fuel - f₁) - f₂) := by omega
  exact ⟨_, OracleProg.run_pair h1' h2' hc, rfl⟩

/-- Budget-additive stepping lemma for `.ite c t f` taking the `true` branch. -/
theorem OracleProg.run_ite_true_of_le {c t f : OracleProg} {A : Oracle} {x : Word}
    {fc ft fuel : Nat} {rc rt : RunOut}
    (hc : c.run A x fc = some rc) (hbit : rc.output.headD false = true)
    (ht : t.run A x ft = some rt) (hle : fc + ft ≤ fuel) :
    ∃ r : RunOut, (c.ite t f).run A x fuel = some r ∧ r.output = rt.output := by
  have hc' := c.run_fuel_add A x fc (fuel - fc) rc hc
  rw [show fc + (fuel - fc) = fuel by omega] at hc'
  have ht' := t.run_fuel_add A x ft (rc.remFuel + (fuel - fc) - ft) rt ht
  rw [show ft + (rc.remFuel + (fuel - fc) - ft) = rc.remFuel + (fuel - fc) by omega] at ht'
  exact ⟨_, OracleProg.run_ite_true hc' hbit ht', rfl⟩

/-- Budget-additive stepping lemma for `.ite c t f` taking the `false` branch. -/
theorem OracleProg.run_ite_false_of_le {c t f : OracleProg} {A : Oracle} {x : Word}
    {fc ff fuel : Nat} {rc rf : RunOut}
    (hc : c.run A x fc = some rc) (hbit : rc.output.headD false = false)
    (hf : f.run A x ff = some rf) (hle : fc + ff ≤ fuel) :
    ∃ r : RunOut, (c.ite t f).run A x fuel = some r ∧ r.output = rf.output := by
  have hc' := c.run_fuel_add A x fc (fuel - fc) rc hc
  rw [show fc + (fuel - fc) = fuel by omega] at hc'
  have hf' := f.run_fuel_add A x ff (rc.remFuel + (fuel - fc) - ff) rf hf
  rw [show ff + (rc.remFuel + (fuel - fc) - ff) = rc.remFuel + (fuel - fc) by omega] at hf'
  exact ⟨_, OracleProg.run_ite_false hc' hbit hf', rfl⟩

/-- Uniform stepping lemma for `runList` over a list `xs` when each element halts within `bound`. -/
theorem runList_map_spec {body : OracleProg} {A : Oracle} {xs : List Word}
    {f : Word → Word} {bound : Nat}
    (hstep : ∀ w ∈ xs, ∃ r : RunOut, body.run A w bound = some r ∧ r.output = f w)
    (fuel : Nat) (hfuel : xs.length * (bound + 1) ≤ fuel) :
    ∃ (rem : Nat) (qs : List Word),
      runList (fun w fl => body.run A w fl) xs fuel = some (xs.map f, rem, qs) ∧
      fuel - xs.length * (bound + 1) ≤ rem := by
  induction xs generalizing fuel with
  | nil => exact ⟨fuel, [], rfl, by simp⟩
  | cons w ws ih =>
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hfuel ⊢
      cases fuel with
      | zero => omega
      | succ fl' =>
          obtain ⟨r1, hr1, ho1⟩ := hstep w (List.mem_cons_self ..)
          have hr1' := body.run_fuel_add A w bound (fl' - bound) r1 hr1
          rw [show bound + (fl' - bound) = fl' by omega] at hr1'
          have hrem1 : ws.length * (bound + 1) ≤ r1.remFuel + (fl' - bound) := by omega
          obtain ⟨rem2, qs2, hlist2, hrem2⟩ := ih
            (fun u hu => hstep u (List.mem_cons_of_mem w hu)) (r1.remFuel + (fl' - bound)) hrem1
          refine ⟨rem2, r1.queries ++ qs2, ?_, ?_⟩
          · unfold runList; dsimp only; rw [hr1']; dsimp only; rw [hlist2]; simp [ho1]
          · omega

/-- Budget-relaxed stepping lemma for `.mapList body` on any raw word `x` (applying `body` to
`decodeWordList x`). -/
theorem OracleProg.run_mapList_raw_of_le {body : OracleProg} {A : Oracle} {x : Word}
    {f : Word → Word} {bound fuel : Nat}
    (hstep : ∀ w ∈ decodeWordList x, ∃ r : RunOut, body.run A w bound = some r ∧ r.output = f w)
    (hfuel : x.length + 1 + (decodeWordList x).length * (bound + 1) +
      (encodeWordList ((decodeWordList x).map f)).length + 1 ≤ fuel) :
    ∃ r : RunOut,
      (OracleProg.mapList body).run A x fuel = some r ∧
      r.output = encodeWordList ((decodeWordList x).map f) := by
  unfold OracleProg.run
  have hov : x.length + 1 ≤ fuel := by omega
  simp only [hov, ↓reduceIte]
  obtain ⟨rem, qs, hrl, hrem⟩ := runList_map_spec hstep (fuel - (x.length + 1)) (by omega)
  rw [hrl]; dsimp only
  have henc : (encodeWordList ((decodeWordList x).map f)).length + 1 ≤ rem := by omega
  simp only [henc, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

/-- Budget-relaxed stepping lemma for `.mapList body` on `encodeWordList xs`. -/
theorem OracleProg.run_mapList_of_le {body : OracleProg} {A : Oracle} {xs : List Word}
    {f : Word → Word} {bound fuel : Nat}
    (hstep : ∀ w ∈ xs, ∃ r : RunOut, body.run A w bound = some r ∧ r.output = f w)
    (hfuel : (encodeWordList xs).length + 1 + xs.length * (bound + 1) +
      (encodeWordList (xs.map f)).length + 1 ≤ fuel) :
    ∃ r : RunOut,
      (OracleProg.mapList body).run A (encodeWordList xs) fuel = some r ∧
      r.output = encodeWordList (xs.map f) := by
  have h := OracleProg.run_mapList_raw_of_le (body := body) (A := A) (x := encodeWordList xs)
    (f := f) (bound := bound) (fuel := fuel)
    (by simpa only [decodeWordList_encodeWordList] using hstep)
    (by simpa only [decodeWordList_encodeWordList] using hfuel)
  simpa only [decodeWordList_encodeWordList] using h

/-- Length bounds for `decodeWordList x`: the decoded list length, every member length, and the
re-encoded length are all bounded linearly by `x.length`. -/
theorem decodeWordList_bounds (x : Word) :
    (decodeWordList x).length ≤ x.length ∧
    (∀ w ∈ decodeWordList x, w.length ≤ x.length) ∧
    (encodeWordList (decodeWordList x)).length ≤ x.length + 1 := by
  unfold decodeWordList
  cases h : decodeWordListAux (x.length + 1) x with
  | none => simp [encodeWordList]
  | some p =>
      rcases p with ⟨ws, tail⟩
      cases tail with
      | cons _ _ => simp [encodeWordList]
      | nil =>
          have hlen := decodeWordListAux_length_eq (x.length + 1) x ws [] h
          simp only [List.length_nil, Nat.add_zero] at hlen
          have h1 : ∀ l : List Word, l.length ≤ (l.map (fun w => 2 * w.length + 2)).sum := by
            intro l; induction l with
            | nil => simp
            | cons a as ihas => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
          have h2 : ∀ l : List Word, ∀ w ∈ l, w.length ≤ (l.map (fun w => 2 * w.length + 2)).sum := by
            intro l; induction l with
            | nil => intro w hw; cases hw
            | cons a as ihas =>
                intro w hw; simp only [List.map_cons, List.sum_cons]
                rcases List.mem_cons.mp hw with rfl | hmem
                · omega
                · have := ihas w hmem; omega
          have h1' := h1 ws
          dsimp only
          refine ⟨by omega, fun w hw => le_trans (h2 ws w hw) (by omega), ?_⟩
          have hlen_enc := encodeWordList_length ws
          omega

/-- Uniform upper bound on `(encodeWordList ws).length` when every element has length `≤ B`. -/
theorem encodeWordList_length_le_of_uniform (ws : List Word) (B : Nat)
    (hB : ∀ w ∈ ws, w.length ≤ B) :
    (encodeWordList ws).length ≤ ws.length * (2 * B + 2) + 1 := by
  rw [encodeWordList_length]
  have hsum : (ws.map (fun w => 2 * w.length + 2)).sum ≤ ws.length * (2 * B + 2) := by
    induction ws with
    | nil => simp
    | cons w rest ih =>
        have hw := hB w (List.mem_cons_self ..)
        have hrest := ih (fun u hu => hB u (List.mem_cons_of_mem w hu))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  omega

/-- Exponential of a logarithmic budget is polynomially bounded:
`2 ^ (c * Nat.log 2 (n + 2) + d) ≤ 2 ^ (c + d) * (n + 1) ^ c`. -/
theorem two_pow_log_poly_le (c d n : Nat) :
    2 ^ (c * Nat.log 2 (n + 2) + d) ≤ 2 ^ (c + d) * (n + 1) ^ c := by
  have hlog : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hn2 : n + 2 ≤ 2 * (n + 1) := by omega
  calc 2 ^ (c * Nat.log 2 (n + 2) + d)
      = (2 ^ Nat.log 2 (n + 2)) ^ c * 2 ^ d := by
          rw [pow_add, show c * Nat.log 2 (n + 2) = Nat.log 2 (n + 2) * c by ring, pow_mul]
    _ ≤ (2 * (n + 1)) ^ c * 2 ^ d :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_trans hlog hn2) c)
    _ = 2 ^ c * (n + 1) ^ c * 2 ^ d := by rw [mul_pow]
    _ = 2 ^ (c + d) * (n + 1) ^ c := by rw [pow_add]; ring

/-- Every polynomial `C * (n + 1) ^ K` is strictly dominated by `2 ^ (K * Nat.log 2 (n + 2) + (K + C))`. -/
theorem poly_lt_two_pow_log (C K n : Nat) :
    C * (n + 1) ^ K < 2 ^ (K * Nat.log 2 (n + 2) + (K + C)) := by
  have hbase : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (n + 2)
  have hpow : (n + 1) ^ K ≤ 2 ^ (K * Nat.log 2 (n + 2) + K) := by
    calc (n + 1) ^ K
        ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ K := Nat.pow_le_pow_left (by omega) K
      _ = 2 ^ ((Nat.log 2 (n + 2) + 1) * K) := by rw [← pow_mul]
      _ = 2 ^ (K * Nat.log 2 (n + 2) + K) := by congr 1; ring
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hpos : 0 < (n + 1) ^ K := Nat.pow_pos (Nat.succ_pos n)
  calc C * (n + 1) ^ K
      < 2 ^ C * (n + 1) ^ K := Nat.mul_lt_mul_of_pos_right hC hpos
    _ ≤ 2 ^ C * 2 ^ (K * Nat.log 2 (n + 2) + K) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ (K * Nat.log 2 (n + 2) + (K + C)) := by rw [← pow_add]; congr 1; omega

/-- Every successful `runAdaptiveNP` execution of `r` rounds appends exactly `r` bits to `hist`. -/
theorem runAdaptiveNP_length (A : Oracle) (NextQ : OracleProg) (clk : Nat) (x : Word) :
    ∀ (r : Nat) (hist out : Word),
      runAdaptiveNP A NextQ clk x r hist = some out → out.length = hist.length + r
  | 0, hist, out, h => by
      simp only [runAdaptiveNP, Option.some.injEq] at h; subst h; simp
  | r + 1, hist, out, h => by
      unfold runAdaptiveNP at h
      cases hq : NextQ.run A (pairWord x hist) clk with
      | none => rw [hq] at h; cases h
      | some rq =>
          rw [hq] at h; dsimp only at h
          have ih := runAdaptiveNP_length A NextQ clk x r (hist ++ [SAT_Oracle A rq.output]) out h
          simp only [List.length_append, List.length_singleton] at ih
          omega

/-- Splits a multi-round `runAdaptiveNP` execution across `r₁ + r₂` rounds into sequential phases. -/
theorem runAdaptiveNP_add (A : Oracle) (NextQ : OracleProg) (clk : Nat) (x : Word)
    (r₁ r₂ : Nat) (hist h₁ h₂ : Word)
    (hstep1 : runAdaptiveNP A NextQ clk x r₁ hist = some h₁)
    (hstep2 : runAdaptiveNP A NextQ clk x r₂ h₁ = some h₂) :
    runAdaptiveNP A NextQ clk x (r₁ + r₂) hist = some h₂ := by
  induction r₁ generalizing hist with
  | zero =>
      simp only [runAdaptiveNP, Option.some.injEq] at hstep1
      subst hstep1
      simpa using hstep2
  | succ r₁ ih =>
      rw [Nat.succ_add]
      unfold runAdaptiveNP at hstep1 ⊢
      cases hq : NextQ.run A (pairWord x hist) clk with
      | none => rw [hq] at hstep1; cases hstep1
      | some rq =>
          rw [hq] at hstep1; dsimp only at hstep1 ⊢
          exact ih (hist ++ [SAT_Oracle A rq.output]) hstep1

/-- Helper: if `decodeWordListOpt w = some ws`, `ws.mapM dec = some res`, and every decoded item
re-encodes to exact input length, then `(encodeWordList (res.map enc)).length = w.length`. -/
theorem encodeWordList_mapM_length {α : Type} (enc : α → Word) (dec : Word → Option α)
    (hlen : ∀ {u : Word} {a : α}, dec u = some a → (enc a).length = u.length)
    {w : Word} {ws : List Word} {res : List α}
    (hd : decodeWordListOpt w = some ws) (hm : ws.mapM dec = some res) :
    (encodeWordList (res.map enc)).length = w.length := by
  unfold decodeWordListOpt at hd
  cases ha : decodeWordListAux (w.length + 1) w with
  | none => rw [ha] at hd; cases hd
  | some p =>
      rw [ha] at hd; rcases p with ⟨ws', tail⟩
      cases tail with
      | cons _ _ => cases hd
      | nil =>
          rcases Option.some.inj hd with rfl
          have hwl := decodeWordListAux_length_eq (w.length + 1) w ws' [] ha
          simp only [List.length_nil, Nat.add_zero] at hwl
          have hmap : (res.map enc).map (fun u => 2 * u.length + 2) =
              ws'.map (fun u => 2 * u.length + 2) := by
            clear ha hwl hd
            induction ws' generalizing res with
            | nil => simp at hm; subst hm; rfl
            | cons a as ih =>
                simp only [List.mapM_cons] at hm
                cases h1 : dec a with
                | none => rw [h1] at hm; cases hm
                | some x =>
                    rw [h1] at hm
                    cases h2 : as.mapM dec with
                    | none => rw [h2] at hm; cases hm
                    | some xs =>
                        rw [h2] at hm; simp at hm; subst hm
                        simp only [List.map_cons, List.cons.injEq]
                        exact ⟨by rw [hlen h1], ih h2⟩
          rw [encodeWordList_length, hmap]; omega

/-- Exact length preservation for `decodeLiteral`. -/
theorem encodeLiteral_decodeLiteral_length {w : Word} {l : Literal}
    (h : decodeLiteral w = some l) : (encodeLiteral l).length = w.length := by
  unfold decodeLiteral at h
  cases hu : unpairWord w with
  | none => rw [hu] at h; cases h
  | some p =>
      rw [hu] at h; rcases p with ⟨vW, bs⟩
      cases bs with
      | nil => cases h
      | cons b tl =>
          cases tl with
          | cons _ _ => cases h
          | nil =>
              simp only [Option.some.injEq] at h; subst h
              have hl := decodePrefixed_length_eq w vW [b] hu
              simp only [encodeLiteral, pairWord_length, encodeNat_length, decodeNat,
                List.length_singleton] at hl ⊢; omega

/-- Exact length preservation for `decodeClause`. -/
theorem encodeClause_decodeClause_length {w : Word} {c : Clause}
    (h : decodeClause w = some c) : (encodeClause c).length = w.length := by
  unfold decodeClause at h
  cases hd : decodeWordListOpt w with
  | none => rw [hd] at h; cases h
  | some ws =>
      rw [hd] at h
      exact encodeWordList_mapM_length encodeLiteral decodeLiteral encodeLiteral_decodeLiteral_length hd h

/-- Exact length preservation for `decodeQueryBit`. -/
theorem encodeQueryBit_decodeQueryBit_length {w : Word} {qb : QueryBit}
    (h : decodeQueryBit w = some qb) : (encodeQueryBit qb).length = w.length := by
  cases w with
  | nil => simp [decodeQueryBit] at h
  | cons b1 rest =>
      cases b1
      · cases rest with
        | nil => simp [decodeQueryBit] at h
        | cons b2 tl =>
            cases tl with
            | nil => simp [decodeQueryBit] at h; subst h; rfl
            | cons _ _ => simp [decodeQueryBit] at h
      · simp [decodeQueryBit] at h; subst h; simp [encodeQueryBit, decodeNat]

/-- Exact length preservation for `decodeOracleGuard`. -/
theorem encodeOracleGuard_decodeOracleGuard_length {w : Word} {g : OracleGuard}
    (h : decodeOracleGuard w = some g) : (encodeOracleGuard g).length = w.length := by
  unfold decodeOracleGuard at h
  cases h1 : unpairWord w with
  | none => rw [h1] at h; cases h
  | some p1 =>
      rw [h1] at h; dsimp only at h; rcases p1 with ⟨gvW, rest⟩
      have hl1 := decodePrefixed_length_eq w gvW rest h1
      cases h2 : decodeWordListOpt gvW with
      | none => rw [h2] at h; cases h
      | some gvs =>
          rw [h2] at h; dsimp only at h
          cases h3 : unpairWord rest with
          | none => rw [h3] at h; cases h
          | some p2 =>
              rw [h3] at h; rcases p2 with ⟨qW, expW⟩
              cases expW with
              | nil => cases h
              | cons exp tl =>
                  cases tl with
                  | cons _ _ => cases h
                  | nil =>
                      dsimp only at h
                      have hl3 := decodePrefixed_length_eq rest qW [exp] h3
                      cases h4 : decodeWordListOpt qW with
                      | none => rw [h4] at h; cases h
                      | some qbs =>
                          rw [h4] at h; dsimp only at h
                          cases h5 : qbs.mapM decodeQueryBit with
                          | none => rw [h5] at h; cases h
                          | some qs =>
                              rw [h5] at h; simp only [Option.some.injEq] at h; subst h
                              have hgv_mapM : gvs.mapM (fun u => some (decodeNat u)) = some (gvs.map decodeNat) := by
                                clear h2
                                induction gvs with
                                | nil => rfl
                                | cons a as ih => simp only [List.mapM_cons, List.map_cons, ih]; rfl
                              have hgv_len : (encodeWordList ((gvs.map decodeNat).map encodeNat)).length =
                                  gvW.length :=
                                encodeWordList_mapM_length encodeNat (fun u => some (decodeNat u))
                                  (by intro u a ha; simp at ha; subst ha; simp [decodeNat])
                                  h2 hgv_mapM
                              have hq_len := encodeWordList_mapM_length encodeQueryBit decodeQueryBit
                                encodeQueryBit_decodeQueryBit_length h4 h5
                              simp only [encodeOracleGuard, pairWord_length, hgv_len, hq_len,
                                List.length_singleton] at hl1 hl3 ⊢; omega

/-- Exact length preservation for `decodeOracleCNF`. -/
theorem encodeOracleCNF_decodeOracleCNF_length {w : Word} {φ : OracleCNF}
    (h : decodeOracleCNF w = some φ) : (encodeOracleCNF φ).length = w.length := by
  unfold decodeOracleCNF at h
  cases h1 : unpairWord w with
  | none => rw [h1] at h; cases h
  | some p1 =>
      rw [h1] at h; dsimp only at h; rcases p1 with ⟨nvW, rest⟩
      have hl1 := decodePrefixed_length_eq w nvW rest h1
      cases h2 : unpairWord rest with
      | none => rw [h2] at h; cases h
      | some p2 =>
          rw [h2] at h; dsimp only at h; rcases p2 with ⟨csW, gsW⟩
          have hl2 := decodePrefixed_length_eq rest csW gsW h2
          cases h3 : decodeWordListOpt csW with
          | none => rw [h3] at h; cases h
          | some cs =>
              rw [h3] at h; dsimp only at h
              cases h4 : decodeWordListOpt gsW with
              | none => rw [h4] at h; cases h
              | some gs =>
                  rw [h4] at h; dsimp only at h
                  cases h5 : cs.mapM decodeClause with
                  | none => rw [h5] at h; cases h
                  | some clauses =>
                      rw [h5] at h
                      cases h6 : gs.mapM decodeOracleGuard with
                      | none => rw [h6] at h; cases h
                      | some guards =>
                          rw [h6] at h; simp only [Option.some.injEq] at h; subst h
                          have hcs_len := encodeWordList_mapM_length encodeClause decodeClause
                            encodeClause_decodeClause_length h3 h5
                          have hgs_len := encodeWordList_mapM_length encodeOracleGuard decodeOracleGuard
                            encodeOracleGuard_decodeOracleGuard_length h4 h6
                          simp only [encodeOracleCNF, pairWord_length, encodeNat_length, decodeNat,
                            hcs_len, hgs_len] at hl1 hl2 ⊢; omega

/-- Length bound on clamping one variable via `OracleCNF.substVar`. -/
theorem encodeOracleCNF_substVar_length_le (φ : OracleCNF) (i : Nat) (b : Bool) :
    (encodeOracleCNF (φ.substVar i b)).length ≤ (encodeOracleCNF φ).length + 16 * i + 32 := by
  simp only [encodeOracleCNF, OracleCNF.substVar, pairWord_length, encodeWordList_length,
    List.map_cons, List.sum_cons, encodeClause, encodeLiteral, encodeNat_length,
    List.length_singleton, List.map_nil, List.sum_nil]
  omega

/-- Structural counts of any `OracleCNF` formula are linearly bounded by `(encodeOracleCNF φ).length`. -/
theorem oracleCNF_counts_le_encode (φ : OracleCNF) :
    φ.numVars ≤ (encodeOracleCNF φ).length ∧
    φ.clauses.length ≤ (encodeOracleCNF φ).length ∧
    (φ.clauses.map List.length).sum ≤ (encodeOracleCNF φ).length ∧
    φ.guards.length ≤ (encodeOracleCNF φ).length ∧
    (φ.guards.map (fun g => g.guardVars.length + g.query.length)).sum ≤
      (encodeOracleCNF φ).length := by
  have hlen_le : ∀ {α : Type} (enc : α → Word) (l : List α),
      l.length ≤ (encodeWordList (l.map enc)).length := fun {α} enc l => by
    rw [encodeWordList_length]
    have haux : ∀ xs : List α, xs.length ≤ ((xs.map enc).map (fun u => 2 * u.length + 2)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons a as ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have := haux l; omega
  have hsum_le : ∀ {α : Type} (f : α → Nat) (enc : α → Word) (l : List α),
      (∀ a, f a ≤ (enc a).length) → (l.map f).sum ≤ (encodeWordList (l.map enc)).length :=
    fun {α} f enc l hf => by
    rw [encodeWordList_length]
    have haux : ∀ xs : List α, (xs.map f).sum ≤ ((xs.map enc).map (fun u => 2 * u.length + 2)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons]; have := hf a; omega
    have := haux l; omega
  have hcs1 := hlen_le encodeClause φ.clauses
  have hcs2 := hsum_le List.length encodeClause φ.clauses (fun c => hlen_le encodeLiteral c)
  have hgs1 := hlen_le encodeOracleGuard φ.guards
  have hgs2 := hsum_le (fun g => g.guardVars.length + g.query.length) encodeOracleGuard φ.guards
    (fun g => by
      have h1 := hlen_le encodeNat g.guardVars
      have h2 := hlen_le encodeQueryBit g.query
      simp only [encodeOracleGuard, pairWord_length]; omega)
  simp only [encodeOracleCNF, pairWord_length, encodeNat_length]
  omega

/-- Universal polynomial length bound on `encodeOracleCNF ψ` for any well-formed `OracleCNF` formula
in terms of its variable count, clause count, total literals, guard count, and total guard atoms. -/
theorem encodeOracleCNF_length_le_of_wellFormed (ψ : OracleCNF) (hwf : ψ.isWellFormed = true) :
    (encodeOracleCNF ψ).length ≤
      4 * ψ.numVars + 10 * ψ.clauses.length + 30 * ψ.guards.length +
      ((ψ.clauses.map List.length).sum +
        (ψ.guards.map (fun g => g.guardVars.length + g.query.length)).sum) *
        (16 * ψ.numVars + 48) + 30 := by
  simp only [OracleCNF.isWellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hwf
  have hcl_len : ∀ c ∈ ψ.clauses,
      (encodeClause c).length ≤ c.length * (4 * ψ.numVars + 10) + 1 := by
    intro c hc
    unfold encodeClause; rw [encodeWordList_length]
    have hlit : ∀ l ∈ c, 2 * (encodeLiteral l).length + 2 ≤ 4 * ψ.numVars + 10 := by
      intro l hl
      have hv := hwf.1 c hc l hl
      simp only [encodeLiteral, pairWord_length, encodeNat_length, List.length_singleton]; omega
    have haux : ∀ ls : List Literal, (∀ l ∈ ls, 2 * (encodeLiteral l).length + 2 ≤ 4 * ψ.numVars + 10) →
        ((ls.map encodeLiteral).map (fun u => 2 * u.length + 2)).sum ≤
          ls.length * (4 * ψ.numVars + 10) := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons l ls ih =>
          intro hls
          have h1 := hls l (List.mem_cons_self ..)
          have h2 := ih (fun u hu => hls u (List.mem_cons_of_mem l hu))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    have := haux c hlit; omega
  have hcs_sum : (encodeWordList (ψ.clauses.map encodeClause)).length ≤
      4 * ψ.clauses.length + (ψ.clauses.map List.length).sum * (8 * ψ.numVars + 20) + 1 := by
    rw [encodeWordList_length]
    have haux : ∀ cs : List Clause,
        (∀ c ∈ cs, (encodeClause c).length ≤ c.length * (4 * ψ.numVars + 10) + 1) →
        ((cs.map encodeClause).map (fun u => 2 * u.length + 2)).sum ≤
          4 * cs.length + (cs.map List.length).sum * (8 * ψ.numVars + 20) := by
      intro cs; induction cs with
      | nil => intro _; simp
      | cons c cs ih =>
          intro hcs
          have h1 := hcs c (List.mem_cons_self ..)
          have h2 := ih (fun u hu => hcs u (List.mem_cons_of_mem c hu))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
          nlinarith
    have := haux ψ.clauses hcl_len; omega
  have hgd_len : ∀ g ∈ ψ.guards,
      (encodeOracleGuard g).length ≤
        (g.guardVars.length + g.query.length) * (4 * ψ.numVars + 12) + 8 := by
    intro g hg
    have hgw := hwf.2 g hg
    unfold encodeOracleGuard
    simp only [pairWord_length, encodeWordList_length, List.length_singleton]
    have hgv : ((g.guardVars.map encodeNat).map (fun u => 2 * u.length + 2)).sum ≤
        g.guardVars.length * (2 * ψ.numVars + 2) := by
      have haux : ∀ vs : List Nat, (∀ v ∈ vs, v < ψ.numVars) →
          ((vs.map encodeNat).map (fun u => 2 * u.length + 2)).sum ≤
            vs.length * (2 * ψ.numVars + 2) := by
        intro vs; induction vs with
        | nil => intro _; simp
        | cons v vs ih =>
            intro hvs
            have h1 := hvs v (List.mem_cons_self ..)
            have h2 := ih (fun u hu => hvs u (List.mem_cons_of_mem v hu))
            simp only [List.map_cons, List.sum_cons, encodeNat_length, List.length_cons,
              Nat.add_mul, Nat.one_mul]; omega
      exact haux g.guardVars hgw.1
    have hqb : ((g.query.map encodeQueryBit).map (fun u => 2 * u.length + 2)).sum ≤
        g.query.length * (2 * ψ.numVars + 6) := by
      have haux : ∀ qbs : List QueryBit,
          (∀ qb ∈ qbs, (match qb with | .const _ => true | .var v => decide (v < ψ.numVars)) = true) →
          ((qbs.map encodeQueryBit).map (fun u => 2 * u.length + 2)).sum ≤
            qbs.length * (2 * ψ.numVars + 6) := by
        intro qbs; induction qbs with
        | nil => intro _; simp
        | cons qb qbs ih =>
            intro hqbs
            have h1 := hqbs qb (List.mem_cons_self ..)
            have h2 := ih (fun u hu => hqbs u (List.mem_cons_of_mem qb hu))
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
            cases qb with
            | const b => simp only [encodeQueryBit, List.length_cons, List.length_nil]; omega
            | var v =>
                simp only [decide_eq_true_eq] at h1
                simp only [encodeQueryBit, List.length_cons, encodeNat_length]; omega
      exact haux g.query hgw.2
    nlinarith
  have hgs_sum : (encodeWordList (ψ.guards.map encodeOracleGuard)).length ≤
      18 * ψ.guards.length +
      (ψ.guards.map (fun g => g.guardVars.length + g.query.length)).sum * (8 * ψ.numVars + 24) + 1 := by
    rw [encodeWordList_length]
    have haux : ∀ gs : List OracleGuard,
        (∀ g ∈ gs, (encodeOracleGuard g).length ≤
          (g.guardVars.length + g.query.length) * (4 * ψ.numVars + 12) + 8) →
        ((gs.map encodeOracleGuard).map (fun u => 2 * u.length + 2)).sum ≤
          18 * gs.length +
          (gs.map (fun g => g.guardVars.length + g.query.length)).sum * (8 * ψ.numVars + 24) := by
      intro gs; induction gs with
      | nil => intro _; simp
      | cons g gs ih =>
          intro hgs
          have h1 := hgs g (List.mem_cons_self ..)
          have h2 := ih (fun u hu => hgs u (List.mem_cons_of_mem g hu))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
          nlinarith
    have := haux ψ.guards hgd_len; omega
  simp only [encodeOracleCNF, pairWord_length, encodeNat_length]
  have hmul_c : (ψ.clauses.map List.length).sum * (8 * ψ.numVars + 20) * 2 ≤
      (ψ.clauses.map List.length).sum * (16 * ψ.numVars + 48) := by
    have : 2 * (8 * ψ.numVars + 20) ≤ 16 * ψ.numVars + 48 := by omega
    calc (ψ.clauses.map List.length).sum * (8 * ψ.numVars + 20) * 2
        = (ψ.clauses.map List.length).sum * (2 * (8 * ψ.numVars + 20)) := by ring
      _ ≤ (ψ.clauses.map List.length).sum * (16 * ψ.numVars + 48) := Nat.mul_le_mul_left _ this
  have hmul_g : (ψ.guards.map (fun g => g.guardVars.length + g.query.length)).sum * (8 * ψ.numVars + 24) ≤
      (ψ.guards.map (fun g => g.guardVars.length + g.query.length)).sum * (16 * ψ.numVars + 48) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul]
  omega

/-! ## Section 2: Exactness of Sinz Sequential Counters and Selector-Gated Subset-SAT -/

/-- Well-formedness helper for `gatedFormulaBlock`. -/
theorem gatedFormulaBlock_wellFormed (idx offset total : Nat) (φs : List OracleCNF)
    (hidx : idx + φs.length ≤ total)
    (hoff : offset + totalNumVars φs ≤ total)
    (hwf : ∀ φ ∈ φs, φ.isWellFormed = true) :
    ((gatedFormulaBlock idx offset φs).1.all
        (fun c => c.all (fun l => decide (l.var < total))) = true) ∧
    ((gatedFormulaBlock idx offset φs).2.all
        (fun g => g.guardVars.all (fun v => decide (v < total)) &&
          g.query.all (fun qb => match qb with
            | .const _ => true | .var v => decide (v < total))) = true) := by
  induction φs generalizing idx offset with
  | nil => simp [gatedFormulaBlock]
  | cons φ rest ih =>
      have hφ := hwf φ (List.mem_cons_self ..)
      have hrest := fun ψ hψ => hwf ψ (List.mem_cons_of_mem φ hψ)
      simp only [totalNumVars, List.map_cons, List.sum_cons, List.length_cons] at hidx hoff
      have hsub := ih (idx + 1) (offset + φ.numVars) (by omega)
        (by unfold totalNumVars; omega) hrest
      simp only [OracleCNF.isWellFormed, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hφ
      simp only [gatedFormulaBlock, OracleCNF.shiftAndGate, List.all_append, Bool.and_eq_true]
      refine ⟨⟨?_, hsub.1⟩, ⟨?_, hsub.2⟩⟩
      · rw [List.all_eq_true]
        intro c hc
        simp only [List.mem_map] at hc
        rcases hc with ⟨c₀, hc₀, rfl⟩
        simp only [List.all_cons, List.all_map, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        rw [List.all_eq_true]
        intro l hl
        have hlv := hφ.1 c₀ hc₀ l hl
        simp only [Function.comp_apply, Literal.shift]
        exact decide_eq_true (by omega)
      · rw [List.all_eq_true]
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, rfl⟩
        have hg₀w := hφ.2 g₀ hg₀
        simp only [OracleGuard.shiftAndGate, List.all_cons, List.all_map, Bool.and_eq_true,
          decide_eq_true_eq]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · rw [List.all_eq_true]
          intro v hv
          have hvv := hg₀w.1 v hv
          simp only [Function.comp_apply, decide_eq_true_eq]
          omega
        · rw [List.all_eq_true]
          intro qb hqb
          cases qb with
          | const _ => rfl
          | var v =>
              have hvv : v < φ.numVars := by
                have := hg₀w.2 (.var v) hqb
                simpa using this
              simp only [Function.comp_apply, QueryBit.shift, decide_eq_true_eq]
              omega

/-- `censusCNF φs w` is always well-formed when all formulas in `φs` are well-formed. -/
theorem censusCNF_isWellFormed (φs : List OracleCNF) (w : Nat)
    (hwf : ∀ φ ∈ φs, φ.isWellFormed = true) :
    (censusCNF φs w).isWellFormed = true := by
  unfold censusCNF OracleCNF.isWellFormed
  set m := φs.length
  set base := censusSharedVars m
  have hblock := gatedFormulaBlock_wellFormed 0 base (base + totalNumVars φs) φs
    (by unfold base censusSharedVars; omega) (by omega) hwf
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨?_, hblock.1⟩, hblock.2⟩
  unfold sinzCounterClauses
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, List.all_map, List.all_eq_true,
      List.mem_range, decide_eq_true_eq, Function.comp_apply]
    refine ⟨?_, ?_⟩
    · have := sinzVar_lt_censusSharedVars (m := m) (i := 0) (j := 0) (Nat.zero_le m) (Nat.zero_le m)
      omega
    · intro j hj
      have := sinzVar_lt_censusSharedVars (m := m) (i := 0) (j := j + 1)
        (Nat.zero_le m) (by omega)
      omega
  · rw [List.all_eq_true]
    intro c hc
    simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_singleton] at hc
    rcases hc with ⟨i, hi, rfl | hc2⟩
    · simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      have := sinzVar_lt_censusSharedVars (m := m) (i := i + 1) (j := 0)
        (by omega) (Nat.zero_le m)
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
      rcases hc2 with ⟨j, hj, rfl | rfl⟩
      · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        have h1 := sinzVar_lt_censusSharedVars (m := m) (i := i + 1) (j := j + 1)
          (by omega) (by omega)
        have h2 := sinzVar_lt_censusSharedVars (m := m) (i := i) (j := j + 1)
          (by omega) (by omega)
        refine ⟨by omega, by omega, ?_⟩
        unfold censusSharedVars; omega
      · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        have h1 := sinzVar_lt_censusSharedVars (m := m) (i := i + 1) (j := j + 1)
          (by omega) (by omega)
        have h2 := sinzVar_lt_censusSharedVars (m := m) (i := i) (j := j + 1)
          (by omega) (by omega)
        have h3 := sinzVar_lt_censusSharedVars (m := m) (i := i) (j := j)
          (by omega) (by omega)
        exact ⟨by omega, by omega, by omega⟩
  · split
    · rename_i hwm
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      have := sinzVar_lt_censusSharedVars (m := m) (i := m) (j := w) le_rfl hwm
      omega
    · simp

/-- `subsetSatCNF φs candidates` is always well-formed when all formulas in `φs` are well-formed. -/
theorem subsetSatCNF_isWellFormed (φs : List OracleCNF) (candidates : List Word)
    (hwf : ∀ φ ∈ φs, φ.isWellFormed = true) :
    (subsetSatCNF φs candidates).isWellFormed = true := by
  unfold subsetSatCNF OracleCNF.isWellFormed
  set m := φs.length
  set r := candidates.length
  set base := m + r
  have hblock := gatedFormulaBlock_wellFormed 0 base (base + totalNumVars φs) φs
    (by unfold base; omega) (by omega) hwf
  simp only [List.all_cons, List.all_append, Bool.and_eq_true]
  refine ⟨⟨?_, ?_, hblock.1⟩, hblock.2⟩
  · simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
      decide_eq_true_eq]
    intro t ht; omega
  · rw [List.all_eq_true]
    intro c hc
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hc
    rcases hc with ⟨t, ht, i, hi, hopt⟩
    split at hopt
    · simp only [Option.some.injEq] at hopt
      subst hopt
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · cases hopt

/-- Soundness of `gatedFormulaBlock`: if `w` satisfies all gated clauses and oracle guards, then
every active index `k` (`w.getD (idx + k) false = true`) corresponds to a satisfiable `φs[k]`. -/
theorem gatedFormulaBlock_sound (A : Oracle) (idx offset : Nat) (φs : List OracleCNF)
    (hwf : ∀ φ ∈ φs, φ.isWellFormed = true) (w : Word)
    (hcs : (gatedFormulaBlock idx offset φs).1.all (fun c => c.evalWord w) = true)
    (hgs : (gatedFormulaBlock idx offset φs).2.all (fun g => g.evalWord A w) = true) :
    ∀ (k : Nat) (hk : k < φs.length),
      w.getD (idx + k) false = true → (φs[k]'hk).sat A := by
  induction φs generalizing idx offset with
  | nil => intro k hk; simp at hk
  | cons φ rest ih =>
      simp only [gatedFormulaBlock, List.all_append, Bool.and_eq_true] at hcs hgs
      intro k hk hbit
      cases k with
      | zero =>
          simp only [Nat.add_zero] at hbit
          have hφw := hwf φ (List.mem_cons_self ..)
          simp only [List.getElem_cons_zero]
          refine ⟨wordToAssign φ.numVars (w.drop offset), ?_⟩
          rw [OracleCNF.eval_wordToAssign A φ hφw (w.drop offset)]
          unfold OracleCNF.evalWord
          simp only [Bool.and_eq_true, List.all_eq_true]
          constructor
          · intro c hc
            have hmem : (⟨idx, true⟩ :: c.map (Literal.shift offset)) ∈
                (φ.shiftAndGate offset idx).1 := by
              simp only [OracleCNF.shiftAndGate, List.mem_map]
              exact ⟨c, hc, rfl⟩
            have hce := (List.all_eq_true.mp hcs.1) _ hmem
            rw [evalWord_gatedClause, hbit] at hce
            simpa using hce
          · intro g hg
            have hmem : g.shiftAndGate offset idx ∈ (φ.shiftAndGate offset idx).2 := by
              simp only [OracleCNF.shiftAndGate, List.mem_map]
              exact ⟨g, hg, rfl⟩
            have hge := (List.all_eq_true.mp hgs.1) _ hmem
            rw [evalWord_gatedGuard, hbit] at hge
            simpa using hge
      | succ k' =>
          have hrestw := fun ψ hψ => hwf ψ (List.mem_cons_of_mem φ hψ)
          have hbit' : w.getD ((idx + 1) + k') false = true := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbit
          exact ih (idx + 1) (offset + φ.numVars) hrestw hcs.2 hgs.2 k'
            (by simpa using hk) hbit'

/-- Completeness of `gatedFormulaBlock`: any full assignment `w` whose shifted slices satisfy every
active formula satisfies all gated clauses and oracle guards. -/
theorem gatedFormulaBlock_complete (A : Oracle) (idx offset : Nat) (φs : List OracleCNF)
    (hwf : ∀ φ ∈ φs, φ.isWellFormed = true) (w : Word)
    (hsat : ∀ (k : Nat) (hk : k < φs.length),
      w.getD (idx + k) false = true →
        (φs[k]'hk).evalWord A
          (w.drop (offset + ((φs.take k).map OracleCNF.numVars).sum)) = true) :
    ((gatedFormulaBlock idx offset φs).1.all (fun c => c.evalWord w) = true) ∧
    ((gatedFormulaBlock idx offset φs).2.all (fun g => g.evalWord A w) = true) := by
  induction φs generalizing idx offset with
  | nil => simp [gatedFormulaBlock]
  | cons φ rest ih =>
      have hrestw := fun ψ hψ => hwf ψ (List.mem_cons_of_mem φ hψ)
      have hsub := ih (idx + 1) (offset + φ.numVars) hrestw (fun k hk hbit => by
        have hbit' : w.getD (idx + (k + 1)) false = true := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbit
        have h := hsat (k + 1) (by simpa using hk) hbit'
        simpa [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc] using h)
      simp only [gatedFormulaBlock, OracleCNF.shiftAndGate, List.all_append, Bool.and_eq_true]
      refine ⟨⟨?_, hsub.1⟩, ⟨?_, hsub.2⟩⟩
      · rw [List.all_eq_true]
        intro c hc
        simp only [List.mem_map] at hc
        rcases hc with ⟨c₀, hc₀, rfl⟩
        rw [evalWord_gatedClause]
        cases hbit : w.getD idx false
        · simp
        · simp only [Bool.not_true, Bool.false_or]
          have h0 := hsat 0 (by simp) (by simpa using hbit)
          simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
            List.getElem_cons_zero, OracleCNF.evalWord, Bool.and_eq_true,
            List.all_eq_true] at h0
          exact h0.1 c₀ hc₀
      · rw [List.all_eq_true]
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, rfl⟩
        rw [evalWord_gatedGuard]
        cases hbit : w.getD idx false
        · simp
        · simp only [ite_true]
          have h0 := hsat 0 (by simp) (by simpa using hbit)
          simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
            List.getElem_cons_zero, OracleCNF.evalWord, Bool.and_eq_true,
            List.all_eq_true] at h0
          exact h0.2 g₀ hg₀

/-- Counts how many indices `i < k` have `w.getD i false = true`. -/
def countTruePrefix (w : Word) : Nat → Nat
  | 0 => 0
  | k + 1 => countTruePrefix w k + (if w.getD k false then 1 else 0)

/-- `countTruePrefix w k` is bounded by `k`. -/
theorem countTruePrefix_le (w : Word) (k : Nat) : countTruePrefix w k ≤ k := by
  induction k with
  | zero => exact Nat.zero_le 0
  | succ k ih =>
      unfold countTruePrefix
      cases w.getD k false <;> simp <;> omega

/-- Soundness of Sinz sequential counter clauses: if `w` satisfies `sinzCounterClauses m t`, then
at least `t` of the indicator bits `0 .. m - 1` are `true`. -/
theorem sinzCounterClauses_sound (m t : Nat) (w : Word)
    (h : (sinzCounterClauses m t).all (fun c => c.evalWord w) = true) :
    t ≤ countTruePrefix w m := by
  unfold sinzCounterClauses at h
  simp only [List.all_append, Bool.and_eq_true] at h
  have hbase := h.1.1
  have htrans := h.1.2
  have htarg := h.2
  have htm : t ≤ m := by
    by_contra hgt
    simp only [hgt, ↓reduceIte, List.all_cons, Clause.evalWord, List.any_nil,
      Bool.false_and] at htarg
    cases htarg
  have hinv : ∀ i ≤ m, ∀ j ≤ m,
      w.getD (sinzVar m i j) false = true → j ≤ countTruePrefix w i := by
    intro i hi
    induction i with
    | zero =>
        intro j hj hbit
        cases j with
        | zero => exact Nat.zero_le _
        | succ j' =>
            have hj' : j' < m := by omega
            have hmem : ([Literal.mk (sinzVar m 0 (j' + 1)) true] : Clause) ∈
                (List.range m).map (fun r => [Literal.mk (sinzVar m 0 (r + 1)) true]) := by
              simp only [List.mem_map, List.mem_range]; exact ⟨j', hj', rfl⟩
            have hc := (List.all_eq_true.mp hbase.2) _ hmem
            simp only [Clause.evalWord, List.any_cons, List.any_nil, Bool.or_false,
              Literal.evalWord, hbit] at hc
            cases hc
    | succ i ih =>
        intro j hj hbit
        cases j with
        | zero => exact Nat.zero_le _
        | succ j' =>
            have hi' : i < m := by omega
            have hj' : j' < m := by omega
            have hmem1 : ([Literal.mk (sinzVar m (i + 1) (j' + 1)) true,
                Literal.mk (sinzVar m i (j' + 1)) false, Literal.mk i false] : Clause) ∈
                (List.range m).flatMap (fun r =>
                  [[Literal.mk (sinzVar m (r + 1) 0) false]] ++
                  (List.range m).flatMap (fun s =>
                    [ [Literal.mk (sinzVar m (r + 1) (s + 1)) true,
                       Literal.mk (sinzVar m r (s + 1)) false, Literal.mk r false],
                      [Literal.mk (sinzVar m (r + 1) (s + 1)) true,
                       Literal.mk (sinzVar m r (s + 1)) false, Literal.mk (sinzVar m r s) false] ])) := by
              simp only [List.mem_flatMap, List.mem_range, List.mem_append]
              exact ⟨i, hi', Or.inr ⟨j', hj', by simp⟩⟩
            have hmem2 : ([Literal.mk (sinzVar m (i + 1) (j' + 1)) true,
                Literal.mk (sinzVar m i (j' + 1)) false, Literal.mk (sinzVar m i j') false] : Clause) ∈
                (List.range m).flatMap (fun r =>
                  [[Literal.mk (sinzVar m (r + 1) 0) false]] ++
                  (List.range m).flatMap (fun s =>
                    [ [Literal.mk (sinzVar m (r + 1) (s + 1)) true,
                       Literal.mk (sinzVar m r (s + 1)) false, Literal.mk r false],
                      [Literal.mk (sinzVar m (r + 1) (s + 1)) true,
                       Literal.mk (sinzVar m r (s + 1)) false, Literal.mk (sinzVar m r s) false] ])) := by
              simp only [List.mem_flatMap, List.mem_range, List.mem_append]
              exact ⟨i, hi', Or.inr ⟨j', hj', by simp⟩⟩
            have hc1 := (List.all_eq_true.mp htrans) _ hmem1
            have hc2 := (List.all_eq_true.mp htrans) _ hmem2
            simp only [Clause.evalWord, List.any_cons, List.any_nil, Bool.or_false,
              Literal.evalWord, hbit, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.false_or, Bool.or_eq_true] at hc1 hc2
            unfold countTruePrefix
            rcases hc1 with hprev | hsi
            · have := ih (by omega) (j' + 1) (by omega) hprev; omega
            · rcases hc2 with hprev | hdiag
              · have := ih (by omega) (j' + 1) (by omega) hprev; omega
              · have := ih (by omega) j' (by omega) hdiag
                rw [hsi]; simp; omega
  simp only [htm, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, Clause.evalWord,
    List.any_cons, List.any_nil, Bool.or_false, Literal.evalWord] at htarg
  exact hinv m le_rfl t htm htarg

/-- Concatenates per-formula witness words (using a valid satisfying word when `φ_k.sat A` and
`replicate φ_k.numVars false` otherwise) for building complete `OracleCNF` witnesses. -/
def buildWitnessSlices (A : Oracle) (φs : List OracleCNF) : Word :=
  φs.flatMap (fun φ =>
    match (allBitvecs φ.numVars).find? (fun u => φ.evalWord A u) with
    | some u => u
    | none => List.replicate φ.numVars false)

/-- Length of `buildWitnessSlices A φs` equals `totalNumVars φs`. -/
theorem buildWitnessSlices_length (A : Oracle) (φs : List OracleCNF) :
    (buildWitnessSlices A φs).length = totalNumVars φs := by
  induction φs with
  | nil => rfl
  | cons φ rest ih =>
      unfold buildWitnessSlices at ih ⊢
      unfold totalNumVars at ih ⊢
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
      cases hf : (allBitvecs φ.numVars).find? (fun u => φ.evalWord A u) with
      | none => simp
      | some u => simp [mem_allBitvecs_length (List.mem_of_find?_eq_some hf)]

/-- Evaluating `φs[k]` at its offset inside `pref ++ buildWitnessSlices A φs` returns `true`
whenever `φs[k].sat A` and `φs[k]` is well-formed. -/
theorem buildWitnessSlices_sat (A : Oracle) (φs : List OracleCNF)
    (hwf : ∀ φ ∈ φs, φ.isWellFormed = true) (pref : Word)
    (k : Nat) (hk : k < φs.length) (hsat : (φs[k]'hk).sat A) :
    (φs[k]'hk).evalWord A
      ((pref ++ buildWitnessSlices A φs).drop
        (pref.length + ((φs.take k).map OracleCNF.numVars).sum)) = true := by
  induction φs generalizing pref k with
  | nil => simp at hk
  | cons φ rest ih =>
      cases k with
      | zero =>
          simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
            List.getElem_cons_zero, List.drop_left]
          unfold buildWitnessSlices
          simp only [List.flatMap_cons]
          have hφw := hwf φ (List.mem_cons_self ..)
          have hsatb : φ.satBool A = true := (OracleCNF.satBool_eq_true_iff A φ).mpr hsat
          unfold OracleCNF.satBool at hsatb
          rw [List.any_eq_true] at hsatb
          cases hf : (allBitvecs φ.numVars).find? (fun u => φ.evalWord A u) with
          | none =>
              rw [List.find?_eq_none] at hf
              obtain ⟨u, hu, hev⟩ := hsatb
              exact absurd hev (hf u hu)
          | some u =>
              dsimp only
              have hlen : u.length = φ.numVars := mem_allBitvecs_length (List.mem_of_find?_eq_some hf)
              have hev : φ.evalWord A u = true := List.find?_some hf
              rw [OracleCNF.evalWord_congr_vars A φ hφw (u ++ _) u]
              · exact hev
              · intro i hi
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by omega)]
      | succ k' =>
          let slice0 : Word :=
            match (allBitvecs φ.numVars).find? (fun u => φ.evalWord A u) with
            | some u => u
            | none => List.replicate φ.numVars false
          have hlen0 : slice0.length = φ.numVars := by
            dsimp only [slice0]
            cases hf : (allBitvecs φ.numVars).find? (fun u => φ.evalWord A u) with
            | none => simp
            | some u => exact mem_allBitvecs_length (List.mem_of_find?_eq_some hf)
          have hrestw := fun ψ hψ => hwf ψ (List.mem_cons_of_mem φ hψ)
          have h := ih hrestw (pref ++ slice0) k' (by simpa using hk) (by simpa using hsat)
          simpa [buildWitnessSlices, slice0, List.flatMap_cons, List.append_assoc,
            List.length_append, hlen0, List.take_succ_cons, List.map_cons, List.sum_cons,
            Nat.add_assoc] using h

/-- Number of satisfiable formulas in `φs` under oracle `A`. -/
def satCount (A : Oracle) (φs : List OracleCNF) : Nat :=
  (φs.filter (fun φ => φ.satBool A)).length

/-- `satCount A φs` equals `hammingWeight (φs.map (fun φ => φ.satBool A))`. -/
theorem satCount_eq_hammingWeight (A : Oracle) (φs : List OracleCNF) :
    satCount A φs = hammingWeight (φs.map (fun φ => φ.satBool A)) := by
  unfold satCount hammingWeight
  induction φs with
  | nil => rfl
  | cons φ rest ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]
      cases φ.satBool A <;> simp [ih]

/-- `satCount A φs` equals `countTruePrefix (φs.map (fun φ => φ.satBool A)) φs.length`. -/
theorem satCount_eq_countTruePrefix (A : Oracle) (φs : List OracleCNF) :
    satCount A φs = countTruePrefix (φs.map (fun φ => φ.satBool A)) φs.length := by
  have hgen : ∀ (l : List Bool), (l.filter id).length = countTruePrefix l l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs b ih =>
        rw [List.filter_append, List.length_append, List.length_append, List.length_singleton]
        unfold countTruePrefix
        have hpref : countTruePrefix (xs ++ [b]) xs.length = countTruePrefix xs xs.length := by
          have haux : ∀ k ≤ xs.length, countTruePrefix (xs ++ [b]) k = countTruePrefix xs k := by
            intro k hk; induction k with
            | zero => rfl
            | succ k ihk =>
                unfold countTruePrefix; rw [ihk (by omega)]
                have hget : (xs ++ [b]).getD k false = xs.getD k false := by
                  simp only [List.getD_eq_getElem?_getD]
                  rw [List.getElem?_append_left (by omega)]
                rw [hget]
          exact haux xs.length le_rfl
        have hlast : (xs ++ [b]).getD xs.length false = b := by
          simp [List.getD_eq_getElem?_getD]
        rw [hpref, hlast, ← ih]
        cases b <;> simp
  unfold satCount
  have h1 := hgen (φs.map (fun φ => φ.satBool A))
  simp only [List.length_map] at h1
  rw [← h1]
  clear h1 hgen
  induction φs with
  | nil => rfl
  | cons φ rest ih =>
      simp only [List.map_cons, List.filter_cons, id_eq]
      cases φ.satBool A <;> simp [ih]

/-- Exact correctness of `censusCNF`: for well-formed formulas `φs`, `(censusCNF φs t).sat A` iff
at least `t` formulas in `φs` are satisfiable under `A`. -/
theorem censusCNF_sat_iff (A : Oracle) (φs : List OracleCNF) (t : Nat)
    (hwf : ∀ φ ∈ φs, φ.isWellFormed = true) :
    (censusCNF φs t).sat A ↔ t ≤ satCount A φs := by
  set m := φs.length
  set base := censusSharedVars m
  constructor
  · rintro ⟨σ, hev⟩
    let w := assignToWord σ
    simp only [OracleCNF.eval, OracleCNF.evalWord, censusCNF, List.all_append,
      Bool.and_eq_true] at hev
    have hcnt : t ≤ countTruePrefix w m := sinzCounterClauses_sound m t w hev.1.1
    have hsound := gatedFormulaBlock_sound A 0 base φs hwf w hev.1.2 hev.2
    have hle : countTruePrefix w m ≤ countTruePrefix (φs.map (fun φ => φ.satBool A)) m := by
      have haux : ∀ n ≤ m, countTruePrefix w n ≤
          countTruePrefix (φs.map (fun φ => φ.satBool A)) n := by
        intro n hn; induction n with
        | zero => exact Nat.zero_le 0
        | succ n ihn =>
            unfold countTruePrefix
            have h1 := ihn (by omega)
            cases hbit : w.getD n false
            · simp; omega
            · have hsat : (φs[n]'(by omega)).sat A := hsound n (by omega) (by simpa using hbit)
              have hsatb : (φs[n]'(by omega)).satBool A = true :=
                (OracleCNF.satBool_eq_true_iff A _).mpr hsat
              have hget : (φs.map (fun φ => φ.satBool A)).getD n false = true := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem (by omega)]
                simpa using hsatb
              rw [hget]; simp; omega
      exact haux m le_rfl
    rw [satCount_eq_countTruePrefix]
    exact le_trans hcnt hle
  · intro ht
    let ind : Word := φs.map (fun φ => φ.satBool A)
    have hind_len : ind.length = m := by simp [ind, m]
    have htm : t ≤ m := by
      rw [satCount_eq_countTruePrefix] at ht
      have hle := countTruePrefix_le ind m
      exact le_trans ht hle
    let dpWord : Word :=
      List.ofFn (fun p : Fin ((m + 1) * (m + 1)) =>
        let i := p.val / (m + 1)
        let j := p.val % (m + 1)
        decide (j ≤ countTruePrefix ind i))
    let pref : Word := ind ++ dpWord
    have hpref_len : pref.length = base := by
      simp only [pref, List.length_append, hind_len, dpWord, List.length_ofFn, base, censusSharedVars]
    let full : Word := pref ++ buildWitnessSlices A φs
    have hfull_len : full.length = (censusCNF φs t).numVars := by
      simp only [full, List.length_append, hpref_len, buildWitnessSlices_length, censusCNF, base, m]
    have hget_ind : ∀ i < m, full.getD i false = ind.getD i false := by
      intro i hi
      simp only [full, pref, List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    have hget_dp : ∀ i ≤ m, ∀ j ≤ m,
        full.getD (sinzVar m i j) false = decide (j ≤ countTruePrefix ind i) := by
      intro i hi j hj
      have hidx_lt : i * (m + 1) + j < (m + 1) * (m + 1) := by nlinarith
      have hpref_gt : m + i * (m + 1) + j < pref.length := by
        rw [hpref_len]; unfold base censusSharedVars; omega
      simp only [full, sinzVar, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hpref_gt]
      simp only [pref]
      rw [List.getElem?_append_right (by omega)]
      have hsub : m + i * (m + 1) + j - ind.length = i * (m + 1) + j := by omega
      rw [hsub, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hidx_lt)]
      simp only [dpWord, List.getElem_ofFn, Option.getD_some]
      have hdiv : (i * (m + 1) + j) / (m + 1) = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos m),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (i * (m + 1) + j) % (m + 1) = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]
    refine ⟨wordToAssign (censusCNF φs t).numVars full, ?_⟩
    unfold OracleCNF.eval
    rw [assignToWord_wordToAssign hfull_len]
    unfold OracleCNF.evalWord censusCNF
    simp only [List.all_append, Bool.and_eq_true]
    have hblock := gatedFormulaBlock_complete A 0 base φs hwf full (fun k hk hbit => by
      simp only [Nat.zero_add] at hbit
      rw [hget_ind k hk] at hbit
      have hsat : (φs[k]'hk).sat A := by
        have hget : ind.getD k false = (φs[k]'hk).satBool A := by
          rw [List.getD_eq_getElem?_getD]; simp only [ind, List.getElem?_map, List.getElem?_eq_getElem hk]
          rfl
        rw [hget] at hbit
        exact (OracleCNF.satBool_eq_true_iff A _).mp hbit
      have h := buildWitnessSlices_sat A φs hwf pref k hk hsat
      simpa [full, hpref_len] using h)
    refine ⟨⟨?_, hblock.1⟩, hblock.2⟩
    unfold sinzCounterClauses
    simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [List.all_cons, List.all_nil, Bool.and_true, List.all_map, List.all_eq_true,
        List.mem_range, Function.comp_apply, Clause.evalWord, List.any_cons, List.any_nil,
        Bool.or_false, Literal.evalWord]
      refine ⟨?_, ?_⟩
      · rw [hget_dp 0 (Nat.zero_le m) 0 (Nat.zero_le m)]; simp
      · intro j hj
        rw [hget_dp 0 (Nat.zero_le m) (j + 1) (by omega)]
        simp [countTruePrefix]
    · rw [List.all_eq_true]
      intro c hc
      simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_singleton] at hc
      rcases hc with ⟨i, hi, rfl | hc2⟩
      · simp only [Clause.evalWord, List.any_cons, List.any_nil, Bool.or_false, Literal.evalWord]
        rw [hget_dp (i + 1) (by omega) 0 (Nat.zero_le m)]; simp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
        rcases hc2 with ⟨j, hj, rfl | rfl⟩
        · simp only [Clause.evalWord, List.any_cons, List.any_nil, Bool.or_false, Literal.evalWord]
          rw [hget_dp (i + 1) (by omega) (j + 1) (by omega),
            hget_dp i (by omega) (j + 1) (by omega), hget_ind i hi]
          have hstep : countTruePrefix ind (i + 1) =
              countTruePrefix ind i + (if ind.getD i false then 1 else 0) := rfl
          rw [hstep]
          cases ind.getD i false <;> by_cases h1 : j + 1 ≤ countTruePrefix ind i <;> simp [h1]
        · simp only [Clause.evalWord, List.any_cons, List.any_nil, Bool.or_false, Literal.evalWord]
          rw [hget_dp (i + 1) (by omega) (j + 1) (by omega),
            hget_dp i (by omega) (j + 1) (by omega), hget_dp i (by omega) j (by omega)]
          have hstep : countTruePrefix ind (i + 1) =
              countTruePrefix ind i + (if ind.getD i false then 1 else 0) := rfl
          rw [hstep]
          cases ind.getD i false
          · by_cases h1 : j + 1 ≤ countTruePrefix ind i <;> simp [h1]
          · by_cases h1 : j + 1 ≤ countTruePrefix ind i
            · simp [h1]
            · by_cases h2 : j ≤ countTruePrefix ind i
              · simp [h2]
              · have h3 : ¬ (j + 1 ≤ countTruePrefix ind i + 1) := by omega
                simp [h3]
    · have htm' : t ≤ φs.length := htm
      simp only [htm', ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, Clause.evalWord,
        List.any_cons, List.any_nil, Bool.or_false, Literal.evalWord]
      change full.getD (sinzVar m m t) false = true
      rw [hget_dp m le_rfl t htm]
      rw [satCount_eq_countTruePrefix] at ht
      simp [ind, m, ht]

/-- Exact correctness of `subsetSatCNF`: for well-formed formulas `φs` and candidate bitvectors
`candidates`, `(subsetSatCNF φs candidates).sat A` iff some `u ∈ candidates` has every `1`-bit
pointing to a satisfiable formula in `φs`. -/
theorem subsetSatCNF_sat_iff (A : Oracle) (φs : List OracleCNF) (candidates : List Word)
    (hwf : ∀ φ ∈ φs, φ.isWellFormed = true) :
    (subsetSatCNF φs candidates).sat A ↔
      ∃ u ∈ candidates, ∀ (i : Nat) (hi : i < φs.length),
        u.getD i false = true → (φs[i]'hi).sat A := by
  set m := φs.length
  set r := candidates.length
  set base := m + r
  constructor
  · rintro ⟨σ, hev⟩
    let w := assignToWord σ
    simp only [OracleCNF.eval, OracleCNF.evalWord, subsetSatCNF, List.all_cons, List.all_append,
      Bool.and_eq_true] at hev
    have hsel := hev.1.1
    have himpl := hev.1.2.1
    have hsound := gatedFormulaBlock_sound A 0 base φs hwf w hev.1.2.2 hev.2
    simp only [Clause.evalWord, List.any_map, List.any_eq_true, List.mem_range,
      Function.comp_apply, Literal.evalWord, Bool.false_eq_true, ↓reduceIte] at hsel
    rcases hsel with ⟨t, ht, hsel_t⟩
    refine ⟨candidates[t]'ht, List.getElem_mem ht, fun i hi hui => ?_⟩
    have hget_cand : candidates.getD t [] = candidates[t]'ht := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    have hmem : ([Literal.mk (m + t) true, Literal.mk i false] : Clause) ∈
        (List.range r).flatMap (fun s =>
          let u := candidates.getD s []
          (List.range m).filterMap (fun j =>
            if u.getD j false then some [Literal.mk (m + s) true, Literal.mk j false] else none)) := by
      simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
      refine ⟨t, ht, i, hi, ?_⟩
      rw [hget_cand, hui]; rfl
    have hc := (List.all_eq_true.mp himpl) _ hmem
    simp only [Clause.evalWord, List.any_cons, List.any_nil, Bool.or_false, Literal.evalWord,
      Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hneg | hpos
    · have h1 : w.getD (m + t) false = false := hneg
      have h2 : w.getD (m + t) false = true := hsel_t
      rw [h1] at h2; cases h2
    · exact hsound i hi (by rw [Nat.zero_add]; exact hpos)
  · rintro ⟨u, hu_mem, hu_sat⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hu_mem
    let ind : Word := φs.map (fun φ => φ.satBool A)
    let sel : Word := List.ofFn (fun s : Fin r => decide (s.val = t))
    let pref : Word := ind ++ sel
    have hpref_len : pref.length = base := by simp [pref, ind, sel, base, m, r]
    let full : Word := pref ++ buildWitnessSlices A φs
    have hfull_len : full.length = (subsetSatCNF φs candidates).numVars := by
      simp [full, hpref_len, buildWitnessSlices_length, subsetSatCNF, base, m, r]
    have hget_ind : ∀ i < m, full.getD i false = ind.getD i false := by
      intro i hi
      simp only [full, pref, List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [ind]; omega)]
    have hget_sel : ∀ s < r, full.getD (m + s) false = decide (s = t) := by
      intro s hs
      simp only [full, pref, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [ind, sel, m, r]; omega)]
      rw [List.getElem?_append_right (by simp [ind, m])]
      have hsub : m + s - ind.length = s := by simp [ind, m]
      rw [hsub, List.getElem?_eq_getElem (by simp [sel, hs])]
      simp [sel]
    refine ⟨wordToAssign (subsetSatCNF φs candidates).numVars full, ?_⟩
    unfold OracleCNF.eval
    rw [assignToWord_wordToAssign hfull_len]
    unfold OracleCNF.evalWord subsetSatCNF
    simp only [List.all_cons, List.all_append, Bool.and_eq_true]
    have hblock := gatedFormulaBlock_complete A 0 base φs hwf full (fun k hk hbit => by
      simp only [Nat.zero_add] at hbit
      rw [hget_ind k hk] at hbit
      have hsat : (φs[k]'hk).sat A := by
        have hget : ind.getD k false = (φs[k]'hk).satBool A := by
          rw [List.getD_eq_getElem?_getD]; simp only [ind, List.getElem?_map, List.getElem?_eq_getElem hk]
          rfl
        rw [hget] at hbit
        exact (OracleCNF.satBool_eq_true_iff A _).mp hbit
      have h := buildWitnessSlices_sat A φs hwf pref k hk hsat
      simpa [full, hpref_len] using h)
    refine ⟨⟨?_, ?_, hblock.1⟩, hblock.2⟩
    · simp only [Clause.evalWord, List.any_map, List.any_eq_true, List.mem_range,
        Function.comp_apply, Literal.evalWord]
      exact ⟨t, ht, by rw [hget_sel t ht]; simp⟩
    · rw [List.all_eq_true]
      intro c hc
      simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hc
      rcases hc with ⟨s, hs, i, hi, hopt⟩
      split at hopt
      · rename_i hbit_s
        simp only [Option.some.injEq] at hopt
        subst hopt
        simp only [Clause.evalWord, List.any_cons, List.any_nil, Bool.or_false, Literal.evalWord]
        rw [hget_sel s hs]
        by_cases hst : s = t
        · subst hst
          simp only [decide_true, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.false_or]
          rw [hget_ind i hi]
          have hget_cand : candidates.getD s [] = candidates[s]'hs := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
          rw [hget_cand] at hbit_s
          have hsat_i := hu_sat i hi hbit_s
          have hsatb_i := (OracleCNF.satBool_eq_true_iff A _).mpr hsat_i
          rw [List.getD_eq_getElem?_getD]
          simp only [ind, List.getElem?_map, List.getElem?_eq_getElem hi]
          simpa using hsatb_i
        · simp [hst]
      · cases hopt

/-- **Weight-Uniqueness Lemma (`eq_of_le_and_hammingWeight_eq`):**
If two Boolean vectors `u, v` of equal length satisfy `u ≤ v` pointwise and have the exact same
Hamming weight, then `u = v`. -/
theorem eq_of_le_and_hammingWeight_eq :
    ∀ (u v : Word), u.length = v.length → hammingWeight u = hammingWeight v →
      (∀ i < u.length, u.getD i false = true → v.getD i false = true) → u = v
  | [], [], _, _, _ => rfl
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | a :: us, b :: vs, hlen, hwt, hle => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have htail_le : ∀ i < us.length, us.getD i false = true → vs.getD i false = true := by
        intro i hi hu
        exact hle (i + 1) (by simp; omega) (by simpa using hu)
      have hwt_tail_le : ∀ (xs ys : Word), xs.length = ys.length →
          (∀ i < xs.length, xs.getD i false = true → ys.getD i false = true) →
          hammingWeight xs ≤ hammingWeight ys := by
        intro xs; induction xs with
        | nil => intro ys _ _; simp [hammingWeight]
        | cons x xs ih =>
            intro ys hyl hyle
            cases ys with
            | nil => simp at hyl
            | cons y ys =>
                simp only [List.length_cons, Nat.succ.injEq] at hyl
                have hrec := ih ys hyl (fun i hi h => hyle (i + 1) (by simp; omega) (by simpa using h))
                have h0 := hyle 0 (by simp)
                unfold hammingWeight at hrec ⊢
                simp only [List.count_cons]
                cases x <;> cases y
                · simp at hrec ⊢; exact hrec
                · simp at hrec ⊢; omega
                · have := h0 rfl; cases this
                · simp at hrec ⊢; exact hrec
      have h0 : a = true → b = true := fun ha => hle 0 (by simp) (by simpa using ha)
      have hwt_rec := hwt_tail_le us vs hlen htail_le
      unfold hammingWeight at hwt hwt_rec
      simp only [List.count_cons] at hwt
      cases a <;> cases b
      · congr 1
        exact eq_of_le_and_hammingWeight_eq us vs hlen (by simpa [hammingWeight] using hwt) htail_le
      · simp at hwt; omega
      · have := h0 rfl; cases this
      · congr 1
        simp at hwt
        exact eq_of_le_and_hammingWeight_eq us vs hlen (by simpa [hammingWeight] using hwt) htail_le

/-- `SAT_Oracle A` on the output of `cnfCensusOp` decides `w ≤ hammingWeight (φWords.map (SAT_Oracle A))`. -/
theorem sat_oracle_census_op (A : Oracle) (φWords : List Word) (w : Nat) :
    SAT_Oracle A (evalPrim .cnfCensusOp (pairWord (encodeWordList φWords) (encodeNat w))) =
      decide (w ≤ hammingWeight (φWords.map (SAT_Oracle A))) := by
  simp only [evalPrim, unpairWord_pairWord, decodeWordList_encodeWordList, decodeNat_encodeNat]
  let φs := φWords.map decodeOracleCNFSafe
  have hwf : ∀ φ ∈ φs, φ.isWellFormed = true := by
    intro φ hφ; simp only [φs, List.mem_map] at hφ
    rcases hφ with ⟨u, _, rfl⟩; exact decodeOracleCNFSafe_isWellFormed u
  apply Bool.eq_iff_iff.mpr
  rw [sat_oracle_encodeOracleCNF A _ (censusCNF_isWellFormed φs w hwf),
    censusCNF_sat_iff A φs w hwf, satCount_eq_hammingWeight, decide_eq_true_eq]
  have hmap : φs.map (fun φ => φ.satBool A) = φWords.map (SAT_Oracle A) := by
    simp only [φs, List.map_map]
    apply List.map_congr_left; intro u _; exact decodeOracleCNFSafe_satBool A u
  rw [hmap]

/-- When every candidate in `cands` has length `φWords.length` and exact Hamming weight equal to
`hammingWeight (φWords.map (SAT_Oracle A))`, `SAT_Oracle A` on `cnfSubsetSatOp` decides exact
membership `(φWords.map (SAT_Oracle A)) ∈ cands`. -/
theorem sat_oracle_subsetSat_op_of_weight (A : Oracle) (φWords cands : List Word)
    (hlen : ∀ u ∈ cands, u.length = φWords.length)
    (hwt : ∀ u ∈ cands, hammingWeight u = hammingWeight (φWords.map (SAT_Oracle A))) :
    SAT_Oracle A (evalPrim .cnfSubsetSatOp
        (pairWord (encodeWordList φWords) (encodeWordList cands))) =
      decide (φWords.map (SAT_Oracle A) ∈ cands) := by
  simp only [evalPrim, unpairWord_pairWord, decodeWordList_encodeWordList]
  let φs := φWords.map decodeOracleCNFSafe
  have hwf : ∀ φ ∈ φs, φ.isWellFormed = true := by
    intro φ hφ; simp only [φs, List.mem_map] at hφ
    rcases hφ with ⟨u, _, rfl⟩; exact decodeOracleCNFSafe_isWellFormed u
  apply Bool.eq_iff_iff.mpr
  rw [sat_oracle_encodeOracleCNF A _ (subsetSatCNF_isWellFormed φs cands hwf),
    subsetSatCNF_sat_iff A φs cands hwf, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, husat⟩
    have heq : u = φWords.map (SAT_Oracle A) := by
      apply eq_of_le_and_hammingWeight_eq u (φWords.map (SAT_Oracle A))
      · rw [List.length_map]; exact hlen u hu
      · exact hwt u hu
      · intro i hi hui
        have hi' : i < φWords.length := by rw [← hlen u hu]; exact hi
        have hsat := husat i (by simpa [φs] using hi') hui
        have hsb := (OracleCNF.satBool_eq_true_iff A _).mpr hsat
        simp only [φs, List.getElem_map, decodeOracleCNFSafe_satBool] at hsb
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
        simpa using hsb
    rwa [← heq]
  · intro hmem
    refine ⟨φWords.map (SAT_Oracle A), hmem, fun i hi hui => ?_⟩
    have hi' : i < φWords.length := by simpa [φs] using hi
    have hget : (φWords.map (SAT_Oracle A)).getD i false = SAT_Oracle A (φWords[i]'hi') := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']; rfl
    rw [hget] at hui
    apply (OracleCNF.satBool_eq_true_iff A _).mp
    simp [φs, decodeOracleCNFSafe_satBool, hui]

/-- Exact counts of clauses, literals, guards, and guard atoms emitted by `gatedFormulaBlock`. -/
theorem gatedFormulaBlock_counts (idx off : Nat) (l : List OracleCNF) :
    (gatedFormulaBlock idx off l).1.length = (l.map (fun φ => φ.clauses.length)).sum ∧
    ((gatedFormulaBlock idx off l).1.map List.length).sum =
      (l.map (fun φ => φ.clauses.length)).sum +
        (l.map (fun φ => (φ.clauses.map List.length).sum)).sum ∧
    (gatedFormulaBlock idx off l).2.length = (l.map (fun φ => φ.guards.length)).sum ∧
    ((gatedFormulaBlock idx off l).2.map (fun g => g.guardVars.length + g.query.length)).sum =
      (l.map (fun φ => φ.guards.length)).sum +
        (l.map (fun φ => (φ.guards.map (fun g => g.guardVars.length + g.query.length)).sum)).sum := by
  induction l generalizing idx off with
  | nil => simp [gatedFormulaBlock]
  | cons φ rest ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (idx + 1) (off + φ.numVars)
      simp only [gatedFormulaBlock, OracleCNF.shiftAndGate, List.length_append, List.length_map,
        List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons, h1, h2, h3, h4]
      refine ⟨trivial, ?_, trivial, ?_⟩
      · have hl : (φ.clauses.map (List.length ∘ fun c =>
            { var := idx, neg := true } :: c.map (Literal.shift off))).sum =
            φ.clauses.length + (φ.clauses.map List.length).sum := by
          induction φ.clauses with
          | nil => simp
          | cons c cs ihc => simp; omega
        omega
      · have hg : (φ.guards.map ((fun g => g.guardVars.length + g.query.length) ∘
            OracleGuard.shiftAndGate off idx)).sum =
            φ.guards.length + (φ.guards.map (fun g => g.guardVars.length + g.query.length)).sum := by
          induction φ.guards with
          | nil => simp
          | cons g gs ihg =>
              simp only [List.map_cons, List.sum_cons, Function.comp_apply,
                OracleGuard.shiftAndGate, List.length_cons, List.length_map, ihg]; omega
        omega

/-- Sum of encoded lengths of `φWords.map decodeOracleCNFSafe` is bounded by `16 * (encodeWordList φWords).length`. -/
theorem sum_encodeOracleCNF_safe_le (φWords : List Word) :
    ((φWords.map decodeOracleCNFSafe).map (fun φ => (encodeOracleCNF φ).length)).sum ≤
      16 * (encodeWordList φWords).length := by
  have hφ_enc : ∀ u : Word, (encodeOracleCNF (decodeOracleCNFSafe u)).length ≤ u.length + 15 := by
    intro u; unfold decodeOracleCNFSafe
    cases hd : decodeOracleCNF u with
    | none => simp [unsatOracleCNF, encodeOracleCNF, encodeWordList, encodeClause]
    | some φ =>
        by_cases hw : φ.isWellFormed = true
        · simp only [hw, ↓reduceIte, encodeOracleCNF_decodeOracleCNF_length hd]; omega
        · simp [Bool.eq_false_iff.mpr hw, unsatOracleCNF, encodeOracleCNF, encodeWordList,
            encodeClause]
  induction φWords with
  | nil => simp [encodeWordList]
  | cons u rest ih =>
      simp only [List.map_cons, List.sum_cons, encodeWordList, List.length_cons,
        List.length_append, encodePrefixed_length]
      have := hφ_enc u; omega

/-- Any per-formula count dominated by `(encodeOracleCNF φ).length` sums over
`φWords.map decodeOracleCNFSafe` to at most `16 * (encodeWordList φWords).length`. -/
theorem sum_safe_count_le (φWords : List Word) (f : OracleCNF → Nat)
    (hf : ∀ φ, f φ ≤ (encodeOracleCNF φ).length) :
    ((φWords.map decodeOracleCNFSafe).map f).sum ≤ 16 * (encodeWordList φWords).length := by
  have haux : ∀ l : List OracleCNF,
      (l.map f).sum ≤ (l.map (fun φ => (encodeOracleCNF φ).length)).sum := by
    intro l; induction l with
    | nil => simp
    | cons φ rest ih => simp only [List.map_cons, List.sum_cons]; have := hf φ; omega
  exact le_trans (haux _) (sum_encodeOracleCNF_safe_le φWords)

/-- Polynomial encoded-size bound on `censusCNF (φWords.map decodeOracleCNFSafe) w`. -/
theorem encodeOracleCNF_census_length_le (φWords : List Word) (w : Nat) :
    (encodeOracleCNF (censusCNF (φWords.map decodeOracleCNFSafe) w)).length ≤
      50000 * ((encodeWordList φWords).length + 1) ^ 4 := by
  let S := (encodeWordList φWords).length
  let φs := φWords.map decodeOracleCNFSafe
  have hm : φs.length ≤ S := by
    simp only [φs, List.length_map, S]; exact le_of_lt (length_lt_encodeWordList φWords)
  have hwf : ∀ φ ∈ φs, φ.isWellFormed = true := by
    intro φ hφ; simp only [φs, List.mem_map] at hφ
    rcases hφ with ⟨u, _, rfl⟩; exact decodeOracleCNFSafe_isWellFormed u
  have hV : (censusCNF φs w).numVars ≤ 20 * (S + 1) ^ 2 := by
    simp only [censusCNF, censusSharedVars, totalNumVars]
    have htv := sum_safe_count_le φWords OracleCNF.numVars (fun φ => (oracleCNF_counts_le_encode φ).1)
    nlinarith
  have hsinz_len : (sinzCounterClauses φs.length w).length ≤ 3 * (S + 1) ^ 2 := by
    unfold sinzCounterClauses
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range]
    have hfm : ((List.range φs.length).flatMap (fun i =>
        [[Literal.mk (sinzVar φs.length (i + 1) 0) false]] ++
        (List.range φs.length).flatMap (fun j =>
          [[Literal.mk (sinzVar φs.length (i + 1) (j + 1)) true,
            Literal.mk (sinzVar φs.length i (j + 1)) false, Literal.mk i false],
           [Literal.mk (sinzVar φs.length (i + 1) (j + 1)) true,
            Literal.mk (sinzVar φs.length i (j + 1)) false,
            Literal.mk (sinzVar φs.length i j) false]]))).length = φs.length * (1 + 2 * φs.length) := by
      have hinner : ∀ i : Nat,
          ([[Literal.mk (sinzVar φs.length (i + 1) 0) false]] ++
          (List.range φs.length).flatMap (fun j =>
            [[Literal.mk (sinzVar φs.length (i + 1) (j + 1)) true,
              Literal.mk (sinzVar φs.length i (j + 1)) false, Literal.mk i false],
             [Literal.mk (sinzVar φs.length (i + 1) (j + 1)) true,
              Literal.mk (sinzVar φs.length i (j + 1)) false,
              Literal.mk (sinzVar φs.length i j) false]])).length = 1 + 2 * φs.length := by
        intro i; simp only [List.length_append, List.length_flatMap,
          List.length_cons, List.length_nil]
        have hsum2 : ((List.range φs.length).map (fun _ => 2)).sum = 2 * φs.length := by
          simp [List.map_const', List.sum_replicate, Nat.mul_comm]
        rw [hsum2]
      rw [List.length_flatMap]
      have hm1 : (List.range φs.length).map (fun i =>
          ([[Literal.mk (sinzVar φs.length (i + 1) 0) false]] ++
          (List.range φs.length).flatMap (fun j =>
            [[Literal.mk (sinzVar φs.length (i + 1) (j + 1)) true,
              Literal.mk (sinzVar φs.length i (j + 1)) false, Literal.mk i false],
             [Literal.mk (sinzVar φs.length (i + 1) (j + 1)) true,
              Literal.mk (sinzVar φs.length i (j + 1)) false,
              Literal.mk (sinzVar φs.length i j) false]])).length) =
          (List.range φs.length).map (fun _ => 1 + 2 * φs.length) :=
        List.map_congr_left (fun i _ => hinner i)
      rw [hm1]; simp [List.map_const', List.sum_replicate]
    rw [hfm]; split <;> simp only [List.length_singleton] <;> nlinarith
  have hsinz_lits : ((sinzCounterClauses φs.length w).map List.length).sum ≤
      3 * (sinzCounterClauses φs.length w).length := by
    have hall3 : ∀ c ∈ sinzCounterClauses φs.length w, c.length ≤ 3 := by
      intro c hc; unfold sinzCounterClauses at hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range, List.mem_flatMap] at hc
      rcases hc with ((rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl | ⟨_, _, rfl | rfl⟩⟩) | ht
      · simp
      · simp
      · simp
      · simp
      · simp
      · split at ht <;> simp at ht <;> subst ht <;> simp
    have haux : ∀ cs : List Clause, (∀ c ∈ cs, c.length ≤ 3) →
        (cs.map List.length).sum ≤ 3 * cs.length := by
      intro cs; induction cs with
      | nil => intro _; simp
      | cons c cs ih =>
          intro h; have h1 := h c (List.mem_cons_self ..)
          have h2 := ih (fun u hu => h u (List.mem_cons_of_mem c hu))
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    exact haux _ hall3
  obtain ⟨hb1, hb2, hb3, hb4⟩ := gatedFormulaBlock_counts 0 (censusSharedVars φs.length) φs
  have hc1 := sum_safe_count_le φWords (fun φ => φ.clauses.length)
    (fun φ => (oracleCNF_counts_le_encode φ).2.1)
  have hc2 := sum_safe_count_le φWords (fun φ => (φ.clauses.map List.length).sum)
    (fun φ => (oracleCNF_counts_le_encode φ).2.2.1)
  have hg1 := sum_safe_count_le φWords (fun φ => φ.guards.length)
    (fun φ => (oracleCNF_counts_le_encode φ).2.2.2.1)
  have hg2 := sum_safe_count_le φWords (fun φ => (φ.guards.map (fun g => g.guardVars.length + g.query.length)).sum)
    (fun φ => (oracleCNF_counts_le_encode φ).2.2.2.2)
  have hC : (censusCNF φs w).clauses.length ≤ 20 * (S + 1) ^ 2 := by
    simp only [censusCNF, List.length_append, hb1]; nlinarith
  have hL : ((censusCNF φs w).clauses.map List.length).sum ≤ 50 * (S + 1) ^ 2 := by
    simp only [censusCNF, List.map_append, List.sum_append, hb2]; nlinarith
  have hG : (censusCNF φs w).guards.length ≤ 16 * S := by simp only [censusCNF, hb3]; exact hg1
  have hQ : ((censusCNF φs w).guards.map (fun g => g.guardVars.length + g.query.length)).sum ≤
      32 * S := by
    simp only [censusCNF, hb4]; dsimp only [φs, S] at hg1 hg2 ⊢; omega
  have hbound := encodeOracleCNF_length_le_of_wellFormed _ (censusCNF_isWellFormed φs w hwf)
  have hS2 : S ≤ (S + 1) ^ 2 := by nlinarith
  have hpow4 : (S + 1) ^ 2 * (S + 1) ^ 2 = (S + 1) ^ 4 := by ring
  have hmul : (((censusCNF φs w).clauses.map List.length).sum +
      ((censusCNF φs w).guards.map (fun g => g.guardVars.length + g.query.length)).sum) *
      (16 * (censusCNF φs w).numVars + 48) ≤ (82 * (S + 1) ^ 2) * (368 * (S + 1) ^ 2) :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have h1 : 1 ≤ (S + 1) ^ 4 := Nat.pow_pos (Nat.succ_pos S)
  have h2 : (S + 1) ^ 2 ≤ (S + 1) ^ 4 := by nlinarith
  nlinarith

/-- Arithmetic envelope for `encodeOracleCNF_subsetSat_length_le`. -/
theorem subsetSat_arith_bound (s r0 v c l g q : Nat)
    (hv : v ≤ 17 * s + r0) (hc : c ≤ 1 + r0 * s + 16 * s)
    (hl : l ≤ r0 + 2 * (r0 * s) + 32 * s) (hg : g ≤ 16 * s) (hq : q ≤ 32 * s) :
    4 * v + 10 * c + 30 * g + (l + q) * (16 * v + 48) + 30 ≤ 50000 * (s + r0 + 1) ^ 3 := by
  set T := s + r0 + 1 with hTdef
  have hrS : r0 * s ≤ T ^ 2 := by rw [hTdef]; nlinarith
  have hT2 : T ≤ T ^ 2 := by nlinarith
  have hT3 : T * T ^ 2 = T ^ 3 := by ring
  have h1 : 1 ≤ T ^ 3 := Nat.pow_pos (by omega)
  have h2 : T ^ 2 ≤ T ^ 3 := by nlinarith
  have hmul : (l + q) * (16 * v + 48) ≤ (67 * T ^ 2) * (320 * T) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul' : (l + q) * (16 * v + 48) ≤ 21440 * T ^ 3 := by
    calc (l + q) * (16 * v + 48) ≤ (67 * T ^ 2) * (320 * T) := hmul
    _ = 21440 * (T * T ^ 2) := by ring
    _ = 21440 * T ^ 3 := by rw [hT3]
  nlinarith

/-- Polynomial encoded-size bound on `subsetSatCNF (φWords.map decodeOracleCNFSafe) cands`. -/
theorem encodeOracleCNF_subsetSat_length_le (φWords cands : List Word) :
    (encodeOracleCNF (subsetSatCNF (φWords.map decodeOracleCNFSafe) cands)).length ≤
      50000 * ((encodeWordList φWords).length + cands.length + 1) ^ 3 := by
  let S := (encodeWordList φWords).length
  let r := cands.length
  let φs := φWords.map decodeOracleCNFSafe
  have hm : φs.length ≤ S := by
    simp only [φs, List.length_map, S]; exact le_of_lt (length_lt_encodeWordList φWords)
  have hwf : ∀ φ ∈ φs, φ.isWellFormed = true := by
    intro φ hφ; simp only [φs, List.mem_map] at hφ
    rcases hφ with ⟨u, _, rfl⟩; exact decodeOracleCNFSafe_isWellFormed u
  let implClauses : List Clause := (List.range r).flatMap (fun t =>
    let u := cands.getD t []
    (List.range φs.length).filterMap (fun i =>
      if u.getD i false then some [Literal.mk (φs.length + t) true, Literal.mk i false] else none))
  have himpl_len : implClauses.length ≤ r * S := by
    have hfm_le : ∀ (l : List Nat) (g : Nat → Option Clause), (l.filterMap g).length ≤ l.length := by
      intro l g; induction l with
      | nil => simp
      | cons a as ih => simp only [List.filterMap_cons, List.length_cons]; cases g a <;> simp <;> omega
    have hflat_le : ∀ (l : List Nat) (f : Nat → List Clause) (B : Nat),
        (∀ a ∈ l, (f a).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
      intro l f B hB; induction l with
      | nil => simp
      | cons a as ih =>
          have h1 := hB a (List.mem_cons_self ..)
          have h2 := ih (fun u hu => hB u (List.mem_cons_of_mem a hu))
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
    have := hflat_le (List.range r) (fun t =>
      (List.range φs.length).filterMap (fun i =>
        if (cands.getD t []).getD i false then
          some [Literal.mk (φs.length + t) true, Literal.mk i false]
        else none))
      S (fun t _ => le_trans (hfm_le (List.range φs.length) _) (by simpa using hm))
    simpa [implClauses] using this
  have himpl_lits : (implClauses.map List.length).sum ≤ 2 * implClauses.length := by
    have hall2 : ∀ c ∈ implClauses, c.length ≤ 2 := by
      intro c hc; simp only [implClauses, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hc
      rcases hc with ⟨_, _, _, _, hopt⟩
      split at hopt
      · simp at hopt; subst hopt; simp
      · cases hopt
    have haux : ∀ cs : List Clause, (∀ c ∈ cs, c.length ≤ 2) →
        (cs.map List.length).sum ≤ 2 * cs.length := by
      intro cs; induction cs with
      | nil => intro _; simp
      | cons c cs ih =>
          intro h; have h1 := h c (List.mem_cons_self ..)
          have h2 := ih (fun u hu => h u (List.mem_cons_of_mem c hu))
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    exact haux implClauses hall2
  obtain ⟨hb1, hb2, hb3, hb4⟩ := gatedFormulaBlock_counts 0 (φs.length + r) φs
  have htv := sum_safe_count_le φWords OracleCNF.numVars (fun φ => (oracleCNF_counts_le_encode φ).1)
  have hc1 := sum_safe_count_le φWords (fun φ => φ.clauses.length)
    (fun φ => (oracleCNF_counts_le_encode φ).2.1)
  have hc2 := sum_safe_count_le φWords (fun φ => (φ.clauses.map List.length).sum)
    (fun φ => (oracleCNF_counts_le_encode φ).2.2.1)
  have hg1 := sum_safe_count_le φWords (fun φ => φ.guards.length)
    (fun φ => (oracleCNF_counts_le_encode φ).2.2.2.1)
  have hg2 := sum_safe_count_le φWords (fun φ => (φ.guards.map (fun g => g.guardVars.length + g.query.length)).sum)
    (fun φ => (oracleCNF_counts_le_encode φ).2.2.2.2)
  have hV : (subsetSatCNF φs cands).numVars ≤ 17 * S + r := by
    have : (subsetSatCNF φs cands).numVars = φs.length + cands.length + totalNumVars φs := rfl
    rw [this]; unfold totalNumVars; dsimp only [φs, S, r] at htv hm ⊢; omega
  have hC : (subsetSatCNF φs cands).clauses.length ≤ 1 + r * S + 16 * S := by
    have : (subsetSatCNF φs cands).clauses.length =
        1 + implClauses.length + (gatedFormulaBlock 0 (φs.length + r) φs).1.length := by
      simp only [subsetSatCNF, List.length_cons, List.length_append, implClauses, r]; omega
    rw [this, hb1]; dsimp only [φs, S, r] at hc1 himpl_len ⊢; omega
  have hL : ((subsetSatCNF φs cands).clauses.map List.length).sum ≤ r + 2 * (r * S) + 32 * S := by
    have : ((subsetSatCNF φs cands).clauses.map List.length).sum =
        r + (implClauses.map List.length).sum +
        ((gatedFormulaBlock 0 (φs.length + r) φs).1.map List.length).sum := by
      simp only [subsetSatCNF, List.map_cons, List.sum_cons, List.length_map, List.length_range,
        List.map_append, List.sum_append, implClauses, r]; omega
    rw [this, hb2]; dsimp only [φs, S, r] at hc1 hc2 himpl_lits himpl_len ⊢; omega
  have hG : (subsetSatCNF φs cands).guards.length ≤ 16 * S := by
    have : (subsetSatCNF φs cands).guards.length = (gatedFormulaBlock 0 (φs.length + r) φs).2.length := rfl
    rw [this, hb3]; exact hg1
  have hQ : ((subsetSatCNF φs cands).guards.map (fun g => g.guardVars.length + g.query.length)).sum ≤
      32 * S := by
    have : ((subsetSatCNF φs cands).guards.map (fun g => g.guardVars.length + g.query.length)).sum =
        ((gatedFormulaBlock 0 (φs.length + r) φs).2.map (fun g => g.guardVars.length + g.query.length)).sum := rfl
    rw [this, hb4]; dsimp only [φs, S] at hg1 hg2 ⊢; omega
  exact le_trans (encodeOracleCNF_length_le_of_wellFormed _ (subsetSatCNF_isWellFormed φs cands hwf))
    (subsetSat_arith_bound S r _ _ _ _ _ hV hC hL hG hQ)

/-! ## Section 3: Sauer–Shelah Pushforward and Weight-Guided Binary Search Convergence -/

/-- `increasingTuples M k` contains no duplicate index tuples. -/
theorem increasingTuples_nodup (M k : Nat) : (increasingTuples M k).Nodup := by
  induction M generalizing k with
  | zero => cases k <;> simp [increasingTuples]
  | succ M ih =>
      cases k with
      | zero => simp [increasingTuples]
      | succ k' =>
          unfold increasingTuples
          rw [List.nodup_append]
          refine ⟨ih (k' + 1), (ih k').map (fun a b h => (List.append_inj_left' h rfl)), ?_⟩
          intro a ha b hb hab
          subst hab
          simp only [List.mem_map] at hb
          rcases hb with ⟨t, _, rfl⟩
          have hlt := mem_increasingTuples_lt ha M (by simp)
          omega

/-- Whenever every pattern in `pats` has length `k` and `tuples` consists of length-`k` tuples,
`lookupExclTable tuples pats idx` has length `k` for every length-`k` index tuple `idx`. -/
theorem lookupExclTable_length (tuples : List (List Nat)) (pats : List Word) (k : Nat)
    (hpats : ∀ p ∈ pats, p.length = k) (idx : List Nat) (hidx : idx.length = k) :
    (lookupExclTable tuples pats idx).length = k := by
  unfold lookupExclTable
  cases hf : (tuples.zip pats).find? (fun p => p.1 == idx) with
  | none => simp [hidx]
  | some pr =>
      have hmem := List.mem_of_find?_eq_some hf
      exact hpats pr.2 (List.of_mem_zip hmem).2

/-- On a duplicate-free key list `tuples`, `lookupExclTable tuples (tuples.map f) idx = f idx` for
every `idx ∈ tuples`. -/
theorem lookupExclTable_map_eq {tuples : List (List Nat)} (hnodup : tuples.Nodup)
    (f : List Nat → Word) {idx : List Nat} (hmem : idx ∈ tuples) :
    lookupExclTable tuples (tuples.map f) idx = f idx := by
  unfold lookupExclTable
  induction tuples with
  | nil => cases hmem
  | cons t ts ih =>
      simp only [List.nodup_cons] at hnodup
      simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
      rcases List.mem_cons.mp hmem with rfl | hts
      · simp
      · have hne : (t == idx) = false := beq_false_of_ne (fun heq => hnodup.1 (heq ▸ hts))
        simp only [hne]
        exact ih hnodup.2 hts

/-- Length of `sliceByLens lens v` equals `lens.length`. -/
@[simp] theorem sliceByLens_length (lens : List Nat) (v : Word) :
    (sliceByLens lens v).length = lens.length := by
  induction lens generalizing v with
  | nil => rfl
  | cons l ls ih => simp [sliceByLens, ih]

/-- When `v.length = lens.sum`, the `i`-th slice of `sliceByLens lens v` has exact length `lens[i]`. -/
theorem sliceByLens_getElem_length (lens : List Nat) (v : Word) (hv : v.length = lens.sum) :
    ∀ (i : Nat) (hi : i < lens.length),
      ((sliceByLens lens v)[i]'(by simp [hi])).length = lens[i]'hi := by
  induction lens generalizing v with
  | nil => intro i hi; simp at hi
  | cons l ls ih =>
      simp only [List.sum_cons] at hv
      intro i hi
      cases i with
      | zero => simp [sliceByLens]; omega
      | succ i' =>
          simp only [sliceByLens, List.getElem_cons_succ]
          exact ih (v.drop l) (by simp [hv]) i' (by simpa using hi)

/-- Slicing `(xss.flatten).map S` by `xss.map List.length` recovers `xss.map (List.map S)`. -/
theorem sliceByLens_map_flatten (S : Word → Bool) (xss : List (List Word)) :
    sliceByLens (xss.map List.length) (xss.flatten.map S) = xss.map (List.map S) := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, sliceByLens]
      have hlen : (xs.map S).length = xs.length := List.length_map _
      rw [List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen),
        List.drop_append_of_le_length (le_of_eq hlen.symm), List.drop_of_length_le (le_of_eq hlen),
        List.nil_append, ih]

/-- One-step invariant of `replayRange`: driven by oracle answers `decide (mid ≤ w*)`, the bracket
`(lo, hi)` always contains `w*` and halves its width `hi - lo`. -/
theorem replayRange_step_inv (m wStar : Nat) (h : Word) (lo hi : Nat)
    (hrep : replayRange m h = (lo, hi)) (hlo : lo ≤ wStar) (hhi : wStar ≤ hi) :
    let mid := (lo + hi + 1) / 2
    let b := decide (mid ≤ wStar)
    let (lo', hi') := replayRange m (h ++ [b])
    lo' ≤ wStar ∧ wStar ≤ hi' ∧ hi' - lo' ≤ (hi - lo) / 2 := by
  dsimp only
  have hstep : replayRange m (h ++ [decide ((lo + hi + 1) / 2 ≤ wStar)]) =
      if decide ((lo + hi + 1) / 2 ≤ wStar) then ((lo + hi + 1) / 2, hi)
      else (lo, (lo + hi + 1) / 2 - 1) := by
    unfold replayRange at hrep ⊢; rw [List.foldl_append, hrep]; rfl
  rw [hstep]
  by_cases hmid : (lo + hi + 1) / 2 ≤ wStar
  · simp only [decide_eq_true hmid, ↓reduceIte]
    exact ⟨hmid, hhi, by omega⟩
  · simp only [decide_eq_false hmid, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hlo, by omega, by omega⟩

/-- Multi-step convergence of `replayRange`: after `B` steps with `m < 2^B`, any oracle-guided
history `h` converges to `(w*, w*)`. -/
theorem replayRange_converges (m wStar B : Nat) (hw : wStar ≤ m) (hB : m < 2 ^ B)
    (h : Word) (hlen : h.length = B)
    (hstep : ∀ (t : Nat) (ht : t < B),
      h[t]'(by omega) =
        decide (((replayRange m (h.take t)).1 + (replayRange m (h.take t)).2 + 1) / 2 ≤ wStar)) :
    replayRange m h = (wStar, wStar) := by
  have hinv : ∀ t ≤ B,
      (replayRange m (h.take t)).1 ≤ wStar ∧
      wStar ≤ (replayRange m (h.take t)).2 ∧
      (replayRange m (h.take t)).2 - (replayRange m (h.take t)).1 ≤ m / 2 ^ t := by
    intro t ht
    induction t with
    | zero => simp [replayRange, hw]
    | succ t ih =>
        obtain ⟨hlo, hhi, hspan⟩ := ih (by omega)
        have htake : h.take (t + 1) = h.take t ++ [h[t]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
        rw [htake, hstep t (by omega)]
        set p := replayRange m (h.take t)
        have h1 := replayRange_step_inv m wStar (h.take t) p.1 p.2 rfl hlo hhi
        dsimp only at h1
        refine ⟨h1.1, h1.2.1, ?_⟩
        calc (replayRange m (h.take t ++ [decide ((p.1 + p.2 + 1) / 2 ≤ wStar)])).2 -
              (replayRange m (h.take t ++ [decide ((p.1 + p.2 + 1) / 2 ≤ wStar)])).1
            ≤ (p.2 - p.1) / 2 := h1.2.2
          _ ≤ (m / 2 ^ t) / 2 := Nat.div_le_div_right hspan
          _ = m / 2 ^ (t + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  obtain ⟨hlo, hhi, hspan⟩ := hinv B le_rfl
  rw [List.take_of_length_le (le_of_eq hlen)] at hlo hhi hspan
  have hzero : m / 2 ^ B = 0 := Nat.div_eq_of_lt hB
  rw [hzero] at hspan
  have heq1 : (replayRange m h).1 = wStar := by omega
  have heq2 : (replayRange m h).2 = wStar := by omega
  exact Prod.ext heq1 heq2

/-- One-step invariant of `replayCands`: driven by membership in the left half `xs.take half`,
`v*` remains in the candidate list and `xs.length - 1` halves at every step. -/
theorem replayCands_step_inv (cands : List Word) (vStar : Word) (h : Word)
    (hv : vStar ∈ replayCands cands h) :
    let xs := replayCands cands h
    let b := decide (vStar ∈ xs.take ((xs.length + 1) / 2))
    let xs' := replayCands cands (h ++ [b])
    vStar ∈ xs' ∧ xs'.length - 1 ≤ (xs.length - 1) / 2 := by
  dsimp only
  set xs := replayCands cands h
  have hstep : replayCands cands (h ++ [decide (vStar ∈ xs.take ((xs.length + 1) / 2))]) =
      if decide (vStar ∈ xs.take ((xs.length + 1) / 2)) then xs.take ((xs.length + 1) / 2)
      else xs.drop ((xs.length + 1) / 2) := by
    unfold replayCands; rw [List.foldl_append]; rfl
  rw [hstep]
  by_cases hmem : vStar ∈ xs.take ((xs.length + 1) / 2)
  · simp only [decide_eq_true hmem, ↓reduceIte, List.length_take]
    exact ⟨hmem, by omega⟩
  · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte, List.length_drop]
    have hdrop : vStar ∈ xs.drop ((xs.length + 1) / 2) := by
      have hsp := List.take_append_drop ((xs.length + 1) / 2) xs
      rw [← hsp, List.mem_append] at hv
      exact hv.resolve_left hmem
    exact ⟨hdrop, by omega⟩

/-- Multi-step convergence of `replayCands`: after `B` steps with `cands.length ≤ 2^B`, any
oracle-guided history `h` shrinks `cands` down to the singleton `[v*]`. -/
theorem replayCands_converges (cands : List Word) (vStar : Word) (B : Nat)
    (hv : vStar ∈ cands) (hB : cands.length ≤ 2 ^ B)
    (h : Word) (hlen : h.length = B)
    (hstep : ∀ (t : Nat) (ht : t < B),
      let xs := replayCands cands (h.take t)
      h[t]'(by omega) = decide (vStar ∈ xs.take ((xs.length + 1) / 2))) :
    replayCands cands h = [vStar] := by
  have hinv : ∀ t ≤ B,
      vStar ∈ replayCands cands (h.take t) ∧
      (replayCands cands (h.take t)).length - 1 ≤ (cands.length - 1) / 2 ^ t := by
    intro t ht; induction t with
    | zero => simp [replayCands, hv]
    | succ t ih =>
        obtain ⟨hvt, hlt⟩ := ih (by omega)
        have htake : h.take (t + 1) = h.take t ++ [h[t]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
        rw [htake, hstep t (by omega)]
        have h1 := replayCands_step_inv cands vStar (h.take t) hvt
        dsimp only at h1
        refine ⟨h1.1, ?_⟩
        calc (replayCands cands _).length - 1
            ≤ ((replayCands cands (h.take t)).length - 1) / 2 := h1.2
          _ ≤ ((cands.length - 1) / 2 ^ t) / 2 := Nat.div_le_div_right hlt
          _ = (cands.length - 1) / 2 ^ (t + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  obtain ⟨hvB, hlB⟩ := hinv B le_rfl
  rw [List.take_of_length_le (le_of_eq hlen)] at hvB hlB
  have hpos : 1 ≤ cands.length := List.length_pos_of_mem hv
  have hzero : (cands.length - 1) / 2 ^ B = 0 := Nat.div_eq_of_lt (by omega)
  rw [hzero] at hlB
  have hlen1 : (replayCands cands h).length = 1 := by
    have := List.length_pos_of_mem hvB; omega
  cases hres : replayCands cands h with
  | nil => rw [hres] at hvB; cases hvB
  | cons u us =>
      rw [hres] at hlen1 hvB
      cases us with
      | cons _ _ => simp at hlen1
      | nil => simp at hvB; subst hvB; rfl

/-- `replayCands cands h` is always a sublist-length subset of `cands`, so its length is `≤ cands.length`
and every element of `replayCands cands h` belongs to `cands`. -/
theorem replayCands_subset_and_length (cands : List Word) (h : Word) :
    (∀ u ∈ replayCands cands h, u ∈ cands) ∧ (replayCands cands h).length ≤ cands.length := by
  induction h using List.reverseRecOn with
  | nil => exact ⟨fun _ hu => hu, le_rfl⟩
  | append_singleton hs b ih =>
      unfold replayCands
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      change (∀ u ∈ (if b then (replayCands cands hs).take _ else (replayCands cands hs).drop _),
          u ∈ cands) ∧
        (if b then (replayCands cands hs).take _ else (replayCands cands hs).drop _).length ≤
          cands.length
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_drop]
        exact ⟨fun u hu => ih.1 u (List.mem_of_mem_drop hu), by omega⟩
      · simp only [↓reduceIte, List.length_take]
        exact ⟨fun u hu => ih.1 u (List.mem_of_mem_take hu), by omega⟩


end PNP.BFT97SauerBinarySearchCore
