/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OlkhovskyO21LinConjGrammarCore

/-!
# `LL(k)`-to-Aligned-`LL(1)` Collapse and Stack-Set Cardinality Bound (`PNP.OlkhovskyO21AlignedNormalizationTheorem`)

This module completes the structural-induction proofs for Section 4 (`Theorem 1`, `Claims 7–15`)
and Section 5 (`Lemmas 6–8`) of Ilya Olkhovsky and Alexander Okhotin,
*On LL(k) linear conjunctive grammars* (`arXiv:2112.08014v1`, Dec 2021), strictly without Mathlib:

1. **Short-Rule Elimination (`Lemma 4`, `Claims 7–11`):**
   - `olkhovsky21_claim7_shift_sound` (`Claim 7`) and `olkhovsky21_claim8_shift_complete` (`Claim 8`):
     exact yield characterization `L_{G'}(A_u) = { y u | y ∈ L_G(A) }`.
   - `olkhovsky21_claim9_shift_subtree` (`Claim 9`): parse-tree subtree correspondence plus
     empty-follower invariant `|s| < k - 1 → r = []`.
   - `olkhovsky21_claim10_no_short_rules` (`Claim 10`), `olkhovsky21_claim11_shift_llk` (`Claim 11`),
     and `olkhovsky21_elim_short_rules` (**Lemma 4**).
2. **Left-Buffer `LL(1)` Reduction (`Lemma 5`, `Claims 12–15`, `k ≥ 2`):**
   - `olkhovsky21_claim12_buf_complete` (`Claim 12`), `olkhovsky21_claim13_buf_sound` (`Claim 13`),
     `olkhovsky21_claim14_buf_subtree` (`Claim 14`), `olkhovsky21_claim15_buf_ll1` (`Claim 15`),
     `olkhovsky21_llk_to_ll1_no_short` (**Lemma 5**), and `olkhovsky21_llk_to_ll_pred`
     (`LL(k) → LL(k - 1)` for `k ≥ 2`).
3. **Hierarchy Collapse (`Theorem 1`):**
   - `olkhovsky21_llk_to_aligned_ll1`: every `LL(k)` linear conjunctive grammar (`k : Nat`,
     handling `k = 0`, `k = 1`, and `k ≥ 2`) admits an equivalent aligned `LL(1)` linear conjunctive
     grammar over the exact same terminal alphabet.
4. **Aligned `LL(1)` Stack-Set Parser and Cardinality Bound (`Lemmas 6–8`):**
   - `stackStep`, `stackTrace`, `stackParserAccepts`, `olkhovsky21_lemma6_stack_sound` (**Lemma 6**),
     `olkhovsky21_lemma7_stack_complete` (**Lemma 7**), and `olkhovsky21_stack_card_le_nonterms`
     (**Lemma 8**: functional suffix uniqueness and `|Z_i| ≤ |N|` on every member `w ∈ L(G)`).

## References

- I. Olkhovsky and A. Okhotin, *On LL(k) linear conjunctive grammars*,
  `arXiv:2112.08014v1 [cs.FL]`, December 2021.
-/

namespace PNP.OlkhovskyO21AlignedNormalizationTheorem

open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Lemma 4 — Short-Rule Elimination (`Claims 7–11`) -/

/-- `shiftLookaheadGrammar G k` preserves the aligned property (`Definition 5`). -/
theorem shiftLookaheadGrammar_aligned {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} (hal : IsAligned G) (k : Nat) :
    IsAligned (shiftLookaheadGrammar G k) := by
  intro r hr
  simp only [shiftLookaheadGrammar, shiftLookaheadRules, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨r0, hr0, u, _, rfl⟩
  have h0 := hal r0 hr0
  cases hrhs : r0.rhs with
  | term _ => trivial
  | conj cs =>
      rw [hrhs] at h0
      rcases h0 with ⟨hne, a, ha⟩
      refine ⟨by simp [hne], a, fun c' hc' => ?_⟩
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      exact ha c hc

/-- Helper extracting the original `G`-rule from a rule of `shiftLookaheadGrammar G k`. -/
private theorem mem_shiftLookaheadRules_iff {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {k : Nat} {A : N} {u : List Sym} {rhs' : LCGRHS Sym (ShiftNT Sym N)} :
    ⟨(A, u), rhs'⟩ ∈ (shiftLookaheadGrammar G k).rules ↔
      u ∈ wordsUpTo G.terminals (k - 1) ∧
      ∃ rhs, ⟨A, rhs⟩ ∈ G.rules ∧ shiftRHS (k - 1) u rhs = rhs' := by
  simp only [shiftLookaheadGrammar, shiftLookaheadRules, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨r0, hr0, u0, hu0, heq⟩
    injection heq with hlhs hrhs
    injection hlhs with hA hu
    subst hA; subst hu
    refine ⟨hu0, r0.rhs, ?_, hrhs⟩
    cases r0; exact hr0
  · rintro ⟨hu, rhs, hr, rfl⟩
    exact ⟨⟨A, rhs⟩, hr, u, hu, rfl⟩

/-- **Claim 7 (Soundness & Erased Tree Construction for Lemma 4):** Every valid parse tree `t'`
    in `shiftLookaheadGrammar G k` rooted at `(A, u)` defines a string `y ++ u`, where `y` is
    defined by a valid parse tree `t` in `G` rooted at `A`, and every subtree `(B, s)` of `t'` at
    `(l, r)` corresponds to a `B`-subtree of `t` at `(l, r₀)` with `s ++ r = r₀ ++ u`,
    `sub'.yield = sub.yield ++ s`, and `shiftRHS (k - 1) s sub.rootRHS = sub'.rootRHS`. -/
theorem olkhovsky21_claim7_shift_sound {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {k : Nat} {t' : LCGParseTree Sym (ShiftNT Sym N)} {A : N}
    {u : List Sym}
    (hv' : ValidTree (shiftLookaheadGrammar G k) t') (hr' : t'.root = (A, u)) :
    ∃ t, ValidTree G t ∧ t.root = A ∧ t'.yield = t.yield ++ u ∧
      shiftRHS (k - 1) u t.rootRHS = t'.rootRHS ∧
      ∀ l r sub' B s, SubtreeOcc t' l r sub' → sub'.root = (B, s) →
        ∃ sub r₀, SubtreeOcc t l r₀ sub ∧ sub.root = B ∧
          sub'.yield = sub.yield ++ s ∧ s ++ r = r₀ ++ u ∧
          shiftRHS (k - 1) s sub.rootRHS = sub'.rootRHS := by
  have aux : ∀ n (t' : LCGParseTree Sym (ShiftNT Sym N)) (A : N) (u : List Sym),
      t'.height ≤ n → ValidTree (shiftLookaheadGrammar G k) t' → t'.root = (A, u) →
      ∃ t, ValidTree G t ∧ t.root = A ∧ t'.yield = t.yield ++ u ∧
        shiftRHS (k - 1) u t.rootRHS = t'.rootRHS ∧
        ∀ l r sub' B s, SubtreeOcc t' l r sub' → sub'.root = (B, s) →
          ∃ sub r₀, SubtreeOcc t l r₀ sub ∧ sub.root = B ∧
            sub'.yield = sub.yield ++ s ∧ s ++ r = r₀ ++ u ∧
            shiftRHS (k - 1) s sub.rootRHS = sub'.rootRHS := by
    intro n
    induction n with
    | zero =>
        intro t' A u hle hv' hr'
        cases t' with
        | term lhs w =>
            simp only [LCGParseTree.root] at hr'; subst hr'
            rcases mem_shiftLookaheadRules_iff.mp hv' with ⟨_, rhs, hrule, hsh⟩
            cases rhs with
            | conj _ => simp [shiftRHS] at hsh
            | term y =>
                simp only [shiftRHS, LCGRHS.term.injEq] at hsh
                refine ⟨.term A y, hrule, rfl, hsh.symm, by simp [LCGParseTree.rootRHS, shiftRHS, hsh],
                  fun l r sub' B s hocc hsr => ?_⟩
                cases hocc with
                | here =>
                    simp only [LCGParseTree.root, Prod.mk.injEq] at hsr
                    rcases hsr with ⟨rfl, rfl⟩
                    exact ⟨.term A y, [], .here _, rfl, hsh.symm, by simp,
                      by simp [LCGParseTree.rootRHS, shiftRHS, hsh]⟩
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro t' A u hle hv' hr'
        cases t' with
        | term lhs w =>
            simp only [LCGParseTree.root] at hr'; subst hr'
            rcases mem_shiftLookaheadRules_iff.mp hv' with ⟨_, rhs, hrule, hsh⟩
            cases rhs with
            | conj _ => simp [shiftRHS] at hsh
            | term y =>
                simp only [shiftRHS, LCGRHS.term.injEq] at hsh
                refine ⟨.term A y, hrule, rfl, hsh.symm, by simp [LCGParseTree.rootRHS, shiftRHS, hsh],
                  fun l r sub' B s hocc hsr => ?_⟩
                cases hocc with
                | here =>
                    simp only [LCGParseTree.root, Prod.mk.injEq] at hsr
                    rcases hsr with ⟨rfl, rfl⟩
                    exact ⟨.term A y, [], .here _, rfl, hsh.symm, by simp,
                      by simp [LCGParseTree.rootRHS, shiftRHS, hsh]⟩
        | conj lhs cs' w ch' =>
            simp only [LCGParseTree.root] at hr'; subst hr'
            rcases hv' with ⟨hrule', _, hch'⟩
            rcases mem_shiftLookaheadRules_iff.mp hrule' with ⟨_, rhs, hrule, hsh⟩
            cases rhs with
            | term _ => simp [shiftRHS] at hsh
            | conj cs =>
                simp only [shiftRHS, LCGRHS.conj.injEq] at hsh
                subst hsh
                have hne : cs ≠ [] := (G.rules_wf _ hrule).2.1
                have hfor_y : ∀ y_tot, w = y_tot ++ u →
                    ∀ cs₀ ch₀', ValidChildren (shiftLookaheadGrammar G k)
                      (cs₀.map (shiftConjunct (k - 1) u)) w ch₀' →
                      (∀ c' u', ChildPair (cs₀.map (shiftConjunct (k - 1) u)) ch₀' c' u' →
                        u'.height ≤ n) →
                      ∃ ch₀, ValidChildren G cs₀ y_tot ch₀ ∧
                        ∀ c' u', ChildPair (cs₀.map (shiftConjunct (k - 1) u)) ch₀' c' u' →
                          ∀ l r sub' B s, SubtreeOcc u' l r sub' → sub'.root = (B, s) →
                            ∃ c t_c sub r₀, ChildPair cs₀ ch₀ c t_c ∧ SubtreeOcc t_c l r₀ sub ∧
                              c'.left = c.left ∧ sub.root = B ∧ sub'.yield = sub.yield ++ s ∧
                              s ++ (r ++ c'.right) = (r₀ ++ c.right) ++ u ∧
                              shiftRHS (k - 1) s sub.rootRHS = sub'.rootRHS := by
                  intro y_tot hw_eq cs₀
                  induction cs₀ with
                  | nil =>
                      intro ch₀' hvc _
                      cases ch₀' with
                      | nil => exact ⟨.nil, trivial, fun _ _ hp => by cases hp⟩
                      | cons _ _ => cases hvc
                  | cons c0 cs0 ih0 =>
                      intro ch₀' hvc hht
                      cases ch₀' with
                      | nil => cases hvc
                      | cons u0' us0' =>
                          rcases hvc with ⟨hu0'v, hu0'r, hu0's, hus0'⟩
                          rcases ih u0' c0.nt (firstK (k - 1) (c0.right ++ u))
                            (hht _ u0' (.head ..)) hu0'v hu0'r with
                            ⟨t0, ht0v, ht0r, ht0y, _, ht0occ⟩
                          rcases ih0 us0' hus0' (fun c' u' hp => hht c' u' (.tail hp)) with
                            ⟨ts0, hts0v, hts0occ⟩
                          have hsplit0 : c0.left ++ t0.yield ++ c0.right = y_tot := by
                            apply append_cancel_right (r := u)
                            rw [← hw_eq, ← hu0's, ht0y]
                            simp only [shiftConjunct, firstK, List.append_assoc,
                              List.take_append_drop]
                          refine ⟨.cons t0 ts0, ⟨ht0v, ht0r, hsplit0, hts0v⟩, ?_⟩
                          intro c' u' hp l r sub' B s hocc hsr
                          cases hp with
                          | head =>
                              rcases ht0occ l r sub' B s hocc hsr with
                                ⟨sub, r₀, hsub, hsubr, hsuby, hsr_eq, hsh_eq⟩
                              refine ⟨c0, t0, sub, r₀, .head .., hsub, rfl, hsubr, hsuby, ?_, hsh_eq⟩
                              calc s ++ (r ++ (c0.right ++ u).drop (k - 1))
                                  = (s ++ r) ++ (c0.right ++ u).drop (k - 1) := by
                                      simp [List.append_assoc]
                                _ = (r₀ ++ firstK (k - 1) (c0.right ++ u)) ++
                                      (c0.right ++ u).drop (k - 1) := by rw [hsr_eq]
                                _ = r₀ ++ (firstK (k - 1) (c0.right ++ u) ++
                                      (c0.right ++ u).drop (k - 1)) := by
                                      simp [List.append_assoc]
                                _ = r₀ ++ (c0.right ++ u) := by
                                      simp only [firstK, List.take_append_drop]
                                _ = (r₀ ++ c0.right) ++ u := by simp [List.append_assoc]
                          | tail hp' =>
                              rcases hts0occ c' u' hp' l r sub' B s hocc hsr with
                                ⟨c, tc, sub, r₀, hpc, hsub, hcl, hsubr, hsuby, hsr_eq, hsh_eq⟩
                              exact ⟨c, tc, sub, r₀, .tail hpc, hsub, hcl, hsubr, hsuby, hsr_eq,
                                hsh_eq⟩
                have hbuild : ∃ y_tot ch, w = y_tot ++ u ∧ ValidChildren G cs y_tot ch ∧
                    ∀ c' u', ChildPair (cs.map (shiftConjunct (k - 1) u)) ch' c' u' →
                      ∀ l r sub' B s, SubtreeOcc u' l r sub' → sub'.root = (B, s) →
                        ∃ c t_c sub r₀, ChildPair cs ch c t_c ∧ SubtreeOcc t_c l r₀ sub ∧
                          c'.left = c.left ∧ sub.root = B ∧ sub'.yield = sub.yield ++ s ∧
                          s ++ (r ++ c'.right) = (r₀ ++ c.right) ++ u ∧
                          shiftRHS (k - 1) s sub.rootRHS = sub'.rootRHS := by
                  cases cs with
                  | nil => exact absurd rfl hne
                  | cons c0 cs0 =>
                      cases ch' with
                      | nil => cases hch'
                      | cons u0' us0' =>
                          have hu0'h : u0'.height ≤ n := by
                            simp only [LCGParseTree.height, LCGTreeList.maxHeight] at hle
                            exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)
                          rcases ih u0' c0.nt (firstK (k - 1) (c0.right ++ u)) hu0'h
                            hch'.1 hch'.2.1 with ⟨t0, _, _, hy0, _, _⟩
                          let y_tot := c0.left ++ t0.yield ++ c0.right
                          have hw_eq : w = y_tot ++ u := by
                            rw [← hch'.2.2.1, hy0]
                            simp only [shiftConjunct, y_tot, List.append_assoc, firstK,
                              List.take_append_drop]
                          rcases hfor_y y_tot hw_eq (c0 :: cs0) (.cons u0' us0') hch'
                            (fun c' u' hp => by
                              have := childPair_height_le hp
                              simp only [LCGParseTree.height] at hle; omega) with ⟨ch, hchv, hchmap⟩
                          exact ⟨y_tot, ch, hw_eq, hchv, hchmap⟩
                rcases hbuild with ⟨y_tot, ch, hw_eq, hchv, hchmap⟩
                refine ⟨.conj A cs y_tot ch, ⟨hrule, hne, hchv⟩, rfl, hw_eq, rfl,
                  fun l r sub' B s hocc hsr => ?_⟩
                cases hocc with
                | here =>
                    simp only [LCGParseTree.root, Prod.mk.injEq] at hsr
                    rcases hsr with ⟨rfl, rfl⟩
                    exact ⟨.conj A cs y_tot ch, [], .here _, rfl, hw_eq, by simp, rfl⟩
                | @step _ _ _ _ c' u' _ l' r' hp hsub =>
                    rcases hchmap c' u' hp l' r' sub' B s hsub hsr with
                      ⟨c, t_c, sub, r₀, hpc, hsub_t, hcl, hsubr, hsuby, hsr_eq, hsh_eq⟩
                    rw [hcl]
                    exact ⟨sub, r₀ ++ c.right, SubtreeOcc.step hpc hsub_t, hsubr, hsuby, hsr_eq,
                      hsh_eq⟩
  exact aux t'.height t' A u (Nat.le_refl _) hv' hr'

/-- Helper converting a universal conjunct tree witness into `ValidChildren`. -/
private theorem validChildren_of_all_aux {Sym N : Type} {G : LCGGrammar Sym N}
    {cs : List (Conjunct Sym N)} {w : List Sym}
    (h : ∀ c ∈ cs, ∃ t, ValidTree G t ∧ t.root = c.nt ∧ c.left ++ t.yield ++ c.right = w) :
    ∃ ch, ValidChildren G cs w ch := by
  induction cs with
  | nil => exact ⟨.nil, trivial⟩
  | cons c cs ih =>
      rcases h c (List.mem_cons_self ..) with ⟨t, ht, hroot, hsplit⟩
      rcases ih (fun c' hc' => h c' (List.mem_cons_of_mem c hc')) with ⟨ts, hts⟩
      exact ⟨.cons t ts, ht, hroot, hsplit, hts⟩

/-- **Claim 8 (Completeness for Lemma 4):** Every valid parse tree `t` in `G` rooted at `A`
    yielding `y` lifts, for any suffix `u ∈ Σ^{≤ k - 1}`, to a valid parse tree in
    `shiftLookaheadGrammar G k` rooted at `(A, u)` yielding `y ++ u`. -/
theorem olkhovsky21_claim8_shift_complete {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {k : Nat} {t : LCGParseTree Sym N} (hv : ValidTree G t) :
    ∀ u ∈ wordsUpTo G.terminals (k - 1),
      ∃ t', ValidTree (shiftLookaheadGrammar G k) t' ∧
        t'.root = (t.root, u) ∧ t'.yield = t.yield ++ u := by
  have aux : ∀ n (t : LCGParseTree Sym N), t.height ≤ n → ValidTree G t →
      ∀ u ∈ wordsUpTo G.terminals (k - 1),
        ∃ t', ValidTree (shiftLookaheadGrammar G k) t' ∧
          t'.root = (t.root, u) ∧ t'.yield = t.yield ++ u := by
    intro n
    induction n with
    | zero =>
        intro t hle hv u hu
        cases t with
        | term A y =>
            have hrule' : ⟨(A, u), .term (y ++ u)⟩ ∈ (shiftLookaheadGrammar G k).rules :=
              mem_shiftLookaheadRules_iff.mpr ⟨hu, .term y, hv, rfl⟩
            exact ⟨.term (A, u) (y ++ u), hrule', rfl, rfl⟩
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro t hle hv u hu
        cases t with
        | term A y =>
            have hrule' : ⟨(A, u), .term (y ++ u)⟩ ∈ (shiftLookaheadGrammar G k).rules :=
              mem_shiftLookaheadRules_iff.mpr ⟨hu, .term y, hv, rfl⟩
            exact ⟨.term (A, u) (y ++ u), hrule', rfl, rfl⟩
        | conj A cs w ch =>
            rcases hv with ⟨hrule, hne, hch⟩
            have hrule' : ⟨(A, u), shiftRHS (k - 1) u (.conj cs)⟩ ∈
                (shiftLookaheadGrammar G k).rules :=
              mem_shiftLookaheadRules_iff.mpr ⟨hu, .conj cs, hrule, rfl⟩
            have hwf := (G.rules_wf _ hrule).2
            rcases mem_wordsUpTo.mp hu with ⟨_, huterm⟩
            have hall : ∀ c' ∈ cs.map (shiftConjunct (k - 1) u),
                ∃ u', ValidTree (shiftLookaheadGrammar G k) u' ∧ u'.root = c'.nt ∧
                  c'.left ++ u'.yield ++ c'.right = w ++ u := by
              intro c' hc'
              rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
              rcases exists_childPair_of_mem hch hc with ⟨tc, hp⟩
              rcases validChildren_childPair hch hp with ⟨htcv, htcr, htcs, _⟩
              have htch : tc.height ≤ n := by
                have := childPair_height_le hp
                simp only [LCGParseTree.height] at hle; omega
              have hvu_mem : firstK (k - 1) (c.right ++ u) ∈ wordsUpTo G.terminals (k - 1) := by
                rw [mem_wordsUpTo]
                refine ⟨firstK_length_le _ _, fun a ha => ?_⟩
                have ha' := List.mem_of_mem_take ha
                exact (List.mem_append.mp ha').elim ((hwf.2 c hc).2.2 a) (huterm a)
              rcases ih tc htch htcv (firstK (k - 1) (c.right ++ u)) hvu_mem with
                ⟨u', hu'v, hu'r, hu'y⟩
              refine ⟨u', hu'v, by simp [shiftConjunct, hu'r, htcr], ?_⟩
              simp only [shiftConjunct, hu'y, List.append_assoc, firstK, List.take_append_drop]
              rw [← htcs]; simp [List.append_assoc]
            rcases validChildren_of_all_aux hall with ⟨ch', hch'⟩
            exact ⟨.conj (A, u) (cs.map (shiftConjunct (k - 1) u)) (w ++ u) ch',
              ⟨hrule', by simp [hne], hch'⟩, rfl, rfl⟩
  exact aux t.height t (Nat.le_refl _) hv

/-- Auxiliary induction proving the empty-follower clause of **Claim 9**. -/
private theorem shift_short_follower_aux {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {k : Nat} {t' sub' : LCGParseTree Sym (ShiftNT Sym N)}
    {l r : List Sym}
    (hv' : ValidTree (shiftLookaheadGrammar G k) t')
    (hocc : SubtreeOcc t' l r sub') :
    ∀ r_ext, (t'.root.2.length < k - 1 → r_ext = []) →
      sub'.root.2.length < k - 1 → r ++ r_ext = [] := by
  induction hocc with
  | here t =>
      intro r_ext hbase hs
      simpa using hbase hs
  | @step A_u cs' w ch' c' child sub_i l_i r_i hp hsub ih =>
      intro r_ext hbase hs
      rcases hv' with ⟨hrule', _, hch'⟩
      rcases A_u with ⟨A, u⟩
      rcases mem_shiftLookaheadRules_iff.mp hrule' with ⟨_, rhs, _, hsh⟩
      cases rhs with
      | term _ => simp [shiftRHS] at hsh
      | conj cs =>
          simp only [shiftRHS, LCGRHS.conj.injEq] at hsh
          subst hsh
          rcases validChildren_childPair hch' hp with ⟨hcval, hcr, _, hcmem⟩
          rcases List.mem_map.mp hcmem with ⟨c, _, rfl⟩
          have hchild_inv : child.root.2.length < k - 1 →
              (shiftConjunct (k - 1) u c).right ++ r_ext = [] := by
            intro hlt
            rw [hcr] at hlt
            simp only [shiftConjunct, firstK, List.length_take] at hlt
            have hvu_lt : (c.right ++ u).length < k - 1 := by omega
            have hdrop : (c.right ++ u).drop (k - 1) = [] :=
              List.drop_eq_nil_of_le (Nat.le_of_lt hvu_lt)
            have hu_lt : u.length < k - 1 := by
              simp only [List.length_append] at hvu_lt; omega
            have hrext0 : r_ext = [] := hbase hu_lt
            simp [shiftConjunct, hdrop, hrext0]
          have hrec := ih hcval ((shiftConjunct (k - 1) u c).right ++ r_ext) hchild_inv hs
          simpa [List.append_assoc] using hrec

/-- **Claim 9 (Subtree Correspondence + Empty-Follower Invariant for Lemma 4):**
    For every parse tree `t'` of `shiftLookaheadGrammar G k` rooted at `(G.start, [])` and every
    `(B, s)`-subtree `sub'` at `(l, r)`:
    1. There exists a parse tree `t` in `G` rooted at `G.start` with `t.yield = t'.yield` and a
       `B`-subtree `sub` of `t` at `(l, s ++ r)` satisfying `sub'.yield = sub.yield ++ s` and
       `shiftRHS (k - 1) s sub.rootRHS = sub'.rootRHS`.
    2. If `s.length < k - 1`, then `r = []`. -/
theorem olkhovsky21_claim9_shift_subtree {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {k : Nat} {t' sub' : LCGParseTree Sym (ShiftNT Sym N)}
    {l r : List Sym} {B : N} {s : List Sym}
    (hv' : ValidTree (shiftLookaheadGrammar G k) t')
    (hroot' : t'.root = (G.start, []))
    (hocc' : SubtreeOcc t' l r sub')
    (hsr' : sub'.root = (B, s)) :
    (∃ t sub, ValidTree G t ∧ t.root = G.start ∧ t.yield = t'.yield ∧
      SubtreeOcc t l (s ++ r) sub ∧ sub.root = B ∧
      sub'.yield = sub.yield ++ s ∧ shiftRHS (k - 1) s sub.rootRHS = sub'.rootRHS) ∧
    (s.length < k - 1 → r = []) := by
  refine ⟨?_, ?_⟩
  · rcases olkhovsky21_claim7_shift_sound hv' hroot' with ⟨t, hv, hrt, hy, _, hmap⟩
    rcases hmap l r sub' B s hocc' hsr' with ⟨sub, r₀, hocc, hsubr, hsuby, hsr_eq, hsh_eq⟩
    simp only [List.append_nil] at hy hsr_eq
    rw [← hsr_eq] at hocc
    exact ⟨t, sub, hv, hrt, hy.symm, hocc, hsubr, hsuby, hsh_eq⟩
  · intro hs
    have h := shift_short_follower_aux hv' hocc' [] (fun _ => rfl) (by rw [hsr']; exact hs)
    simpa using h

/-- **Claim 10 (Lemma 4 eliminates all short rules):** `shiftLookaheadGrammar G k` has no short
    rules for lookahead `k`. -/
theorem olkhovsky21_claim10_no_short_rules {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (k : Nat) :
    NoShortRules (shiftLookaheadGrammar G k) k := by
  intro t' l r Au y' hv' hroot' hocc' hr
  rcases Au with ⟨A, u⟩
  rcases olkhovsky21_claim9_shift_subtree hv' hroot' hocc' rfl with
    ⟨⟨_, sub, _, _, _, _, _, hy, _⟩, hemp⟩
  have hge : k - 1 ≤ u.length := Nat.le_of_not_lt fun hlt => hr (hemp hlt)
  simp only [LCGParseTree.yield] at hy
  rw [hy, List.length_append]
  omega

/-- **Claim 11 (Lemma 4 preserves `LL(k)`):** `shiftLookaheadTable G tbl k` is a valid `LL(k)`
    table for `shiftLookaheadGrammar G k`. -/
theorem olkhovsky21_claim11_shift_llk {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k : Nat}
    (hll : IsLLk G tbl k) :
    IsLLk (shiftLookaheadGrammar G k) (shiftLookaheadTable G tbl k) k where
  table_sound Au x rhs' h := by
    rcases Au with ⟨A, u⟩
    simp only [shiftLookaheadTable] at h
    split at h
    · next hu =>
        cases ht : tbl A x with
        | none => simp [ht] at h
        | some rhs =>
            simp only [ht, Option.map_some, Option.some.injEq] at h
            subst h
            exact mem_shiftLookaheadRules_iff.mpr ⟨hu, rhs, hll.table_sound A x rhs ht, rfl⟩
    · cases h
  predict t' l r sub' hv' hroot' hocc' := by
    cases hsr : sub'.root with
    | mk B s =>
        rcases olkhovsky21_claim9_shift_subtree hv' hroot' hocc' hsr with
          ⟨⟨t, sub, hv, hrt, _, hocc, hsubr, hsuby, hsh⟩, _⟩
        have hsubv' := (subtreeOcc_props hv' hocc').1
        have hmem_nt := validTree_root_mem_nonterms hsubv'
        rw [hsr] at hmem_nt
        simp only [shiftLookaheadGrammar, shiftLookaheadNonterms, mem_dedupList,
          List.mem_flatMap, List.mem_map] at hmem_nt
        rcases hmem_nt with ⟨_, _, u0, hu0, heq⟩
        injection heq with _ hs_eq
        subst hs_eq
        have hp := hll.predict t l (u0 ++ r) sub hv hrt hocc
        rw [hsubr] at hp
        have hlook : sub'.yield ++ r = sub.yield ++ (u0 ++ r) := by
          rw [hsuby, List.append_assoc]
        simp only [shiftLookaheadTable, hu0, ↓reduceIte, hlook, hp, Option.map_some, hsh]

/-- **Lemma 4 (Olkhovsky–Okhotin 2021, Claims 7–11):** Every aligned `LL(k)` linear conjunctive
    grammar (`k ≥ 1`) admits an equivalent aligned `LL(k)` grammar with no short rules over the
    same terminal alphabet. -/
theorem olkhovsky21_elim_short_rules {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat)
    (hal : IsAligned G) (hll : IsLLk G tbl k) :
    let G' := shiftLookaheadGrammar G k
    let tbl' := shiftLookaheadTable G tbl k
    IsAligned G' ∧ IsLLk G' tbl' k ∧ NoShortRules G' k ∧
    ∀ w, InLang G' w ↔ InLang G w := by
  intro G' tbl'
  refine ⟨shiftLookaheadGrammar_aligned hal k, olkhovsky21_claim11_shift_llk hll,
    olkhovsky21_claim10_no_short_rules G k, fun w => ?_⟩
  simp only [InLang, lcgDerives_iff_exists_tree]
  constructor
  · rintro ⟨t', hv', hr', hy'⟩
    rcases olkhovsky21_claim7_shift_sound hv' hr' with ⟨t, hv, hrt, hy, _, _⟩
    simp only [List.append_nil] at hy
    exact ⟨t, hv, hrt, hy.symm.trans hy'⟩
  · rintro ⟨t, hv, hrt, hy⟩
    have hnil : ([] : List Sym) ∈ wordsUpTo G.terminals (k - 1) :=
      mem_wordsUpTo.mpr ⟨Nat.zero_le _, fun _ h => by cases h⟩
    rcases olkhovsky21_claim8_shift_complete hv [] hnil with ⟨t', hv', hr', hy'⟩
    exact ⟨t', hv', hr'.trans (by simp [hrt, G', shiftLookaheadGrammar]), by simpa [hy] using hy'⟩

/-! ## Section 2: Lemma 5 — Left-Buffer Reduction `LL(k) → LL(1)` (`Claims 12–15`, `k ≥ 2`) -/

/-- Helper characterizing rules in `bufferLL1Grammar` by their disjoint origin (`R_buf`, `R_G`,
    or `R_empty`). -/
private theorem mem_bufferLL1Rules_cases {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k : Nat} (hll : IsLLk G tbl k)
    {u : List Sym} {A : N} {rhs' : LCGRHS Sym (BufNT Sym N)}
    (hr : ⟨(u, A), rhs'⟩ ∈ (bufferLL1Grammar G tbl k hll).rules) :
    u ∈ wordsUpTo G.terminals (k - 1) ∧ A ∈ G.nonterms ∧
    ((u.length < k - 1 ∧ ∃ b ∈ G.terminals, rhs' = .conj [⟨[b], (u ++ [b], A), []⟩]) ∨
     (u.length = k - 1 ∧ ∃ l1 rhs, (l1 = [] ∨ ∃ b ∈ G.terminals, l1 = [b]) ∧
        tbl A (u ++ l1) = some rhs ∧ stripBufferFromRHS u rhs = some rhs') ∨
     (u.length < k - 1 ∧ derivesAligned G A u = true ∧ rhs' = .term [])) := by
  simp only [bufferLL1Grammar, List.mem_append] at hr
  rcases hr with (hbuf | hsim) | hemp
  · simp only [bufferRulesBuf, List.mem_flatMap] at hbuf
    rcases hbuf with ⟨u0, hu0, hrest⟩
    split at hrest
    · next hlt =>
        simp only [List.mem_flatMap, List.mem_map] at hrest
        rcases hrest with ⟨A0, hA0, b, hb, heq⟩
        injection heq with hl hrhs
        injection hl with hu hA
        subst hu; subst hA
        exact ⟨hu0, hA0, Or.inl ⟨hlt, b, hb, hrhs.symm⟩⟩
    · cases hrest
  · simp only [bufferRulesSim, mem_dedupList, List.mem_flatMap] at hsim
    rcases hsim with ⟨u0, hu0, hrest⟩
    split at hrest
    · next hlen =>
        simp only [List.mem_flatMap, List.mem_filterMap] at hrest
        rcases hrest with ⟨A0, hA0, l1, hl1, hopt⟩
        cases ht : tbl A0 (u0 ++ l1) with
        | none => simp [ht] at hopt
        | some rhs =>
            simp only [ht, Option.map_eq_some_iff] at hopt
            rcases hopt with ⟨rhs₀, hstrip, heq⟩
            injection heq with hl hrhs
            injection hl with hu hA
            subst hu; subst hA; subst hrhs
            have hl1_ok : l1 = [] ∨ ∃ b ∈ G.terminals, l1 = [b] := by
              rcases List.mem_cons.mp hl1 with rfl | hm
              · exact Or.inl rfl
              · rcases List.mem_map.mp hm with ⟨b, hb, rfl⟩
                exact Or.inr ⟨b, hb, rfl⟩
            exact ⟨hu0, hA0, Or.inr (Or.inl ⟨hlen, l1, rhs, hl1_ok, ht, hstrip⟩)⟩
    · cases hrest
  · simp only [bufferRulesEmpty, List.mem_flatMap] at hemp
    rcases hemp with ⟨u0, hu0, hrest⟩
    split at hrest
    · next hlt =>
        simp only [List.mem_filterMap] at hrest
        rcases hrest with ⟨A0, hA0, hopt⟩
        split at hopt
        · next hd =>
            injection hopt with heq
            injection heq with hl hrhs
            injection hl with hu hA
            subst hu; subst hA
            exact ⟨hu0, hA0, Or.inr (Or.inr ⟨hlt, hd, hrhs.symm⟩)⟩
        · cases hopt
    · cases hrest

/-- **Claim 12 (Completeness for Lemma 5):** Let `G` be aligned, `LL(k)` (`k ≥ 2`), and free of
    short rules. If a valid parse tree `t` of `G` rooted at `G.start` contains a subtree `sub`
    yielding `u ++ x` with `|u| ≤ k - 1`, then `(u, sub.root)` derives `x` in `bufferLL1Grammar`. -/
theorem olkhovsky21_claim12_buf_complete {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k : Nat}
    (hk : 2 ≤ k) (hal : IsAligned G) (hll : IsLLk G tbl k) (hns : NoShortRules G k)
    {t : LCGParseTree Sym N} (hv : ValidTree G t) (hroot : t.root = G.start) :
    ∀ l r sub u x, SubtreeOcc t l r sub → sub.yield = u ++ x → u.length ≤ k - 1 →
      LCGDerives (bufferLL1Grammar G tbl k hll) (u, sub.root) x := by
  have aux : ∀ m l r sub u x,
      x.length + sub.height ≤ m →
      SubtreeOcc t l r sub → sub.yield = u ++ x → u.length ≤ k - 1 →
      LCGDerives (bufferLL1Grammar G tbl k hll) (u, sub.root) x := by
    intro m
    induction m with
    | zero =>
        intro l r sub u x hm hocc hy hulen
        have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hx0
        simp only [List.append_nil] at hy
        have hsubv := (subtreeOcc_props hv hocc).1
        have hAmem := validTree_root_mem_nonterms hsubv
        have humem : u ∈ wordsUpTo G.terminals (k - 1) := by
          rw [mem_wordsUpTo]
          refine ⟨hulen, fun a ha => ?_⟩
          apply validTree_yield_mem_terminals hsubv a
          rw [hy]; exact ha
        by_cases hlt : u.length < k - 1
        · have hder : LCGDerives G sub.root u :=
            lcgDerives_iff_exists_tree.mpr ⟨sub, hsubv, rfl, hy⟩
          have hda : derivesAligned G sub.root u = true :=
            (derivesAligned_eq_true_iff hal).mpr hder
          have hrule' : ⟨(u, sub.root), .term []⟩ ∈ (bufferLL1Grammar G tbl k hll).rules := by
            simp only [bufferLL1Grammar, List.mem_append, bufferRulesEmpty, List.mem_flatMap]
            refine Or.inr ⟨u, humem, ?_⟩
            simp only [hlt, ↓reduceIte, List.mem_filterMap]
            exact ⟨sub.root, hAmem, by simp [hda]⟩
          exact .term hrule'
        · have hueq : u.length = k - 1 := by omega
          have hpred := hll.predict t l r sub hv hroot hocc
          have hlook : firstK k (sub.yield ++ r) = u ++ firstK 1 r := by
            rw [hy]
            have hk_eq : k = (k - 1) + 1 := by omega
            exact (congrArg (fun j => firstK j (u ++ r)) hk_eq).trans (firstK_succ_append_eq hueq)
          rw [hlook] at hpred
          have h1mem : firstK 1 r = [] ∨ ∃ b ∈ G.terminals, firstK 1 r = [b] := by
            cases r with
            | nil => exact Or.inl rfl
            | cons b rs =>
                refine Or.inr ⟨b, ?_, rfl⟩
                apply validTree_yield_mem_terminals hv b
                rw [← (subtreeOcc_props hv hocc).2.1]
                simp
          cases sub with
          | term A y =>
              simp only [LCGParseTree.root, LCGParseTree.yield, LCGParseTree.rootRHS] at hy hpred ⊢
              have hrule' : ⟨(u, A), .term []⟩ ∈ (bufferLL1Grammar G tbl k hll).rules := by
                simp only [bufferLL1Grammar, List.mem_append, bufferRulesSim, mem_dedupList,
                  List.mem_flatMap]
                refine Or.inl (Or.inr ⟨u, humem, ?_⟩)
                simp only [hueq, ↓reduceIte, List.mem_flatMap, List.mem_filterMap]
                refine ⟨A, hAmem, firstK 1 r, ?_, ?_⟩
                · rcases h1mem with h0 | ⟨b, hb, hb_eq⟩
                  · rw [h0]; exact List.mem_cons_self ..
                  · rw [hb_eq]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
                · simp [hpred, stripBufferFromRHS,
                    stripPrefix_eq_some_iff.mpr (by simpa using hy : y = u ++ [])]
              exact .term hrule'
          | conj _ _ _ _ => simp [LCGParseTree.height] at hm
    | succ m ih =>
        intro l r sub u x hm hocc hy hulen
        have hsubv := (subtreeOcc_props hv hocc).1
        have hAmem := validTree_root_mem_nonterms hsubv
        have humem : u ∈ wordsUpTo G.terminals (k - 1) := by
          rw [mem_wordsUpTo]
          refine ⟨hulen, fun a ha => ?_⟩
          apply validTree_yield_mem_terminals hsubv a
          rw [hy]; simp [ha]
        by_cases hlt : u.length < k - 1
        · cases x with
          | nil =>
              simp only [List.append_nil] at hy
              have hder : LCGDerives G sub.root u :=
                lcgDerives_iff_exists_tree.mpr ⟨sub, hsubv, rfl, hy⟩
              have hda : derivesAligned G sub.root u = true :=
                (derivesAligned_eq_true_iff hal).mpr hder
              have hrule' : ⟨(u, sub.root), .term []⟩ ∈ (bufferLL1Grammar G tbl k hll).rules := by
                simp only [bufferLL1Grammar, List.mem_append, bufferRulesEmpty, List.mem_flatMap]
                refine Or.inr ⟨u, humem, ?_⟩
                simp only [hlt, ↓reduceIte, List.mem_filterMap]
                exact ⟨sub.root, hAmem, by simp [hda]⟩
              exact .term hrule'
          | cons b x' =>
              have hb : b ∈ G.terminals := by
                apply validTree_yield_mem_terminals hsubv b
                rw [hy]; simp
              have hrule' : ⟨(u, sub.root), .conj [⟨[b], (u ++ [b], sub.root), []⟩]⟩ ∈
                  (bufferLL1Grammar G tbl k hll).rules := by
                simp only [bufferLL1Grammar, List.mem_append, bufferRulesBuf, List.mem_flatMap]
                refine Or.inl (Or.inl ⟨u, humem, ?_⟩)
                simp only [hlt, ↓reduceIte, List.mem_flatMap, List.mem_map]
                exact ⟨sub.root, hAmem, b, hb, rfl⟩
              have hrec := ih l r sub (u ++ [b]) x' (by simp at hm; omega) hocc
                (by simpa [List.append_assoc] using hy) (by simp; omega)
              exact .conj hrule' (by simp) (.cons (by simp) hrec (.nil _))
        · have hueq : u.length = k - 1 := by omega
          have hpred := hll.predict t l r sub hv hroot hocc
          have hlook : firstK k (sub.yield ++ r) = u ++ firstK 1 (x ++ r) := by
            rw [hy, List.append_assoc]
            have hk_eq : k = (k - 1) + 1 := by omega
            exact (congrArg (fun j => firstK j (u ++ (x ++ r))) hk_eq).trans
              (firstK_succ_append_eq hueq)
          rw [hlook] at hpred
          have h1mem : firstK 1 (x ++ r) = [] ∨ ∃ b ∈ G.terminals, firstK 1 (x ++ r) = [b] := by
            cases hxr : x ++ r with
            | nil => exact Or.inl rfl
            | cons b rs =>
                refine Or.inr ⟨b, ?_, rfl⟩
                apply validTree_yield_mem_terminals hv b
                rw [← (subtreeOcc_props hv hocc).2.1, List.append_assoc, hy, List.append_assoc, hxr]
                simp
          have hl1_in : firstK 1 (x ++ r) ∈ ([] :: G.terminals.map fun b => [b]) := by
            rcases h1mem with h0 | ⟨b, hb, hb_eq⟩
            · rw [h0]; exact List.mem_cons_self ..
            · rw [hb_eq]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
          cases sub with
          | term A y =>
              simp only [LCGParseTree.root, LCGParseTree.yield, LCGParseTree.rootRHS] at hy hpred ⊢
              have hrule' : ⟨(u, A), .term x⟩ ∈ (bufferLL1Grammar G tbl k hll).rules := by
                simp only [bufferLL1Grammar, List.mem_append, bufferRulesSim, mem_dedupList,
                  List.mem_flatMap]
                refine Or.inl (Or.inr ⟨u, humem, ?_⟩)
                simp only [hueq, ↓reduceIte, List.mem_flatMap, List.mem_filterMap]
                refine ⟨A, hAmem, firstK 1 (x ++ r), hl1_in, ?_⟩
                simp [hpred, stripBufferFromRHS, stripPrefix_eq_some_iff.mpr hy]
              exact .term hrule'
          | conj A cs w ch =>
              rcases hsubv with ⟨hrule, hne, hch⟩
              rcases hal _ hrule with ⟨_, a, ha⟩
              cases u with
              | nil => simp at hueq; omega
              | cons a' u₀ =>
                  have ha_eq : a' = a := by
                    cases cs with
                    | nil => exact absurd rfl hne
                    | cons c0 cs0 =>
                        cases ch with
                        | nil => cases hch
                        | cons t0 ts0 =>
                            have hsp0 := hch.2.2.1
                            rw [ha c0 (List.mem_cons_self ..)] at hsp0
                            simp only [LCGParseTree.yield] at hy
                            rw [hy] at hsp0
                            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp0
                            exact hsp0.1.symm
                  have hstrip : stripBufferFromRHS (a' :: u₀) (.conj cs) =
                      some (.conj (cs.map fun c => ⟨[], (u₀, c.nt), c.right⟩)) := by
                    have hne_b : cs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
                    have hall_b : cs.all (fun c => c.left == [a']) = true := by
                      rw [List.all_eq_true]
                      intro c hc; rw [ha c hc, ha_eq]; simp
                    simp [stripBufferFromRHS, hne_b, hall_b]
                  have hrule' : ⟨(a' :: u₀, A),
                      .conj (cs.map fun c => ⟨[], (u₀, c.nt), c.right⟩)⟩ ∈
                      (bufferLL1Grammar G tbl k hll).rules := by
                    simp only [bufferLL1Grammar, List.mem_append, bufferRulesSim, mem_dedupList,
                      List.mem_flatMap]
                    refine Or.inl (Or.inr ⟨a' :: u₀, humem, ?_⟩)
                    simp only [hueq, ↓reduceIte, List.mem_flatMap, List.mem_filterMap]
                    refine ⟨A, hAmem, firstK 1 (x ++ r), hl1_in, ?_⟩
                    simp only [LCGParseTree.root, LCGParseTree.rootRHS] at hpred
                    rw [hpred]; dsimp only; rw [hstrip]; rfl
                  refine .conj hrule' (by simp [hne]) (lcgDerivesAll_iff.mpr fun c' hc' => ?_)
                  rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
                  rcases exists_childPair_of_mem hch hc with ⟨tc, hp⟩
                  rcases validChildren_childPair hch hp with ⟨htcv, htcr, htcs, _⟩
                  have hcl : c.left = [a'] := by rw [ha c hc, ha_eq]
                  rw [hcl] at htcs
                  simp only [LCGParseTree.yield] at hy
                  rw [hy] at htcs
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at htcs
                  have hsplit_u : tc.yield ++ c.right = u₀ ++ x := htcs.2
                  -- Prove `u₀` is a prefix of `tc.yield` using `NoShortRules` when `c.right ≠ []`
                  have hu0_le : u₀.length ≤ tc.yield.length := by
                    by_cases hcr0 : c.right = []
                    · rw [hcr0, List.append_nil] at hsplit_u
                      have := congrArg List.length hsplit_u
                      simp only [List.length_append] at this; omega
                    · have hocc_c : SubtreeOcc t (l ++ c.left) (c.right ++ r) tc := by
                        simpa using hocc.trans (.step hp (.here tc))
                      have hcr_ne : c.right ++ r ≠ [] := fun h =>
                        hcr0 (List.append_eq_nil_iff.mp h).1
                      have hge := noShortRules_subtree_length hns hv hroot hocc_c hcr_ne
                      simp only [List.length_cons] at hueq
                      omega
                  let x_c := tc.yield.drop u₀.length
                  have htc_eq : tc.yield = u₀ ++ x_c := by
                    have htk : tc.yield.take u₀.length = u₀ := by
                      have h1 := congrArg (List.take u₀.length) hsplit_u
                      rw [List.take_append_of_le_length hu0_le,
                          List.take_append_of_le_length (Nat.le_refl _),
                          List.take_length] at h1
                      exact h1
                    rw [← htk]; exact (List.take_append_drop u₀.length tc.yield).symm
                  have hx_eq : x_c ++ c.right = x := by
                    apply append_cancel_left (l := u₀)
                    rw [← List.append_assoc, ← htc_eq]; exact hsplit_u
                  have hocc_c : SubtreeOcc t (l ++ c.left) (c.right ++ r) tc := by
                    simpa using hocc.trans (.step hp (.here tc))
                  have hmeas : x_c.length + tc.height ≤ m := by
                    have hx_le : x_c.length ≤ x.length := by
                      have := congrArg List.length hx_eq
                      simp only [List.length_append] at this; omega
                    have hh_lt : tc.height < (LCGParseTree.conj A cs w ch).height := by
                      have := childPair_height_le hp
                      simp only [LCGParseTree.height]; omega
                    omega
                  have hu0len : u₀.length ≤ k - 1 := by simp only [List.length_cons] at hueq; omega
                  have hrec := ih (l ++ c.left) (c.right ++ r) tc u₀ x_c hmeas hocc_c htc_eq hu0len
                  rw [htcr] at hrec
                  exact ⟨x_c, by simpa using hx_eq, hrec⟩
  intro l r sub u x hocc hy hulen
  exact aux (x.length + sub.height) l r sub u x (Nat.le_refl _) hocc hy hulen

/-- **Claims 13 & 14 (Soundness & Subtree Correspondence for Lemma 5):** Every valid parse tree
    `t'` in `bufferLL1Grammar G tbl k hll` rooted at `(u, A)` maps to a valid parse tree `t` in `G`
    rooted at `A` yielding `u ++ t'.yield`, such that:
    1. If `|u| = k - 1`, then `stripBufferFromRHS u t.rootRHS = some t'.rootRHS`.
    2. For every subtree `SubtreeOcc t' l r sub'` with `sub'.root = (v, B)`, there exist a subtree
       `sub` of `t` and a left prefix `l₀` satisfying `l₀ ++ v = u ++ l`, `SubtreeOcc t l₀ r sub`,
       `sub.root = B`, `sub.yield = v ++ sub'.yield`, and (whenever `|v| = k - 1`)
       `stripBufferFromRHS v sub.rootRHS = some sub'.rootRHS`. -/
theorem olkhovsky21_claim13_14_buf_sound_subtree {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k : Nat}
    (hal : IsAligned G) (hll : IsLLk G tbl k)
    {t' : LCGParseTree Sym (BufNT Sym N)} {u : List Sym} {A : N}
    (hv' : ValidTree (bufferLL1Grammar G tbl k hll) t') (hr' : t'.root = (u, A)) :
    ∃ t, ValidTree G t ∧ t.root = A ∧ t.yield = u ++ t'.yield ∧
      (u.length = k - 1 → stripBufferFromRHS u t.rootRHS = some t'.rootRHS) ∧
      ∀ l r sub' v B, SubtreeOcc t' l r sub' → sub'.root = (v, B) →
        ∃ l₀ sub, l₀ ++ v = u ++ l ∧ SubtreeOcc t l₀ r sub ∧ sub.root = B ∧
          sub.yield = v ++ sub'.yield ∧
          (v.length = k - 1 → stripBufferFromRHS v sub.rootRHS = some sub'.rootRHS) := by
  have aux : ∀ n (t' : LCGParseTree Sym (BufNT Sym N)) (u : List Sym) (A : N),
      t'.height ≤ n → ValidTree (bufferLL1Grammar G tbl k hll) t' → t'.root = (u, A) →
      ∃ t, ValidTree G t ∧ t.root = A ∧ t.yield = u ++ t'.yield ∧
        (u.length = k - 1 → stripBufferFromRHS u t.rootRHS = some t'.rootRHS) ∧
        ∀ l r sub' v B, SubtreeOcc t' l r sub' → sub'.root = (v, B) →
          ∃ l₀ sub, l₀ ++ v = u ++ l ∧ SubtreeOcc t l₀ r sub ∧ sub.root = B ∧
            sub.yield = v ++ sub'.yield ∧
            (v.length = k - 1 → stripBufferFromRHS v sub.rootRHS = some sub'.rootRHS) := by
    intro n
    induction n with
    | zero =>
        intro t' u A hle hv' hr'
        cases t' with
        | term lhs x =>
            simp only [LCGParseTree.root] at hr'; subst hr'
            rcases mem_bufferLL1Rules_cases hll hv' with ⟨_, _, hcases⟩
            rcases hcases with ⟨_, _, _, h⟩ | ⟨hlen, l1, rhs, _, ht, hstrip⟩ | ⟨hlt, hda, hx0⟩
            · cases h
            · cases rhs with
              | conj cs =>
                  simp only [stripBufferFromRHS] at hstrip
                  cases u with
                  | nil => cases hstrip
                  | cons a u₀ =>
                      cases h1 : cs.isEmpty with
                      | true => simp [h1] at hstrip
                      | false =>
                          cases h2 : cs.all (fun c => c.left == [a]) with
                          | true => simp [h1, h2] at hstrip
                          | false => simp [h1, h2] at hstrip
              | term y =>
                  simp only [stripBufferFromRHS, Option.map_eq_some_iff] at hstrip
                  rcases hstrip with ⟨x0, hsp, hxeq⟩
                  injection hxeq with hxeq; subst hxeq
                  have hy := stripPrefix_eq_some_iff.mp hsp
                  have hrule := hll.table_sound A (u ++ l1) (.term y) ht
                  refine ⟨.term A y, hrule, rfl, hy,
                    fun _ => by simp [LCGParseTree.rootRHS, stripBufferFromRHS, hsp],
                    fun l r sub' v B hocc hsr => ?_⟩
                  cases hocc with
                  | here =>
                      simp only [LCGParseTree.root, Prod.mk.injEq] at hsr
                      rcases hsr with ⟨rfl, rfl⟩
                      exact ⟨[], .term A y, by simp, .here _, rfl, hy,
                        fun _ => by simp [LCGParseTree.rootRHS, stripBufferFromRHS, hsp]⟩
            · injection hx0 with hx0; subst hx0
              have hder := (derivesAligned_eq_true_iff hal).mp hda
              rcases lcgDerives_iff_exists_tree.mp hder with ⟨t, hv, hrt, hyt⟩
              refine ⟨t, hv, hrt, by simpa [LCGParseTree.yield] using hyt, fun heq => by omega,
                fun l r sub' v B hocc hsr => ?_⟩
              cases hocc with
              | here =>
                  simp only [LCGParseTree.root, Prod.mk.injEq] at hsr
                  rcases hsr with ⟨rfl, rfl⟩
                  exact ⟨[], t, by simp, .here _, hrt, by simpa [LCGParseTree.yield] using hyt,
                    fun heq => by omega⟩
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro t' u A hle hv' hr'
        cases t' with
        | term lhs x =>
            simp only [LCGParseTree.root] at hr'; subst hr'
            rcases mem_bufferLL1Rules_cases hll hv' with ⟨_, _, hcases⟩
            rcases hcases with ⟨_, _, _, h⟩ | ⟨hlen, l1, rhs, _, ht, hstrip⟩ | ⟨hlt, hda, hx0⟩
            · cases h
            · cases rhs with
              | conj cs =>
                  simp only [stripBufferFromRHS] at hstrip
                  cases u with
                  | nil => cases hstrip
                  | cons a u₀ =>
                      cases h1 : cs.isEmpty with
                      | true => simp [h1] at hstrip
                      | false =>
                          cases h2 : cs.all (fun c => c.left == [a]) with
                          | true => simp [h1, h2] at hstrip
                          | false => simp [h1, h2] at hstrip
              | term y =>
                  simp only [stripBufferFromRHS, Option.map_eq_some_iff] at hstrip
                  rcases hstrip with ⟨x0, hsp, hxeq⟩
                  injection hxeq with hxeq; subst hxeq
                  have hy := stripPrefix_eq_some_iff.mp hsp
                  have hrule := hll.table_sound A (u ++ l1) (.term y) ht
                  refine ⟨.term A y, hrule, rfl, hy,
                    fun _ => by simp [LCGParseTree.rootRHS, stripBufferFromRHS, hsp],
                    fun l r sub' v B hocc hsr => ?_⟩
                  cases hocc with
                  | here =>
                      simp only [LCGParseTree.root, Prod.mk.injEq] at hsr
                      rcases hsr with ⟨rfl, rfl⟩
                      exact ⟨[], .term A y, by simp, .here _, rfl, hy,
                        fun _ => by simp [LCGParseTree.rootRHS, stripBufferFromRHS, hsp]⟩
            · injection hx0 with hx0; subst hx0
              have hder := (derivesAligned_eq_true_iff hal).mp hda
              rcases lcgDerives_iff_exists_tree.mp hder with ⟨t, hv, hrt, hyt⟩
              refine ⟨t, hv, hrt, by simpa [LCGParseTree.yield] using hyt, fun heq => by omega,
                fun l r sub' v B hocc hsr => ?_⟩
              cases hocc with
              | here =>
                  simp only [LCGParseTree.root, Prod.mk.injEq] at hsr
                  rcases hsr with ⟨rfl, rfl⟩
                  exact ⟨[], t, by simp, .here _, hrt, by simpa [LCGParseTree.yield] using hyt,
                    fun heq => by omega⟩
        | conj lhs cs' x ch' =>
            simp only [LCGParseTree.root] at hr'; subst hr'
            rcases hv' with ⟨hrule', _, hch'⟩
            rcases mem_bufferLL1Rules_cases hll hrule' with ⟨_, _, hcases⟩
            rcases hcases with ⟨hlt, b, _, hcs_eq⟩ | ⟨hlen, l1, rhs, _, ht, hstrip⟩ | ⟨_, _, h⟩
            · -- `R_buf` rule: `(u, A) → b (u ++ [b], A)`
              injection hcs_eq with hcs_eq; subst hcs_eq
              cases ch' with
              | nil => cases hch'
              | cons u0' ts0' =>
                  cases ts0' with
                  | cons _ _ => cases hch'.2.2.2
                  | nil =>
                      rcases hch' with ⟨hu0'v, hu0'r, hu0's, _⟩
                      have hu0'h : u0'.height ≤ n := by
                        simp only [LCGParseTree.height, LCGTreeList.maxHeight] at hle
                        exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)
                      rcases ih u0' (u ++ [b]) A hu0'h hu0'v hu0'r with
                        ⟨t, htv, htr, hty, _, htocc⟩
                      have hty' : t.yield = u ++ x := by
                        rw [hty, ← hu0's]; simp [List.append_assoc]
                      refine ⟨t, htv, htr, hty', fun heq => by omega,
                        fun l r sub' v B hocc hsr => ?_⟩
                      cases hocc with
                      | here =>
                          simp only [LCGParseTree.root, Prod.mk.injEq] at hsr
                          rcases hsr with ⟨rfl, rfl⟩
                          exact ⟨[], t, by simp, .here _, htr, hty', fun heq => by omega⟩
                      | @step _ _ _ _ c_i child_i _ l_i r_i hp hsub =>
                          cases hp with
                          | head =>
                              rcases htocc l_i r_i sub' v B hsub hsr with
                                ⟨l₀, sub, hl0, hsub_t, hsubr, hsuby, hsubrhs⟩
                              refine ⟨l₀, sub, ?_, by simpa using hsub_t, hsubr, hsuby, hsubrhs⟩
                              simpa [List.append_assoc] using hl0
                          | tail hp' => cases hp'
            · -- `R_G` simulation rule: `|u| = k - 1`, `u = a :: u₀`
              cases rhs with
              | term y => simp [stripBufferFromRHS] at hstrip
              | conj cs =>
                  simp only [stripBufferFromRHS] at hstrip
                  cases u with
                  | nil => cases hstrip
                  | cons a u₀ =>
                      cases h1 : cs.isEmpty with
                      | true => simp [h1] at hstrip
                      | false =>
                          cases h2 : cs.all (fun c => c.left == [a]) with
                          | false => simp [h1, h2] at hstrip
                          | true =>
                              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte,
                                Option.some.injEq, LCGRHS.conj.injEq] at hstrip
                              subst hstrip
                              have hrule := hll.table_sound A ((a :: u₀) ++ l1) (.conj cs) ht
                              have hne : cs ≠ [] := List.isEmpty_eq_false_iff.mp h1
                              have hall_a : ∀ c ∈ cs, c.left = [a] := by
                                rw [List.all_eq_true] at h2
                                intro c hc; simpa using h2 c hc
                              have buildCh : ∀ cs₀ ch₀',
                                  ValidChildren (bufferLL1Grammar G tbl k hll)
                                    (cs₀.map fun c => ⟨[], (u₀, c.nt), c.right⟩) x ch₀' →
                                  (∀ c ∈ cs₀, c.left = [a]) →
                                  (∀ c' u', ChildPair (cs₀.map fun c => ⟨[], (u₀, c.nt), c.right⟩)
                                    ch₀' c' u' → u'.height ≤ n) →
                                  ∃ ch₀, ValidChildren G cs₀ ((a :: u₀) ++ x) ch₀ ∧
                                    ∀ c' u', ChildPair (cs₀.map fun c => ⟨[], (u₀, c.nt), c.right⟩)
                                      ch₀' c' u' →
                                      ∀ l r sub' v B, SubtreeOcc u' l r sub' → sub'.root = (v, B) →
                                        ∃ c tc l₀ sub, ChildPair cs₀ ch₀ c tc ∧
                                          SubtreeOcc tc l₀ r sub ∧ c.left ++ l₀ ++ v = (a :: u₀) ++ l ∧
                                          c'.right = c.right ∧ sub.root = B ∧
                                          sub.yield = v ++ sub'.yield ∧
                                          (v.length = k - 1 →
                                            stripBufferFromRHS v sub.rootRHS = some sub'.rootRHS) := by
                                intro cs₀
                                induction cs₀ with
                                | nil =>
                                    intro ch₀' hvc _ _
                                    cases ch₀' with
                                    | nil => exact ⟨.nil, trivial, fun _ _ hp => by cases hp⟩
                                    | cons _ _ => cases hvc
                                | cons c0 cs0 ih0 =>
                                    intro ch₀' hvc ha0 hht
                                    cases ch₀' with
                                    | nil => cases hvc
                                    | cons u0' us0' =>
                                        rcases hvc with ⟨hu0'v, hu0'r, hu0's, hus0'⟩
                                        rcases ih u0' u₀ c0.nt (hht _ u0' (.head ..)) hu0'v hu0'r with
                                          ⟨t0, ht0v, ht0r, ht0y, _, ht0occ⟩
                                        rcases ih0 us0' hus0'
                                          (fun c hc => ha0 c (List.mem_cons_of_mem c0 hc))
                                          (fun c' u' hp => hht c' u' (.tail hp)) with
                                          ⟨ts0, hts0v, hts0occ⟩
                                        have hc0a := ha0 c0 (List.mem_cons_self ..)
                                        have hsp0 : c0.left ++ t0.yield ++ c0.right = (a :: u₀) ++ x := by
                                          rw [hc0a, ht0y]
                                          simp only [List.nil_append] at hu0's
                                          rw [← hu0's]; simp [List.append_assoc]
                                        refine ⟨.cons t0 ts0, ⟨ht0v, ht0r, hsp0, hts0v⟩, ?_⟩
                                        intro c' u' hp l r sub' v B hocc hsr
                                        cases hp with
                                        | head =>
                                            rcases ht0occ l r sub' v B hocc hsr with
                                              ⟨l₀, sub, hl0, hsub, hsubr, hsuby, hsubrhs⟩
                                            refine ⟨c0, t0, l₀, sub, .head .., hsub, ?_, rfl,
                                              hsubr, hsuby, hsubrhs⟩
                                            rw [hc0a, List.append_assoc, hl0]; simp
                                        | tail hp' =>
                                            rcases hts0occ c' u' hp' l r sub' v B hocc hsr with
                                              ⟨c, tc, l₀, sub, hpc, hsub, hl0, hcr, hsubr, hsuby, hsrhs⟩
                                            exact ⟨c, tc, l₀, sub, .tail hpc, hsub, hl0, hcr,
                                              hsubr, hsuby, hsrhs⟩
                              rcases buildCh cs ch' hch' hall_a (fun c' u' hp => by
                                have := childPair_height_le hp
                                simp only [LCGParseTree.height] at hle; omega) with
                                ⟨ch, hchv, hchmap⟩
                              have hstrip_root : stripBufferFromRHS (a :: u₀) (.conj cs) =
                                  some (.conj (cs.map fun c => ⟨[], (u₀, c.nt), c.right⟩)) := by
                                simp [stripBufferFromRHS, h1, h2]
                              refine ⟨.conj A cs ((a :: u₀) ++ x) ch, ⟨hrule, hne, hchv⟩,
                                rfl, rfl, fun _ => hstrip_root,
                                fun l r sub' v B hocc hsr => ?_⟩
                              cases hocc with
                              | here =>
                                  simp only [LCGParseTree.root, Prod.mk.injEq] at hsr
                                  rcases hsr with ⟨rfl, rfl⟩
                                  exact ⟨[], .conj A cs ((a :: u₀) ++ x) ch, by simp, .here _,
                                    rfl, rfl, fun _ => hstrip_root⟩
                              | @step _ _ _ _ c' u' _ l' r' hp hsub =>
                                  rcases hchmap c' u' hp l' r' sub' v B hsub hsr with
                                    ⟨c, tc, l₀, sub, hpc, hsub_t, hl0, hcr, hsubr, hsuby, hsrhs⟩
                                  have hc'l : c'.left = [] := by
                                    rcases List.mem_map.mp (validChildren_childPair hch' hp).2.2.2 with
                                      ⟨c_orig, _, hceq⟩
                                    rw [← hceq]
                                  refine ⟨c.left ++ l₀, sub, ?_, ?_, hsubr, hsuby, hsrhs⟩
                                  · rw [hc'l, List.nil_append]; exact hl0
                                  · rw [hcr]; exact SubtreeOcc.step hpc hsub_t
            · cases h
  exact aux t'.height t' u A (Nat.le_refl _) hv' hr'

/-- **Claim 13 (Soundness corollary for Lemma 5):** Every string derived by `(u, A)` in
    `bufferLL1Grammar` has `u ++ x` derived by `A` in `G`. -/
theorem olkhovsky21_claim13_buf_sound {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k : Nat}
    (hal : IsAligned G) (hll : IsLLk G tbl k) {u x : List Sym} {A : N}
    (hd : LCGDerives (bufferLL1Grammar G tbl k hll) (u, A) x) :
    LCGDerives G A (u ++ x) := by
  rcases lcgDerives_iff_exists_tree.mp hd with ⟨t', hv', hr', hy'⟩
  rcases olkhovsky21_claim13_14_buf_sound_subtree hal hll hv' hr' with ⟨t, htv, htr, hty, _, _⟩
  exact lcgDerives_iff_exists_tree.mpr ⟨t, htv, htr, by rw [hty, hy']⟩

/-- **Claim 15 (Lemma 5 `LL(1)` predictability):** `bufferLL1Table G tbl k` is a valid `LL(1)`
    table for `bufferLL1Grammar G tbl k hll` when `G` is aligned, `LL(k)` (`k ≥ 2`), and free of
    short rules. -/
theorem olkhovsky21_claim15_buf_ll1 {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k : Nat}
    (hk : 2 ≤ k) (hal : IsAligned G) (hll : IsLLk G tbl k) (hns : NoShortRules G k) :
    IsLLk (bufferLL1Grammar G tbl k hll) (bufferLL1Table G tbl k) 1 where
  table_sound uA l1 rhs' h := by
    rcases uA with ⟨u, A⟩
    simp only [bufferLL1Table] at h
    by_cases hmem : u ∈ wordsUpTo G.terminals (k - 1) ∧ A ∈ G.nonterms
    · simp only [hmem.1, hmem.2, and_self, ↓reduceIte] at h
      rcases hmem with ⟨hu, hA⟩
      by_cases hlt : u.length < k - 1
      · simp only [hlt, ↓reduceIte] at h
        cases l1 with
        | nil =>
            cases hda : derivesAligned G A u with
            | false => simp [hda] at h
            | true =>
                simp [hda] at h
                rw [← h]
                simp only [bufferLL1Grammar, List.mem_append, bufferRulesEmpty, List.mem_flatMap]
                refine Or.inr ⟨u, hu, ?_⟩
                simp only [hlt, ↓reduceIte, List.mem_filterMap]
                exact ⟨A, hA, by simp [hda]⟩
        | cons b rest =>
            cases rest with
            | cons _ _ => cases h
            | nil =>
                by_cases hb : b ∈ G.terminals
                · simp [hb] at h
                  rw [← h]
                  simp only [bufferLL1Grammar, List.mem_append, bufferRulesBuf, List.mem_flatMap]
                  refine Or.inl (Or.inl ⟨u, hu, ?_⟩)
                  simp only [hlt, ↓reduceIte, List.mem_flatMap, List.mem_map]
                  exact ⟨A, hA, b, hb, rfl⟩
                · simp [hb] at h
      · simp only [hlt, ↓reduceIte] at h
        by_cases heq : u.length = k - 1
        · simp only [heq, ↓reduceIte] at h
          cases l1 with
          | nil =>
              cases ht : tbl A u with
              | none => simp [ht] at h
              | some rhs =>
                  simp only [ht] at h
                  simp only [bufferLL1Grammar, List.mem_append, bufferRulesSim, mem_dedupList,
                    List.mem_flatMap]
                  refine Or.inl (Or.inr ⟨u, hu, ?_⟩)
                  simp only [heq, ↓reduceIte, List.mem_flatMap, List.mem_filterMap]
                  refine ⟨A, hA, [], List.mem_cons_self .., ?_⟩
                  simp [List.append_nil, ht, h]
          | cons b rest =>
              cases rest with
              | cons _ _ => cases h
              | nil =>
                  by_cases hb : b ∈ G.terminals
                  · simp only [hb, ↓reduceIte] at h
                    cases ht : tbl A (u ++ [b]) with
                    | none => simp [ht] at h
                    | some rhs =>
                        simp only [ht] at h
                        simp only [bufferLL1Grammar, List.mem_append, bufferRulesSim,
                          mem_dedupList, List.mem_flatMap]
                        refine Or.inl (Or.inr ⟨u, hu, ?_⟩)
                        simp only [heq, ↓reduceIte, List.mem_flatMap, List.mem_filterMap]
                        refine ⟨A, hA, [b],
                          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩), ?_⟩
                        simp [ht, h]
                  · simp [hb] at h
        · simp [heq] at h
    · simp [hmem] at h
  predict t' l r sub' hv' hroot' hocc' := by
    have hsubv' := (subtreeOcc_props hv' hocc').1
    have hrule_mem : ⟨sub'.root, sub'.rootRHS⟩ ∈ (bufferLL1Grammar G tbl k hll).rules := by
      cases sub' with
      | term _ _ => exact hsubv'
      | conj _ _ _ _ => exact hsubv'.1
    cases hsr : sub'.root with
    | mk v B =>
        rw [hsr] at hrule_mem
        rcases mem_bufferLL1Rules_cases hll hrule_mem with ⟨hv_mem, hB_mem, hcases⟩
        rcases olkhovsky21_claim13_14_buf_sound_subtree hal hll hv' hroot' with
          ⟨t, htv, htr, _, _, hmap⟩
        rcases hmap l r sub' v B hocc' hsr with
          ⟨l₀, sub, _, hocc, hsubr, hsuby, hstrip_sub⟩
        rcases hcases with ⟨hlt, b, hb, hrhs⟩ | ⟨hlen, _, _, _, _, _⟩ | ⟨hlt, hda, hrhs⟩
        · -- `sub'` applied `R_buf` with leading terminal `b`
          have hx_cons : ∃ x', sub'.yield = b :: x' := by
            cases sub' with
            | term _ _ => simp [LCGParseTree.rootRHS] at hrhs
            | conj _ cs w ch =>
                simp only [LCGParseTree.rootRHS, LCGRHS.conj.injEq] at hrhs
                subst hrhs
                rcases hsubv' with ⟨_, _, hch⟩
                cases ch with
                | nil => cases hch
                | cons u0 us0 =>
                    exact ⟨u0.yield, by simpa [LCGParseTree.yield] using hch.2.2.1.symm⟩
          rcases hx_cons with ⟨x', hx'⟩
          have hl1 : firstK 1 (sub'.yield ++ r) = [b] := by simp [firstK, hx']
          simp only [bufferLL1Table, hv_mem, hB_mem, and_self, ↓reduceIte, hlt, hl1, hb, hrhs]
        · -- `sub'` applied `R_G` with `|v| = k - 1`
          have hstrip := hstrip_sub hlen
          have hpred := hll.predict t l₀ r sub htv htr hocc
          have hlook : firstK k (sub.yield ++ r) = v ++ firstK 1 (sub'.yield ++ r) := by
            rw [hsuby, List.append_assoc]
            have hk_eq : k = (k - 1) + 1 := by omega
            exact (congrArg (fun j => firstK j (v ++ (sub'.yield ++ r))) hk_eq).trans
              (firstK_succ_append_eq hlen)
          rw [hsubr, hlook] at hpred
          have hnlt : ¬ v.length < k - 1 := by omega
          cases hxr : sub'.yield ++ r with
          | nil =>
              have hl1 : firstK 1 (sub'.yield ++ r) = [] := by simp [firstK, hxr]
              rw [hl1, List.append_nil] at hpred
              simp only [firstK, List.take_nil, bufferLL1Table, hv_mem, hB_mem, and_self,
                ↓reduceIte, hlen, Nat.lt_irrefl, hpred, hstrip]
          | cons b rs =>
              have hl1 : firstK 1 (sub'.yield ++ r) = [b] := by simp [firstK, hxr]
              have hb : b ∈ G.terminals := by
                apply validTree_yield_mem_terminals hv' b
                rw [← (subtreeOcc_props hv' hocc').2.1, List.append_assoc, hxr]
                simp
              rw [hl1] at hpred
              simp only [firstK, List.take_succ_cons, List.take_zero, bufferLL1Table, hv_mem,
                hB_mem, and_self, ↓reduceIte, hlen, Nat.lt_irrefl, hb, hpred, hstrip]
        · -- `sub'` applied `R_empty`: `sub'.yield = []` and `|v| < k - 1`, so `r = []` by `NoShortRules`!
          have hx0 : sub'.yield = [] := by
            cases sub' with
            | term _ y => simp [LCGParseTree.rootRHS] at hrhs; exact hrhs
            | conj _ _ _ _ => simp [LCGParseTree.rootRHS] at hrhs
          have hr0 : r = [] := by
            cases hr : r with
            | nil => rfl
            | cons b bs =>
                exfalso
                have hge := noShortRules_subtree_length hns htv htr hocc (by simp [hr])
                rw [hsuby, hx0, List.append_nil] at hge
                omega
          have hl1 : firstK 1 (sub'.yield ++ r) = [] := by simp [firstK, hx0, hr0]
          rw [hl1]
          simp only [bufferLL1Table, hv_mem, hB_mem, and_self, ↓reduceIte, hlt, hda, ↓reduceIte,
            hrhs]

/-- **Lemma 5 (Olkhovsky–Okhotin 2021, Claims 12–15 + Lemma 3):** Every aligned, short-rule-free
    `LL(k)` linear conjunctive grammar (`k ≥ 2`) admits an equivalent aligned `LL(1)` grammar over
    the same terminal alphabet. -/
theorem olkhovsky21_llk_to_ll1_no_short {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat)
    (hk : 2 ≤ k) (hal : IsAligned G) (hll : IsLLk G tbl k) (hns : NoShortRules G k) :
    let G_buf := bufferLL1Grammar G tbl k hll
    let tbl_buf := bufferLL1Table G tbl k
    let G₁ := elimLeftRecGrammar G_buf tbl_buf 1 (olkhovsky21_claim15_buf_ll1 hk hal hll hns)
    let tbl₁ := elimLeftRecTable G_buf tbl_buf 1
    let G₂ := splitPrefixGrammar G₁
    let tbl₂ := splitPrefixTable G₁ tbl₁
    G₂.terminals = G.terminals ∧ IsAlignedLL1 G₂ tbl₂ ∧
    ∀ w, InLang G₂ w ↔ InLang G w := by
  intro G_buf tbl_buf G₁ tbl₁ G₂ tbl₂
  have hll_buf := olkhovsky21_claim15_buf_ll1 hk hal hll hns
  rcases olkhovsky21_to_aligned G_buf tbl_buf 1 hll_buf with ⟨hal₂, hll₂, hlang₂⟩
  refine ⟨rfl, ⟨hal₂, hll₂⟩, fun w => ?_⟩
  rw [hlang₂ w]
  constructor
  · intro hbuf
    have h1 : LCGDerives G_buf ([], G.start) w := hbuf
    simpa [InLang] using olkhovsky21_claim13_buf_sound hal hll h1
  · intro hg
    rcases lcgDerives_iff_exists_tree.mp hg with ⟨t, hv, hrt, hy⟩
    have h := olkhovsky21_claim12_buf_complete hk hal hll hns hv hrt [] [] t [] w (.here t)
      (by simpa using hy) (Nat.zero_le _)
    rw [hrt] at h
    exact h

/-- **Shift Reduction Corollary (`LL(k) → LL(k - 1)` for `k ≥ 2`):** Every aligned, short-rule-free
    `LL(k)` linear conjunctive grammar (`k ≥ 2`) reduces to an equivalent aligned `LL(k - 1)`
    grammar over the same terminal alphabet. -/
theorem olkhovsky21_llk_to_ll_pred {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat)
    (hk : 2 ≤ k) (hal : IsAligned G) (hll : IsLLk G tbl k) (hns : NoShortRules G k) :
    ∃ (N' : Type) (_ : DecidableEq N') (G' : LCGGrammar Sym N') (tbl' : LLTable Sym N'),
      G'.terminals = G.terminals ∧ IsAligned G' ∧ IsLLk G' tbl' (k - 1) ∧
      ∀ w, InLang G' w ↔ InLang G w := by
  rcases olkhovsky21_llk_to_ll1_no_short G tbl k hk hal hll hns with ⟨hterm, ⟨hal₂, hll₂⟩, hlang₂⟩
  exact ⟨_, inferInstance, _, _, hterm, hal₂, isLLk_mono hll₂ (by omega), hlang₂⟩

/-! ## Section 3: Theorem 1 — `LL(k)` Hierarchy Collapse to Aligned `LL(1)` -/

/-- **Theorem 1 (Olkhovsky–Okhotin 2021):** For every `k : Nat` (including `k = 0`, `k = 1`, and
    `k ≥ 2`) and every `LL(k)` linear conjunctive grammar `G`, there exists an equivalent aligned
    `LL(1)` linear conjunctive grammar `G'` over the exact same terminal alphabet `G.terminals`. -/
theorem olkhovsky21_llk_to_aligned_ll1 {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) (hll : IsLLk G tbl k) :
    ∃ (N' : Type) (_ : DecidableEq N') (G' : LCGGrammar Sym N') (tbl' : LLTable Sym N'),
      G'.terminals = G.terminals ∧ IsAlignedLL1 G' tbl' ∧
      ∀ w, InLang G' w ↔ InLang G w := by
  by_cases hk1 : k ≤ 1
  · have hll1 : IsLLk G (fun A x => tbl A (firstK k x)) 1 := isLLk_mono hll hk1
    rcases olkhovsky21_to_aligned G _ 1 hll1 with ⟨hal, hll', hlang⟩
    exact ⟨SplitNT Sym N, inferInstance, _, _, rfl, ⟨hal, hll'⟩, hlang⟩
  · have hk2 : 2 ≤ k := by omega
    rcases olkhovsky21_to_aligned G tbl k hll with ⟨hal₁, hll₁, hlang₁⟩
    let G_al := splitPrefixGrammar (elimLeftRecGrammar G tbl k hll)
    let tbl_al := splitPrefixTable (elimLeftRecGrammar G tbl k hll) (elimLeftRecTable G tbl k)
    rcases olkhovsky21_elim_short_rules G_al tbl_al k hal₁ hll₁ with
      ⟨hal₂, hll₂, hns₂, hlang₂⟩
    let G_sh := shiftLookaheadGrammar G_al k
    let tbl_sh := shiftLookaheadTable G_al tbl_al k
    rcases olkhovsky21_llk_to_ll1_no_short G_sh tbl_sh k hk2 hal₂ hll₂ hns₂ with
      ⟨hterm₃, hall₁₃, hlang₃⟩
    refine ⟨_, inferInstance, _, _, hterm₃, hall₁₃, fun w => ?_⟩
    rw [hlang₃ w, hlang₂ w, hlang₁ w]

/-! ## Section 4: Section 5 Stack-Set Parser and Cardinality Bound (`Lemmas 6–8`) -/

/-- One stack element `(A, v)` representing the conjunct `A v` in the Section 5 parser. -/
abbrev StackElem (Sym N : Type) := N × List Sym

/-- Process a single stack element `(A, v)` against unread suffix `rem` using `LL(1)` table `tbl`.
    Returns `some spawned` on success or `none` on parse error. -/
def stackStepElem {Sym N : Type} [DecidableEq Sym]
    (tbl : LLTable Sym N) (rem : List Sym) (elem : StackElem Sym N) :
    Option (List (StackElem Sym N)) :=
  match tbl elem.1 (firstK 1 rem) with
  | none => none
  | some (.term y) =>
      if y ++ elem.2 == rem then some [] else none
  | some (.conj cs) =>
      match rem with
      | [] => none
      | a :: _ =>
          if cs.all (fun c => c.left == [a]) then
            some (cs.map fun c => (c.nt, c.right ++ elem.2))
          else none

/-- Process every element of stack set `Z` in one step against unread suffix `rem`, returning
    the deduplicated next stack set `some Z'` or `none` on parse error. -/
def stackStepRaw {Sym N : Type} [DecidableEq Sym]
    (tbl : LLTable Sym N) (rem : List Sym) :
    List (StackElem Sym N) → Option (List (StackElem Sym N))
  | [] => some []
  | e :: es =>
      match stackStepElem tbl rem e, stackStepRaw tbl rem es with
      | some sp, some rest => some (sp ++ rest)
      | _, _ => none

/-- One deduplicated step of the Section 5 stack-set parser on unread suffix `rem`. -/
def stackStep {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (tbl : LLTable Sym N) (rem : List Sym) (Z : List (StackElem Sym N)) :
    Option (List (StackElem Sym N)) :=
  (stackStepRaw tbl rem Z).map dedupList

/-- Helper characterizing `stackStepRaw` success and output membership. -/
private theorem stackStepRaw_eq_some_iff {Sym N : Type} [DecidableEq Sym]
    {tbl : LLTable Sym N} {rem : List Sym} {Z Z' : List (StackElem Sym N)} :
    stackStepRaw tbl rem Z = some Z' →
    (∀ e ∈ Z, ∃ sp, stackStepElem tbl rem e = some sp ∧ ∀ x ∈ sp, x ∈ Z') ∧
    (∀ x ∈ Z', ∃ e ∈ Z, ∃ sp, stackStepElem tbl rem e = some sp ∧ x ∈ sp) := by
  induction Z generalizing Z' with
  | nil =>
      intro h
      simp only [stackStepRaw, Option.some.injEq] at h; subst h
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons e es ih =>
      intro h
      simp only [stackStepRaw] at h
      cases he : stackStepElem tbl rem e with
      | none => simp [he] at h
      | some sp =>
          cases hr : stackStepRaw tbl rem es with
          | none => simp [he, hr] at h
          | some rest =>
              simp only [he, hr, Option.some.injEq] at h
              subst h
              rcases ih hr with ⟨h1, h2⟩
              refine ⟨fun e0 he0 => ?_, fun x hx => ?_⟩
              · rcases List.mem_cons.mp he0 with rfl | hmem
                · exact ⟨sp, he, fun x hx => List.mem_append.mpr (Or.inl hx)⟩
                · rcases h1 e0 hmem with ⟨sp0, hsp0, hsub⟩
                  exact ⟨sp0, hsp0, fun x hx => List.mem_append.mpr (Or.inr (hsub x hx))⟩
              · rcases List.mem_append.mp hx with hsp | hrest
                · exact ⟨e, List.mem_cons_self .., sp, he, hsp⟩
                · rcases h2 x hrest with ⟨e0, he0, sp0, hsp0, hx0⟩
                  exact ⟨e0, List.mem_cons_of_mem e he0, sp0, hsp0, hx0⟩

/-- Construct `stackStepRaw tbl rem Z = some _` whenever every `e ∈ Z` succeeds. -/
private theorem exists_stackStepRaw_of_all {Sym N : Type} [DecidableEq Sym]
    {tbl : LLTable Sym N} {rem : List Sym} {Z : List (StackElem Sym N)}
    (hall : ∀ e ∈ Z, ∃ sp, stackStepElem tbl rem e = some sp) :
    ∃ Z', stackStepRaw tbl rem Z = some Z' := by
  induction Z with
  | nil => exact ⟨[], rfl⟩
  | cons e es ih =>
      rcases hall e (List.mem_cons_self ..) with ⟨sp, hsp⟩
      rcases ih (fun e' he' => hall e' (List.mem_cons_of_mem e he')) with ⟨rest, hrest⟩
      exact ⟨sp ++ rest, by simp [stackStepRaw, hsp, hrest]⟩

/-- Stack-set configuration `Z_i` after `i` steps on input word `w` (`Z_0 = [(G.start, [])]`). -/
def stackTrace {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) :
    Nat → Option (List (StackElem Sym N))
  | 0 => some [(G.start, [])]
  | i + 1 =>
      match stackTrace G tbl w i with
      | none => none
      | some Z => stackStep tbl (w.drop i) Z

/-- Boolean acceptance predicate of the Section 5 stack-set parser (`Z_{n+1} = ∅`). -/
def stackParserAccepts {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) : Bool :=
  stackTrace G tbl w (w.length + 1) == some []

/-- **Lemma 6 (Soundness of the Section 5 Stack-Set Parser):** If the stack-set parser accepts `w`
    for an aligned `LL(1)` grammar `(G, tbl)`, then `w ∈ L(G)`. -/
theorem olkhovsky21_lemma6_stack_sound {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N}
    (hal : IsAligned G) (hll : IsLLk G tbl 1) {w : List Sym}
    (hacc : stackParserAccepts G tbl w = true) :
    InLang G w := by
  have htrace_end : stackTrace G tbl w (w.length + 1) = some [] := by
    simpa [stackParserAccepts] using hacc
  -- Downward induction on `i` (`m = w.length + 1 - i`)
  have hdown : ∀ m i Z, i + m = w.length + 1 → i ≤ w.length →
      stackTrace G tbl w i = some Z →
      (∃ Z_next, stackTrace G tbl w (i + 1) = some Z_next) →
      ∀ A v, (A, v) ∈ Z → ∃ y, y ++ v = w.drop i ∧ LCGDerives G A y := by
    intro m
    induction m with
    | zero => intro i _ hm hle; omega
    | succ m ih =>
        intro i Z hm hle hti hnext A v hmem
        rcases hnext with ⟨Z_next, hti1⟩
        have hstep : stackStep tbl (w.drop i) Z = some Z_next := by
          simpa [stackTrace, hti] using hti1
        simp only [stackStep, Option.map_eq_some_iff] at hstep
        rcases hstep with ⟨raw, hraw, rfl⟩
        rcases (stackStepRaw_eq_some_iff hraw).1 (A, v) hmem with ⟨sp, hsp, hsub⟩
        simp only [stackStepElem] at hsp
        cases ht : tbl A (firstK 1 (w.drop i)) with
        | none => simp [ht] at hsp
        | some rhs =>
            simp only [ht] at hsp
            have hrule := hll.table_sound A (firstK 1 (w.drop i)) rhs ht
            cases rhs with
            | term y =>
                cases hcmp : (y ++ v == w.drop i) with
                | false => simp [hcmp] at hsp
                | true =>
                    have heq : y ++ v = w.drop i := by simpa using hcmp
                    exact ⟨y, heq, .term hrule⟩
            | conj cs =>
                cases hdrop : w.drop i with
                | nil => simp [hdrop] at hsp
                | cons a rest =>
                    have hilt : i < w.length := Nat.lt_of_not_ge fun hge => by
                      rw [List.drop_eq_nil_of_le hge] at hdrop; cases hdrop
                    have hrest_eq : rest = w.drop (i + 1) := by
                      have h1 := List.drop_eq_getElem_cons hilt
                      rw [hdrop] at h1
                      exact (List.cons.inj h1).2
                    cases hall : cs.all (fun c => c.left == [a]) with
                    | false => simp [hdrop, hall] at hsp
                    | true =>
                        simp only [hdrop, hall, ↓reduceIte, Option.some.injEq] at hsp
                        subst hsp
                        have hne : cs ≠ [] := (hal _ hrule).1
                        have ha_cs : ∀ c ∈ cs, c.left = [a] := by
                          rw [List.all_eq_true] at hall
                          intro c hc; simpa using hall c hc
                        -- `stackTrace` at `i + 2` exists when `i + 1 ≤ w.length`
                        have hnext_ok : ∃ Z2, stackTrace G tbl w (i + 2) = some Z2 := by
                          have aux : ∀ d j, j + d = w.length + 1 →
                              ∃ Zj, stackTrace G tbl w j = some Zj := by
                            intro d
                            induction d with
                            | zero =>
                                intro j hd
                                have : j = w.length + 1 := by omega
                                subst this; exact ⟨[], htrace_end⟩
                            | succ d ihd =>
                                intro j hd
                                rcases ihd (j + 1) (by omega) with ⟨Z1, hZ1⟩
                                simp only [stackTrace] at hZ1
                                cases hj0 : stackTrace G tbl w j with
                                | none => simp [hj0] at hZ1
                                | some Z0 => exact ⟨Z0, rfl⟩
                          exact aux (w.length + 1 - (i + 2)) (i + 2) (by omega)
                        -- Apply IH to every conjunct in `cs`
                        have hconj_der : ∀ c ∈ cs,
                            ∃ y_c, y_c ++ (c.right ++ v) = rest ∧ LCGDerives G c.nt y_c := by
                          intro c hc
                          have hc_mem : (c.nt, c.right ++ v) ∈ dedupList raw := by
                            rw [mem_dedupList]
                            exact hsub _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
                          rcases ih (i + 1) (dedupList raw) (by omega) (by omega) hti1 hnext_ok
                            c.nt (c.right ++ v) hc_mem with ⟨yc, hyc, hdyc⟩
                          exact ⟨yc, by rw [hrest_eq]; exact hyc, hdyc⟩
                        cases cs with
                        | nil => exact absurd rfl hne
                        | cons c0 cs0 =>
                            rcases hconj_der c0 (List.mem_cons_self ..) with ⟨y0, hy0, _⟩
                            let y_tot := a :: y0 ++ c0.right
                            have hytot_eq : y_tot ++ v = a :: rest := by
                              simpa [y_tot, List.append_assoc] using congrArg (a :: ·) hy0
                            refine ⟨y_tot, hytot_eq,
                              .conj hrule hne (lcgDerivesAll_iff.mpr fun c hc => ?_)⟩
                            rcases hconj_der c hc with ⟨yc, hyc, hdyc⟩
                            have hsplit : c.left ++ yc ++ c.right = y_tot := by
                              apply append_cancel_right (r := v)
                              rw [ha_cs c hc, hytot_eq]
                              simpa [List.append_assoc] using congrArg (a :: ·) hyc
                            exact ⟨yc, hsplit, hdyc⟩
  have hnext0 : ∃ Z1, stackTrace G tbl w 1 = some Z1 := by
    have aux : ∀ d j, j + d = w.length + 1 → ∃ Zj, stackTrace G tbl w j = some Zj := by
      intro d
      induction d with
      | zero =>
          intro j hd
          have : j = w.length + 1 := by omega
          subst this; exact ⟨[], htrace_end⟩
      | succ d ih =>
          intro j hd
          rcases ih (j + 1) (by omega) with ⟨Z1, hZ1⟩
          simp only [stackTrace] at hZ1
          cases hj0 : stackTrace G tbl w j with
          | none => simp [hj0] at hZ1
          | some Z0 => exact ⟨Z0, rfl⟩
    exact aux w.length 1 (by omega)
  rcases hdown (w.length + 1) 0 [(G.start, [])] (by omega) (Nat.zero_le _) rfl hnext0
    G.start [] (List.mem_cons_self ..) with ⟨y, hy, hdy⟩
  simp only [List.append_nil, List.drop_zero] at hy
  rw [hy] at hdy
  exact hdy

/-- Helper: in an aligned grammar, every non-root subtree has a nonempty left prefix `l ≠ []`. -/
private theorem aligned_proper_subtree_left_ne_nil {Sym N : Type} {G : LCGGrammar Sym N}
    (hal : IsAligned G) {t sub : LCGParseTree Sym N} {l r : List Sym}
    (hv : ValidTree G t) (hocc : SubtreeOcc t l r sub) (hl : l = []) :
    sub = t ∧ r = [] := by
  cases hocc with
  | here _ => exact ⟨rfl, rfl⟩
  | @step A cs w ch c child sub_i l_i r_i hp _ =>
      rcases hv with ⟨hrule, _, hch⟩
      rcases hal _ hrule with ⟨_, a, ha⟩
      have hcmem := (validChildren_childPair hch hp).2.2.2
      rw [ha c hcmem] at hl
      simp at hl

/-- Helper: in an aligned grammar, every subtree at left prefix `l` of length `i + 1` is a child
    of a parent subtree at left prefix `l.take i` (of length `i`). -/
private theorem aligned_subtree_parent {Sym N : Type} {G : LCGGrammar Sym N}
    (hal : IsAligned G) {t sub : LCGParseTree Sym N} {l r : List Sym} {a : Sym}
    (hv : ValidTree G t) (hocc : SubtreeOcc t (l ++ [a]) r sub) :
    ∃ (A : N) (cs : List (Conjunct Sym N)) (w : List Sym) (ch : LCGTreeList Sym N)
      (c : Conjunct Sym N) (r_p : List Sym),
      SubtreeOcc t l r_p (.conj A cs w ch) ∧
      ChildPair cs ch c sub ∧ c.left = [a] ∧ r = c.right ++ r_p := by
  have aux : ∀ (t sub : LCGParseTree Sym N) (l_all r : List Sym),
      ValidTree G t → SubtreeOcc t l_all r sub →
      ∀ l a, l_all = l ++ [a] →
      ∃ (A : N) (cs : List (Conjunct Sym N)) (w : List Sym) (ch : LCGTreeList Sym N)
        (c : Conjunct Sym N) (r_p : List Sym),
        SubtreeOcc t l r_p (.conj A cs w ch) ∧
        ChildPair cs ch c sub ∧ c.left = [a] ∧ r = c.right ++ r_p := by
    intro t sub l_all r hv hocc
    induction hocc with
    | here _ =>
        intro l a h
        have := congrArg List.length h
        simp at this
    | @step A cs w ch c child sub_i l_i r_i hp hsub ih =>
        intro l a heq
        rcases hv with ⟨hrule, _, hch⟩
        rcases hal _ hrule with ⟨_, a₀, ha₀⟩
        rcases validChildren_childPair hch hp with ⟨hcval, _, _, hcmem⟩
        have hcl : c.left = [a₀] := ha₀ c hcmem
        cases hli : l_i with
        | nil =>
            rcases aligned_proper_subtree_left_ne_nil hal hcval (hli ▸ hsub) rfl with ⟨rfl, rfl⟩
            rw [hcl, hli, List.append_nil] at heq
            have hl0 : l = [] ∧ a = a₀ := by
              cases l with
              | nil => simp at heq; exact ⟨rfl, heq.symm⟩
              | cons _ _ =>
                  have := congrArg List.length heq
                  simp at this
            rcases hl0 with ⟨rfl, rfl⟩
            exact ⟨A, cs, w, ch, c, [], .here _, hp, hcl, by simp⟩
        | cons x xs =>
            rw [hcl, hli] at heq
            cases l with
            | nil =>
                have := congrArg List.length heq
                simp at this
            | cons l0 ls =>
                simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                rcases heq with ⟨rfl, htail⟩
                rcases ih hcval ls a (hli ▸ htail) with
                  ⟨Ap, csp, wp, chp, cp, r_p, hocc_p, hpp, hcp, hrp⟩
                refine ⟨Ap, csp, wp, chp, cp, r_p ++ c.right, ?_, hpp, hcp, ?_⟩
                · have hs := SubtreeOcc.step (A := A) (w := w) hp hocc_p
                  simpa [hcl] using hs
                · rw [hrp, List.append_assoc]
  exact aux t sub (l ++ [a]) r hv hocc l a rfl

/-- **Lemma 7 (Completeness & Exact Subtree Characterization of the Section 5 Parser):**
    For every aligned `LL(1)` grammar `(G, tbl)` and valid parse tree `t` of `w` as `G.start`:
    1. For every `i ≤ w.length`, `stackTrace G tbl w i = some Z_i` with `Z_i.Nodup`, and
       `(A, v) ∈ Z_i ↔ ∃ sub, SubtreeOcc t (w.take i) v sub ∧ sub.root = A`.
    2. `stackTrace G tbl w (w.length + 1) = some []`, so `stackParserAccepts G tbl w = true`. -/
theorem olkhovsky21_lemma7_stack_complete {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N}
    (hal : IsAligned G) (hll : IsLLk G tbl 1) {t : LCGParseTree Sym N} {w : List Sym}
    (hv : ValidTree G t) (hroot : t.root = G.start) (hyield : t.yield = w) :
    (∀ i ≤ w.length, ∃ Z_i, stackTrace G tbl w i = some Z_i ∧ Z_i.Nodup ∧
      ∀ A v, (A, v) ∈ Z_i ↔ ∃ sub, SubtreeOcc t (w.take i) v sub ∧ sub.root = A) ∧
    stackTrace G tbl w (w.length + 1) = some [] := by
  have hprefix : ∀ i ≤ w.length, ∃ Z_i, stackTrace G tbl w i = some Z_i ∧ Z_i.Nodup ∧
      ∀ A v, (A, v) ∈ Z_i ↔ ∃ sub, SubtreeOcc t (w.take i) v sub ∧ sub.root = A := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨[(G.start, [])], rfl, by simp, fun A v => ?_⟩
        simp only [List.mem_singleton, Prod.mk.injEq, List.take_zero]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨t, .here t, hroot⟩
        · rintro ⟨sub, hocc, hsr⟩
          rcases aligned_proper_subtree_left_ne_nil hal hv hocc rfl with ⟨rfl, rfl⟩
          exact ⟨hsr.symm.trans hroot, rfl⟩
    | succ i ih =>
        intro hle
        rcases ih (by omega) with ⟨Z_i, hti, _, hiff⟩
        have hilt : i < w.length := by omega
        let a := w[i]
        have hdrop : w.drop i = a :: w.drop (i + 1) := List.drop_eq_getElem_cons hilt
        have htake_succ : w.take (i + 1) = w.take i ++ [a] := List.take_succ_eq_append_getElem hilt
        have hall_ok : ∀ e ∈ Z_i, ∃ sp, stackStepElem tbl (w.drop i) e = some sp := by
          intro e he
          rcases e with ⟨A, v⟩
          rcases (hiff A v).mp he with ⟨sub, hocc, hsr⟩
          have hp := subtreeOcc_props hv hocc
          have hsub_rem : sub.yield ++ v = w.drop i := by
            apply append_cancel_left (l := w.take i)
            rw [← List.append_assoc, hp.2.1, hyield, List.take_append_drop]
          have hpred := hll.predict t (w.take i) v sub hv hroot hocc
          rw [hsr, hsub_rem] at hpred
          cases sub with
          | term A₀ y =>
              simp only [LCGParseTree.rootRHS] at hpred
              simp only [LCGParseTree.yield] at hsub_rem
              exact ⟨[], by simp [stackStepElem, hpred, hsub_rem]⟩
          | conj A₀ cs w₀ ch =>
              simp only [LCGParseTree.rootRHS] at hpred
              rcases hal _ (hll.table_sound _ _ _ hpred) with ⟨_, a₀, ha₀⟩
              have ha_eq : a₀ = a := by
                rcases hp.1 with ⟨_, hne, hch⟩
                cases cs with
                | nil => exact absurd rfl hne
                | cons c0 cs0 =>
                    cases ch with
                    | nil => cases hch
                    | cons u0 us0 =>
                        have hsp0 := hch.2.2.1
                        rw [ha₀ c0 (List.mem_cons_self ..)] at hsp0
                        simp only [LCGParseTree.yield] at hsub_rem
                        rw [← hsp0, hdrop] at hsub_rem
                        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsub_rem
                        exact hsub_rem.1
              have hall_a : cs.all (fun c => c.left == [a]) = true := by
                rw [List.all_eq_true]; intro c hc; rw [ha₀ c hc, ha_eq]; simp
              refine ⟨cs.map fun c => (c.nt, c.right ++ v), ?_⟩
              simp only [stackStepElem]
              rw [hpred, hdrop]
              simp [hall_a]
        rcases exists_stackStepRaw_of_all hall_ok with ⟨raw, hraw⟩
        refine ⟨dedupList raw, by simp [stackTrace, hti, stackStep, hraw], nodup_dedupList _,
          fun B v' => ?_⟩
        rw [mem_dedupList]
        constructor
        · intro hmem
          rcases (stackStepRaw_eq_some_iff hraw).2 (B, v') hmem with
            ⟨⟨A, v⟩, hAv, sp, hsp, hBv⟩
          rcases (hiff A v).mp hAv with ⟨sub, hocc, hsr⟩
          have hp := subtreeOcc_props hv hocc
          have hsub_rem : sub.yield ++ v = w.drop i := by
            apply append_cancel_left (l := w.take i)
            rw [← List.append_assoc, hp.2.1, hyield, List.take_append_drop]
          have hpred := hll.predict t (w.take i) v sub hv hroot hocc
          rw [hsr, hsub_rem] at hpred
          simp only [stackStepElem, hpred] at hsp
          cases sub with
          | term _ y =>
              simp only [LCGParseTree.rootRHS] at hsp
              split at hsp
              · injection hsp with hsp; subst hsp; cases hBv
              · cases hsp
          | conj A₀ cs w₀ ch =>
              simp only [LCGParseTree.rootRHS, hdrop] at hsp
              split at hsp
              · next hall_a =>
                  injection hsp with hsp; subst hsp
                  rcases List.mem_map.mp hBv with ⟨c, hc, heq⟩
                  injection heq with hB hv'
                  subst hB; subst hv'
                  rcases exists_childPair_of_mem hp.1.2.2 hc with ⟨child, hcp⟩
                  have hcp_p := validChildren_childPair hp.1.2.2 hcp
                  rw [List.all_eq_true] at hall_a
                  have hcl : c.left = [a] := by simpa using hall_a c hc
                  refine ⟨child, ?_, hcp_p.2.1⟩
                  have hs := hocc.trans (.step hcp (.here child))
                  simpa [htake_succ, hcl] using hs
              · cases hsp
        · rintro ⟨sub, hocc, hsr⟩
          rw [htake_succ] at hocc
          rcases aligned_subtree_parent hal hv hocc with
            ⟨A, cs, w₀, ch, c, r_p, hocc_p, hcp, hcl, hr_eq⟩
          have hAv : (A, r_p) ∈ Z_i := (hiff A r_p).mpr ⟨.conj A cs w₀ ch, hocc_p, rfl⟩
          rcases (stackStepRaw_eq_some_iff hraw).1 (A, r_p) hAv with ⟨sp, hsp, hsub⟩
          have hpp := subtreeOcc_props hv hocc_p
          have hsub_rem : w₀ ++ r_p = w.drop i := by
            apply append_cancel_left (l := w.take i)
            rw [← List.append_assoc, show w.take i ++ w₀ ++ r_p = t.yield from hpp.2.1, hyield,
              List.take_append_drop]
          have hpred := hll.predict t (w.take i) r_p (.conj A cs w₀ ch) hv hroot hocc_p
          simp only [LCGParseTree.root, LCGParseTree.yield, LCGParseTree.rootRHS, hsub_rem] at hpred
          simp only [stackStepElem] at hsp
          rw [hpred, hdrop] at hsp
          have hcmem := (validChildren_childPair hpp.1.2.2 hcp).2.2.2
          have hall_a : cs.all (fun c' => c'.left == [a]) = true := by
            rcases hal _ hpp.1.1 with ⟨_, a₀, ha₀⟩
            have ha_eq : a₀ = a := by
              have h1 := ha₀ c hcmem
              rw [hcl] at h1; exact ((List.cons.inj h1).1).symm
            rw [List.all_eq_true]; intro c' hc'; rw [ha₀ c' hc', ha_eq]; simp
          simp only [hall_a, ↓reduceIte, Option.some.injEq] at hsp
          subst hsp
          apply hsub
          refine List.mem_map.mpr ⟨c, hcmem, ?_⟩
          have hcnt : c.nt = B := (validChildren_childPair hpp.1.2.2 hcp).2.1.symm.trans hsr
          rw [hcnt, hr_eq]
  refine ⟨hprefix, ?_⟩
  rcases hprefix w.length (Nat.le_refl _) with ⟨Z_n, htn, _, hiff_n⟩
  have hraw_nil : stackStepRaw tbl (w.drop w.length) Z_n = some [] := by
    have hall_nil : ∀ e ∈ Z_n, stackStepElem tbl [] e = some [] := by
      intro e he
      rcases e with ⟨A, v⟩
      rcases (hiff_n A v).mp he with ⟨sub, hocc, hsr⟩
      have hp := subtreeOcc_props hv hocc
      have hy0 : sub.yield ++ v = [] := by
        apply append_cancel_left (l := w)
        have htake : w.take w.length = w := List.take_length
        rw [htake] at hp
        rw [← List.append_assoc, hp.2.1, hyield, List.append_nil]
      rcases List.append_eq_nil_iff.mp hy0 with ⟨hsy0, rfl⟩
      have hpred := hll.predict t (w.take w.length) [] sub hv hroot hocc
      rw [hsr, hsy0] at hpred
      cases sub with
      | term A₀ y =>
          simp only [LCGParseTree.yield] at hsy0; subst hsy0
          simp only [LCGParseTree.rootRHS, List.nil_append] at hpred
          simp [stackStepElem, hpred]
      | conj A₀ cs w₀ ch =>
          rcases hp.1 with ⟨hrule, hne, hch⟩
          rcases hal _ hrule with ⟨_, a, ha⟩
          cases cs with
          | nil => exact absurd rfl hne
          | cons c0 cs0 =>
              cases ch with
              | nil => cases hch
              | cons u0 us0 =>
                  have hsp := hch.2.2.1
                  rw [ha c0 (List.mem_cons_self ..)] at hsp
                  simp only [LCGParseTree.yield] at hsy0
                  rw [hsy0] at hsp
                  simp at hsp
    rw [List.drop_length]
    have aux_nil : ∀ l, (∀ e ∈ l, stackStepElem tbl [] e = some []) →
        stackStepRaw tbl [] l = some [] := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons e es ih =>
          intro hall
          have h1 := hall e (List.mem_cons_self ..)
          have h2 := ih (fun e' he' => hall e' (List.mem_cons_of_mem e he'))
          simp [stackStepRaw, h1, h2]
    exact aux_nil Z_n hall_nil
  simp only [stackTrace, htn, stackStep, hraw_nil, Option.map_some, dedupList]

/-- **Lemma 8 (Olkhovsky–Okhotin 2021, Stack-Set Cardinality Bound):** For every aligned `LL(1)`
    linear conjunctive grammar `(G, tbl)`, every member `w ∈ L(G)`, and every prefix length
    `i ≤ w.length`, the stack set `Z_i` exists (`stackTrace G tbl w i = some Z_i`), satisfies
    **functional suffix uniqueness** (`(A, v₁) ∈ Z_i → (A, v₂) ∈ Z_i → v₁ = v₂`), and has
    cardinality at most `|N|` (`Z_i.length ≤ G.nonterms.length`). -/
theorem olkhovsky21_stack_card_le_nonterms {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N}
    (hal : IsAligned G) (hll : IsLLk G tbl 1) {w : List Sym}
    (hmem : InLang G w) (i : Nat) (hi : i ≤ w.length) :
    ∃ Z_i, stackTrace G tbl w i = some Z_i ∧ Z_i.Nodup ∧
      (∀ A v₁ v₂, (A, v₁) ∈ Z_i → (A, v₂) ∈ Z_i → v₁ = v₂) ∧
      Z_i.length ≤ G.nonterms.length := by
  rcases lcgDerives_iff_exists_tree.mp hmem with ⟨t, hv, hroot, hyield⟩
  rcases (olkhovsky21_lemma7_stack_complete hal hll hv hroot hyield).1 i hi with
    ⟨Z_i, hti, hnd, hiff⟩
  have huniq : ∀ A v₁ v₂, (A, v₁) ∈ Z_i → (A, v₂) ∈ Z_i → v₁ = v₂ := by
    intro A v₁ v₂ h1 h2
    rcases (hiff A v₁).mp h1 with ⟨sub₁, hocc₁, hsr₁⟩
    rcases (hiff A v₂).mp h2 with ⟨sub₂, hocc₂, hsr₂⟩
    have hsubeq := lcg_subtree_unique hll hv hroot hv hroot rfl hocc₁ hocc₂
      (hsr₁.trans hsr₂.symm)
    have hp₁ := (subtreeOcc_props hv hocc₁).2.1
    have hp₂ := (subtreeOcc_props hv hocc₂).2.1
    rw [hsubeq] at hp₁
    have h3 : (w.take i ++ sub₂.yield) ++ v₁ = (w.take i ++ sub₂.yield) ++ v₂ :=
      hp₁.trans hp₂.symm
    exact append_cancel_left h3
  have hnd_fst : (Z_i.map Prod.fst).Nodup := by
    have aux : ∀ l : List (StackElem Sym N), l.Nodup →
        (∀ A v₁ v₂, (A, v₁) ∈ l → (A, v₂) ∈ l → v₁ = v₂) → (l.map Prod.fst).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons e es ih =>
          intro hndl hu
          rcases List.nodup_cons.mp hndl with ⟨hne, hndes⟩
          rcases e with ⟨A, v⟩
          refine List.nodup_cons.mpr ⟨?_, ih hndes (fun B v1 v2 h1 h2 =>
            hu B v1 v2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2))⟩
          intro hmem_map
          rcases List.mem_map.mp hmem_map with ⟨⟨B, v'⟩, hB, hBA⟩
          simp only at hBA; subst hBA
          have hv_eq := hu B v v' (List.mem_cons_self ..) (List.mem_cons_of_mem _ hB)
          subst hv_eq
          exact hne hB
    exact aux Z_i hnd huniq
  have hsub_nt : ∀ A ∈ Z_i.map Prod.fst, A ∈ G.nonterms := by
    intro A hA
    rcases List.mem_map.mp hA with ⟨⟨B, v⟩, hBv, hBA⟩
    simp only at hBA; subst hBA
    rcases (hiff B v).mp hBv with ⟨sub, hocc, hsr⟩
    exact hsr ▸ validTree_root_mem_nonterms (subtreeOcc_props hv hocc).1
  have hlen : Z_i.length ≤ G.nonterms.length := by
    have := nodup_length_le_of_subset hnd_fst hsub_nt
    simpa [List.length_map] using this
  exact ⟨Z_i, hti, hnd, huniq, hlen⟩

end PNP.OlkhovskyO21AlignedNormalizationTheorem
