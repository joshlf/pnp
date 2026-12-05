/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ogden68OgdensLemmaCore
import Mathlib.Computability.DFA
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Parikh–Ogden Inherent Ambiguity and the Strict Hierarchy `REG ⊊ UnambiguousCFL ⊊ CFL`

This module proves the flagship inherent-ambiguity and formal-language hierarchy theorems using
Ogden's Lemma (`PNP.Ogden68OgdensLemmaCore`), following William Ogden, *A helpful result for
proving inherent ambiguity*, Mathematical Systems Theory 2(3):191–194 (1968),
`doi:10.1007/bf01694004`, and crediting Rohit J. Parikh (1966) for the original inherent ambiguity
result on `L_amb`.

## Main Results

1. **Flagship Theorem 1 — Inherent Ambiguity (`ogden68_lAmb_inherently_ambiguous`,
   `ogden68_inherently_ambiguous_cfl`):**
   For `L_amb := { a^i b^j c^k | 1 ≤ i, j, k ∧ (i = j ∨ j = k) }`:
   - `L_amb = L_1 ∪ L_2` where both `L_1 = { a^n b^n c^k }` and `L_2 = { a^i b^n c^n }` are
     unambiguous context-free languages (`l1_isUnambiguousCFL`, `l2_isUnambiguousCFL`), so
     `L_amb` is a context-free language (`lAmb_isCFL`).
   - Every finite-nonterminal CFG `G` with `Lang G = L_amb` is **ambiguous**: pumping
     `a^p b^p c^{p + p!}` (marking `a`'s) and `a^{p + p!} b^p c^p` (marking `c`'s) produces two
     valid parse trees `T_1, T_2` for `a^{p + p!} b^{p + p!} c^{p + p!}` whose pumped subtrees
     cannot nest or be disjoint without violating `2(p! + 1) ≤ p + p!`, forcing `T_1 ≠ T_2`.
2. **Flagship Theorem 2 — Strict Hierarchy & Non-Closure (`ogden68_unambiguous_strictly_below_cfl`):**
   - Every regular language is an unambiguous CFL via an explicit right-linear grammar compiler
     `dfaToCFG` (`isRegular_imp_isUnambiguousCFL`).
   - `L_anbn := { a^n b^n | 1 ≤ n }` separates `REG` from `UnambiguousCFL`.
   - `L_amb` separates `UnambiguousCFL` from `CFL` and proves `UnambiguousCFL` is **not closed
     under union**.
3. **Flagship Theorem 3 — Sharpness & Kernel-Checked Witnesses (`ogden68_sharpness_and_witnesses`):**
   - Sharpness 1: `L_pump` satisfies Bar-Hillel pumping (`p = 2`) yet fails Ogden's Lemma and is
     not context-free.
   - Sharpness 2: Kernel-verified distinct parse trees `witness_aabbcc_tree1 ≠ witness_aabbcc_tree2`
     for `"aabbcc"` in `gAmb`, and unique parse tree verification for `"aabb"` in `gAnBn`.
-/

namespace PNP.Ogden68

/-! ## Section 1: `L_1`, `L_2`, `L_amb`, and Explicit Unambiguous Grammars -/

/-- First unambiguous component language `L_1 := { a^i b^i c^k | 1 ≤ i, 1 ≤ k }`. -/
def L_1 (w : List Alpha3) : Prop :=
  ∃ i k : ℕ, 1 ≤ i ∧ 1 ≤ k ∧ w = word3 i i k

/-- Second unambiguous component language `L_2 := { a^i b^j c^j | 1 ≤ i, 1 ≤ j }`. -/
def L_2 (w : List Alpha3) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ w = word3 i j j

/-- Classic inherently ambiguous context-free language
`L_amb := { a^i b^j c^k | 1 ≤ i, j, k ∧ (i = j ∨ j = k) }`. -/
def L_amb (w : List Alpha3) : Prop :=
  ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ (i = j ∨ j = k) ∧ w = word3 i j k

/-- `L_amb` is exactly the union `L_1 ∪ L_2`. -/
theorem lAmb_iff_union (w : List Alpha3) : L_amb w ↔ L_1 w ∨ L_2 w := by
  constructor
  · rintro ⟨i, j, k, hi, hj, hk, rfl | rfl, rfl⟩
    · exact Or.inl ⟨i, k, hi, hk, rfl⟩
    · exact Or.inr ⟨i, j, hi, hj, rfl⟩
  · rintro (⟨i, k, hi, hk, rfl⟩ | ⟨i, j, hi, hj, rfl⟩)
    · exact ⟨i, i, k, hi, hi, hk, Or.inl rfl, rfl⟩
    · exact ⟨i, j, j, hi, hj, hj, Or.inr rfl, rfl⟩

/-- Nonterminals for the unambiguous grammar `g1` generating `L_1`. -/
inductive NT1 where
  | S : NT1
  | A : NT1
  | C : NT1
deriving DecidableEq, Repr

instance : Fintype NT1 where
  elems := {.S, .A, .C}
  complete := fun x => by cases x <;> simp

/-- Explicit unambiguous CFG `g1` for `L_1`: `S → A C`, `A → a A b | a b`, `C → c C | c`. -/
def g1 : OgdenCFG NT1 Alpha3 where
  start := .S
  rules := [
    (.S, [.nt .A, .nt .C]),
    (.A, [.tm .a, .nt .A, .tm .b]),
    (.A, [.tm .a, .tm .b]),
    (.C, [.tm .c, .nt .C]),
    (.C, [.tm .c])
  ]

/-- Canonical `A`-subtree in `g1` yielding `a^(n + 1) b^(n + 1)`. -/
def g1TreeA : ℕ → RawTree NT1 Alpha3
  | 0 => .node .A [.leaf .a, .leaf .b]
  | n + 1 => .node .A [.leaf .a, g1TreeA n, .leaf .b]

/-- Canonical `C`-subtree in `g1` yielding `c^(k + 1)`. -/
def g1TreeC : ℕ → RawTree NT1 Alpha3
  | 0 => .node .C [.leaf .c]
  | k + 1 => .node .C [.leaf .c, g1TreeC k]

/-- Validity, root, and yield of `g1TreeA n`. -/
private theorem g1TreeA_spec (n : ℕ) :
    (g1TreeA n).rootSym = .nt .A ∧
    (g1TreeA n).Valid g1 ∧
    (g1TreeA n).yield = List.replicate (n + 1) .a ++ List.replicate (n + 1) .b := by
  induction n with
  | zero =>
      refine ⟨rfl, ?_, by simp [g1TreeA, RawTree.yield]⟩
      simp [g1TreeA, RawTree.Valid, g1, RawTree.rootSym]
  | succ m ih =>
      refine ⟨rfl, ?_, ?_⟩
      · simp only [g1TreeA, RawTree.Valid, List.map_cons, List.map_nil]
        rw [ih.1]
        simp only [RawTree.rootSym]
        refine ⟨by simp [g1], ?_⟩
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simp [RawTree.Valid]
        · exact ih.2.1
        · simp [RawTree.Valid]
      · simp only [g1TreeA, RawTree.yield, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, ih.2.2]
        rw [List.replicate_succ (n := m + 1), List.replicate_succ' (n := m + 1)]
        simp only [List.nil_append, List.cons_append, List.append_assoc]

/-- Validity, root, and yield of `g1TreeC k`. -/
private theorem g1TreeC_spec (k : ℕ) :
    (g1TreeC k).rootSym = .nt .C ∧
    (g1TreeC k).Valid g1 ∧
    (g1TreeC k).yield = List.replicate (k + 1) .c := by
  induction k with
  | zero =>
      refine ⟨rfl, ?_, by simp [g1TreeC, RawTree.yield]⟩
      simp [g1TreeC, RawTree.Valid, g1, RawTree.rootSym]
  | succ m ih =>
      refine ⟨rfl, ?_, ?_⟩
      · simp only [g1TreeC, RawTree.Valid, List.map_cons, List.map_nil]
        rw [ih.1]
        simp only [RawTree.rootSym]
        refine ⟨by simp [g1], ?_⟩
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp [RawTree.Valid]
        · exact ih.2.1
      · simp only [g1TreeC, RawTree.yield, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, ih.2.2]
        conv_rhs => rw [List.replicate_succ]
        simp only [List.nil_append, List.cons_append]

/-- Characterization of every valid `A`-rooted tree in `g1`: it must be `g1TreeA n` for a unique
`n`. -/
private theorem g1_valid_A_eq {t : RawTree NT1 Alpha3} (hr : t.rootSym = .nt .A)
    (hv : t.Valid g1) : ∃ n : ℕ, t = g1TreeA n := by
  refine RawTree.ind
    (P := fun t => t.rootSym = .nt .A → t.Valid g1 → ∃ n : ℕ, t = g1TreeA n) ?_ ?_ t hr hv
  · intro ch h; simp [RawTree.rootSym] at h
  · intro X cs ih hroot hval
    simp only [RawTree.rootSym, Sym.nt.injEq] at hroot
    subst hroot
    simp only [RawTree.Valid, g1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hval
    rcases hval with ⟨hrule, hcs⟩
    rcases hrule with ⟨h, _⟩ | ⟨_, hmap⟩ | ⟨_, hmap⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · cases h
    · cases cs with
      | nil => simp at hmap
      | cons c1 r1 =>
          cases r1 with
          | nil => simp at hmap
          | cons c2 r2 =>
              cases r2 with
              | nil => simp at hmap
              | cons c3 r3 =>
                  cases r3 with
                  | cons _ _ => simp at hmap
                  | nil =>
                      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                      cases c1 with
                      | node _ _ => simp [RawTree.rootSym] at hmap
                      | leaf a1 =>
                          cases c3 with
                          | node _ _ => simp [RawTree.rootSym] at hmap
                          | leaf a3 =>
                              simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                              rcases hmap with ⟨rfl, hc2r, rfl⟩
                              have hc2m : c2 ∈ [RawTree.leaf Alpha3.a, c2, RawTree.leaf Alpha3.b] :=
                                by simp
                              rcases ih c2 hc2m hc2r (hcs c2 hc2m) with ⟨n, rfl⟩
                              exact ⟨n + 1, rfl⟩
    · cases cs with
      | nil => simp at hmap
      | cons c1 r1 =>
          cases r1 with
          | nil => simp at hmap
          | cons c2 r2 =>
              cases r2 with
              | cons _ _ => simp at hmap
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                  cases c1 with
                  | node _ _ => simp [RawTree.rootSym] at hmap
                  | leaf a1 =>
                      cases c2 with
                      | node _ _ => simp [RawTree.rootSym] at hmap
                      | leaf a2 =>
                          simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                          rcases hmap with ⟨rfl, rfl⟩
                          exact ⟨0, rfl⟩
    · cases h
    · cases h

/-- Characterization of every valid `C`-rooted tree in `g1`: it must be `g1TreeC k` for a unique
`k`. -/
private theorem g1_valid_C_eq {t : RawTree NT1 Alpha3} (hr : t.rootSym = .nt .C)
    (hv : t.Valid g1) : ∃ k : ℕ, t = g1TreeC k := by
  refine RawTree.ind
    (P := fun t => t.rootSym = .nt .C → t.Valid g1 → ∃ k : ℕ, t = g1TreeC k) ?_ ?_ t hr hv
  · intro ch h; simp [RawTree.rootSym] at h
  · intro X cs ih hroot hval
    simp only [RawTree.rootSym, Sym.nt.injEq] at hroot
    subst hroot
    simp only [RawTree.Valid, g1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hval
    rcases hval with ⟨hrule, hcs⟩
    rcases hrule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hmap⟩ | ⟨_, hmap⟩
    · cases h
    · cases h
    · cases h
    · cases cs with
      | nil => simp at hmap
      | cons c1 r1 =>
          cases r1 with
          | nil => simp at hmap
          | cons c2 r2 =>
              cases r2 with
              | cons _ _ => simp at hmap
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                  cases c1 with
                  | node _ _ => simp [RawTree.rootSym] at hmap
                  | leaf a1 =>
                      simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                      rcases hmap with ⟨rfl, hc2r⟩
                      have hc2m : c2 ∈ [RawTree.leaf Alpha3.c, c2] := by simp
                      rcases ih c2 hc2m hc2r (hcs c2 hc2m) with ⟨k, rfl⟩
                      exact ⟨k + 1, rfl⟩
    · cases cs with
      | nil => simp at hmap
      | cons c1 r1 =>
          cases r1 with
          | cons _ _ => simp at hmap
          | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
              cases c1 with
              | node _ _ => simp [RawTree.rootSym] at hmap
              | leaf a1 =>
                  simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                  subst hmap
                  exact ⟨0, rfl⟩

/-- Every valid `ParseTree g1` has the canonical form `node .S [g1TreeA n, g1TreeC k]`. -/
private theorem g1_parseTree_canonical (t : ParseTree g1) :
    ∃ n k : ℕ, t.tree = .node .S [g1TreeA n, g1TreeC k] := by
  cases ht : t.tree with
  | leaf ch => have := t.root_eq; rw [ht] at this; simp [RawTree.rootSym] at this
  | node X cs =>
      have hroot := t.root_eq
      rw [ht] at hroot
      simp only [RawTree.rootSym, g1, Sym.nt.injEq] at hroot
      subst hroot
      have hval := t.valid
      rw [ht] at hval
      simp only [RawTree.Valid, g1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hval
      rcases hval with ⟨hrule, hcs⟩
      rcases hrule with ⟨_, hmap⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · cases cs with
        | nil => simp at hmap
        | cons c1 r1 =>
            cases r1 with
            | nil => simp at hmap
            | cons c2 r2 =>
                cases r2 with
                | cons _ _ => simp at hmap
                | nil =>
                    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                    rcases g1_valid_A_eq hmap.1 (hcs c1 (by simp)) with ⟨n, rfl⟩
                    rcases g1_valid_C_eq hmap.2 (hcs c2 (by simp)) with ⟨k, rfl⟩
                    exact ⟨n, k, rfl⟩
      · cases h
      · cases h
      · cases h
      · cases h

/-- `g1` generates exactly `L_1`. -/
theorem g1_lang (w : List Alpha3) : Lang g1 w ↔ L_1 w := by
  constructor
  · rintro ⟨t, rfl⟩
    rcases g1_parseTree_canonical t with ⟨n, k, ht⟩
    refine ⟨n + 1, k + 1, by omega, by omega, ?_⟩
    simp only [ParseTree.yield, ht, RawTree.yield, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, (g1TreeA_spec n).2.2, (g1TreeC_spec k).2.2, word3]
  · rintro ⟨i, k, hi, hk, rfl⟩
    let n := i - 1
    let m := k - 1
    have hni : n + 1 = i := by omega
    have hmk : m + 1 = k := by omega
    let t : ParseTree g1 := {
      tree := .node .S [g1TreeA n, g1TreeC m]
      root_eq := rfl
      valid := by
        simp only [RawTree.Valid, List.map_cons, List.map_nil,
          (g1TreeA_spec n).1, (g1TreeC_spec m).1]
        refine ⟨by simp [g1], ?_⟩
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact (g1TreeA_spec n).2.1
        · exact (g1TreeC_spec m).2.1
    }
    refine ⟨t, ?_⟩
    simp only [t, ParseTree.yield, RawTree.yield, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, (g1TreeA_spec n).2.2, (g1TreeC_spec m).2.2, hni, hmk, word3]

/-- `g1` is unambiguous: every word in `L_1` has a unique parse tree in `g1`. -/
theorem g1_unambiguous : IsUnambiguous g1 := by
  intro t₁ t₂ hy
  rcases g1_parseTree_canonical t₁ with ⟨n₁, k₁, h1⟩
  rcases g1_parseTree_canonical t₂ with ⟨n₂, k₂, h2⟩
  have hy1 : t₁.yield = word3 (n₁ + 1) (n₁ + 1) (k₁ + 1) := by
    simp [ParseTree.yield, h1, RawTree.yield, (g1TreeA_spec n₁).2.2, (g1TreeC_spec k₁).2.2, word3]
  have hy2 : t₂.yield = word3 (n₂ + 1) (n₂ + 1) (k₂ + 1) := by
    simp [ParseTree.yield, h2, RawTree.yield, (g1TreeA_spec n₂).2.2, (g1TreeC_spec k₂).2.2, word3]
  rw [hy1, hy2] at hy
  have ha := congrArg (fun w => w.count Alpha3.a) hy
  have hc := congrArg (fun w => w.count Alpha3.c) hy
  rw [(word3_counts _ _ _).1, (word3_counts _ _ _).1] at ha
  rw [(word3_counts _ _ _).2.2, (word3_counts _ _ _).2.2] at hc
  have hn : n₁ = n₂ := by omega
  have hk : k₁ = k₂ := by omega
  subst hn; subst hk
  apply ParseTree.ext
  rw [h1, h2]

/-- `L_1` is an unambiguous context-free language. -/
theorem l1_isUnambiguousCFL : IsUnambiguousCFL L_1 :=
  ⟨NT1, inferInstance, inferInstance, g1, g1_unambiguous, g1_lang⟩

/-- Nonterminals for the unambiguous grammar `g2` generating `L_2`. -/
inductive NT2 where
  | S : NT2
  | A : NT2
  | B : NT2
deriving DecidableEq, Repr

instance : Fintype NT2 where
  elems := {.S, .A, .B}
  complete := fun x => by cases x <;> simp

/-- Explicit unambiguous CFG `g2` for `L_2`: `S → A B`, `A → a A | a`, `B → b B c | b c`. -/
def g2 : OgdenCFG NT2 Alpha3 where
  start := .S
  rules := [
    (.S, [.nt .A, .nt .B]),
    (.A, [.tm .a, .nt .A]),
    (.A, [.tm .a]),
    (.B, [.tm .b, .nt .B, .tm .c]),
    (.B, [.tm .b, .tm .c])
  ]

/-- Canonical `A`-subtree in `g2` yielding `a^(i + 1)`. -/
def g2TreeA : ℕ → RawTree NT2 Alpha3
  | 0 => .node .A [.leaf .a]
  | i + 1 => .node .A [.leaf .a, g2TreeA i]

/-- Canonical `B`-subtree in `g2` yielding `b^(j + 1) c^(j + 1)`. -/
def g2TreeB : ℕ → RawTree NT2 Alpha3
  | 0 => .node .B [.leaf .b, .leaf .c]
  | j + 1 => .node .B [.leaf .b, g2TreeB j, .leaf .c]

/-- Validity, root, and yield of `g2TreeA i`. -/
private theorem g2TreeA_spec (i : ℕ) :
    (g2TreeA i).rootSym = .nt .A ∧
    (g2TreeA i).Valid g2 ∧
    (g2TreeA i).yield = List.replicate (i + 1) .a := by
  induction i with
  | zero =>
      refine ⟨rfl, ?_, by simp [g2TreeA, RawTree.yield]⟩
      simp [g2TreeA, RawTree.Valid, g2, RawTree.rootSym]
  | succ m ih =>
      refine ⟨rfl, ?_, ?_⟩
      · simp only [g2TreeA, RawTree.Valid, List.map_cons, List.map_nil]
        rw [ih.1]
        simp only [RawTree.rootSym]
        refine ⟨by simp [g2], ?_⟩
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp [RawTree.Valid]
        · exact ih.2.1
      · simp only [g2TreeA, RawTree.yield, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, ih.2.2]
        conv_rhs => rw [List.replicate_succ]
        simp only [List.nil_append, List.cons_append]

/-- Validity, root, and yield of `g2TreeB j`. -/
private theorem g2TreeB_spec (j : ℕ) :
    (g2TreeB j).rootSym = .nt .B ∧
    (g2TreeB j).Valid g2 ∧
    (g2TreeB j).yield = List.replicate (j + 1) .b ++ List.replicate (j + 1) .c := by
  induction j with
  | zero =>
      refine ⟨rfl, ?_, by simp [g2TreeB, RawTree.yield]⟩
      simp [g2TreeB, RawTree.Valid, g2, RawTree.rootSym]
  | succ m ih =>
      refine ⟨rfl, ?_, ?_⟩
      · simp only [g2TreeB, RawTree.Valid, List.map_cons, List.map_nil]
        rw [ih.1]
        simp only [RawTree.rootSym]
        refine ⟨by simp [g2], ?_⟩
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simp [RawTree.Valid]
        · exact ih.2.1
        · simp [RawTree.Valid]
      · simp only [g2TreeB, RawTree.yield, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, ih.2.2]
        rw [List.replicate_succ (n := m + 1), List.replicate_succ' (n := m + 1)]
        simp only [List.nil_append, List.cons_append, List.append_assoc]

/-- Characterization of every valid `A`-rooted tree in `g2`. -/
private theorem g2_valid_A_eq {t : RawTree NT2 Alpha3} (hr : t.rootSym = .nt .A)
    (hv : t.Valid g2) : ∃ i : ℕ, t = g2TreeA i := by
  refine RawTree.ind
    (P := fun t => t.rootSym = .nt .A → t.Valid g2 → ∃ i : ℕ, t = g2TreeA i) ?_ ?_ t hr hv
  · intro ch h; simp [RawTree.rootSym] at h
  · intro X cs ih hroot hval
    simp only [RawTree.rootSym, Sym.nt.injEq] at hroot
    subst hroot
    simp only [RawTree.Valid, g2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hval
    rcases hval with ⟨hrule, hcs⟩
    rcases hrule with ⟨h, _⟩ | ⟨_, hmap⟩ | ⟨_, hmap⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · cases h
    · cases cs with
      | nil => simp at hmap
      | cons c1 r1 =>
          cases r1 with
          | nil => simp at hmap
          | cons c2 r2 =>
              cases r2 with
              | cons _ _ => simp at hmap
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                  cases c1 with
                  | node _ _ => simp [RawTree.rootSym] at hmap
                  | leaf a1 =>
                      simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                      rcases hmap with ⟨rfl, hc2r⟩
                      have hc2m : c2 ∈ [RawTree.leaf Alpha3.a, c2] := by simp
                      rcases ih c2 hc2m hc2r (hcs c2 hc2m) with ⟨i, rfl⟩
                      exact ⟨i + 1, rfl⟩
    · cases cs with
      | nil => simp at hmap
      | cons c1 r1 =>
          cases r1 with
          | cons _ _ => simp at hmap
          | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
              cases c1 with
              | node _ _ => simp [RawTree.rootSym] at hmap
              | leaf a1 =>
                  simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                  subst hmap
                  exact ⟨0, rfl⟩
    · cases h
    · cases h

/-- Characterization of every valid `B`-rooted tree in `g2`. -/
private theorem g2_valid_B_eq {t : RawTree NT2 Alpha3} (hr : t.rootSym = .nt .B)
    (hv : t.Valid g2) : ∃ j : ℕ, t = g2TreeB j := by
  refine RawTree.ind
    (P := fun t => t.rootSym = .nt .B → t.Valid g2 → ∃ j : ℕ, t = g2TreeB j) ?_ ?_ t hr hv
  · intro ch h; simp [RawTree.rootSym] at h
  · intro X cs ih hroot hval
    simp only [RawTree.rootSym, Sym.nt.injEq] at hroot
    subst hroot
    simp only [RawTree.Valid, g2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hval
    rcases hval with ⟨hrule, hcs⟩
    rcases hrule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hmap⟩ | ⟨_, hmap⟩
    · cases h
    · cases h
    · cases h
    · cases cs with
      | nil => simp at hmap
      | cons c1 r1 =>
          cases r1 with
          | nil => simp at hmap
          | cons c2 r2 =>
              cases r2 with
              | nil => simp at hmap
              | cons c3 r3 =>
                  cases r3 with
                  | cons _ _ => simp at hmap
                  | nil =>
                      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                      cases c1 with
                      | node _ _ => simp [RawTree.rootSym] at hmap
                      | leaf a1 =>
                          cases c3 with
                          | node _ _ => simp [RawTree.rootSym] at hmap
                          | leaf a3 =>
                              simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                              rcases hmap with ⟨rfl, hc2r, rfl⟩
                              have hc2m : c2 ∈ [RawTree.leaf Alpha3.b, c2, RawTree.leaf Alpha3.c] :=
                                by simp
                              rcases ih c2 hc2m hc2r (hcs c2 hc2m) with ⟨j, rfl⟩
                              exact ⟨j + 1, rfl⟩
    · cases cs with
      | nil => simp at hmap
      | cons c1 r1 =>
          cases r1 with
          | nil => simp at hmap
          | cons c2 r2 =>
              cases r2 with
              | cons _ _ => simp at hmap
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                  cases c1 with
                  | node _ _ => simp [RawTree.rootSym] at hmap
                  | leaf a1 =>
                      cases c2 with
                      | node _ _ => simp [RawTree.rootSym] at hmap
                      | leaf a2 =>
                          simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                          rcases hmap with ⟨rfl, rfl⟩
                          exact ⟨0, rfl⟩

/-- Every valid `ParseTree g2` has the canonical form `node .S [g2TreeA i, g2TreeB j]`. -/
private theorem g2_parseTree_canonical (t : ParseTree g2) :
    ∃ i j : ℕ, t.tree = .node .S [g2TreeA i, g2TreeB j] := by
  cases ht : t.tree with
  | leaf ch => have := t.root_eq; rw [ht] at this; simp [RawTree.rootSym] at this
  | node X cs =>
      have hroot := t.root_eq
      rw [ht] at hroot
      simp only [RawTree.rootSym, g2, Sym.nt.injEq] at hroot
      subst hroot
      have hval := t.valid
      rw [ht] at hval
      simp only [RawTree.Valid, g2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hval
      rcases hval with ⟨hrule, hcs⟩
      rcases hrule with ⟨_, hmap⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · cases cs with
        | nil => simp at hmap
        | cons c1 r1 =>
            cases r1 with
            | nil => simp at hmap
            | cons c2 r2 =>
                cases r2 with
                | cons _ _ => simp at hmap
                | nil =>
                    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                    rcases g2_valid_A_eq hmap.1 (hcs c1 (by simp)) with ⟨i, rfl⟩
                    rcases g2_valid_B_eq hmap.2 (hcs c2 (by simp)) with ⟨j, rfl⟩
                    exact ⟨i, j, rfl⟩
      · cases h
      · cases h
      · cases h
      · cases h

/-- `g2` generates exactly `L_2`. -/
theorem g2_lang (w : List Alpha3) : Lang g2 w ↔ L_2 w := by
  constructor
  · rintro ⟨t, rfl⟩
    rcases g2_parseTree_canonical t with ⟨i, j, ht⟩
    refine ⟨i + 1, j + 1, by omega, by omega, ?_⟩
    simp only [ParseTree.yield, ht, RawTree.yield, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, (g2TreeA_spec i).2.2, (g2TreeB_spec j).2.2, word3,
      List.append_assoc]
  · rintro ⟨i, j, hi, hj, rfl⟩
    let n := i - 1
    let m := j - 1
    have hni : n + 1 = i := by omega
    have hmj : m + 1 = j := by omega
    let t : ParseTree g2 := {
      tree := .node .S [g2TreeA n, g2TreeB m]
      root_eq := rfl
      valid := by
        simp only [RawTree.Valid, List.map_cons, List.map_nil,
          (g2TreeA_spec n).1, (g2TreeB_spec m).1]
        refine ⟨by simp [g2], ?_⟩
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact (g2TreeA_spec n).2.1
        · exact (g2TreeB_spec m).2.1
    }
    refine ⟨t, ?_⟩
    simp only [t, ParseTree.yield, RawTree.yield, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, (g2TreeA_spec n).2.2, (g2TreeB_spec m).2.2, hni, hmj,
      word3, List.append_assoc]

/-- `g2` is unambiguous: every word in `L_2` has a unique parse tree in `g2`. -/
theorem g2_unambiguous : IsUnambiguous g2 := by
  intro t₁ t₂ hy
  rcases g2_parseTree_canonical t₁ with ⟨i₁, j₁, h1⟩
  rcases g2_parseTree_canonical t₂ with ⟨i₂, j₂, h2⟩
  have hy1 : t₁.yield = word3 (i₁ + 1) (j₁ + 1) (j₁ + 1) := by
    simp [ParseTree.yield, h1, RawTree.yield, (g2TreeA_spec i₁).2.2, (g2TreeB_spec j₁).2.2,
      word3, List.append_assoc]
  have hy2 : t₂.yield = word3 (i₂ + 1) (j₂ + 1) (j₂ + 1) := by
    simp [ParseTree.yield, h2, RawTree.yield, (g2TreeA_spec i₂).2.2, (g2TreeB_spec j₂).2.2,
      word3, List.append_assoc]
  rw [hy1, hy2] at hy
  have ha := congrArg (fun w => w.count Alpha3.a) hy
  have hc := congrArg (fun w => w.count Alpha3.c) hy
  rw [(word3_counts _ _ _).1, (word3_counts _ _ _).1] at ha
  rw [(word3_counts _ _ _).2.2, (word3_counts _ _ _).2.2] at hc
  have hi : i₁ = i₂ := by omega
  have hj : j₁ = j₂ := by omega
  subst hi; subst hj
  apply ParseTree.ext
  rw [h1, h2]

/-- `L_2` is an unambiguous context-free language. -/
theorem l2_isUnambiguousCFL : IsUnambiguousCFL L_2 :=
  ⟨NT2, inferInstance, inferInstance, g2, g2_unambiguous, g2_lang⟩

/-- Maps nonterminals of a `Sym` via `f`. -/
def Sym.mapNT {N₁ N₂ T : Type} (f : N₁ → N₂) : Sym N₁ T → Sym N₂ T
  | .nt A => .nt (f A)
  | .tm a => .tm a

/-- Maps nonterminals of a `RawTree` via `f`, preserving terminal yield. -/
def RawTree.mapNT {N₁ N₂ T : Type} (f : N₁ → N₂) : RawTree N₁ T → RawTree N₂ T
  | .leaf a => .leaf a
  | .node A cs => .node (f A) (cs.map (RawTree.mapNT f))

/-- Mapping nonterminals preserves `RawTree.yield`. -/
theorem RawTree.mapNT_yield {N₁ N₂ T : Type} (f : N₁ → N₂) (t : RawTree N₁ T) :
    (t.mapNT f).yield = t.yield := by
  refine RawTree.ind (P := fun t => (t.mapNT f).yield = t.yield) ?_ ?_ t
  · intro ch; simp [RawTree.mapNT, RawTree.yield]
  · intro A cs ih
    simp only [RawTree.mapNT, RawTree.yield, List.map_map]
    congr 1
    have haux : ∀ l : List (RawTree N₁ T),
        (∀ c ∈ l, (c.mapNT f).yield = c.yield) →
        l.map (RawTree.yield ∘ RawTree.mapNT f) = l.map RawTree.yield := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ihr =>
          simp only [List.map_cons, Function.comp_apply]
          rw [hl x List.mem_cons_self, ihr (fun c hc => hl c (List.mem_cons_of_mem _ hc))]
    exact haux cs ih

/-- Mapping nonterminals commutes with `RawTree.rootSym`. -/
theorem RawTree.mapNT_rootSym {N₁ N₂ T : Type} (f : N₁ → N₂) (t : RawTree N₁ T) :
    (t.mapNT f).rootSym = t.rootSym.mapNT f := by
  cases t <;> simp [RawTree.mapNT, RawTree.rootSym, Sym.mapNT]

/-- Nonterminals for the natural union CFG `gAmb` generating `L_amb = L_1 ∪ L_2`. -/
inductive NTAmb where
  | S : NTAmb
  | left : NT1 → NTAmb
  | right : NT2 → NTAmb
deriving DecidableEq, Repr

instance : Fintype NTAmb where
  elems := {.S, .left .S, .left .A, .left .C, .right .S, .right .A, .right .B}
  complete := fun x => by
    cases x with
    | S => simp
    | left y => cases y <;> simp
    | right y => cases y <;> simp

/-- Natural union CFG `gAmb` for `L_amb = L_1 ∪ L_2`. -/
def gAmb : OgdenCFG NTAmb Alpha3 where
  start := .S
  rules :=
    (.S, [.nt (.left .S)]) ::
    (.S, [.nt (.right .S)]) ::
    (g1.rules.map (fun r => (.left r.1, r.2.map (Sym.mapNT NTAmb.left)))) ++
    (g2.rules.map (fun r => (.right r.1, r.2.map (Sym.mapNT NTAmb.right))))

/-- Lifts a valid tree of `g1` into `gAmb` under `.left`. -/
private theorem lift_g1_valid {t : RawTree NT1 Alpha3} (hv : t.Valid g1) :
    (t.mapNT NTAmb.left).Valid gAmb := by
  refine RawTree.ind (P := fun t => t.Valid g1 → (t.mapNT NTAmb.left).Valid gAmb) ?_ ?_ t hv
  · intro ch _; simp [RawTree.mapNT, RawTree.Valid]
  · intro X cs ih hval
    simp only [RawTree.Valid] at hval
    rcases hval with ⟨hrule, hcs⟩
    simp only [RawTree.mapNT, RawTree.Valid]
    refine ⟨?_, ?_⟩
    · have hmap : (cs.map (RawTree.mapNT NTAmb.left)).map RawTree.rootSym =
          (cs.map RawTree.rootSym).map (Sym.mapNT NTAmb.left) := by
        simp only [List.map_map]
        congr 1; funext c; exact RawTree.mapNT_rootSym NTAmb.left c
      rw [hmap]
      simp only [gAmb, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
      right; right; left
      exact ⟨(X, cs.map RawTree.rootSym), hrule, rfl⟩
    · intro c hc
      rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
      exact ih x hx (hcs x hx)

/-- Lifts a valid tree of `g2` into `gAmb` under `.right`. -/
private theorem lift_g2_valid {t : RawTree NT2 Alpha3} (hv : t.Valid g2) :
    (t.mapNT NTAmb.right).Valid gAmb := by
  refine RawTree.ind (P := fun t => t.Valid g2 → (t.mapNT NTAmb.right).Valid gAmb) ?_ ?_ t hv
  · intro ch _; simp [RawTree.mapNT, RawTree.Valid]
  · intro X cs ih hval
    simp only [RawTree.Valid] at hval
    rcases hval with ⟨hrule, hcs⟩
    simp only [RawTree.mapNT, RawTree.Valid]
    refine ⟨?_, ?_⟩
    · have hmap : (cs.map (RawTree.mapNT NTAmb.right)).map RawTree.rootSym =
          (cs.map RawTree.rootSym).map (Sym.mapNT NTAmb.right) := by
        simp only [List.map_map]
        congr 1; funext c; exact RawTree.mapNT_rootSym NTAmb.right c
      rw [hmap]
      simp only [gAmb, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
      right; right; right
      exact ⟨(X, cs.map RawTree.rootSym), hrule, rfl⟩
    · intro c hc
      rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
      exact ih x hx (hcs x hx)

/-- Projects any valid `gAmb`-tree whose root is `.left X` or terminal back to `g1`. -/
private theorem unlift_g1 {t : RawTree NTAmb Alpha3} (hv : t.Valid gAmb)
    (hroot : (∃ X : NT1, t.rootSym = .nt (.left X)) ∨ ∃ ch : Alpha3, t.rootSym = .tm ch) :
    ∃ t' : RawTree NT1 Alpha3, t'.mapNT NTAmb.left = t ∧ t'.Valid g1 := by
  refine RawTree.ind
    (P := fun t => t.Valid gAmb →
      ((∃ X : NT1, t.rootSym = .nt (.left X)) ∨ ∃ ch : Alpha3, t.rootSym = .tm ch) →
      ∃ t' : RawTree NT1 Alpha3, t'.mapNT NTAmb.left = t ∧ t'.Valid g1) ?_ ?_ t hv hroot
  · intro ch _ _
    exact ⟨.leaf ch, by simp [RawTree.mapNT], by simp [RawTree.Valid]⟩
  · intro X cs ih hval hrt
    have hX : ∃ Z : NT1, X = .left Z := by
      rcases hrt with ⟨Z, hZ⟩ | ⟨ch, hch⟩
      · simp only [RawTree.rootSym, Sym.nt.injEq] at hZ; exact ⟨Z, hZ⟩
      · simp [RawTree.rootSym] at hch
    rcases hX with ⟨Z, rfl⟩
    simp only [RawTree.Valid] at hval
    rcases hval with ⟨hrule, hcs⟩
    simp only [gAmb, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      Prod.mk.injEq] at hrule
    rcases hrule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨Z', rhs⟩, hmem, hZeq, hmap⟩ | ⟨⟨_, _⟩, _, h, _⟩
    · cases h
    · cases h
    · cases hZeq
      have hchildren : ∀ l : List (RawTree NTAmb Alpha3),
          (∀ c ∈ l, c.Valid gAmb) →
          (∀ c ∈ l, ((∃ Y, c.rootSym = .nt (.left Y)) ∨ ∃ ch, c.rootSym = .tm ch) →
            ∃ c' : RawTree NT1 Alpha3, c'.mapNT NTAmb.left = c ∧ c'.Valid g1) →
          (∀ s ∈ l.map RawTree.rootSym, ∃ s' : Sym NT1 Alpha3, s'.mapNT NTAmb.left = s) →
          ∃ l' : List (RawTree NT1 Alpha3),
            l'.map (RawTree.mapNT NTAmb.left) = l ∧ ∀ c' ∈ l', c'.Valid g1 := by
        intro l
        induction l with
        | nil => intro _ _ _; exact ⟨[], rfl, fun _ h => by cases h⟩
        | cons x xs ihl =>
            intro hvl hihl hsym
            have hx_sym : ∃ s' : Sym NT1 Alpha3, s'.mapNT NTAmb.left = x.rootSym :=
              hsym x.rootSym List.mem_cons_self
            have hx_rt : (∃ Y, x.rootSym = .nt (.left Y)) ∨ ∃ ch, x.rootSym = .tm ch := by
              rcases hx_sym with ⟨s', hs'⟩
              cases s' with
              | nt Y => exact Or.inl ⟨Y, hs'.symm⟩
              | tm ch => exact Or.inr ⟨ch, hs'.symm⟩
            rcases hihl x List.mem_cons_self hx_rt with ⟨x', hx'eq, hx'v⟩
            rcases ihl (fun c hc => hvl c (List.mem_cons_of_mem _ hc))
              (fun c hc => hihl c (List.mem_cons_of_mem _ hc))
              (fun s hs => hsym s (List.mem_cons_of_mem _ hs)) with ⟨xs', hxs'eq, hxs'v⟩
            refine ⟨x' :: xs', by simp [hx'eq, hxs'eq], ?_⟩
            intro c' hc'
            rcases List.mem_cons.mp hc' with rfl | hrest
            · exact hx'v
            · exact hxs'v c' hrest
      have hsym_cs : ∀ s ∈ cs.map RawTree.rootSym, ∃ s' : Sym NT1 Alpha3, s'.mapNT NTAmb.left = s := by
        intro s hs
        rw [← hmap] at hs
        rcases List.mem_map.mp hs with ⟨s', _, rfl⟩
        exact ⟨s', rfl⟩
      rcases hchildren cs hcs (fun c hc hrt' => ih c hc (hcs c hc) hrt') hsym_cs with
        ⟨cs', hcs'eq, hcs'v⟩
      refine ⟨.node Z' cs', ?_, ?_⟩
      · simp only [RawTree.mapNT]
        rw [hcs'eq]
      · simp only [RawTree.Valid]
        refine ⟨?_, hcs'v⟩
        have hmap_eq : cs'.map RawTree.rootSym = rhs := by
          have h1 : (cs'.map RawTree.rootSym).map (Sym.mapNT NTAmb.left) =
              rhs.map (Sym.mapNT NTAmb.left) := by
            rw [hmap, ← hcs'eq]
            simp only [List.map_map]
            congr 1; funext c'; exact (RawTree.mapNT_rootSym NTAmb.left c').symm
          have hinj : Function.Injective (Sym.mapNT (T := Alpha3) NTAmb.left) := by
            intro x y hxy
            cases x <;> cases y <;> simp [Sym.mapNT] at hxy
            · exact congrArg Sym.nt hxy
            · exact congrArg Sym.tm hxy
          exact List.map_injective_iff.mpr hinj h1
        rw [hmap_eq]
        exact hmem
    · cases h

/-- Projects any valid `gAmb`-tree whose root is `.right X` or terminal back to `g2`. -/
private theorem unlift_g2 {t : RawTree NTAmb Alpha3} (hv : t.Valid gAmb)
    (hroot : (∃ X : NT2, t.rootSym = .nt (.right X)) ∨ ∃ ch : Alpha3, t.rootSym = .tm ch) :
    ∃ t' : RawTree NT2 Alpha3, t'.mapNT NTAmb.right = t ∧ t'.Valid g2 := by
  refine RawTree.ind
    (P := fun t => t.Valid gAmb →
      ((∃ X : NT2, t.rootSym = .nt (.right X)) ∨ ∃ ch : Alpha3, t.rootSym = .tm ch) →
      ∃ t' : RawTree NT2 Alpha3, t'.mapNT NTAmb.right = t ∧ t'.Valid g2) ?_ ?_ t hv hroot
  · intro ch _ _
    exact ⟨.leaf ch, by simp [RawTree.mapNT], by simp [RawTree.Valid]⟩
  · intro X cs ih hval hrt
    have hX : ∃ Z : NT2, X = .right Z := by
      rcases hrt with ⟨Z, hZ⟩ | ⟨ch, hch⟩
      · simp only [RawTree.rootSym, Sym.nt.injEq] at hZ; exact ⟨Z, hZ⟩
      · simp [RawTree.rootSym] at hch
    rcases hX with ⟨Z, rfl⟩
    simp only [RawTree.Valid] at hval
    rcases hval with ⟨hrule, hcs⟩
    simp only [gAmb, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      Prod.mk.injEq] at hrule
    rcases hrule with ⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, _⟩, _, h, _⟩ | ⟨⟨Z', rhs⟩, hmem, hZeq, hmap⟩
    · cases h
    · cases h
    · cases h
    · cases hZeq
      have hchildren : ∀ l : List (RawTree NTAmb Alpha3),
          (∀ c ∈ l, c.Valid gAmb) →
          (∀ c ∈ l, ((∃ Y, c.rootSym = .nt (.right Y)) ∨ ∃ ch, c.rootSym = .tm ch) →
            ∃ c' : RawTree NT2 Alpha3, c'.mapNT NTAmb.right = c ∧ c'.Valid g2) →
          (∀ s ∈ l.map RawTree.rootSym, ∃ s' : Sym NT2 Alpha3, s'.mapNT NTAmb.right = s) →
          ∃ l' : List (RawTree NT2 Alpha3),
            l'.map (RawTree.mapNT NTAmb.right) = l ∧ ∀ c' ∈ l', c'.Valid g2 := by
        intro l
        induction l with
        | nil => intro _ _ _; exact ⟨[], rfl, fun _ h => by cases h⟩
        | cons x xs ihl =>
            intro hvl hihl hsym
            have hx_sym : ∃ s' : Sym NT2 Alpha3, s'.mapNT NTAmb.right = x.rootSym :=
              hsym x.rootSym List.mem_cons_self
            have hx_rt : (∃ Y, x.rootSym = .nt (.right Y)) ∨ ∃ ch, x.rootSym = .tm ch := by
              rcases hx_sym with ⟨s', hs'⟩
              cases s' with
              | nt Y => exact Or.inl ⟨Y, hs'.symm⟩
              | tm ch => exact Or.inr ⟨ch, hs'.symm⟩
            rcases hihl x List.mem_cons_self hx_rt with ⟨x', hx'eq, hx'v⟩
            rcases ihl (fun c hc => hvl c (List.mem_cons_of_mem _ hc))
              (fun c hc => hihl c (List.mem_cons_of_mem _ hc))
              (fun s hs => hsym s (List.mem_cons_of_mem _ hs)) with ⟨xs', hxs'eq, hxs'v⟩
            refine ⟨x' :: xs', by simp [hx'eq, hxs'eq], ?_⟩
            intro c' hc'
            rcases List.mem_cons.mp hc' with rfl | hrest
            · exact hx'v
            · exact hxs'v c' hrest
      have hsym_cs : ∀ s ∈ cs.map RawTree.rootSym, ∃ s' : Sym NT2 Alpha3, s'.mapNT NTAmb.right = s := by
        intro s hs
        rw [← hmap] at hs
        rcases List.mem_map.mp hs with ⟨s', _, rfl⟩
        exact ⟨s', rfl⟩
      rcases hchildren cs hcs (fun c hc hrt' => ih c hc (hcs c hc) hrt') hsym_cs with
        ⟨cs', hcs'eq, hcs'v⟩
      refine ⟨.node Z' cs', ?_, ?_⟩
      · simp only [RawTree.mapNT]
        rw [hcs'eq]
      · simp only [RawTree.Valid]
        refine ⟨?_, hcs'v⟩
        have hmap_eq : cs'.map RawTree.rootSym = rhs := by
          have h1 : (cs'.map RawTree.rootSym).map (Sym.mapNT NTAmb.right) =
              rhs.map (Sym.mapNT NTAmb.right) := by
            rw [hmap, ← hcs'eq]
            simp only [List.map_map]
            congr 1; funext c'; exact (RawTree.mapNT_rootSym NTAmb.right c').symm
          have hinj : Function.Injective (Sym.mapNT (T := Alpha3) NTAmb.right) := by
            intro x y hxy
            cases x <;> cases y <;> simp [Sym.mapNT] at hxy
            · exact congrArg Sym.nt hxy
            · exact congrArg Sym.tm hxy
          exact List.map_injective_iff.mpr hinj h1
        rw [hmap_eq]
        exact hmem

/-- `gAmb` generates exactly `L_amb`. -/
theorem gAmb_lang (w : List Alpha3) : Lang gAmb w ↔ L_amb w := by
  rw [lAmb_iff_union]
  constructor
  · rintro ⟨t, rfl⟩
    cases ht : t.tree with
    | leaf ch => have := t.root_eq; rw [ht] at this; simp [RawTree.rootSym] at this
    | node X cs =>
        have hroot := t.root_eq; rw [ht] at hroot
        simp only [RawTree.rootSym, gAmb, Sym.nt.injEq] at hroot
        subst hroot
        have hval := t.valid; rw [ht] at hval
        simp only [RawTree.Valid] at hval
        rcases hval with ⟨hrule, hcs⟩
        simp only [gAmb, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
          Prod.mk.injEq] at hrule
        rcases hrule with ⟨_, hmap⟩ | ⟨_, hmap⟩ | ⟨⟨_, _⟩, _, h, _⟩ | ⟨⟨_, _⟩, _, h, _⟩
        · cases cs with
          | nil => simp at hmap
          | cons c1 r1 =>
              cases r1 with
              | cons _ _ => simp at hmap
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                  rcases unlift_g1 (hcs c1 (by simp)) (Or.inl ⟨.S, hmap⟩) with ⟨t', ht'eq, ht'v⟩
                  have ht'r : t'.rootSym = .nt .S := by
                    have h1 := RawTree.mapNT_rootSym NTAmb.left t'
                    rw [ht'eq, hmap] at h1
                    cases ht' : t'.rootSym with
                    | nt Y => simp [ht', Sym.mapNT] at h1; subst h1; rfl
                    | tm ch => simp [ht', Sym.mapNT] at h1
                  left
                  refine (g1_lang _).mp ⟨⟨t', ht'r, ht'v⟩, ?_⟩
                  have hy := RawTree.mapNT_yield NTAmb.left t'
                  rw [ht'eq] at hy
                  simp [ParseTree.yield, ht, RawTree.yield, hy]
        · cases cs with
          | nil => simp at hmap
          | cons c1 r1 =>
              cases r1 with
              | cons _ _ => simp at hmap
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                  rcases unlift_g2 (hcs c1 (by simp)) (Or.inl ⟨.S, hmap⟩) with ⟨t', ht'eq, ht'v⟩
                  have ht'r : t'.rootSym = .nt .S := by
                    have h1 := RawTree.mapNT_rootSym NTAmb.right t'
                    rw [ht'eq, hmap] at h1
                    cases ht' : t'.rootSym with
                    | nt Y => simp [ht', Sym.mapNT] at h1; subst h1; rfl
                    | tm ch => simp [ht', Sym.mapNT] at h1
                  right
                  refine (g2_lang _).mp ⟨⟨t', ht'r, ht'v⟩, ?_⟩
                  have hy := RawTree.mapNT_yield NTAmb.right t'
                  rw [ht'eq] at hy
                  simp [ParseTree.yield, ht, RawTree.yield, hy]
        · cases h
        · cases h
  · rintro (h1 | h2)
    · rcases (g1_lang w).mpr h1 with ⟨t1, ht1y⟩
      let t : ParseTree gAmb := {
        tree := .node .S [t1.tree.mapNT NTAmb.left]
        root_eq := rfl
        valid := by
          simp only [RawTree.Valid, List.map_cons, List.map_nil,
            RawTree.mapNT_rootSym, t1.root_eq]
          refine ⟨by simp [gAmb, Sym.mapNT, g1], ?_⟩
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc
          exact lift_g1_valid t1.valid
      }
      refine ⟨t, ?_⟩
      simpa [t, ParseTree.yield, RawTree.yield, RawTree.mapNT_yield] using ht1y
    · rcases (g2_lang w).mpr h2 with ⟨t2, ht2y⟩
      let t : ParseTree gAmb := {
        tree := .node .S [t2.tree.mapNT NTAmb.right]
        root_eq := rfl
        valid := by
          simp only [RawTree.Valid, List.map_cons, List.map_nil,
            RawTree.mapNT_rootSym, t2.root_eq]
          refine ⟨by simp [gAmb, Sym.mapNT, g2], ?_⟩
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc
          exact lift_g2_valid t2.valid
      }
      refine ⟨t, ?_⟩
      simpa [t, ParseTree.yield, RawTree.yield, RawTree.mapNT_yield] using ht2y

/-- `L_amb` is a context-free language. -/
theorem lAmb_isCFL : IsCFL L_amb :=
  ⟨NTAmb, inferInstance, inferInstance, gAmb, gAmb_lang⟩

/-! ## Section 2: Flagship Theorem 1 — Parikh–Ogden Inherent Ambiguity of `L_amb` -/

/-- Helper: counting a symbol `s` equals `listWeight (fun x => if x = s then 1 else 0)`. -/
private theorem count_eq_listWeight {T : Type} [DecidableEq T] (s : T) (xs : List T) :
    xs.count s = listWeight (fun x => if x = s then 1 else 0) xs := by
  induction xs with
  | nil => simp [listWeight]
  | cons a as ih =>
      simp only [List.count_cons, listWeight, List.map_cons, List.sum_cons] at ih ⊢
      by_cases h : a = s
      · subst h; simp [ih]; omega
      · have hne : (a == s) = false := beq_eq_false_iff_ne.mpr h
        simp [h, hne, ih]

/-- Helper: if `w = word3 i j k` is masked by `List.replicate i true ++ List.replicate (j + k) false`,
then for any prefix-split matching mask lengths, the `true` count of each mask slice equals the `.a`
count of the corresponding word slice. -/
private theorem zip_mask_a_count_eq {u v w x y : List Alpha3}
    {mU mV mW mX mY : List Bool} {i j k : ℕ}
    (hw : u ++ v ++ w ++ x ++ y = word3 i j k)
    (hm : mU ++ mV ++ mW ++ mX ++ mY =
      List.replicate i true ++ List.replicate j false ++ List.replicate k false)
    (hlu : mU.length = u.length) (hlv : mV.length = v.length) (hlw : mW.length = w.length)
    (hlx : mX.length = x.length) :
    v.count .a = mV.count true ∧ w.count .a = mW.count true ∧ x.count .a = mX.count true := by
  have hzip_all : ∀ (s : List Alpha3) (ms : List Bool),
      (∀ q ∈ s.zip ms, q.2 = decide (q.1 = .a)) → ms.length = s.length →
      s.count .a = ms.count true := by
    intro s
    induction s with
    | nil =>
        intro ms _ hlen
        cases ms with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons ch as ih =>
        intro ms hq hlen
        cases ms with
        | nil => simp at hlen
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have hb : b = decide (ch = .a) := hq (ch, b) (by simp)
            have hrest := ih bs (fun q hq' => hq q (by simp [hq'])) hlen
            subst hb
            by_cases ha : ch = .a
            · subst ha; simp [hrest]
            · rw [List.count_cons, List.count_cons, decide_eq_false ha,
                beq_eq_false_iff_ne.mpr ha]
              simp [hrest]
  have hzip_full : ∀ q ∈ (word3 i j k).zip
      (List.replicate i true ++ List.replicate j false ++ List.replicate k false),
      q.2 = decide (q.1 = .a) := by
    intro q hq
    have hsplit : (word3 i j k).zip
        (List.replicate i true ++ List.replicate j false ++ List.replicate k false) =
        (List.replicate i Alpha3.a).zip (List.replicate i true) ++
        (List.replicate j Alpha3.b).zip (List.replicate j false) ++
        (List.replicate k Alpha3.c).zip (List.replicate k false) := by
      unfold word3
      rw [List.zip_append (by simp), List.zip_append (by simp)]
    rw [hsplit] at hq
    simp only [List.mem_append] at hq
    rcases hq with (ha | hb) | hc
    · rw [List.eq_of_mem_replicate (List.of_mem_zip ha).1,
          List.eq_of_mem_replicate (List.of_mem_zip ha).2]; rfl
    · rw [List.eq_of_mem_replicate (List.of_mem_zip hb).1,
          List.eq_of_mem_replicate (List.of_mem_zip hb).2]; rfl
    · rw [List.eq_of_mem_replicate (List.of_mem_zip hc).1,
          List.eq_of_mem_replicate (List.of_mem_zip hc).2]; rfl
  have hzip_eq : u.zip mU ++ v.zip mV ++ w.zip mW ++ x.zip mX ++ y.zip mY =
      (word3 i j k).zip
        (List.replicate i true ++ List.replicate j false ++ List.replicate k false) := by
    rw [← hw, ← hm]
    rw [List.zip_append (by simp only [List.length_append]; omega),
      List.zip_append (by simp only [List.length_append]; omega),
      List.zip_append (by simp only [List.length_append]; omega),
      List.zip_append (by omega)]
  refine ⟨hzip_all v mV (fun q hq => hzip_full q (by rw [← hzip_eq]; simp [hq])) hlv,
          hzip_all w mW (fun q hq => hzip_full q (by rw [← hzip_eq]; simp [hq])) hlw,
          hzip_all x mX (fun q hq => hzip_full q (by rw [← hzip_eq]; simp [hq])) hlx⟩

/-- Symmetric helper for masking all `.c` positions in `word3 i j k`. -/
private theorem zip_mask_c_count_eq {u v w x y : List Alpha3}
    {mU mV mW mX mY : List Bool} {i j k : ℕ}
    (hw : u ++ v ++ w ++ x ++ y = word3 i j k)
    (hm : mU ++ mV ++ mW ++ mX ++ mY =
      List.replicate i false ++ List.replicate j false ++ List.replicate k true)
    (hlu : mU.length = u.length) (hlv : mV.length = v.length) (hlw : mW.length = w.length)
    (hlx : mX.length = x.length) :
    v.count .c = mV.count true ∧ w.count .c = mW.count true ∧ x.count .c = mX.count true := by
  have hzip_all : ∀ (s : List Alpha3) (ms : List Bool),
      (∀ q ∈ s.zip ms, q.2 = decide (q.1 = .c)) → ms.length = s.length →
      s.count .c = ms.count true := by
    intro s
    induction s with
    | nil =>
        intro ms _ hlen
        cases ms with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons ch as ih =>
        intro ms hq hlen
        cases ms with
        | nil => simp at hlen
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have hb : b = decide (ch = .c) := hq (ch, b) (by simp)
            have hrest := ih bs (fun q hq' => hq q (by simp [hq'])) hlen
            subst hb
            by_cases ha : ch = .c
            · subst ha; simp [hrest]
            · rw [List.count_cons, List.count_cons, decide_eq_false ha,
                beq_eq_false_iff_ne.mpr ha]
              simp [hrest]
  have hzip_full : ∀ q ∈ (word3 i j k).zip
      (List.replicate i false ++ List.replicate j false ++ List.replicate k true),
      q.2 = decide (q.1 = .c) := by
    intro q hq
    have hsplit : (word3 i j k).zip
        (List.replicate i false ++ List.replicate j false ++ List.replicate k true) =
        (List.replicate i Alpha3.a).zip (List.replicate i false) ++
        (List.replicate j Alpha3.b).zip (List.replicate j false) ++
        (List.replicate k Alpha3.c).zip (List.replicate k true) := by
      unfold word3
      rw [List.zip_append (by simp), List.zip_append (by simp)]
    rw [hsplit] at hq
    simp only [List.mem_append] at hq
    rcases hq with (ha | hb) | hc
    · rw [List.eq_of_mem_replicate (List.of_mem_zip ha).1,
          List.eq_of_mem_replicate (List.of_mem_zip ha).2]; rfl
    · rw [List.eq_of_mem_replicate (List.of_mem_zip hb).1,
          List.eq_of_mem_replicate (List.of_mem_zip hb).2]; rfl
    · rw [List.eq_of_mem_replicate (List.of_mem_zip hc).1,
          List.eq_of_mem_replicate (List.of_mem_zip hc).2]; rfl
  have hzip_eq : u.zip mU ++ v.zip mV ++ w.zip mW ++ x.zip mX ++ y.zip mY =
      (word3 i j k).zip
        (List.replicate i false ++ List.replicate j false ++ List.replicate k true) := by
    rw [← hw, ← hm]
    rw [List.zip_append (by simp only [List.length_append]; omega),
      List.zip_append (by simp only [List.length_append]; omega),
      List.zip_append (by simp only [List.length_append]; omega),
      List.zip_append (by omega)]
  refine ⟨hzip_all v mV (fun q hq => hzip_full q (by rw [← hzip_eq]; simp [hq])) hlv,
          hzip_all w mW (fun q hq => hzip_full q (by rw [← hzip_eq]; simp [hq])) hlw,
          hzip_all x mX (fun q hq => hzip_full q (by rw [← hzip_eq]; simp [hq])) hlx⟩

/-- Helper: in any `RankSorted Alpha3.rank` concatenation `xs ++ ys`, if `ys` contains `s`, then
every element of `xs` has rank `≤ s.rank`. -/
private theorem rank_le_of_mem_right {xs ys : List Alpha3} {s : Alpha3}
    (hs : RankSorted Alpha3.rank (xs ++ ys)) (hy : s ∈ ys) :
    ∀ x ∈ xs, x.rank ≤ s.rank := by
  intro x hx
  exact (rankSorted_append_iff Alpha3.rank xs ys).mp hs |>.2.2 x hx s hy

/-- Helper: in any `RankSorted Alpha3.rank` concatenation `xs ++ ys`, if `xs` contains `s`, then
every element of `ys` has rank `≥ s.rank`. -/
private theorem rank_ge_of_mem_left {xs ys : List Alpha3} {s : Alpha3}
    (hs : RankSorted Alpha3.rank (xs ++ ys)) (hx : s ∈ xs) :
    ∀ y ∈ ys, s.rank ≤ y.rank := by
  intro y hy
  exact (rankSorted_append_iff Alpha3.rank xs ys).mp hs |>.2.2 s hx y hy

/-- Helper: count of `s` in `u ++ repeatList m v ++ w ++ repeatList m x ++ y` for `m = 0` and
general `m`. -/
private theorem pump_count_eq {u v w x y z : List Alpha3}
    (hz : u ++ v ++ w ++ x ++ y = z) (m : ℕ) (s : Alpha3) :
    (u ++ repeatList m v ++ w ++ repeatList m x ++ y).count s + (v.count s + x.count s) =
    z.count s + m * (v.count s + x.count s) := by
  rw [← hz]
  simp only [List.count_append, repeatList_count, Nat.mul_add]
  omega

/-- Helper: for any `p : ℕ`, `p ≤ p.factorial`. -/
private theorem self_le_factorial (p : ℕ) : p ≤ p.factorial := by
  induction p with
  | zero => simp
  | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
          rw [Nat.factorial_succ]
          exact Nat.le_mul_of_pos_right (m + 1 + 1) (Nat.factorial_pos (m + 1))

/-- Part A of Ogden's inherent-ambiguity proof: pumping `a^p b^p c^(p + p!)` (marking `a`'s) yields
a parse tree `T₁` for `a^(p + p!) b^(p + p!) c^(p + p!)` containing a subtree `S₁` with at least one
`a`, zero `c`'s, and at least `p! + 1` `b`'s. -/
private theorem lAmb_pump_left {N : Type} [Fintype N] [DecidableEq N]
    (G : OgdenCFG N Alpha3) (hGL : ∀ w, Lang G w ↔ L_amb w) :
    let p := ogdenConst G
    let F := p.factorial
    ∃ (T₁ : ParseTree G) (outer₁ : RawCtx N Alpha3) (S₁ : RawTree N Alpha3),
      T₁.yield = word3 (p + F) (p + F) (p + F) ∧
      T₁.tree = outer₁.plug S₁ ∧
      0 < S₁.yield.count .a ∧
      S₁.yield.count .c = 0 ∧
      F + 1 ≤ S₁.yield.count .b := by
  intro p F
  have hp8 : 8 ≤ p := eight_le_ogdenConst G
  have hF_pos : 1 ≤ F := Nat.factorial_pos p
  let w₁ := word3 p p (p + F)
  have hw₁_mem : L_amb w₁ := ⟨p, p, p + F, by omega, by omega, by omega, Or.inl rfl, rfl⟩
  rcases (hGL w₁).mpr hw₁_mem with ⟨t₁, ht₁y⟩
  let mask₁ := List.replicate p true ++ List.replicate p false ++ List.replicate (p + F) false
  have hmlen₁ : mask₁.length = t₁.yield.length := by
    rw [ht₁y]; simp [mask₁, w₁, word3]
  have hmcnt₁ : p ≤ mask₁.count true := by
    simp [mask₁, List.count_append, List.count_replicate]
  obtain ⟨d₁⟩ := ogden68_ogdens_lemma G t₁ mask₁ hmlen₁ hmcnt₁
  have hy₁ : d₁.u ++ d₁.v ++ d₁.w ++ d₁.x ++ d₁.y = word3 p p (p + F) := by
    rw [d₁.yield_eq, ht₁y]
  have hcntA₁ := zip_mask_a_count_eq hy₁ d₁.mask_eq d₁.lenU d₁.lenV d₁.lenW d₁.lenX
  have hw₁_has_a : Alpha3.a ∈ d₁.w := List.count_pos_iff.mp (by have := d₁.w_marked; omega)
  have hvx₁_has_a : 1 ≤ d₁.v.count .a + d₁.x.count .a := by have := d₁.vx_marked; omega
  have hvwx₁_a_le : d₁.v.count .a + d₁.w.count .a + d₁.x.count .a ≤ p := by
    have := d₁.vwx_marked_le; omega
  have hp1_2 : L_amb (d₁.u ++ repeatList 2 d₁.v ++ d₁.w ++ repeatList 2 d₁.x ++ d₁.y) :=
    (hGL _).mp (d₁.pumped_mem 2)
  rcases hp1_2 with ⟨i2, j2, k2, hi2, hj2, hk2, hcond2, heq2⟩
  have hsort1_2 : RankSorted Alpha3.rank
      (d₁.u ++ repeatList 2 d₁.v ++ d₁.w ++ repeatList 2 d₁.x ++ d₁.y) := by
    rw [heq2]; exact word3_rankSorted i2 j2 k2
  rcases rankSorted_pump2_monochromatic alpha3_rank_injective hsort1_2 with ⟨hv₁M, hx₁M⟩
  have hsort1 : RankSorted Alpha3.rank (d₁.u ++ d₁.v ++ d₁.w ++ d₁.x ++ d₁.y) := by
    rw [hy₁]; exact word3_rankSorted p p (p + F)
  have hv₁_only_a : ∀ s ∈ d₁.v, s = .a := by
    intro s hs
    have hpre : RankSorted Alpha3.rank ((d₁.u ++ d₁.v) ++ (d₁.w ++ d₁.x ++ d₁.y)) := by
      simpa [List.append_assoc] using hsort1
    have hmem_r : Alpha3.a ∈ d₁.w ++ d₁.x ++ d₁.y :=
      List.mem_append_left _ (List.mem_append_left _ hw₁_has_a)
    have hle := rank_le_of_mem_right hpre hmem_r s (List.mem_append_right _ hs)
    cases s <;> simp [Alpha3.rank] at hle ⊢
  have hv₁_no_b : d₁.v.count .b = 0 :=
    List.count_eq_zero.mpr (fun hb => by cases hv₁_only_a .b hb)
  have hv₁_no_c : d₁.v.count .c = 0 :=
    List.count_eq_zero.mpr (fun hc => by cases hv₁_only_a .c hc)
  have hi2_eq : i2 = p + (d₁.v.count .a + d₁.x.count .a) := by
    have h := pump_count_eq hy₁ 2 .a
    rw [heq2, (word3_counts i2 j2 k2).1, (word3_counts p p (p + F)).1] at h; omega
  have hj2_eq : j2 = p + d₁.x.count .b := by
    have h := pump_count_eq hy₁ 2 .b
    rw [heq2, (word3_counts i2 j2 k2).2.1, (word3_counts p p (p + F)).2.1, hv₁_no_b] at h; omega
  have hk2_eq : k2 = p + F + d₁.x.count .c := by
    have h := pump_count_eq hy₁ 2 .c
    rw [heq2, (word3_counts i2 j2 k2).2.2, (word3_counts p p (p + F)).2.2, hv₁_no_c] at h; omega
  have hx₁_has_b : Alpha3.b ∈ d₁.x := by
    by_contra hnob
    have hxb0 : d₁.x.count .b = 0 := List.count_eq_zero.mpr hnob
    rcases hcond2 with hij | hjk <;> omega
  have hx₁_only_b : ∀ s ∈ d₁.x, s = .b := fun s hs => hx₁M s hs .b hx₁_has_b
  have hx₁_no_a : d₁.x.count .a = 0 :=
    List.count_eq_zero.mpr (fun ha => by cases hx₁_only_b .a ha)
  have hx₁_no_c : d₁.x.count .c = 0 :=
    List.count_eq_zero.mpr (fun hc => by cases hx₁_only_b .c hc)
  have hw₁_no_c : d₁.w.count .c = 0 := by
    rw [List.count_eq_zero]
    intro hc
    have hmid : RankSorted Alpha3.rank ((d₁.u ++ d₁.v ++ d₁.w) ++ (d₁.x ++ d₁.y)) := by
      simpa [List.append_assoc] using hsort1
    have hle := rank_le_of_mem_right hmid (List.mem_append_left _ hx₁_has_b)
      .c (List.mem_append_right _ hc)
    simp [Alpha3.rank] at hle
  have hp1_0 : L_amb (d₁.u ++ repeatList 0 d₁.v ++ d₁.w ++ repeatList 0 d₁.x ++ d₁.y) :=
    (hGL _).mp (d₁.pumped_mem 0)
  rcases hp1_0 with ⟨i0, j0, k0, _, _, _, hcond0, heq0⟩
  have hi0_eq : i0 + d₁.v.count .a = p := by
    have h := pump_count_eq hy₁ 0 .a
    rw [heq0, (word3_counts i0 j0 k0).1, (word3_counts p p (p + F)).1, hx₁_no_a] at h; omega
  have hj0_eq : j0 + d₁.x.count .b = p := by
    have h := pump_count_eq hy₁ 0 .b
    rw [heq0, (word3_counts i0 j0 k0).2.1, (word3_counts p p (p + F)).2.1, hv₁_no_b] at h; omega
  have hk0_eq : k0 = p + F := by
    have h := pump_count_eq hy₁ 0 .c
    rw [heq0, (word3_counts i0 j0 k0).2.2, (word3_counts p p (p + F)).2.2, hv₁_no_c, hx₁_no_c] at h
    omega
  have hd1_eq : d₁.v.count .a = d₁.x.count .b := by
    rcases hcond0 with hij | hjk <;> omega
  let step₁ := d₁.v.count .a
  have hstep1_pos : 1 ≤ step₁ := by omega
  have hstep1_le : step₁ ≤ p := by omega
  have hdvd1 : step₁ ∣ F := Nat.dvd_factorial (by omega) hstep1_le
  let q₁ := F / step₁
  have hq1_mul : q₁ * step₁ = F := Nat.div_mul_cancel hdvd1
  have hmul1 : (1 + q₁) * step₁ = step₁ + F := by rw [Nat.add_mul, Nat.one_mul, hq1_mul]
  let T₁ : ParseTree G := d₁.pumpedTree (1 + q₁)
  have hT1_yield : T₁.yield = word3 (p + F) (p + F) (p + F) := by
    have hmem : L_amb T₁.yield := by
      rw [d₁.pumpedTree_yield]
      exact (hGL _).mp (d₁.pumped_mem (1 + q₁))
    rcases hmem with ⟨i', j', k', _, _, _, _, heq'⟩
    have hty := d₁.pumpedTree_yield (1 + q₁)
    have ha : i' = p + F := by
      have h := pump_count_eq hy₁ (1 + q₁) .a
      rw [← hty, heq', (word3_counts i' j' k').1, (word3_counts p p (p + F)).1, hx₁_no_a] at h
      simp only [Nat.add_zero] at h
      have h' : i' + step₁ = p + (1 + q₁) * step₁ := h
      rw [hmul1] at h'
      omega
    have hb : j' = p + F := by
      have h := pump_count_eq hy₁ (1 + q₁) .b
      rw [← hty, heq', (word3_counts i' j' k').2.1, (word3_counts p p (p + F)).2.1, hv₁_no_b] at h
      simp only [Nat.zero_add] at h
      have hxb : d₁.x.count .b = step₁ := hd1_eq.symm
      rw [hxb, hmul1] at h
      omega
    have hc : k' = p + F := by
      have h := pump_count_eq hy₁ (1 + q₁) .c
      rw [← hty, heq', (word3_counts i' j' k').2.2, (word3_counts p p (p + F)).2.2,
        hv₁_no_c, hx₁_no_c] at h
      omega
    rw [heq', ha, hb, hc]
  let S₁ : RawTree N Alpha3 := (d₁.mid.iter (1 + q₁)).plug d₁.inner
  refine ⟨T₁, d₁.outer, S₁, hT1_yield, rfl, ?_, ?_, ?_⟩
  · rw [RawCtx.iter_plug_yield]
    simp only [List.count_append, repeatList_count]
    have : 0 < d₁.w.count .a := List.count_pos_iff.mpr hw₁_has_a
    change 0 < (1 + q₁) * d₁.v.count .a + d₁.w.count .a + (1 + q₁) * d₁.x.count .a
    omega
  · rw [RawCtx.iter_plug_yield]
    simp only [List.count_append, repeatList_count]
    change (1 + q₁) * d₁.v.count .c + d₁.w.count .c + (1 + q₁) * d₁.x.count .c = 0
    rw [hv₁_no_c, hw₁_no_c, hx₁_no_c]; simp
  · rw [RawCtx.iter_plug_yield]
    simp only [List.count_append, repeatList_count]
    change F + 1 ≤ (1 + q₁) * d₁.v.count .b + d₁.w.count .b + (1 + q₁) * d₁.x.count .b
    have hxb : d₁.x.count .b = step₁ := hd1_eq.symm
    rw [hxb, hmul1]; omega

/-- Part B of Ogden's inherent-ambiguity proof: symmetrically pumping `a^(p + p!) b^p c^p` (marking
`c`'s) yields a parse tree `T₂` for `a^(p + p!) b^(p + p!) c^(p + p!)` containing a subtree `S₂`
with zero `a`'s, at least one `c`, and at least `p! + 1` `b`'s. -/
private theorem lAmb_pump_right {N : Type} [Fintype N] [DecidableEq N]
    (G : OgdenCFG N Alpha3) (hGL : ∀ w, Lang G w ↔ L_amb w) :
    let p := ogdenConst G
    let F := p.factorial
    ∃ (T₂ : ParseTree G) (outer₂ : RawCtx N Alpha3) (S₂ : RawTree N Alpha3),
      T₂.yield = word3 (p + F) (p + F) (p + F) ∧
      T₂.tree = outer₂.plug S₂ ∧
      0 < S₂.yield.count .c ∧
      S₂.yield.count .a = 0 ∧
      F + 1 ≤ S₂.yield.count .b := by
  intro p F
  have hp8 : 8 ≤ p := eight_le_ogdenConst G
  have hF_pos : 1 ≤ F := Nat.factorial_pos p
  let w₂ := word3 (p + F) p p
  have hw₂_mem : L_amb w₂ := ⟨p + F, p, p, by omega, by omega, by omega, Or.inr rfl, rfl⟩
  rcases (hGL w₂).mpr hw₂_mem with ⟨t₂, ht₂y⟩
  let mask₂ := List.replicate (p + F) false ++ List.replicate p false ++ List.replicate p true
  have hmlen₂ : mask₂.length = t₂.yield.length := by
    rw [ht₂y]; simp [mask₂, w₂, word3]
  have hmcnt₂ : p ≤ mask₂.count true := by
    simp [mask₂, List.count_append, List.count_replicate]
  obtain ⟨d₂⟩ := ogden68_ogdens_lemma G t₂ mask₂ hmlen₂ hmcnt₂
  have hy₂ : d₂.u ++ d₂.v ++ d₂.w ++ d₂.x ++ d₂.y = word3 (p + F) p p := by
    rw [d₂.yield_eq, ht₂y]
  have hcntC₂ := zip_mask_c_count_eq hy₂ d₂.mask_eq d₂.lenU d₂.lenV d₂.lenW d₂.lenX
  have hw₂_has_c : Alpha3.c ∈ d₂.w := List.count_pos_iff.mp (by have := d₂.w_marked; omega)
  have hvx₂_has_c : 1 ≤ d₂.v.count .c + d₂.x.count .c := by have := d₂.vx_marked; omega
  have hvwx₂_c_le : d₂.v.count .c + d₂.w.count .c + d₂.x.count .c ≤ p := by
    have := d₂.vwx_marked_le; omega
  have hp2_2 : L_amb (d₂.u ++ repeatList 2 d₂.v ++ d₂.w ++ repeatList 2 d₂.x ++ d₂.y) :=
    (hGL _).mp (d₂.pumped_mem 2)
  rcases hp2_2 with ⟨i2', j2', k2', _, _, _, hcond2', heq2'⟩
  have hsort2_2 : RankSorted Alpha3.rank
      (d₂.u ++ repeatList 2 d₂.v ++ d₂.w ++ repeatList 2 d₂.x ++ d₂.y) := by
    rw [heq2']; exact word3_rankSorted i2' j2' k2'
  rcases rankSorted_pump2_monochromatic alpha3_rank_injective hsort2_2 with ⟨hv₂M, hx₂M⟩
  have hsort2 : RankSorted Alpha3.rank (d₂.u ++ d₂.v ++ d₂.w ++ d₂.x ++ d₂.y) := by
    rw [hy₂]; exact word3_rankSorted (p + F) p p
  have hx₂_only_c : ∀ s ∈ d₂.x, s = .c := by
    intro s hs
    have hpost : RankSorted Alpha3.rank ((d₂.u ++ d₂.v ++ d₂.w) ++ (d₂.x ++ d₂.y)) := by
      simpa [List.append_assoc] using hsort2
    have hge := rank_ge_of_mem_left hpost (List.mem_append_right _ hw₂_has_c)
      s (List.mem_append_left _ hs)
    cases s <;> simp [Alpha3.rank] at hge ⊢
  have hx₂_no_a : d₂.x.count .a = 0 :=
    List.count_eq_zero.mpr (fun ha => by cases hx₂_only_c .a ha)
  have hx₂_no_b : d₂.x.count .b = 0 :=
    List.count_eq_zero.mpr (fun hb => by cases hx₂_only_c .b hb)
  have hi2'_eq : i2' = p + F + d₂.v.count .a := by
    have h := pump_count_eq hy₂ 2 .a
    rw [heq2', (word3_counts i2' j2' k2').1, (word3_counts (p + F) p p).1, hx₂_no_a] at h; omega
  have hj2'_eq : j2' = p + d₂.v.count .b := by
    have h := pump_count_eq hy₂ 2 .b
    rw [heq2', (word3_counts i2' j2' k2').2.1, (word3_counts (p + F) p p).2.1, hx₂_no_b] at h
    omega
  have hk2'_eq : k2' = p + (d₂.v.count .c + d₂.x.count .c) := by
    have h := pump_count_eq hy₂ 2 .c
    rw [heq2', (word3_counts i2' j2' k2').2.2, (word3_counts (p + F) p p).2.2] at h; omega
  have hv₂_has_b : Alpha3.b ∈ d₂.v := by
    by_contra hnob
    have hvb0 : d₂.v.count .b = 0 := List.count_eq_zero.mpr hnob
    rcases hcond2' with hij | hjk <;> omega
  have hv₂_only_b : ∀ s ∈ d₂.v, s = .b := fun s hs => hv₂M s hs .b hv₂_has_b
  have hv₂_no_a : d₂.v.count .a = 0 :=
    List.count_eq_zero.mpr (fun ha => by cases hv₂_only_b .a ha)
  have hv₂_no_c : d₂.v.count .c = 0 :=
    List.count_eq_zero.mpr (fun hc => by cases hv₂_only_b .c hc)
  have hw₂_no_a : d₂.w.count .a = 0 := by
    rw [List.count_eq_zero]
    intro ha
    have hpre : RankSorted Alpha3.rank ((d₂.u ++ d₂.v) ++ (d₂.w ++ d₂.x ++ d₂.y)) := by
      simpa [List.append_assoc] using hsort2
    have hmem_r : Alpha3.a ∈ d₂.w ++ d₂.x ++ d₂.y :=
      List.mem_append_left _ (List.mem_append_left _ ha)
    have hge := rank_ge_of_mem_left hpre (List.mem_append_right _ hv₂_has_b) .a hmem_r
    simp [Alpha3.rank] at hge
  have hp2_0 : L_amb (d₂.u ++ repeatList 0 d₂.v ++ d₂.w ++ repeatList 0 d₂.x ++ d₂.y) :=
    (hGL _).mp (d₂.pumped_mem 0)
  rcases hp2_0 with ⟨i0', j0', k0', _, _, _, hcond0', heq0'⟩
  have hi0'_eq : i0' = p + F := by
    have h := pump_count_eq hy₂ 0 .a
    rw [heq0', (word3_counts i0' j0' k0').1, (word3_counts (p + F) p p).1, hv₂_no_a, hx₂_no_a] at h
    omega
  have hj0'_eq : j0' + d₂.v.count .b = p := by
    have h := pump_count_eq hy₂ 0 .b
    rw [heq0', (word3_counts i0' j0' k0').2.1, (word3_counts (p + F) p p).2.1, hx₂_no_b] at h; omega
  have hk0'_eq : k0' + d₂.x.count .c = p := by
    have h := pump_count_eq hy₂ 0 .c
    rw [heq0', (word3_counts i0' j0' k0').2.2, (word3_counts (p + F) p p).2.2, hv₂_no_c] at h; omega
  have hd2_eq : d₂.v.count .b = d₂.x.count .c := by
    rcases hcond0' with hij | hjk <;> omega
  let step₂ := d₂.x.count .c
  have hstep2_pos : 1 ≤ step₂ := by omega
  have hstep2_le : step₂ ≤ p := by omega
  have hdvd2 : step₂ ∣ F := Nat.dvd_factorial (by omega) hstep2_le
  let q₂ := F / step₂
  have hq2_mul : q₂ * step₂ = F := Nat.div_mul_cancel hdvd2
  have hmul2 : (1 + q₂) * step₂ = step₂ + F := by rw [Nat.add_mul, Nat.one_mul, hq2_mul]
  let T₂ : ParseTree G := d₂.pumpedTree (1 + q₂)
  have hT2_yield : T₂.yield = word3 (p + F) (p + F) (p + F) := by
    have hmem : L_amb T₂.yield := by
      rw [d₂.pumpedTree_yield]
      exact (hGL _).mp (d₂.pumped_mem (1 + q₂))
    rcases hmem with ⟨i', j', k', _, _, _, _, heq'⟩
    have hty := d₂.pumpedTree_yield (1 + q₂)
    have ha : i' = p + F := by
      have h := pump_count_eq hy₂ (1 + q₂) .a
      rw [← hty, heq', (word3_counts i' j' k').1, (word3_counts (p + F) p p).1,
        hv₂_no_a, hx₂_no_a] at h
      omega
    have hb : j' = p + F := by
      have h := pump_count_eq hy₂ (1 + q₂) .b
      rw [← hty, heq', (word3_counts i' j' k').2.1, (word3_counts (p + F) p p).2.1, hx₂_no_b] at h
      simp only [Nat.add_zero] at h
      have hvb : d₂.v.count .b = step₂ := hd2_eq
      rw [hvb, hmul2] at h
      omega
    have hc : k' = p + F := by
      have h := pump_count_eq hy₂ (1 + q₂) .c
      rw [← hty, heq', (word3_counts i' j' k').2.2, (word3_counts (p + F) p p).2.2, hv₂_no_c] at h
      simp only [Nat.zero_add] at h
      have h' : k' + step₂ = p + (1 + q₂) * step₂ := h
      rw [hmul2] at h'
      omega
    rw [heq', ha, hb, hc]
  let S₂ : RawTree N Alpha3 := (d₂.mid.iter (1 + q₂)).plug d₂.inner
  refine ⟨T₂, d₂.outer, S₂, hT2_yield, rfl, ?_, ?_, ?_⟩
  · rw [RawCtx.iter_plug_yield]
    simp only [List.count_append, repeatList_count]
    have : 0 < d₂.w.count .c := List.count_pos_iff.mpr hw₂_has_c
    change 0 < (1 + q₂) * d₂.v.count .c + d₂.w.count .c + (1 + q₂) * d₂.x.count .c
    omega
  · rw [RawCtx.iter_plug_yield]
    simp only [List.count_append, repeatList_count]
    change (1 + q₂) * d₂.v.count .a + d₂.w.count .a + (1 + q₂) * d₂.x.count .a = 0
    rw [hv₂_no_a, hw₂_no_a, hx₂_no_a]; simp
  · rw [RawCtx.iter_plug_yield]
    simp only [List.count_append, repeatList_count]
    change F + 1 ≤ (1 + q₂) * d₂.v.count .b + d₂.w.count .b + (1 + q₂) * d₂.x.count .b
    have hvb : d₂.v.count .b = step₂ := hd2_eq
    rw [hvb, hmul2]; omega

/-- **Flagship Theorem 1 (`ogden68_lAmb_inherently_ambiguous` — Parikh 1966 / Ogden 1968):**
Every finite-nonterminal CFG `G` generating `L_amb` is ambiguous, so `L_amb` is inherently
ambiguous. -/
theorem ogden68_lAmb_inherently_ambiguous : IsInherentlyAmbiguous L_amb := by
  refine ⟨lAmb_isCFL, ?_⟩
  intro N _ _ G hGL
  let p := ogdenConst G
  let F := p.factorial
  have hp_le_F : p ≤ F := self_le_factorial p
  rcases lAmb_pump_left G hGL with ⟨T₁, outer₁, S₁, hT1_yield, hT1_decomp, hS1_a, hS1_c, hS1_b⟩
  rcases lAmb_pump_right G hGL with ⟨T₂, outer₂, S₂, hT2_yield, hT2_decomp, hS2_c, hS2_a, hS2_b⟩
  refine ⟨T₁, T₂, by rw [hT1_yield, hT2_yield], ?_⟩
  intro hEq
  have htreeEq : outer₁.plug S₁ = outer₂.plug S₂ := by
    rw [← hT1_decomp, ← hT2_decomp, hEq]
  let wb : Alpha3 → ℕ := fun s => if s = .b then 1 else 0
  rcases rawTree_no_crossing_subtrees wb outer₁ outer₂ S₁ S₂ htreeEq with
    ⟨c, hc⟩ | ⟨c, hc⟩ | hdisj
  · let wc : Alpha3 → ℕ := fun s => if s = .c then 1 else 0
    have hle := listWeight_subtree_le wc c S₂
    dsimp only [wc] at hle
    rw [← hc, ← count_eq_listWeight Alpha3.c, ← count_eq_listWeight Alpha3.c] at hle
    omega
  · let wa : Alpha3 → ℕ := fun s => if s = .a then 1 else 0
    have hle := listWeight_subtree_le wa c S₁
    dsimp only [wa] at hle
    rw [← hc, ← count_eq_listWeight Alpha3.a, ← count_eq_listWeight Alpha3.a] at hle
    omega
  · dsimp only [wb] at hdisj
    rw [← count_eq_listWeight Alpha3.b, ← count_eq_listWeight Alpha3.b,
      ← count_eq_listWeight Alpha3.b] at hdisj
    have htot : (outer₁.plug S₁).yield.count Alpha3.b = p + F := by
      rw [← hT1_decomp]
      change T₁.yield.count Alpha3.b = p + F
      rw [hT1_yield, (word3_counts (p + F) (p + F) (p + F)).2.1]
    dsimp only [p, F] at hp_le_F htot
    omega

/-- Existential form of Flagship Theorem 1: there exists an inherently ambiguous context-free
language over `Alpha3`. -/
theorem ogden68_inherently_ambiguous_cfl : ∃ L : List Alpha3 → Prop, IsInherentlyAmbiguous L :=
  ⟨L_amb, ogden68_lAmb_inherently_ambiguous⟩

/-! ## Section 3: Flagship Theorem 2 — Strict Hierarchy `REG ⊊ UnambiguousCFL ⊊ CFL` -/

/-- A language `L` over `T` is regular if some finite-state `DFA` recognizes `L`. -/
def IsRegular {T : Type} (L : List T → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : DFA T Q), ∀ w, w ∈ M.accepts ↔ L w

/-- Explicit right-linear CFG compiler `dfaToCFG M` for any finite DFA over a finite alphabet `T`. -/
noncomputable def dfaToCFG {T Q : Type} [Fintype T] [Fintype Q] (M : DFA T Q) : OgdenCFG Q T :=
  letI := Classical.decPred (· ∈ M.accept)
  {
    start := M.start
    rules :=
      (Finset.univ.toList.flatMap fun q : Q =>
        Finset.univ.toList.map fun a : T => (q, [.tm a, .nt (M.step q a)])) ++
      ((Finset.univ.filter (fun q : Q => q ∈ M.accept)).toList.map fun q : Q => (q, []))
  }

/-- Rule membership characterization for `dfaToCFG M`. -/
private theorem mem_dfaToCFG_rules {T Q : Type} [Fintype T] [Fintype Q] (M : DFA T Q)
    (q : Q) (rhs : List (Sym Q T)) :
    (q, rhs) ∈ (dfaToCFG M).rules ↔
      (∃ a : T, rhs = [.tm a, .nt (M.step q a)]) ∨ (q ∈ M.accept ∧ rhs = []) := by
  classical
  simp only [dfaToCFG, List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro (⟨q', a, rfl, rfl⟩ | ⟨q', hacc, rfl, rfl⟩)
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨hacc, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨hacc, rfl⟩)
    · exact Or.inl ⟨q, a, rfl, rfl⟩
    · exact Or.inr ⟨q, hacc, rfl, rfl⟩

/-- Canonical right-linear parse tree of `dfaToCFG M` starting from state `q` on word `w`. -/
def dfaToTree {T Q : Type} (M : DFA T Q) : Q → List T → RawTree Q T
  | q, [] => .node q []
  | q, a :: as => .node q [.leaf a, dfaToTree M (M.step q a) as]

/-- Root, yield, and validity of `dfaToTree M q w` when `M.evalFrom q w ∈ M.accept`. -/
private theorem dfaToTree_spec {T Q : Type} [Fintype T] [Fintype Q] (M : DFA T Q) :
    ∀ (w : List T) (q : Q),
      (dfaToTree M q w).rootSym = .nt q ∧
      (dfaToTree M q w).yield = w ∧
      (M.evalFrom q w ∈ M.accept → (dfaToTree M q w).Valid (dfaToCFG M))
  | [], q => by
      refine ⟨rfl, by simp [dfaToTree, RawTree.yield], ?_⟩
      intro hacc
      simp only [dfaToTree, RawTree.Valid, List.map_nil]
      exact ⟨(mem_dfaToCFG_rules M q []).mpr (Or.inr ⟨hacc, rfl⟩), fun _ h => by cases h⟩
  | a :: as, q => by
      have ih := dfaToTree_spec M as (M.step q a)
      refine ⟨rfl, ?_, ?_⟩
      · simp [dfaToTree, RawTree.yield, ih.2.1]
      · intro hacc
        rw [DFA.evalFrom_cons] at hacc
        simp only [dfaToTree, RawTree.Valid, List.map_cons, List.map_nil]
        rw [ih.1]
        simp only [RawTree.rootSym]
        refine ⟨(mem_dfaToCFG_rules M q _).mpr (Or.inl ⟨a, rfl⟩), ?_⟩
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp [RawTree.Valid]
        · exact ih.2.2 hacc

/-- Uniqueness and soundness of valid trees of `dfaToCFG M`: any valid `q`-rooted tree with yield
`w` must equal `dfaToTree M q w` and satisfies `M.evalFrom q w ∈ M.accept`. -/
private theorem dfaToCFG_valid_unique {T Q : Type} [Fintype T] [Fintype Q] (M : DFA T Q)
    (t : RawTree Q T) :
    ∀ q : Q, t.rootSym = .nt q → t.Valid (dfaToCFG M) →
      t = dfaToTree M q t.yield ∧ M.evalFrom q t.yield ∈ M.accept := by
  refine RawTree.ind
    (P := fun t => ∀ q : Q, t.rootSym = .nt q → t.Valid (dfaToCFG M) →
      t = dfaToTree M q t.yield ∧ M.evalFrom q t.yield ∈ M.accept) ?_ ?_ t
  · intro a q hr; simp [RawTree.rootSym] at hr
  · intro X cs ih q hroot hval
    simp only [RawTree.rootSym, Sym.nt.injEq] at hroot
    subst hroot
    simp only [RawTree.Valid] at hval
    rcases hval with ⟨hrule, hcs⟩
    rw [mem_dfaToCFG_rules] at hrule
    rcases hrule with ⟨a, hmap⟩ | ⟨hacc, hnil⟩
    · cases cs with
      | nil => simp at hmap
      | cons c1 r1 =>
          cases r1 with
          | nil => simp at hmap
          | cons c2 r2 =>
              cases r2 with
              | cons _ _ => simp at hmap
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                  cases c1 with
                  | node _ _ => simp [RawTree.rootSym] at hmap
                  | leaf a1 =>
                      simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                      rcases hmap with ⟨rfl, hc2r⟩
                      have hc2m : c2 ∈ [RawTree.leaf a1, c2] := by simp
                      rcases ih c2 hc2m (M.step X a1) hc2r (hcs c2 hc2m) with ⟨hc2eq, hc2acc⟩
                      have hy : (RawTree.node X [RawTree.leaf a1, c2]).yield = a1 :: c2.yield := by
                        simp [RawTree.yield]
                      rw [hy]
                      refine ⟨?_, ?_⟩
                      · simp only [dfaToTree]; rw [← hc2eq]
                      · rw [DFA.evalFrom_cons]; exact hc2acc
    · cases cs with
      | cons _ _ => simp at hnil
      | nil =>
          have hy : (RawTree.node X ([] : List (RawTree Q T))).yield = [] := by
            simp [RawTree.yield]
          rw [hy]
          exact ⟨rfl, by simpa [DFA.evalFrom_nil] using hacc⟩

/-- `dfaToCFG M` recognizes the exact same language as `M`. -/
theorem dfaToCFG_lang {T Q : Type} [Fintype T] [Fintype Q] (M : DFA T Q) (w : List T) :
    Lang (dfaToCFG M) w ↔ w ∈ M.accepts := by
  constructor
  · rintro ⟨t, rfl⟩
    exact (dfaToCFG_valid_unique M t.tree M.start t.root_eq t.valid).2
  · intro hw
    have hsp := dfaToTree_spec M w M.start
    exact ⟨⟨dfaToTree M M.start w, hsp.1, hsp.2.2 hw⟩, hsp.2.1⟩

/-- Every right-linear grammar `dfaToCFG M` compiled from a DFA is unambiguous. -/
theorem dfaToCFG_unambiguous {T Q : Type} [Fintype T] [Fintype Q] (M : DFA T Q) :
    IsUnambiguous (dfaToCFG M) := by
  intro t₁ t₂ hy
  have h1 := (dfaToCFG_valid_unique M t₁.tree M.start t₁.root_eq t₁.valid).1
  have h2 := (dfaToCFG_valid_unique M t₂.tree M.start t₂.root_eq t₂.valid).1
  apply ParseTree.ext
  rw [h1, h2]
  exact congrArg (dfaToTree M M.start) hy

/-- `Fintype` instance for `Alpha3`. -/
instance : Fintype Alpha3 where
  elems := {.a, .b, .c}
  complete := fun x => by cases x <;> simp

/-- **Every regular language over a finite alphabet is an unambiguous CFL (`REG ⊆ UnambiguousCFL`).** -/
theorem isRegular_imp_isUnambiguousCFL {T : Type} [Fintype T] {L : List T → Prop}
    (hreg : IsRegular L) : IsUnambiguousCFL L := by
  rcases hreg with ⟨Q, hF, hD, M, hML⟩
  refine ⟨Q, hF, hD, dfaToCFG M, dfaToCFG_unambiguous M, ?_⟩
  intro w
  rw [dfaToCFG_lang, hML]

/-- Classic non-regular unambiguous CFL `L_anbn := { a^n b^n | 1 ≤ n }` over `Alpha3`. -/
def L_anbn (w : List Alpha3) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n .a ++ List.replicate n .b

/-- Single-nonterminal grammar `gAnBn` for `L_anbn`: `A → a A b | a b`. -/
def gAnBn : OgdenCFG Unit Alpha3 where
  start := ()
  rules := [
    ((), [.tm .a, .nt (), .tm .b]),
    ((), [.tm .a, .tm .b])
  ]

/-- Canonical parse tree `gAnBnTree n` yielding `a^(n + 1) b^(n + 1)`. -/
def gAnBnTree : ℕ → RawTree Unit Alpha3
  | 0 => .node () [.leaf .a, .leaf .b]
  | n + 1 => .node () [.leaf .a, gAnBnTree n, .leaf .b]

/-- Specification of `gAnBnTree n`. -/
private theorem gAnBnTree_spec (n : ℕ) :
    (gAnBnTree n).rootSym = .nt () ∧
    (gAnBnTree n).Valid gAnBn ∧
    (gAnBnTree n).yield = List.replicate (n + 1) .a ++ List.replicate (n + 1) .b := by
  induction n with
  | zero =>
      refine ⟨rfl, ?_, by simp [gAnBnTree, RawTree.yield]⟩
      simp [gAnBnTree, RawTree.Valid, gAnBn, RawTree.rootSym]
  | succ m ih =>
      refine ⟨rfl, ?_, ?_⟩
      · simp only [gAnBnTree, RawTree.Valid, List.map_cons, List.map_nil]
        rw [ih.1]
        simp only [RawTree.rootSym]
        refine ⟨by simp [gAnBn], ?_⟩
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simp [RawTree.Valid]
        · exact ih.2.1
        · simp [RawTree.Valid]
      · simp only [gAnBnTree, RawTree.yield, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, ih.2.2]
        rw [List.replicate_succ (n := m + 1), List.replicate_succ' (n := m + 1)]
        simp only [List.nil_append, List.cons_append, List.append_assoc]

/-- Every valid `ParseTree gAnBn` equals `gAnBnTree n` for a unique `n`. -/
private theorem gAnBn_valid_eq {t : RawTree Unit Alpha3} (hr : t.rootSym = .nt ())
    (hv : t.Valid gAnBn) : ∃ n : ℕ, t = gAnBnTree n := by
  refine RawTree.ind
    (P := fun t => t.rootSym = .nt () → t.Valid gAnBn → ∃ n : ℕ, t = gAnBnTree n) ?_ ?_ t hr hv
  · intro ch h; simp [RawTree.rootSym] at h
  · intro u cs ih _ hval
    cases u
    simp only [RawTree.Valid, gAnBn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      true_and] at hval
    rcases hval with ⟨hrule, hcs⟩
    rcases hrule with hmap | hmap
    · cases cs with
      | nil => simp at hmap
      | cons c1 r1 =>
          cases r1 with
          | nil => simp at hmap
          | cons c2 r2 =>
              cases r2 with
              | nil => simp at hmap
              | cons c3 r3 =>
                  cases r3 with
                  | cons _ _ => simp at hmap
                  | nil =>
                      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                      cases c1 with
                      | node _ _ => simp [RawTree.rootSym] at hmap
                      | leaf a1 =>
                          cases c3 with
                          | node _ _ => simp [RawTree.rootSym] at hmap
                          | leaf a3 =>
                              simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                              rcases hmap with ⟨rfl, hc2r, rfl⟩
                              have hc2m : c2 ∈ [RawTree.leaf Alpha3.a, c2, RawTree.leaf Alpha3.b] :=
                                by simp
                              rcases ih c2 hc2m hc2r (hcs c2 hc2m) with ⟨n, rfl⟩
                              exact ⟨n + 1, rfl⟩
    · cases cs with
      | nil => simp at hmap
      | cons c1 r1 =>
          cases r1 with
          | nil => simp at hmap
          | cons c2 r2 =>
              cases r2 with
              | cons _ _ => simp at hmap
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                  cases c1 with
                  | node _ _ => simp [RawTree.rootSym] at hmap
                  | leaf a1 =>
                      cases c2 with
                      | node _ _ => simp [RawTree.rootSym] at hmap
                      | leaf a2 =>
                          simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                          rcases hmap with ⟨rfl, rfl⟩
                          exact ⟨0, rfl⟩

/-- `gAnBn` generates `L_anbn`. -/
theorem gAnBn_lang (w : List Alpha3) : Lang gAnBn w ↔ L_anbn w := by
  constructor
  · rintro ⟨t, rfl⟩
    rcases gAnBn_valid_eq t.root_eq t.valid with ⟨n, ht⟩
    exact ⟨n + 1, by omega, by simpa [ParseTree.yield, ht] using (gAnBnTree_spec n).2.2⟩
  · rintro ⟨n, hn, rfl⟩
    let m := n - 1
    have hm : m + 1 = n := by omega
    refine ⟨⟨gAnBnTree m, (gAnBnTree_spec m).1, (gAnBnTree_spec m).2.1⟩, ?_⟩
    simpa [ParseTree.yield, hm] using (gAnBnTree_spec m).2.2

/-- `gAnBn` is unambiguous. -/
theorem gAnBn_unambiguous : IsUnambiguous gAnBn := by
  intro t₁ t₂ hy
  rcases gAnBn_valid_eq t₁.root_eq t₁.valid with ⟨n₁, h1⟩
  rcases gAnBn_valid_eq t₂.root_eq t₂.valid with ⟨n₂, h2⟩
  have hy1 : t₁.yield = List.replicate (n₁ + 1) .a ++ List.replicate (n₁ + 1) .b := by
    simpa [ParseTree.yield, h1] using (gAnBnTree_spec n₁).2.2
  have hy2 : t₂.yield = List.replicate (n₂ + 1) .a ++ List.replicate (n₂ + 1) .b := by
    simpa [ParseTree.yield, h2] using (gAnBnTree_spec n₂).2.2
  rw [hy1, hy2] at hy
  have ha := congrArg (fun w => w.count Alpha3.a) hy
  simp only [List.count_append, List.count_replicate] at ha
  have hn : n₁ = n₂ := by simp at ha; omega
  subst hn
  apply ParseTree.ext
  rw [h1, h2]

/-- `L_anbn` is an unambiguous context-free language. -/
theorem lAnBn_isUnambiguousCFL : IsUnambiguousCFL L_anbn :=
  ⟨Unit, inferInstance, inferInstance, gAnBn, gAnBn_unambiguous, gAnBn_lang⟩

/-- `L_anbn` is not regular (Myhill–Nerode pigeonhole on `a^i`). -/
theorem lAnBn_not_isRegular : ¬ IsRegular L_anbn := by
  rintro ⟨Q, hF, hD, M, hML⟩
  let f : Fin (Fintype.card Q + 1) → Q :=
    fun i => M.evalFrom M.start (List.replicate (i.1 + 1) .a)
  have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hacc_i : List.replicate (i.1 + 1) .a ++ List.replicate (i.1 + 1) .b ∈ M.accepts :=
    (hML _).mpr ⟨i.1 + 1, by omega, rfl⟩
  have hacc_j : List.replicate (j.1 + 1) .a ++ List.replicate (i.1 + 1) .b ∈ M.accepts := by
    change M.evalFrom M.start (List.replicate (j.1 + 1) .a ++ List.replicate (i.1 + 1) .b) ∈
      M.accept
    rw [DFA.evalFrom_of_append]
    change M.evalFrom (f j) (List.replicate (i.1 + 1) .b) ∈ M.accept
    rw [← heq]
    change M.evalFrom (M.evalFrom M.start (List.replicate (i.1 + 1) .a))
      (List.replicate (i.1 + 1) .b) ∈ M.accept
    rw [← DFA.evalFrom_of_append]
    exact hacc_i
  rcases (hML _).mp hacc_j with ⟨m, _, hm⟩
  have ha := congrArg (fun w => w.count Alpha3.a) hm
  have hb := congrArg (fun w => w.count Alpha3.b) hm
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte] at ha hb
  have hba : (Alpha3.b == Alpha3.a) = false := rfl
  have hab : (Alpha3.a == Alpha3.b) = false := rfl
  simp only [hba, hab, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] at ha hb
  exact hne (Fin.ext (by omega))

/-- **Flagship Theorem 2 (`ogden68_unambiguous_strictly_below_cfl`):**
Unconditional strict hierarchy `REG ⊊ UnambiguousCFL ⊊ CFL`, together with non-closure of
`UnambiguousCFL` under union (`L_1, L_2 ∈ UnambiguousCFL`, `L_1 ∪ L_2 = L_amb ∉ UnambiguousCFL`). -/
theorem ogden68_unambiguous_strictly_below_cfl :
    ((∀ L : List Alpha3 → Prop, IsRegular L → IsUnambiguousCFL L) ∧
      ∃ L : List Alpha3 → Prop, IsUnambiguousCFL L ∧ ¬ IsRegular L) ∧
    ((∀ L : List Alpha3 → Prop, IsUnambiguousCFL L → IsCFL L) ∧
      ∃ L : List Alpha3 → Prop, IsCFL L ∧ ¬ IsUnambiguousCFL L) ∧
    (∃ L₁ L₂ : List Alpha3 → Prop,
      IsUnambiguousCFL L₁ ∧ IsUnambiguousCFL L₂ ∧
      ¬ IsUnambiguousCFL (fun w => L₁ w ∨ L₂ w)) := by
  refine ⟨⟨fun _ h => isRegular_imp_isUnambiguousCFL h, ⟨L_anbn, lAnBn_isUnambiguousCFL,
    lAnBn_not_isRegular⟩⟩,
    ⟨fun _ h => h.isCFL, ⟨L_amb, lAmb_isCFL,
      ogden68_lAmb_inherently_ambiguous.not_isUnambiguousCFL⟩⟩,
    ⟨L_1, L_2, l1_isUnambiguousCFL, l2_isUnambiguousCFL, ?_⟩⟩
  intro hU
  rcases hU with ⟨N, hF, hD, G, hUnamb, hLang⟩
  have hLangAmb : ∀ w, Lang G w ↔ L_amb w := fun w => by
    rw [hLang w, lAmb_iff_union]
  exact ogden68_lAmb_inherently_ambiguous.not_isUnambiguousCFL ⟨N, hF, hD, G, hUnamb, hLangAmb⟩

/-! ## Section 4: Flagship Theorem 3 — Sharpness and Kernel-Checked Witnesses -/

/-- Concrete left-branch (`L_1`) parse tree for `"aabbcc"` in `gAmb`. -/
def witness_aabbcc_tree1 : ParseTree gAmb where
  tree := .node .S [(RawTree.node NT1.S [g1TreeA 1, g1TreeC 1]).mapNT NTAmb.left]
  root_eq := rfl
  valid := by
    have ht1 : (RawTree.node NT1.S [g1TreeA 1, g1TreeC 1]).Valid g1 := by
      simp only [RawTree.Valid, List.map_cons, List.map_nil, (g1TreeA_spec 1).1, (g1TreeC_spec 1).1]
      refine ⟨by simp [g1], ?_⟩
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact (g1TreeA_spec 1).2.1
      · exact (g1TreeC_spec 1).2.1
    simp only [RawTree.Valid, List.map_cons, List.map_nil, RawTree.mapNT_rootSym]
    refine ⟨by simp [gAmb, RawTree.rootSym, Sym.mapNT], ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact lift_g1_valid ht1

/-- Concrete right-branch (`L_2`) parse tree for `"aabbcc"` in `gAmb`. -/
def witness_aabbcc_tree2 : ParseTree gAmb where
  tree := .node .S [(RawTree.node NT2.S [g2TreeA 1, g2TreeB 1]).mapNT NTAmb.right]
  root_eq := rfl
  valid := by
    have ht2 : (RawTree.node NT2.S [g2TreeA 1, g2TreeB 1]).Valid g2 := by
      simp only [RawTree.Valid, List.map_cons, List.map_nil, (g2TreeA_spec 1).1, (g2TreeB_spec 1).1]
      refine ⟨by simp [g2], ?_⟩
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact (g2TreeA_spec 1).2.1
      · exact (g2TreeB_spec 1).2.1
    simp only [RawTree.Valid, List.map_cons, List.map_nil, RawTree.mapNT_rootSym]
    refine ⟨by simp [gAmb, RawTree.rootSym, Sym.mapNT], ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact lift_g2_valid ht2

/-- Both concrete parse trees yield `[.a, .a, .b, .b, .c, .c]` and are distinct in `gAmb`. -/
theorem witness_aabbcc_ambiguous :
    witness_aabbcc_tree1.yield = [.a, .a, .b, .b, .c, .c] ∧
    witness_aabbcc_tree2.yield = [.a, .a, .b, .b, .c, .c] ∧
    witness_aabbcc_tree1 ≠ witness_aabbcc_tree2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [witness_aabbcc_tree1, ParseTree.yield, RawTree.yield, RawTree.mapNT_yield,
      g1TreeA, g1TreeC]
  · simp [witness_aabbcc_tree2, ParseTree.yield, RawTree.yield, RawTree.mapNT_yield,
      g2TreeA, g2TreeB]
  · intro h
    have ht := congrArg ParseTree.tree h
    simp [witness_aabbcc_tree1, witness_aabbcc_tree2, RawTree.mapNT] at ht

/-- Concrete unique parse tree for `"aabb"` in `gAnBn`. -/
def witness_aabb_tree : ParseTree gAnBn where
  tree := gAnBnTree 1
  root_eq := (gAnBnTree_spec 1).1
  valid := (gAnBnTree_spec 1).2.1

/-- Kernel-checked unique parse verification for `"aabb"` in `gAnBn`. -/
theorem witness_aabb_unique :
    witness_aabb_tree.yield = [.a, .a, .b, .b] ∧
    ∀ t : ParseTree gAnBn, t.yield = [.a, .a, .b, .b] → t = witness_aabb_tree := by
  have hy : witness_aabb_tree.yield = [.a, .a, .b, .b] := by
    simp [witness_aabb_tree, ParseTree.yield, gAnBnTree, RawTree.yield]
  exact ⟨hy, fun t ht => gAnBn_unambiguous t witness_aabb_tree (ht.trans hy.symm)⟩

/-- **Flagship Theorem 3 (`ogden68_sharpness_and_witnesses`):**
Bundles the strict separation of Ogden's Lemma over classical Bar-Hillel pumping (`L_pump`) with
the kernel-verified ambiguity witness on `"aabbcc"` in `gAmb` and unique parse witness on `"aabb"`
in `gAnBn`. -/
theorem ogden68_sharpness_and_witnesses :
    (SatisfiesBarHillel L_pump 2 ∧ (∀ p, ¬ SatisfiesOgden L_pump p) ∧ ¬ IsCFL L_pump) ∧
    (witness_aabbcc_tree1.yield = [.a, .a, .b, .b, .c, .c] ∧
     witness_aabbcc_tree2.yield = [.a, .a, .b, .b, .c, .c] ∧
     witness_aabbcc_tree1 ≠ witness_aabbcc_tree2) ∧
    (witness_aabb_tree.yield = [.a, .a, .b, .b] ∧
     ∀ t : ParseTree gAnBn, t.yield = [.a, .a, .b, .b] → t = witness_aabb_tree) :=
  ⟨⟨lPump_satisfiesBarHillel, not_satisfiesOgden_lPump, not_isCFL_lPump⟩,
   witness_aabbcc_ambiguous, witness_aabb_unique⟩

end PNP.Ogden68
