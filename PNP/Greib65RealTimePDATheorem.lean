/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Greib65GreibachTransformCore

/-!
# Greibach's Normal-Form Theorem, Real-Time Empty-Stack PDAs, and Sharpness Witnesses

This module proves the three flagship theorems of Greibach (1965):

- S. A. Greibach, *"A New Normal-Form Theorem for Context-Free Phrase Structure Grammars"*,
  *Journal of the ACM* **12**(1):42–52 (January 1965), `doi:10.1145/321250.321254`.

## Main Theorems

1. **Flagship Theorem 1 (`greib65_greibach_normal_form`):** Every context-free grammar `G`
   transforms constructively into an equivalent Greibach Normal Form grammar `toGNF G`
   generating `lang G \ {[]}` in which **every** leftmost derivation of any terminal word `w`
   has length **exact `|w|`** (`gnf_derivation_length_eq_word_length`), yielding a direct
   `|w|`-step depth-bounded decision procedure `decideGNFMem` for CFL membership, together
   with the strict `2`-GNF companion `toGNF2 G` (`|α| ≤ 2`).
2. **Flagship Theorem 2 (`greib65_realtime_epfree_pda_equiv`):** Defines real-time
   (`ε`-move-free) single-state empty-stack pushdown automata (`RealTimePDA Γ T`), which
   consume **exactly one** input symbol per transition and accept on exhausted input and
   empty stack. Proves exact bidirectional language equivalence
   `L ∈ CFL \ {ε} ↔ L` is accepted by a `RealTimePDA` via explicit compilers
   `gnfToRealTimePDA` and `realTimePDAToGNF`, with every accepting run taking **exact `|w|`**
   steps (`pda_accept_length_eq`).
3. **Flagship Theorem 3 (`greib65_sharpness_and_concrete_witnesses`):**
   - **Sharpness contrast (`left_rec_causes_unbounded_deriv_without_gnf`):** Exhibits an
     explicit unit-loop grammar (`S → S | a`) with arbitrarily long leftmost derivations of a
     single-letter word, and an `ε`-free, unit-free left-recursive grammar (`S → S a | a`)
     with arbitrarily long non-terminal-emitting leftmost derivation prefixes, contrasted
     against GNF's exact `|w|`-step bound.
   - **Concrete kernel-verified witnesses:** Verified `toGNF` and `RealTimePDA` executions
     (via kernel-checked `decide`) on `{ a^n b^n | n ≥ 1 }`, classic left-recursive arithmetic
     expressions `E → E + T | T, T → a`, and nonempty Dyck-1 balanced parentheses
     `S → ( S ) | ( ) | S S`.
-/

namespace PNP.Greib65RealTimePDATheorem

open PNP.Greib65CFGAndLeftRecCore
open PNP.Greib65GreibachTransformCore

/-! ## Section 1: Exact `|w|`-Step Derivation Bound and Computable GNF Decision Procedure -/

/-- In a Greibach Normal Form grammar, every derivation tree from a purely nonterminal string
`α.map Sym.nt` to `w` has step count equal to `w.length` and stack size at most `w.length`. -/
theorem gnf_yieldsN_length_and_stack {N T : Type} {G : GreibCFG N T} (hgnf : IsGNF G) :
    ∀ {k : Nat} {α : List N} {w : List T},
      YieldsN G k (α.map Sym.nt) w → k = w.length ∧ α.length ≤ w.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro α w h
      cases α with
      | nil =>
          rcases yieldsN_nil_iff.mp h with ⟨rfl, rfl⟩
          exact ⟨rfl, Nat.zero_le 0⟩
      | cons A α' =>
          obtain ⟨r, k₁, k₂, w₁, w₂, hr, _, rfl, rfl, h₁, h₂⟩ := yieldsN_cons_nt_iff.mp h
          obtain ⟨a, β, hβ⟩ := hgnf r hr
          rw [hβ] at h₁
          obtain ⟨w₁', rfl, h₁'⟩ := yieldsN_cons_tm_iff.mp h₁
          obtain ⟨hk₁, _⟩ := ih k₁ (by omega) h₁'
          obtain ⟨hk₂, hlen₂⟩ := ih k₂ (by omega) h₂
          constructor
          · simp only [List.cons_append, List.length_cons, List.length_append]
            omega
          · simp only [List.length_cons, List.cons_append, List.length_append]
            omega

/-- **Exact `|w|`-Step Theorem (Greibach 1965):** In any GNF grammar, every leftmost derivation
of a terminal word `w` from `[Sym.nt G.start]` takes **exact length `|w|`** steps. -/
theorem gnf_derivation_length_eq_word_length {N T : Type} {G : GreibCFG N T} (hgnf : IsGNF G)
    {k : Nat} {w : List T} (h : LeftDerivesN G k [Sym.nt G.start] (w.map Sym.tm)) :
    k = w.length := by
  have hy : YieldsN G k ([G.start].map Sym.nt) w := leftDerivesN_iff_yieldsN.mp h
  exact (gnf_yieldsN_length_and_stack hgnf hy).1

/-- Exact `|w|`-step theorem for unrestricted derivations in a GNF grammar. -/
theorem gnf_general_derivation_length_eq_word_length {N T : Type} {G : GreibCFG N T}
    (hgnf : IsGNF G) {k : Nat} {w : List T}
    (h : DerivesN G k [Sym.nt G.start] (w.map Sym.tm)) :
    k = w.length :=
  gnf_derivation_length_eq_word_length hgnf (derivesN_iff_leftDerivesN.mp h)

/-- Computable `|w|`-step depth-bounded decision procedure for a GNF grammar starting from
nonterminal stack `α : List N` and remaining input `w : List T`. Recurses structurally on `w`,
consuming one terminal per step and pruning branches whose stack exceeds remaining input. -/
def gnfAcceptsStack {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) : List N → List T → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | A :: rest, a :: w =>
      G.rules.any fun r =>
        if r.lhs = A then
          match r.rhs with
          | Sym.tm b :: tail =>
              if b = a then
                match extractNTs tail with
                | some β =>
                    if β.length + rest.length ≤ w.length then
                      gnfAcceptsStack G (β ++ rest) w
                    else false
                | none => false
              else false
          | _ => false
        else false

/-- `gnfAcceptsStack G α w = true` iff `α.map Sym.nt` derives `w` in a GNF grammar `G`. -/
theorem gnfAcceptsStack_eq_true_iff {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : GreibCFG N T} (hgnf : IsGNF G) :
    ∀ (w : List T) (α : List N),
      gnfAcceptsStack G α w = true ↔ Yields G (α.map Sym.nt) w := by
  intro w
  induction w with
  | nil =>
      intro α
      cases α with
      | nil =>
          simp only [gnfAcceptsStack, List.map_nil, true_iff]
          exact ⟨0, .nil⟩
      | cons A α' =>
          simp only [gnfAcceptsStack, Bool.false_eq_true, false_iff]
          rintro ⟨k, hk⟩
          have hle := (gnf_yieldsN_length_and_stack hgnf hk).2
          simp at hle
  | cons a w ih =>
      intro α
      cases α with
      | nil =>
          simp only [gnfAcceptsStack, Bool.false_eq_true, false_iff]
          rintro ⟨k, hk⟩
          rcases yieldsN_nil_iff.mp hk with ⟨_, hnil⟩
          cases hnil
      | cons A rest =>
          simp only [gnfAcceptsStack, List.any_eq_true]
          constructor
          · rintro ⟨r, hr, hmatch⟩
            split_ifs at hmatch with hlhs
            cases hrhs : r.rhs with
            | nil => rw [hrhs] at hmatch; simp at hmatch
            | cons s tail =>
                rw [hrhs] at hmatch
                cases s with
                | nt _ => simp at hmatch
                | tm b =>
                    dsimp only at hmatch
                    split_ifs at hmatch with hba
                    · subst hba
                      cases hext : extractNTs tail with
                      | none => rw [hext] at hmatch; simp at hmatch
                      | some β =>
                          rw [hext] at hmatch
                          dsimp only at hmatch
                          split_ifs at hmatch with hlen
                          obtain ⟨k', hk'⟩ := (ih (β ++ rest)).mp hmatch
                          have htail : tail = β.map Sym.nt :=
                            (extractNTs_eq_some_iff tail β).mp hext
                          rw [List.map_append] at hk'
                          obtain ⟨k₁, k₂, w₁, w₂, _, hw, h₁, h₂⟩ := yieldsN_append_iff.mp hk'
                          have hr_yields : YieldsN G k₁ r.rhs (b :: w₁) := by
                            rw [hrhs, htail]
                            exact .cons_tm b h₁
                          refine ⟨k₁ + k₂ + 1, ?_⟩
                          rw [hw, List.map_cons]
                          rw [← hlhs]
                          exact .cons_nt hr hr_yields h₂
          · rintro ⟨k, hk⟩
            obtain ⟨r, k₁, k₂, w₁, w₂, hr, hlhs, _, hw, h₁, h₂⟩ := yieldsN_cons_nt_iff.mp hk
            obtain ⟨b, β, hβ⟩ := hgnf r hr
            rw [hβ] at h₁
            obtain ⟨w₁', rfl, h₁'⟩ := yieldsN_cons_tm_iff.mp h₁
            simp only [List.cons_append, List.cons.injEq] at hw
            obtain ⟨hba, hw'⟩ := hw
            subst hba
            have hcomb : YieldsN G (k₁ + k₂) ((β ++ rest).map Sym.nt) w := by
              rw [List.map_append, hw']
              exact h₁'.append h₂
            have hlen : β.length + rest.length ≤ w.length := by
              have h := (gnf_yieldsN_length_and_stack hgnf hcomb).2
              simpa [List.length_append] using h
            refine ⟨r, hr, ?_⟩
            simp only [hlhs, hβ, extractNTs_map_nt, hlen, ↓reduceIte]
            exact (ih (β ++ rest)).mpr ⟨k₁ + k₂, hcomb⟩

/-- Computable `|w|`-step membership decider for a GNF grammar `G`. -/
def decideGNFMem {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) (w : List T) : Bool :=
  gnfAcceptsStack G [G.start] w

/-- Exact correctness of `decideGNFMem`: for any GNF grammar `G`, `decideGNFMem G w = true`
iff `w ∈ lang G`. -/
theorem decideGNFMem_iff {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : GreibCFG N T} (hgnf : IsGNF G) (w : List T) :
    decideGNFMem G w = true ↔ w ∈ lang G := by
  rw [decideGNFMem, gnfAcceptsStack_eq_true_iff hgnf, mem_lang_iff_yields]
  rfl

/-- Computable CFL nonempty-word membership decider for any CFG `G` via `toGNF G`. -/
def decideCFGNonemptyMem {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) (w : List T) : Bool :=
  decideGNFMem (toGNF G) w

/-- Exact correctness of `decideCFGNonemptyMem`: decides `w ∈ lang G \ {[]}` for any CFG `G`. -/
theorem decideCFGNonemptyMem_iff {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) (w : List T) :
    decideCFGNonemptyMem G w = true ↔ w ∈ lang G \ {[]} := by
  rw [decideCFGNonemptyMem, decideGNFMem_iff (greib65_toGNF_isGNF G), greib65_toGNF_lang_eq]

/-- **Flagship Theorem 1 (`greib65_greibach_normal_form`, Greibach 1965):**
Every context-free grammar `G` has an explicit Greibach Normal Form grammar `toGNF G`
generating `lang G \ {[]}` such that every leftmost derivation of `w` takes exact length
`|w|`, yielding a computable `|w|`-step membership decider, together with the strict
`2`-GNF companion `toGNF2 G` (`|α| ≤ 2`). -/
theorem greib65_greibach_normal_form {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) :
    IsGNF (toGNF G) ∧
    lang (toGNF G) = lang G \ {[]} ∧
    (∀ (k : Nat) (w : List T),
      LeftDerivesN (toGNF G) k [Sym.nt (toGNF G).start] (w.map Sym.tm) → k = w.length) ∧
    (∀ w : List T, decideGNFMem (toGNF G) w = true ↔ w ∈ lang G \ {[]}) ∧
    (IsGNF2 (toGNF2 G) ∧ lang (toGNF2 G) = lang G \ {[]}) :=
  ⟨greib65_toGNF_isGNF G,
   greib65_toGNF_lang_eq G,
   fun _ _ h => gnf_derivation_length_eq_word_length (greib65_toGNF_isGNF G) h,
   decideCFGNonemptyMem_iff G,
   ⟨greib65_toGNF2_isGNF2 G, greib65_toGNF2_lang_eq G⟩⟩

/-! ## Section 2: Real-Time (`ε`-Move-Free) Single-State Empty-Stack Pushdown Automata -/

/-- A real-time (`ε`-move-free) single-state empty-stack pushdown automaton over stack alphabet
`Γ` and input alphabet `T`. Each transition `(X, a, β)` pops `X` from the stack, consumes
**exactly one** input symbol `a`, and pushes `β` onto the stack (zero `ε`-moves). -/
structure RealTimePDA (Γ T : Type) where
  -- Initial stack symbol (initial stack is `[start]`).
  start : Γ
  -- Finite list of transitions `(topOfStack, inputSymbol, pushString)`.
  transitions : List (Γ × T × List Γ)
  deriving Repr

/-- Lists all push strings `β` enabled when reading input `a` with top-of-stack `X`. -/
def RealTimePDA.trans {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) (X : Γ) (a : T) : List (List Γ) :=
  M.transitions.filterMap fun t =>
    if t.1 = X ∧ t.2.1 = a then some t.2.2 else none

/-- Membership characterization for `M.trans X a`. -/
theorem RealTimePDA.mem_trans_iff {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    {M : RealTimePDA Γ T} {X : Γ} {a : T} {β : List Γ} :
    β ∈ M.trans X a ↔ (X, a, β) ∈ M.transitions := by
  simp only [RealTimePDA.trans, List.mem_filterMap]
  constructor
  · rintro ⟨⟨Y, b, γ⟩, hmem, h⟩
    dsimp only at h
    split_ifs at h with hcond
    obtain ⟨rfl, rfl⟩ := hcond
    simp only [Option.some.injEq] at h
    subst h
    exact hmem
  · intro hmem
    exact ⟨(X, a, β), hmem, by simp⟩

/-- Single real-time PDA transition step: consumes exactly one input symbol `a` and replaces
top-of-stack `X` by `β`. -/
def PDAStep {Γ T : Type} (M : RealTimePDA Γ T) (c₁ c₂ : List Γ × List T) : Prop :=
  ∃ (X : Γ) (rest : List Γ) (a : T) (w : List T) (β : List Γ),
    c₁ = (X :: rest, a :: w) ∧ c₂ = (β ++ rest, w) ∧ (X, a, β) ∈ M.transitions

/-- Exact `k`-step run of a real-time PDA between configurations `(stack, remainingInput)`. -/
inductive PDARunN {Γ T : Type} (M : RealTimePDA Γ T) :
    Nat → List Γ × List T → List Γ × List T → Prop where
  -- Zero-step reflexive run.
  | zero (c : List Γ × List T) : PDARunN M 0 c c
  -- Prepending one real-time transition step.
  | step {k : Nat} {c₁ c₂ c₃ : List Γ × List T} :
      PDAStep M c₁ c₂ → PDARunN M k c₂ c₃ → PDARunN M (k + 1) c₁ c₃

/-- Transitivity of `PDARunN`, adding step counts. -/
theorem PDARunN.trans {Γ T : Type} {M : RealTimePDA Γ T}
    {k₁ k₂ : Nat} {c₁ c₂ c₃ : List Γ × List T}
    (h₁ : PDARunN M k₁ c₁ c₂) (h₂ : PDARunN M k₂ c₂ c₃) :
    PDARunN M (k₁ + k₂) c₁ c₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hs _ ih =>
      rw [Nat.add_right_comm]
      exact .step hs (ih h₂)

/-- Appending a stack bottom `bot` and an input suffix `v` preserves `PDAStep`. -/
theorem PDAStep.frame {Γ T : Type} {M : RealTimePDA Γ T}
    {γ₁ γ₂ : List Γ} {w₁ w₂ : List T} (h : PDAStep M (γ₁, w₁) (γ₂, w₂))
    (bot : List Γ) (v : List T) :
    PDAStep M (γ₁ ++ bot, w₁ ++ v) (γ₂ ++ bot, w₂ ++ v) := by
  obtain ⟨X, rest, a, w, β, hc₁, hc₂, ht⟩ := h
  injection hc₁ with hγ₁ hw₁
  injection hc₂ with hγ₂ hw₂
  subst hγ₁ hw₁ hγ₂ hw₂
  exact ⟨X, rest ++ bot, a, w₂ ++ v, β, rfl, by simp [List.append_assoc], ht⟩

/-- Appending a stack bottom `bot` and an input suffix `v` preserves `PDARunN`. -/
theorem PDARunN.frame {Γ T : Type} {M : RealTimePDA Γ T}
    {k : Nat} {γ₁ γ₂ : List Γ} {w₁ w₂ : List T}
    (h : PDARunN M k (γ₁, w₁) (γ₂, w₂)) (bot : List Γ) (v : List T) :
    PDARunN M k (γ₁ ++ bot, w₁ ++ v) (γ₂ ++ bot, w₂ ++ v) := by
  generalize hc₁ : (γ₁, w₁) = c₁ at h
  generalize hc₂ : (γ₂, w₂) = c₂ at h
  induction h generalizing γ₁ w₁ γ₂ w₂ with
  | zero c =>
      subst hc₁
      injection hc₂ with hγ hw
      subst hγ hw
      exact .zero _
  | step hs _ ih =>
      subst hc₁ hc₂
      rename_i c_mid _
      rcases c_mid with ⟨γm, wm⟩
      exact .step (hs.frame bot v) (ih rfl rfl)

/-- Every real-time PDA step consumes exactly one input symbol, so a `k`-step run reduces the
input length by exactly `k`. -/
theorem pdaRunN_input_length {Γ T : Type} {M : RealTimePDA Γ T}
    {k : Nat} {γ₁ γ₂ : List Γ} {w₁ w₂ : List T}
    (h : PDARunN M k (γ₁, w₁) (γ₂, w₂)) : w₁.length = k + w₂.length := by
  generalize hc₁ : (γ₁, w₁) = c₁ at h
  generalize hc₂ : (γ₂, w₂) = c₂ at h
  induction h generalizing γ₁ w₁ γ₂ w₂ with
  | zero c =>
      subst hc₁
      injection hc₂ with _ hw
      subst hw
      simp
  | step hs _ ih =>
      subst hc₁ hc₂
      obtain ⟨X, rest, a, w, β, h1, h2, _⟩ := hs
      injection h1 with _ hw₁
      subst hw₁
      rcases h2 with rfl
      have hih := ih rfl rfl
      simp only [List.length_cons]
      omega

/-- Language accepted by `M : RealTimePDA Γ T` by empty stack on exhausted input. -/
def pdaLang {Γ T : Type} (M : RealTimePDA Γ T) : Set (List T) :=
  { w | ∃ k, PDARunN M k ([M.start], w) ([], []) }

/-- Every accepting run of a `RealTimePDA` on input `w` takes **exact length `|w|`** steps. -/
theorem pda_accept_length_eq {Γ T : Type} {M : RealTimePDA Γ T} {k : Nat} {w : List T}
    (h : PDARunN M k ([M.start], w) ([], [])) : k = w.length := by
  have hlen := pdaRunN_input_length h
  simp at hlen
  exact hlen.symm

/-- Every `RealTimePDA` run reaching empty stack `([], [])` starts with stack length `≤ |w|`. -/
theorem pdaRunN_empty_stack_le {Γ T : Type} {M : RealTimePDA Γ T}
    {k : Nat} {γ : List Γ} {w : List T}
    (h : PDARunN M k (γ, w) ([], [])) : γ.length ≤ w.length := by
  generalize hc₁ : (γ, w) = c₁ at h
  generalize hc₂ : (([] : List Γ), ([] : List T)) = c₂ at h
  induction h generalizing γ w with
  | zero c =>
      subst hc₁
      injection hc₂ with hγ hw
      subst hγ hw
      exact Nat.zero_le 0
  | step hs _ ih =>
      subst hc₁ hc₂
      obtain ⟨X, rest, a, w', β, h1, h2, _⟩ := hs
      injection h1 with hγ hw
      subst hγ hw
      rcases h2 with rfl
      have hih := ih rfl rfl
      simp only [List.length_append] at hih
      simp only [List.length_cons]
      omega

/-- Executable real-time PDA recognizer starting from stack `γ` and input `w`. Recurses
structurally on `w`, consuming one input symbol per call. -/
def pdaAcceptsStack {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) : List Γ → List T → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | X :: rest, a :: w =>
      (M.trans X a).any fun β =>
        if β.length + rest.length ≤ w.length then
          pdaAcceptsStack M (β ++ rest) w
        else false

/-- `pdaAcceptsStack M γ w = true` iff `(γ, w)` reaches `([], [])` in `M`. -/
theorem pdaAcceptsStack_eq_true_iff {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) :
    ∀ (w : List T) (γ : List Γ),
      pdaAcceptsStack M γ w = true ↔ ∃ k, PDARunN M k (γ, w) ([], []) := by
  intro w
  induction w with
  | nil =>
      intro γ
      cases γ with
      | nil =>
          simp only [pdaAcceptsStack, true_iff]
          exact ⟨0, .zero _⟩
      | cons X rest =>
          simp only [pdaAcceptsStack, Bool.false_eq_true, false_iff]
          rintro ⟨k, hk⟩
          have hle := pdaRunN_empty_stack_le hk
          simp at hle
  | cons a w ih =>
      intro γ
      cases γ with
      | nil =>
          simp only [pdaAcceptsStack, Bool.false_eq_true, false_iff]
          rintro ⟨k, hk⟩
          cases hk with
          | step hs _ =>
              obtain ⟨_, _, _, _, _, h1, _, _⟩ := hs
              cases h1
      | cons X rest =>
          simp only [pdaAcceptsStack, List.any_eq_true, RealTimePDA.mem_trans_iff]
          constructor
          · rintro ⟨β, hmem, hstep⟩
            split_ifs at hstep with hlen
            obtain ⟨k, hk⟩ := (ih (β ++ rest)).mp hstep
            exact ⟨k + 1, .step ⟨X, rest, a, w, β, rfl, rfl, hmem⟩ hk⟩
          · rintro ⟨k, hk⟩
            cases hk with
            | step hs hrest =>
                obtain ⟨X', rest', a', w', β, h1, h2, hmem⟩ := hs
                injection h1 with hγ hw
                injection hγ with hX hrest'
                injection hw with ha hw'
                subst hX hrest' ha hw'
                rcases h2 with rfl
                have hlen : β.length + rest.length ≤ w.length := by
                  have h := pdaRunN_empty_stack_le hrest
                  simpa [List.length_append] using h
                refine ⟨β, hmem, ?_⟩
                simp only [hlen, ↓reduceIte]
                exact (ih (β ++ rest)).mpr ⟨_, hrest⟩

/-- Executable membership decider for a real-time PDA `M`. -/
def decidePDAMem {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) (w : List T) : Bool :=
  pdaAcceptsStack M [M.start] w

/-- Exact correctness of `decidePDAMem`: `decidePDAMem M w = true ↔ w ∈ pdaLang M`. -/
theorem decidePDAMem_iff {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) (w : List T) :
    decidePDAMem M w = true ↔ w ∈ pdaLang M :=
  pdaAcceptsStack_eq_true_iff M w [M.start]

/-! ### Exact Compilers Between GNF Grammars and Real-Time PDAs -/

/-- Compiles any GNF grammar `G` into a real-time single-state empty-stack PDA. Each GNF
rule `A → a α` becomes transition `(A, a, α)`. -/
def gnfToRealTimePDA {N T : Type} (G : GreibCFG N T) : RealTimePDA N T where
  start := G.start
  transitions := G.rules.filterMap fun r =>
    match r.rhs with
    | Sym.tm a :: tail => (extractNTs tail).map fun β => (r.lhs, a, β)
    | _ => none

/-- Exact transition membership for `gnfToRealTimePDA G`. -/
theorem mem_gnfToRealTimePDA_transitions_iff {N T : Type} {G : GreibCFG N T}
    {A : N} {a : T} {β : List N} :
    (A, a, β) ∈ (gnfToRealTimePDA G).transitions ↔
      Rule.mk A (Sym.tm a :: β.map Sym.nt) ∈ G.rules := by
  simp only [gnfToRealTimePDA, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    cases r with
    | mk lhs rhs =>
        cases rhs with
        | nil => simp at h
        | cons s tail =>
            cases s with
            | nt _ => simp at h
            | tm b =>
                dsimp only at h
                cases hext : extractNTs tail with
                | none => rw [hext] at h; simp at h
                | some γ =>
                    rw [hext] at h
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl, rfl⟩ := h
                    have htail := (extractNTs_eq_some_iff tail γ).mp hext
                    rw [htail] at hr
                    exact hr
  · intro hr
    exact ⟨Rule.mk A (Sym.tm a :: β.map Sym.nt), hr, by simp⟩

/-- Exact step-for-step correspondence between `YieldsN G` and `PDARunN (gnfToRealTimePDA G)`
for any GNF grammar `G`. -/
theorem pdaRunN_gnfToRealTimePDA_iff {N T : Type} {G : GreibCFG N T} (hgnf : IsGNF G) :
    ∀ (k : Nat) (α : List N) (w : List T),
      PDARunN (gnfToRealTimePDA G) k (α, w) ([], []) ↔ YieldsN G k (α.map Sym.nt) w := by
  intro k
  induction k with
  | zero =>
      intro α w
      constructor
      · intro h
        cases h
        exact .nil
      · intro h
        cases α with
        | nil =>
            rcases yieldsN_nil_iff.mp h with ⟨_, rfl⟩
            exact .zero _
        | cons A α' =>
            obtain ⟨_, _, _, _, _, _, _, hk, _, _, _⟩ := yieldsN_cons_nt_iff.mp h
            omega
  | succ k ih =>
      intro α w
      constructor
      · intro h
        cases h with
        | step hs hrest =>
            obtain ⟨X, rest, a, w', β, h1, h2, hmem⟩ := hs
            injection h1 with hα hw
            subst hα hw
            rcases h2 with rfl
            have hr : Rule.mk X (Sym.tm a :: β.map Sym.nt) ∈ G.rules :=
              mem_gnfToRealTimePDA_transitions_iff.mp hmem
            have hy := (ih (β ++ rest) w').mp hrest
            rw [List.map_append] at hy
            obtain ⟨k₁, k₂, w₁, w₂, hk, hw', h₁, h₂⟩ := yieldsN_append_iff.mp hy
            have hk_eq : k₁ + k₂ + 1 = k + 1 := by omega
            rw [← hk_eq, hw', List.map_cons]
            exact .cons_nt hr (.cons_tm a h₁) h₂
      · intro h
        cases α with
        | nil =>
            rcases yieldsN_nil_iff.mp h with ⟨hk, _⟩
            omega
        | cons X rest =>
            obtain ⟨r, k₁, k₂, w₁, w₂, hr, hlhs, hk, hw, h₁, h₂⟩ := yieldsN_cons_nt_iff.mp h
            obtain ⟨a, β, hβ⟩ := hgnf r hr
            rw [hβ] at h₁
            obtain ⟨w₁', rfl, h₁'⟩ := yieldsN_cons_tm_iff.mp h₁
            have hr' : Rule.mk X (Sym.tm a :: β.map Sym.nt) ∈ G.rules := by
              cases r; dsimp only at hlhs hβ; subst hlhs hβ; exact hr
            have hmem : (X, a, β) ∈ (gnfToRealTimePDA G).transitions :=
              mem_gnfToRealTimePDA_transitions_iff.mpr hr'
            have hcomb : YieldsN G k ((β ++ rest).map Sym.nt) (w₁' ++ w₂) := by
              have hk' : k₁ + k₂ = k := by omega
              rw [← hk', List.map_append]
              exact h₁'.append h₂
            have hrest := (ih (β ++ rest) (w₁' ++ w₂)).mpr hcomb
            rw [hw]
            exact .step ⟨X, rest, a, w₁' ++ w₂, β, rfl, rfl, hmem⟩ hrest

/-- Exact language preservation for `gnfToRealTimePDA`: for any GNF grammar `G`,
`pdaLang (gnfToRealTimePDA G) = lang G`. -/
theorem lang_gnfToRealTimePDA {N T : Type} {G : GreibCFG N T} (hgnf : IsGNF G) :
    pdaLang (gnfToRealTimePDA G) = lang G := by
  ext w
  rw [mem_lang_iff_yields]
  exact exists_congr fun k => pdaRunN_gnfToRealTimePDA_iff hgnf k [G.start] w

/-- Decompiles any real-time single-state empty-stack PDA `M` into a GNF grammar. Each
transition `(X, a, β)` becomes GNF production `X → a β`. -/
def realTimePDAToGNF {Γ T : Type} (M : RealTimePDA Γ T) : GreibCFG Γ T where
  start := M.start
  rules := M.transitions.map fun t => Rule.mk t.1 (Sym.tm t.2.1 :: t.2.2.map Sym.nt)

/-- `realTimePDAToGNF M` is always in Greibach Normal Form. -/
theorem realTimePDAToGNF_isGNF {Γ T : Type} (M : RealTimePDA Γ T) :
    IsGNF (realTimePDAToGNF M) := by
  intro r hr
  obtain ⟨⟨X, a, β⟩, _, rfl⟩ := List.mem_map.mp hr
  exact ⟨a, β, rfl⟩

/-- `gnfToRealTimePDA (realTimePDAToGNF M)` has the exact same transitions as `M`. -/
theorem mem_gnfToRealTimePDA_realTimePDAToGNF_iff {Γ T : Type} (M : RealTimePDA Γ T)
    {X : Γ} {a : T} {β : List Γ} :
    (X, a, β) ∈ (gnfToRealTimePDA (realTimePDAToGNF M)).transitions ↔
      (X, a, β) ∈ M.transitions := by
  rw [mem_gnfToRealTimePDA_transitions_iff]
  simp only [realTimePDAToGNF, List.mem_map]
  constructor
  · rintro ⟨⟨Y, b, γ⟩, hmem, heq⟩
    injection heq with hY hrhs
    injection hrhs with hb hγ
    have ha : b = a := Sym.tm.inj hb
    have hβ : γ = β := List.map_injective_iff.mpr (fun _ _ h => Sym.nt.inj h) hγ
    subst hY ha hβ
    exact hmem
  · intro hmem
    exact ⟨(X, a, β), hmem, rfl⟩

/-- Exact step-for-step correspondence between `PDARunN M` and `YieldsN (realTimePDAToGNF M)`. -/
theorem pdaRunN_realTimePDAToGNF_iff {Γ T : Type} (M : RealTimePDA Γ T) :
    ∀ (k : Nat) (α : List Γ) (w : List T),
      PDARunN M k (α, w) ([], []) ↔ YieldsN (realTimePDAToGNF M) k (α.map Sym.nt) w := by
  have hstep_iff : ∀ c₁ c₂,
      PDAStep M c₁ c₂ ↔ PDAStep (gnfToRealTimePDA (realTimePDAToGNF M)) c₁ c₂ := by
    intro c₁ c₂
    constructor
    · rintro ⟨X, rest, a, w, β, h1, h2, hmem⟩
      exact ⟨X, rest, a, w, β, h1, h2, (mem_gnfToRealTimePDA_realTimePDAToGNF_iff M).mpr hmem⟩
    · rintro ⟨X, rest, a, w, β, h1, h2, hmem⟩
      exact ⟨X, rest, a, w, β, h1, h2, (mem_gnfToRealTimePDA_realTimePDAToGNF_iff M).mp hmem⟩
  have hrun_iff : ∀ k c₁ c₂,
      PDARunN M k c₁ c₂ ↔ PDARunN (gnfToRealTimePDA (realTimePDAToGNF M)) k c₁ c₂ := by
    intro k
    induction k with
    | zero =>
        intro c₁ c₂
        constructor <;> (intro h; cases h; exact .zero _)
    | succ k ih =>
        intro c₁ c₂
        constructor
        · intro h
          cases h with
          | step hs hr => exact .step ((hstep_iff _ _).mp hs) ((ih _ _).mp hr)
        · intro h
          cases h with
          | step hs hr => exact .step ((hstep_iff _ _).mpr hs) ((ih _ _).mpr hr)
  intro k α w
  exact (hrun_iff k (α, w) ([], [])).trans
    (pdaRunN_gnfToRealTimePDA_iff (realTimePDAToGNF_isGNF M) k α w)

/-- Exact language preservation for `realTimePDAToGNF`: `lang (realTimePDAToGNF M) = pdaLang M`. -/
theorem lang_realTimePDAToGNF {Γ T : Type} (M : RealTimePDA Γ T) :
    lang (realTimePDAToGNF M) = pdaLang M := by
  ext w
  rw [mem_lang_iff_yields]
  exact exists_congr fun k => (pdaRunN_realTimePDAToGNF_iff M k [M.start] w).symm

/-- **Flagship Theorem 2 (`greib65_realtime_epfree_pda_equiv`, Greibach 1965):**
Exact bidirectional characterization of `ε`-free context-free languages by real-time
(`ε`-move-free) single-state empty-stack pushdown automata: `L = lang G \ {[]}` for some
CFG `G` iff `L = pdaLang M` for some `RealTimePDA M`, and every accepting run of `M` on `w`
takes exact length `|w|` steps. -/
theorem greib65_realtime_epfree_pda_equiv {T : Type} [DecidableEq T] (L : Set (List T)) :
    ((∃ (N : Type) (_ : DecidableEq N) (G : GreibCFG N T), L = lang G \ {[]}) ↔
     (∃ (Γ : Type) (_ : DecidableEq Γ) (M : RealTimePDA Γ T), L = pdaLang M)) ∧
    (∀ (Γ : Type) (M : RealTimePDA Γ T) (k : Nat) (w : List T),
      PDARunN M k ([M.start], w) ([], []) → k = w.length) := by
  refine ⟨⟨?_, ?_⟩, fun _ _ _ _ h => pda_accept_length_eq h⟩
  · rintro ⟨N, hdec, G, rfl⟩
    let _ := hdec
    refine ⟨GNFNonTerm N T, inferInstance, gnfToRealTimePDA (toGNF G), ?_⟩
    rw [lang_gnfToRealTimePDA (greib65_toGNF_isGNF G), greib65_toGNF_lang_eq]
  · rintro ⟨Γ, hdec, M, rfl⟩
    let _ := hdec
    refine ⟨Γ, inferInstance, realTimePDAToGNF M, ?_⟩
    rw [lang_realTimePDAToGNF]
    ext w
    change w ∈ pdaLang M ↔ w ∈ pdaLang M ∧ w ≠ []
    refine ⟨fun hw => ⟨hw, ?_⟩, And.left⟩
    intro hnil
    subst hnil
    obtain ⟨k, hk⟩ := hw
    have hle := pdaRunN_empty_stack_le hk
    simp at hle

/-! ## Section 3: Sharpness Contrast and Concrete Kernel-Verified Witnesses -/

/-- Explicit unit-loop grammar `S → S | true` over `Unit` and `Bool`. -/
def unitLoopCFG : GreibCFG Unit Bool where
  start := ()
  rules := [Rule.mk () [Sym.nt ()], Rule.mk () [Sym.tm true]]

/-- Explicit `ε`-free, unit-free left-recursive grammar `S → S true | true` over `Unit` and `Bool`. -/
def leftRecCFG : GreibCFG Unit Bool where
  start := ()
  rules := [Rule.mk () [Sym.nt (), Sym.tm true], Rule.mk () [Sym.tm true]]

/-- `unitLoopCFG` admits leftmost derivations of `[true]` of arbitrary length `n + 1`. -/
theorem unitLoopCFG_unbounded_leftDerives (n : Nat) :
    LeftDerivesN unitLoopCFG (n + 1) [Sym.nt ()] [Sym.tm true] := by
  induction n with
  | zero =>
      exact .step ⟨[], [], Rule.mk () [Sym.tm true], by simp [unitLoopCFG], rfl, rfl⟩ (.zero _)
  | succ n ih =>
      exact .step ⟨[], [], Rule.mk () [Sym.nt ()], by simp [unitLoopCFG], rfl, rfl⟩ ih

/-- `leftRecCFG` is already `ε`-free and unit-free. -/
theorem leftRecCFG_clean : IsEpsFree leftRecCFG ∧ IsUnitFree leftRecCFG := by
  constructor
  · intro r hr
    simp only [leftRecCFG, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp
  · intro r hr B
    simp only [leftRecCFG, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp

/-- Without Greibach Normal Form, naive leftmost expansion of `leftRecCFG` (`S → S true | true`)
produces arbitrarily long leftmost derivation prefixes `S ⇒^n_L S true^n` without emitting any
leading terminal. -/
theorem leftRecCFG_unbounded_left_prefix (n : Nat) :
    LeftDerivesN leftRecCFG n [Sym.nt ()] (Sym.nt () :: List.replicate n (Sym.tm true)) := by
  induction n with
  | zero => exact .zero _
  | succ n ih =>
      have hstep : LeftStep leftRecCFG
          (Sym.nt () :: List.replicate n (Sym.tm true))
          (Sym.nt () :: List.replicate (n + 1) (Sym.tm true)) := by
        refine ⟨[], List.replicate n (Sym.tm true),
          Rule.mk () [Sym.nt (), Sym.tm true], by simp [leftRecCFG], rfl, ?_⟩
        simp [List.replicate_succ]
      have h1 : LeftDerivesN leftRecCFG 1
          (Sym.nt () :: List.replicate n (Sym.tm true))
          (Sym.nt () :: List.replicate (n + 1) (Sym.tm true)) :=
        .step hstep (.zero _)
      exact ih.trans h1

/-- **Sharpness Contrast (`left_rec_causes_unbounded_deriv_without_gnf`):**
Contrasts (a) arbitrarily long leftmost derivations of `[true]` in `unitLoopCFG` and
arbitrarily long non-consuming leftmost prefixes in the `ε`-free, unit-free left-recursive
grammar `leftRecCFG` against (b) exact `|w|`-step leftmost derivations in `toGNF unitLoopCFG`
and `toGNF leftRecCFG`. -/
theorem left_rec_causes_unbounded_deriv_without_gnf :
    (∀ n : Nat, LeftDerivesN unitLoopCFG (n + 1) [Sym.nt ()] [Sym.tm true]) ∧
    (IsEpsFree leftRecCFG ∧ IsUnitFree leftRecCFG ∧
      ∀ n : Nat, LeftDerivesN leftRecCFG n [Sym.nt ()]
        (Sym.nt () :: List.replicate n (Sym.tm true))) ∧
    (∀ (k : Nat) (w : List Bool),
      LeftDerivesN (toGNF unitLoopCFG) k [Sym.nt (toGNF unitLoopCFG).start] (w.map Sym.tm) →
        k = w.length) ∧
    (∀ (k : Nat) (w : List Bool),
      LeftDerivesN (toGNF leftRecCFG) k [Sym.nt (toGNF leftRecCFG).start] (w.map Sym.tm) →
        k = w.length) :=
  ⟨unitLoopCFG_unbounded_leftDerives,
   ⟨leftRecCFG_clean.1, leftRecCFG_clean.2, leftRecCFG_unbounded_left_prefix⟩,
   fun _ _ h => gnf_derivation_length_eq_word_length (greib65_toGNF_isGNF unitLoopCFG) h,
   fun _ _ h => gnf_derivation_length_eq_word_length (greib65_toGNF_isGNF leftRecCFG) h⟩

/-! ### Concrete Witness 1: `{ a^n b^n | n ≥ 1 }` -/

/-- CFG generating `{ false^n ++ true^n | n ≥ 1 }`: `S → a S b | a b`. -/
def cfgAnBn : GreibCFG Unit Bool where
  start := ()
  rules :=
    [Rule.mk () [Sym.tm false, Sym.nt (), Sym.tm true],
     Rule.mk () [Sym.tm false, Sym.tm true]]

/-- Compiled real-time PDA for `cfgAnBn` via Greibach's `toGNF`. -/
def pdaAnBn : RealTimePDA (GNFNonTerm Unit Bool) Bool :=
  gnfToRealTimePDA (toGNF cfgAnBn)

/-- Universal membership witness: `false^(n+1) ++ true^(n+1) ∈ lang cfgAnBn` for every `n`. -/
theorem anbn_mem_cfgAnBn (n : Nat) :
    List.replicate (n + 1) false ++ List.replicate (n + 1) true ∈ lang cfgAnBn := by
  rw [mem_lang_iff_yields]
  induction n with
  | zero =>
      refine ⟨1, yieldsN_single_nt_iff.mpr ⟨Rule.mk () [Sym.tm false, Sym.tm true], 0,
        by simp [cfgAnBn], rfl, rfl, .cons_tm false (.cons_tm true .nil)⟩⟩
  | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      have hbody : YieldsN cfgAnBn k [Sym.tm false, Sym.nt (), Sym.tm true]
          (List.replicate (n + 2) false ++ List.replicate (n + 2) true) := by
        have hinner : YieldsN cfgAnBn k [Sym.nt (), Sym.tm true]
            ((List.replicate (n + 1) false ++ List.replicate (n + 1) true) ++ [true]) :=
          hk.append (.cons_tm true .nil)
        have heq : false :: ((List.replicate (n + 1) false ++ List.replicate (n + 1) true) ++ [true]) =
            List.replicate (n + 2) false ++ List.replicate (n + 2) true := by
          rw [List.replicate_succ (n := n + 1) (a := false),
              List.replicate_succ' (n := n + 1) (a := true)]
          simp [List.append_assoc]
        rw [← heq]
        exact .cons_tm false hinner
      exact ⟨k + 1, yieldsN_single_nt_iff.mpr
        ⟨Rule.mk () [Sym.tm false, Sym.nt (), Sym.tm true], k, by simp [cfgAnBn], rfl, rfl, hbody⟩⟩

/-- Every word `a^(n+1) b^(n+1)` is accepted by the compiled real-time PDA `pdaAnBn`. -/
theorem anbn_mem_pdaAnBn (n : Nat) :
    List.replicate (n + 1) false ++ List.replicate (n + 1) true ∈ pdaLang pdaAnBn := by
  rw [pdaAnBn, lang_gnfToRealTimePDA (greib65_toGNF_isGNF cfgAnBn), greib65_toGNF_lang_eq]
  refine ⟨anbn_mem_cfgAnBn n, ?_⟩
  intro h
  change List.replicate (n + 1) false ++ List.replicate (n + 1) true = [] at h
  simp [List.replicate_succ] at h

/-! ### Concrete Witness 2: Left-Recursive Arithmetic Expressions `E → E + T | T, T → a` -/

/-- Nonterminals for the classic left-recursive arithmetic expression grammar. -/
inductive ArithNT where
  -- Expression nonterminal `E`.
  | E
  -- Term nonterminal `T`.
  | T
  deriving DecidableEq, Repr

/-- Terminals for the arithmetic expression grammar: `a` and `+`. -/
inductive ArithTm where
  -- Identifier/atom `a`.
  | a
  -- Addition operator `+`.
  | plus
  deriving DecidableEq, Repr

/-- Classic left-recursive arithmetic grammar `E → E + T | T, T → a` (contains both a unit
production `E → T` and direct left recursion `E → E + T`). -/
def cfgArith : GreibCFG ArithNT ArithTm where
  start := .E
  rules :=
    [Rule.mk .E [Sym.nt .E, Sym.tm .plus, Sym.nt .T],
     Rule.mk .E [Sym.nt .T],
     Rule.mk .T [Sym.tm .a]]

/-- Compiled real-time PDA for `cfgArith` via Greibach's `toGNF`. -/
def pdaArith : RealTimePDA (GNFNonTerm ArithNT ArithTm) ArithTm :=
  gnfToRealTimePDA (toGNF cfgArith)

/-- Generates the `n`-addition arithmetic word `a + a + … + a` (`n` occurrences of `+ a`). -/
def arithWord : Nat → List ArithTm
  | 0 => [.a]
  | n + 1 => arithWord n ++ [.plus, .a]

/-- Every arithmetic sum `arithWord n` is generated by `cfgArith` and accepted by `pdaArith`. -/
theorem arithWord_mem_pdaArith (n : Nat) : arithWord n ∈ pdaLang pdaArith := by
  have hmem : arithWord n ∈ lang cfgArith := by
    rw [mem_lang_iff_yields]
    have hT : YieldsN cfgArith 1 [Sym.nt .T] [.a] :=
      yieldsN_single_nt_iff.mpr ⟨Rule.mk .T [Sym.tm .a], 0, by simp [cfgArith], rfl, rfl,
        .cons_tm ArithTm.a .nil⟩
    induction n with
    | zero =>
        exact ⟨2, yieldsN_single_nt_iff.mpr
          ⟨Rule.mk .E [Sym.nt .T], 1, by simp [cfgArith], rfl, rfl, hT⟩⟩
    | succ n ih =>
        obtain ⟨k, hk⟩ := ih
        have htail : YieldsN cfgArith 1 [Sym.tm .plus, Sym.nt .T] [.plus, .a] :=
          .cons_tm .plus hT
        have hbody : YieldsN cfgArith (k + 1) [Sym.nt .E, Sym.tm .plus, Sym.nt .T]
            (arithWord n ++ [.plus, .a]) := hk.append htail
        exact ⟨(k + 1) + 1, yieldsN_single_nt_iff.mpr
          ⟨Rule.mk .E [Sym.nt .E, Sym.tm .plus, Sym.nt .T], k + 1, by simp [cfgArith], rfl, rfl,
            hbody⟩⟩
  have hne : arithWord n ≠ [] := by
    cases n with
    | zero => simp [arithWord]
    | succ n => simp [arithWord]
  rw [pdaArith, lang_gnfToRealTimePDA (greib65_toGNF_isGNF cfgArith), greib65_toGNF_lang_eq]
  exact ⟨hmem, hne⟩

/-! ### Concrete Witness 3: Nonempty Dyck-1 Balanced Parentheses `S → ( S ) | ( ) | S S` -/

/-- Left-recursive grammar for nonempty Dyck-1 balanced parentheses (`false = '('`, `true = ')'`). -/
def cfgDyck1 : GreibCFG Unit Bool where
  start := ()
  rules :=
    [Rule.mk () [Sym.tm false, Sym.nt (), Sym.tm true],
     Rule.mk () [Sym.tm false, Sym.tm true],
     Rule.mk () [Sym.nt (), Sym.nt ()]]

/-- Compiled real-time PDA for `cfgDyck1` via Greibach's `toGNF`. -/
def pdaDyck1 : RealTimePDA (GNFNonTerm Unit Bool) Bool :=
  gnfToRealTimePDA (toGNF cfgDyck1)

/-- Kernel-verified concrete execution checks on `pdaAnBn` via `decide`. -/
theorem pdaAnBn_concrete_traces :
    decidePDAMem pdaAnBn [false, true] = true ∧
    decidePDAMem pdaAnBn [false, false, true, true] = true ∧
    decidePDAMem pdaAnBn [false, false, false, true, true, true] = true ∧
    decidePDAMem pdaAnBn [] = false ∧
    decidePDAMem pdaAnBn [false] = false ∧
    decidePDAMem pdaAnBn [true, false] = false ∧
    decidePDAMem pdaAnBn [false, false, true] = false := by
  decide

/-- Kernel-verified concrete execution checks on `pdaArith` via `decide`. -/
theorem pdaArith_concrete_traces :
    decidePDAMem pdaArith [.a] = true ∧
    decidePDAMem pdaArith [.a, .plus, .a] = true ∧
    decidePDAMem pdaArith [.a, .plus, .a, .plus, .a] = true ∧
    decidePDAMem pdaArith [] = false ∧
    decidePDAMem pdaArith [.plus] = false ∧
    decidePDAMem pdaArith [.a, .plus] = false ∧
    decidePDAMem pdaArith [.a, .a] = false := by
  decide

/-- Kernel-verified concrete execution checks on `pdaDyck1` via `decide`. -/
theorem pdaDyck1_concrete_traces :
    decidePDAMem pdaDyck1 [false, true] = true ∧
    decidePDAMem pdaDyck1 [false, false, true, true] = true ∧
    decidePDAMem pdaDyck1 [false, true, false, true] = true ∧
    decidePDAMem pdaDyck1 [false, false, true, false, true, true] = true ∧
    decidePDAMem pdaDyck1 [] = false ∧
    decidePDAMem pdaDyck1 [false] = false ∧
    decidePDAMem pdaDyck1 [true, false] = false ∧
    decidePDAMem pdaDyck1 [false, false, true] = false := by
  decide

/-- **Flagship Theorem 3 (`greib65_sharpness_and_concrete_witnesses`):**
Packages the left-recursion sharpness contrast together with universal and kernel-verified
concrete `toGNF` / `RealTimePDA` witnesses on `{ a^n b^n | n ≥ 1 }`, left-recursive
arithmetic expressions `E → E + T | T, T → a`, and nonempty Dyck-1 balanced parentheses. -/
theorem greib65_sharpness_and_concrete_witnesses :
    ((∀ n : Nat, LeftDerivesN unitLoopCFG (n + 1) [Sym.nt ()] [Sym.tm true]) ∧
     (∀ n : Nat, LeftDerivesN leftRecCFG n [Sym.nt ()]
       (Sym.nt () :: List.replicate n (Sym.tm true))) ∧
     (∀ (k : Nat) (w : List Bool),
       LeftDerivesN (toGNF leftRecCFG) k [Sym.nt (toGNF leftRecCFG).start] (w.map Sym.tm) →
         k = w.length)) ∧
    (∀ n : Nat, List.replicate (n + 1) false ++ List.replicate (n + 1) true ∈ pdaLang pdaAnBn) ∧
    (∀ n : Nat, arithWord n ∈ pdaLang pdaArith) ∧
    ([false, true, false, true] ∈ pdaLang pdaDyck1 ∧
     [false, false, true, false, true, true] ∈ pdaLang pdaDyck1 ∧
     [true, false] ∉ pdaLang pdaDyck1) := by
  refine ⟨⟨unitLoopCFG_unbounded_leftDerives, leftRecCFG_unbounded_left_prefix,
      fun _ _ h => gnf_derivation_length_eq_word_length (greib65_toGNF_isGNF leftRecCFG) h⟩,
    anbn_mem_pdaAnBn, arithWord_mem_pdaArith, ?_⟩
  have hd := pdaDyck1_concrete_traces
  refine ⟨(decidePDAMem_iff pdaDyck1 _).mp hd.2.2.1,
    (decidePDAMem_iff pdaDyck1 _).mp hd.2.2.2.1, ?_⟩
  intro hmem
  have htrue := (decidePDAMem_iff pdaDyck1 _).mpr hmem
  rw [hd.2.2.2.2.2.2.1] at htrue
  cases htrue

end PNP.Greib65RealTimePDATheorem
