/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kuroda64CSGAndLBACore
import PNP.Kuroda64CSGToNLBACore
import PNP.Kuroda64NLBAToCSGTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis
import Mathlib.Data.Nat.Log

/-!
# Kuroda (1964) Linear-Bounded Automata & Context-Sensitive Languages Atlas

This atlas integrates the formalization of S.-Y. Kuroda, *"Classes of languages and
linear-bounded automata"*, *Information and Control* **7**(2):207–223 (June 1964,
`doi:10.1016/s0019-9958(64)90120-2`), across five live complexity-theoretic bridges in the
repository:

1. **Chomsky Hierarchy Bridge (`PNP.FiniteAutomata`):**
   Constructs an explicit right-linear context-free grammar `dfaToCFG` for every finite `DFA`,
   proving `REG ⊆ CFL` (`kuroda64_regular_subset_cfl`), lifts `PNP.FiniteAutomata`'s compiled
   finite-list and diagonal regular languages into `CFL` and `CSL = NLBA`, and assembles the
   full nonempty-word hierarchy **`REG ⊆ CFL ⊊ CSL = NLBA`** (`kuroda64_chomsky_hierarchy_bridge`).
2. **Savitch & Alternating Space Bridge (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Embeds every `NLBA` configuration graph directly as a nondeterministic `ATM` (`nlbaToATM`),
   proves the `O(n)` bit-width bound `lbaConfig_bitwidth_linear` from `card_lbaConfig`, applies
   `CKSAPTimeEqPSPACETheorem.accepts_iff_savitch` directly to obtain an `O(n²)`-depth
   midpoint-splitting simulation (`kuroda64_nlba_savitch_midpoint_simulation`), and bridges
   `NLBA = NSPACE(n)` with `NPSPACE ⊆ APTIME` and `APTIME = PSPACE`
   (`kuroda64_cks_savitch_pspace_bridge`).
3. **`PSPACE`-Complete `TQBF` Contrast Bridge (`PNP.SelfReduciblePSPACE`):**
   Contrasts computable `NLBA`/`CSG` membership decidability (`kuroda64_csg_membership_decidable`)
   with `SelfReduciblePSPACE`'s primitive-recursive `qbfWord`, downward self-reducibility local
   tests, and one-sided universal spoofing barrier (`kuroda64_self_reducible_pspace_bridge`).
4. **Space-Bounded Time-Space Tradeoff Bridge (`PNP.SATTimeSpaceTradeoff`):**
   Connects linear-bounded space (`card_lbaConfig`, `lbaConfig_bitwidth_linear`) with
   Fortnow–Lipton space-compressed `Σ₂` waypoint tableaux (`space_compressed_sigma2_tableau_size`)
   and the indirect-diagonalization exponent ceiling (`indirect_diag_ceiling_barrier`,
   `indirect_diag_barrier_model`) (`kuroda64_sat_time_space_tradeoff_bridge`).
5. **Grand Barrier Atlas Synthesis (`PNP.GrandBarrierSynthesis`):**
   Unites Kuroda's exact characterization `CSG = Monotonic = KurodaNF = NLBA` and strict
   separation `CFL ⊊ CSL` with the repository's unconditional constructive separations and
   four-barrier synthesis (`kuroda64_grand_barrier_atlas_capstone`).

## Prior Art and Honest Scope Notes

- **Prior Lean 4 Formalizations:** This work complements existing Lean 4 formalizations of
  context-sensitive languages and linear-bounded automata — in particular `nielstron/langlib`
  (which formalizes `CS_eq_LBA` in Lean 4). The present four-module development adds a
  self-contained Kuroda Normal Form equivalence (`CSG = Monotonic = KurodaNF`), constructive
  two-track `NLBA ↔ CSG` simulations, computable bounded-BFS CSG membership decidability,
  full `ε`-elimination `CFL ⊆ CSL` and Bar-Hillel pumping separation `CFL ⊊ CSL` against
  Mathlib's `Language.IsContextFree`, and the five live complexity-atlas bridges below.
- **Kuroda's First Problem (Resolved, 1988):** Whether `NLBA = CSL` is closed under
  complementation (Kuroda 1964, Section 5) was resolved positively by Neil Immerman (1988)
  and Róbert Szelepcsényi (1988) via inductive counting (`NSPACE(s) = coNSPACE(s)`). That
  inductive-counting theorem is formalized independently in `cslib-frontier`'s
  `InductiveCounting` and in this repository's `PNP.VNLImmermanSzelepcsenyi` and
  `PNP.VNLImmermanSzelepcsenyiCore` modules.
- **Kuroda's Second Problem (Open):** Whether deterministic and nondeterministic
  linear-bounded automata recognize the same class of languages (`DLBA =? NLBA`, i.e.,
  `DSPACE(n) =? NSPACE(n)`) remains a famous open problem in computational complexity theory
  and is not claimed or resolved here.
-/

namespace PNP.LinearBoundedAutomataKuroda64Atlas

open PNP.Kuroda64CSGAndLBACore
open PNP.Kuroda64CSGToNLBACore
open PNP.Kuroda64NLBAToCSGTheorem

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` and the Chomsky Hierarchy `REG ⊆ CFL ⊊ CSL = NLBA` -/

section FiniteAutomataBridge

/-- Rule set of the right-linear `ContextFreeGrammar` recognizing a finite `DFA`. -/
noncomputable def dfaToCFGRules {T Q : Type} [Fintype T] [DecidableEq T]
    [Fintype Q] [DecidableEq Q] (D : DFA T Q) : Finset (ContextFreeRule T Q) :=
  ((Finset.univ : Finset (Q × T)).image fun p =>
    ⟨p.1, [.terminal p.2, .nonterminal (D.step p.1 p.2)]⟩) ∪
  ((@Finset.filter Q (fun q => q ∈ D.accept) (Classical.decPred _) Finset.univ).image
    fun q => ⟨q, []⟩)

/-- Right-linear `ContextFreeGrammar` recognizing the exact language of any finite `DFA`. -/
noncomputable def dfaToCFG {T Q : Type} [Fintype T] [DecidableEq T]
    [Fintype Q] [DecidableEq Q] (D : DFA T Q) : ContextFreeGrammar T where
  NT := Q
  initial := D.start
  rules := dfaToCFGRules D

/-- Step rule `q → a (D.step q a)` belongs to `dfaToCFG D`. -/
theorem mem_dfaToCFG_step {T Q : Type} [Fintype T] [DecidableEq T]
    [Fintype Q] [DecidableEq Q] (D : DFA T Q) (q : Q) (a : T) :
    ContextFreeRule.mk q [.terminal a, .nonterminal (D.step q a)] ∈ (dfaToCFG D).rules := by
  change _ ∈ dfaToCFGRules D
  simp only [dfaToCFGRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  left
  exact ⟨(q, a), rfl⟩

/-- Epsilon acceptance rule `q → []` belongs to `dfaToCFG D` whenever `q ∈ D.accept`. -/
theorem mem_dfaToCFG_accept {T Q : Type} [Fintype T] [DecidableEq T]
    [Fintype Q] [DecidableEq Q] (D : DFA T Q) {q : Q} (hq : q ∈ D.accept) :
    ContextFreeRule.mk q [] ∈ (dfaToCFG D).rules := by
  change _ ∈ dfaToCFGRules D
  simp only [dfaToCFGRules, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  right
  exact ⟨q, hq, rfl⟩

/-- Sentential-form invariant for right-linear derivations of `dfaToCFG D`. -/
def DFACFGInv {T Q : Type} (D : DFA T Q) (s : List (Symbol T Q)) : Prop :=
  (∃ u : List T, s = u.map .terminal ∧ D.eval u ∈ D.accept) ∨
  (∃ u : List T, ∃ q : Q, s = u.map .terminal ++ [.nonterminal q] ∧ D.eval u = q)

/-- Every single rewriting step of `dfaToCFG D` preserves `DFACFGInv D`. -/
theorem dfaCFGInv_step {T Q : Type} [Fintype T] [DecidableEq T]
    [Fintype Q] [DecidableEq Q] (D : DFA T Q) {s₁ s₂ : List (Symbol T Q)}
    (h1 : DFACFGInv D s₁) (hprod : (dfaToCFG D).Produces s₁ s₂) : DFACFGInv D s₂ := by
  change ∃ r ∈ dfaToCFGRules D, r.Rewrites s₁ s₂ at hprod
  rcases hprod with ⟨r, hr, hrw⟩
  rcases hrw.exists_parts with ⟨p, q, heq, rfl⟩
  rcases h1 with ⟨u, hu, _⟩ | ⟨u, q0, hu, heval⟩
  · have hmem : (Symbol.nonterminal r.input : Symbol T Q) ∈ u.map Symbol.terminal := by
      have heq' : u.map Symbol.terminal = p ++ [Symbol.nonterminal r.input] ++ q :=
        hu.symm.trans heq
      rw [heq']; simp
    rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
  · have heq' : u.map (Symbol.terminal (N := Q)) ++ [.nonterminal q0] =
        p ++ [.nonterminal r.input] ++ q := hu.symm.trans heq
    have hq_nil : q = [] := by
      cases q with
      | nil => rfl
      | cons hd tl =>
        exfalso
        have hlen := congrArg List.length heq'
        simp only [List.length_append, List.length_map, List.length_cons] at hlen
        have hp_lt : p.length < u.length := by omega
        have hget := congrArg (fun l => l[p.length]?) heq'
        let lhs : List (Symbol T Q) := u.map .terminal ++ [.nonterminal q0]
        let rhs : List (Symbol T Q) := p ++ [.nonterminal r.input] ++ hd :: tl
        have hL : lhs[p.length]? = some (.terminal u[p.length]) := by
          dsimp only [lhs]
          rw [List.getElem?_append_left (by simp [hp_lt]),
            List.getElem?_eq_getElem (by simp [hp_lt])]
          simp
        have hR : rhs[p.length]? = some (.nonterminal r.input) := by
          dsimp only [rhs]
          rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
        change lhs[p.length]? = rhs[p.length]? at hget
        rw [hL, hR] at hget
        cases Option.some.inj hget
    subst hq_nil
    simp only [List.append_nil] at heq'
    have hp_eq : p = u.map .terminal ∧ r.input = q0 := by
      have h := List.append_inj heq' (by
        have hlen := congrArg List.length heq'
        simp at hlen ⊢; omega)
      exact ⟨h.1.symm, Symbol.nonterminal.inj (List.singleton_injective h.2.symm)⟩
    rcases hp_eq with ⟨rfl, hr_in⟩
    simp only [dfaToCFGRules, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr
    rcases hr with ⟨⟨q', a⟩, rfl⟩ | ⟨q', hq'acc, rfl⟩
    · dsimp only at hr_in
      subst hr_in
      right
      refine ⟨u ++ [a], D.step q' a, ?_, ?_⟩
      · simp [List.map_append, List.append_assoc]
      · simp [DFA.eval, DFA.evalFrom_of_append, ← heval]
    · dsimp only at hr_in
      subst hr_in
      left
      refine ⟨u, by simp, ?_⟩
      simpa [heval] using hq'acc

/-- Completeness of `dfaToCFG`: every word accepted from state `q` is derived from `[.nonterminal q]`. -/
theorem dfaToCFG_complete {T Q : Type} [Fintype T] [DecidableEq T]
    [Fintype Q] [DecidableEq Q] (D : DFA T Q) :
    ∀ (w : List T) (q : Q), D.evalFrom q w ∈ D.accept →
      (dfaToCFG D).Derives [.nonterminal q] (w.map .terminal)
  | [], q, hacc =>
    ContextFreeGrammar.Produces.single ⟨⟨q, []⟩, mem_dfaToCFG_accept D hacc,
      ContextFreeRule.Rewrites.input_output⟩
  | a :: w', q, hacc => by
    have hstep : (dfaToCFG D).Produces [.nonterminal q]
        [.terminal a, .nonterminal (D.step q a)] :=
      ⟨⟨q, [.terminal a, .nonterminal (D.step q a)]⟩, mem_dfaToCFG_step D q a,
        ContextFreeRule.Rewrites.input_output⟩
    have ih := dfaToCFG_complete D w' (D.step q a) (by simpa [DFA.evalFrom] using hacc)
    exact hstep.trans_derives (by simpa [List.singleton_append] using ih.append_left [.terminal a])

/-- Exact language equality `(dfaToCFG D).language = D.accepts`. -/
theorem dfaToCFG_lang {T Q : Type} [Fintype T] [DecidableEq T]
    [Fintype Q] [DecidableEq Q] (D : DFA T Q) :
    (dfaToCFG D).language = D.accepts := by
  ext w
  constructor
  · intro hw
    have hall : ∀ s : List (Symbol T Q),
        (dfaToCFG D).Derives [.nonterminal D.start] s → DFACFGInv D s := by
      intro s hd
      induction hd with
      | refl => exact Or.inr ⟨[], D.start, rfl, rfl⟩
      | tail _ hprod ih => exact dfaCFGInv_step D ih hprod
    rcases hall (w.map .terminal) hw with ⟨u, hu, hacc⟩ | ⟨u, q, hu, _⟩
    · have hweq : w = u := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hu
      subst hweq
      exact hacc
    · exfalso
      have hmem : (Symbol.nonterminal q : Symbol T Q) ∈ w.map Symbol.terminal := by
        rw [hu]; simp
      rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
  · intro hw
    exact dfaToCFG_complete D w D.start hw

/-- **Regular Languages are Context-Free (`kuroda64_regular_subset_cfl`):**
Every regular language over a finite alphabet `T` is context-free (`REG ⊆ CFL`). -/
theorem kuroda64_regular_subset_cfl {T : Type} [Fintype T] [DecidableEq T] {L : Language T}
    (hreg : L.IsRegular) : L.IsContextFree := by
  classical
  rcases hreg with ⟨Q, hFQ, D, rfl⟩
  exact ⟨dfaToCFG D, dfaToCFG_lang D⟩

/-- **Regular Languages without `ε` are Context-Sensitive / `NLBA` (`kuroda64_regular_subset_csl`):**
Every regular language over a finite alphabet not containing `[]` lies in `CSL = NLBA`. -/
theorem kuroda64_regular_subset_csl {T : Type} [Fintype T] [DecidableEq T] {L : Language T}
    (hreg : L.IsRegular) (hne : [] ∉ L) : IsCSL L ∧ IsNLBALang L := by
  have hcf := kuroda64_regular_subset_cfl hreg
  have hcsl := kuroda64_cfl_subset_csl hcf hne
  exact ⟨hcsl, (kuroda64_csg_eq_nlba L).2.2.2.mp hcsl⟩

/-- **Bridge 1 (`kuroda64_chomsky_hierarchy_bridge`):**
Places Kuroda's theorem inside the full Chomsky hierarchy `REG ⊆ CFL ⊊ CSL = NLBA`,
lifting `PNP.FiniteAutomata`'s compiled finite-list and diagonal regular languages directly
into `CFL` (and into `CSL = NLBA` whenever `[] ∉ L`) while separating `CFL ⊊ CSL` via `anbncn`. -/
theorem kuroda64_chomsky_hierarchy_bridge :
    -- (1) Full nonempty-word Chomsky chain `REG ⊆ CFL ⊆ CSL = NLBA`:
    (∀ (T : Type) [Fintype T] [DecidableEq T] (L : Language T),
      L.IsRegular → L.IsContextFree) ∧
    (∀ (T : Type) [Fintype T] [DecidableEq T] (L : Language T),
      L.IsContextFree → [] ∉ L → IsCSL L ∧ IsNLBALang L) ∧
    -- (2) Strict separation `CFL ⊊ CSL = NLBA` witnessed by `{a^n b^n c^n | n ≥ 1}`:
    (IsCSL anbncn ∧ IsNLBALang anbncn ∧ ¬ anbncn.IsContextFree) ∧
    -- (3) Live lift of `PNP.FiniteAutomata.list_language_regular`:
    (∀ (α : Type) [Fintype α] [DecidableEq α] (words : List (List α)),
      [] ∉ words →
      Language.IsRegular ({input | input ∈ words} : Language α) ∧
      Language.IsContextFree ({input | input ∈ words} : Language α) ∧
      IsCSL ({input | input ∈ words} : Set (List α)) ∧
      IsNLBALang ({input | input ∈ words} : Set (List α))) ∧
    -- (4) Live lift of `PNP.FiniteAutomata.diagonal_language_regular`:
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool) ∧
      Language.IsContextFree ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) := by
  refine ⟨fun T _ _ L h => kuroda64_regular_subset_cfl h,
    fun T _ _ L hcf hne =>
      let hcsl := kuroda64_cfl_subset_csl hcf hne
      ⟨hcsl, (kuroda64_csg_eq_nlba L).2.2.2.mp hcsl⟩,
    kuroda64_anbncn_in_csl_not_cfl, ?_, ?_⟩
  · intro α _ _ words hnil
    have hreg := PNP.FiniteAutomata.list_language_regular words
    have hcf := kuroda64_regular_subset_cfl hreg
    have hcsl := kuroda64_cfl_subset_csl hcf hnil
    exact ⟨hreg, hcf, hcsl, (kuroda64_csg_eq_nlba _).2.2.2.mp hcsl⟩
  · intro run p
    have hreg := PNP.FiniteAutomata.diagonal_language_regular run p
    exact ⟨hreg, kuroda64_regular_subset_cfl hreg⟩

end FiniteAutomataBridge

/-! ## Section 2: Bridge 2 — `PNP.CKSAPTimeEqPSPACETheorem` (`NLBA` → Savitch → `PSPACE = APTIME`) -/

section CKSSavitchBridge

open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore PNP.CKSAPTimeEqPSPACETheorem

/-- Embed an `NLBA` on fixed tape length `n` as a configuration-graph `ATM` whose accepting
states halt in `.acc` and non-accepting states branch existentially via `M.nextConfigs n`. -/
def nlbaToATM {Q Γ T : Type} (M : NLBA Q Γ T) (n : ℕ) : ATM (LBAConfig Q Γ n) where
  mode c := if M.accept c.state then .acc else .exist
  next c := M.nextConfigs n c

/-- Every `nlbaToATM M n` is purely nondeterministic (has no universal configurations). -/
theorem nlbaToATM_isNondet {Q Γ T : Type} (M : NLBA Q Γ T) (n : ℕ) :
    (nlbaToATM M n).IsNondet := by
  intro c
  simp only [nlbaToATM]
  split_ifs <;> simp

/-- `ATM.Accepts` on `nlbaToATM M w.length` coincides exactly with `M.accepts w`. -/
theorem nlbaToATM_accepts_iff {Q Γ T : Type} (M : NLBA Q Γ T) (w : List T) :
    (nlbaToATM M w.length).Accepts (M.initConfig w) ↔ M.accepts w := by
  have hgen : ∀ c : LBAConfig Q Γ w.length,
      (nlbaToATM M w.length).Accepts c ↔ ∃ c', M.Reaches w.length c c' ∧ M.accept c'.state = true := by
    intro c
    constructor
    · intro ha
      induction ha with
      | acc hm =>
        simp only [nlbaToATM] at hm
        split_ifs at hm with hacc
        · exact ⟨_, .refl, hacc⟩
      | exist hm hmem _ ih =>
        obtain ⟨c', hr, hacc⟩ := ih
        exact ⟨c', .head hmem hr, hacc⟩
      | univ hm _ _ =>
        exact absurd hm (nlbaToATM_isNondet M w.length _)
    · rintro ⟨c', hr, hacc⟩
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact .acc (by simp [nlbaToATM, hacc])
      | @head c₁ c₂ hstep _ ih =>
        by_cases ha1 : M.accept c₁.state = true
        · exact .acc (by simp [nlbaToATM, ha1])
        · exact .exist (by simp [nlbaToATM, ha1]) hstep ih
  exact hgen (M.initConfig w)

/-- Linear bit-width bound: `Nat.size (a * b) ≤ Nat.size a + Nat.size b`. -/
theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  apply Nat.size_le.mpr
  calc a * b < 2 ^ Nat.size a * 2 ^ Nat.size b :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ = 2 ^ (Nat.size a + Nat.size b) := (pow_add 2 _ _).symm

/-- **Linear Configuration Bit-Width Bound (`lbaConfig_bitwidth_linear`):**
The binary width `W = Nat.size |LBAConfig Q Γ n|` of an `NLBA` configuration on length-`n`
input is bounded linearly by `Nat.size |Q| + Nat.size (n + 2) + n * Nat.size |Γ| + 1 = O(n)`. -/
theorem lbaConfig_bitwidth_linear (Q Γ : Type) [Fintype Q] [Fintype Γ] (n : ℕ) :
    Nat.size (Fintype.card (LBAConfig Q Γ n)) ≤
      Nat.size (Fintype.card Q) + Nat.size (n + 2) + n * Nat.size (Fintype.card Γ) + 1 := by
  rw [card_lbaConfig]
  have h1 := size_mul_le (Fintype.card Q * (n + 2)) (Fintype.card Γ ^ n)
  have h2 := size_mul_le (Fintype.card Q) (n + 2)
  have h3 := size_pow_le (Fintype.card Γ) n
  omega

/-- **Direct Savitch Midpoint-Splitting Simulation of Every `NLBA` (`kuroda64_nlba_savitch_midpoint_simulation`):**
Applies `PNP.CKSAPTimeEqPSPACETheorem.accepts_iff_savitch` directly to `nlbaToATM M w.length`
over `U = Finset.univ : Finset (LBAConfig Q Γ w.length)`, proving that every `NLBA` (and hence
every context-sensitive grammar!) is decided by the CKS Savitch midpoint-splitting alternating
machine at depth `W * (W + 2) + W + 1 = O(|w|²)`, where `W = O(|w|)` is the linear-space
configuration encoding width. -/
theorem kuroda64_nlba_savitch_midpoint_simulation {Q Γ T : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : NLBA Q Γ T) (w : List T) :
    let U : Finset (LBAConfig Q Γ w.length) := Finset.univ
    let W : ℕ := Nat.size (Fintype.card (LBAConfig Q Γ w.length))
    (M.accepts w ↔
      (savitchATM (encEdge (nlbaToATM M w.length) U) (encGoal (nlbaToATM M w.length) U) W).eval
        (W * (W + 2) + W + 1) (.target (encode U W (M.initConfig w)) W []) = true) ∧
      W ≤ Nat.size (Fintype.card Q) + Nat.size (w.length + 2) +
        w.length * Nat.size (Fintype.card Γ) + 1 := by
  dsimp only
  refine ⟨?_, lbaConfig_bitwidth_linear Q Γ w.length⟩
  rw [← nlbaToATM_accepts_iff M w]
  have hcard : (Finset.univ : Finset (LBAConfig Q Γ w.length)).card =
      Fintype.card (LBAConfig Q Γ w.length) := Finset.card_univ
  have hW : (Finset.univ : Finset (LBAConfig Q Γ w.length)).card ≤
      2 ^ Nat.size (Fintype.card (LBAConfig Q Γ w.length)) := by
    rw [hcard]; exact (Nat.lt_size_self _).le
  exact accepts_iff_savitch (nlbaToATM M w.length) (nlbaToATM_isNondet M w.length)
    Finset.univ (M.initConfig w) (fun _ _ _ => Finset.mem_univ _) _ hW

/-- **Bridge 2 (`kuroda64_cks_savitch_pspace_bridge`):**
Combines direct `NLBA` → `savitchATM` `O(n²)` midpoint-splitting simulation with
`PNP.CKSAPTimeEqPSPACETheorem`'s `NPSPACE ⊆ APTIME` and `APTIME = PSPACE` simulation laws. -/
theorem kuroda64_cks_savitch_pspace_bridge :
    -- (1) Every `NLBA` (equivalently every CSG) admits a direct `O(n²)`-depth Savitch simulation:
    (∀ (Q Γ T : Type) [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (M : NLBA Q Γ T) (w : List T),
      let U : Finset (LBAConfig Q Γ w.length) := Finset.univ
      let W : ℕ := Nat.size (Fintype.card (LBAConfig Q Γ w.length))
      (M.accepts w ↔
        (savitchATM (encEdge (nlbaToATM M w.length) U) (encGoal (nlbaToATM M w.length) U) W).eval
          (W * (W + 2) + W + 1) (.target (encode U W (M.initConfig w)) W []) = true) ∧
        W ≤ Nat.size (Fintype.card Q) + Nat.size (w.length + 2) +
          w.length * Nat.size (Fintype.card Γ) + 1) ∧
    -- (2) `NPSPACE ⊆ APTIME` via CKS Savitch midpoint splitting (`npspace_subset_aptime_savitch`):
    (∀ L : List Bool → Bool, NPSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : TapeATM Q Γ) (S : ℕ → ℕ), PolyBounded S ∧ ∀ x : List Bool,
        (L x = true ↔
          (savitchATM (encEdge (M.toATM x) (cfgSet x.length (S x.length)))
              (encGoal (M.toATM x) (cfgSet x.length (S x.length)))
              (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card)).eval
            (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
                (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card + 2) +
              Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card + 1)
            (.target (encode (cfgSet x.length (S x.length))
                (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) M.init)
              (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) []) = true) ∧
          Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
            Nat.size (Fintype.card Q * ((x.length + 1) *
              (S x.length * (Fintype.card Γ + 1) ^ S x.length)))) ∧
    -- (3) `APTIME = PSPACE` two-way simulation (`aptime_pspace_simulations`):
    ((∀ L, APTIME L → ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
        dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
          q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
            ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PSPACE L → NPSPACE L) ∧ (∀ L, APTIME L → APTIME (fun x => !L x))) :=
  ⟨fun _ _ _ _ _ _ _ M w => kuroda64_nlba_savitch_midpoint_simulation M w,
   fun _ h => npspace_subset_aptime_savitch h,
   aptime_pspace_simulations⟩

end CKSSavitchBridge

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` (`NLBA` Decidability vs. `PSPACE`-Complete `TQBF`) -/

section SelfReduciblePSPACEBridge

/-- **Bridge 3 (`kuroda64_self_reducible_pspace_bridge`):**
Contrasts linear-space computable membership decidability of every `NLBA` and context-sensitive
grammar (`kuroda64_nlba_decidable`, `kuroda64_csg_membership_decidable`) with `PNP.SelfReduciblePSPACE`'s
polynomial-space `TQBF` decision problem (`qbfWord_primrec`, downward self-reducibility local
consistency `passesQBFLocalTests_iff_correct`, and the universal one-sided spoofing barrier). -/
theorem kuroda64_self_reducible_pspace_bridge :
    -- (1) Computable membership decidability for every `NLBA` and Kuroda-NF CSG:
    (∀ (Q Γ T : Type) [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (M : NLBA Q Γ T), Nonempty (DecidablePred M.accepts)) ∧
    (∀ (T N : Type) [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]
      (G : KurodaNFGrammar T N), Nonempty (DecidablePred G.lang)) ∧
    -- (2) `TQBF` (`SelfReduciblePSPACE.qbfWord`) is primitive recursive:
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    -- (3) Downward self-reducibility characterizes exact `TQBF` correctness:
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    -- (4) Universal one-sided spoofing barrier for `TQBF` (`spoofTrue` fools all-universal instances):
    (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
      ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
        ∃ s : PNP.FiniteSearch.Assignment qs.length,
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) = true ∧
          (∀ m : Nat, 0 < m →
            PNP.SelfReduciblePSPACE.combineQBFCandidates
              (List.replicate m PNP.SelfReduciblePSPACE.spoofTrue)
              qs (PNP.SelfReduciblePSPACE.avoidSecret s) = some true)) := by
  refine ⟨fun _ _ _ _ _ _ _ M => ⟨kuroda64_nlba_decidable M⟩,
    fun _ _ _ _ _ _ G => ⟨kuroda64_csg_membership_decidable G⟩,
    PNP.SelfReduciblePSPACE.qbfWord_primrec,
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct, ?_⟩
  intro qs hq Q hQ
  obtain ⟨s, h1, h2, _, _, h5⟩ :=
    PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
  exact ⟨s, h1, h2, h5⟩

end SelfReduciblePSPACEBridge

/-! ## Section 4: Bridge 4 — `PNP.SATTimeSpaceTradeoff` (Linear Space & Time-Space Barriers) -/

section SATTimeSpaceBridge

/-- **Bridge 4 (`kuroda64_sat_time_space_tradeoff_bridge`):**
Connects Kuroda's exact linear-bounded configuration space (`card_lbaConfig` and linear bit-width
`lbaConfig_bitwidth_linear`) with `PNP.SATTimeSpaceTradeoff`'s Fortnow–Lipton space-compressed
`Σ₂` waypoint tableau law (`space_compressed_sigma2_tableau_size`) and the indirect-diagonalization
exponent ceiling barrier (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`). -/
theorem kuroda64_sat_time_space_tradeoff_bridge :
    -- (1) Exact linear-bounded configuration count and `O(n)` bit-width for every `NLBA`:
    (∀ (Q Γ : Type) [Fintype Q] [Fintype Γ] (n : ℕ),
      Fintype.card (LBAConfig Q Γ n) = Fintype.card Q * (n + 2) * Fintype.card Γ ^ n ∧
      Nat.size (Fintype.card (LBAConfig Q Γ n)) ≤
        Nat.size (Fintype.card Q) + Nat.size (n + 2) + n * Nat.size (Fintype.card Γ) + 1) ∧
    -- (2) Fortnow–Lipton space-compressed `Σ₂` waypoint tableau compression (instantiated at any `1 ≤ S ≤ T`):
    (∀ (p : PNP.BinaryMachine.Program) (x : PNP.SATTimeSpaceTradeoff.Word) (S T : Nat),
      1 ≤ S → S ≤ T → ∀ c_halt : PNP.BinaryMachine.Config,
        let b := Nat.sqrt (T / S)
        let L := (T + b - 1) / b
        1 ≤ b ∧ T ≤ b * L ∧ b * S ≤ Nat.sqrt (T * S) ∧ L ≤ 5 * Nat.sqrt (T * S) + 1 ∧
        (PNP.SATTimeSpaceTradeoff.stepPadSpace p S (b * L) (PNP.BinaryMachine.initial x) =
            some c_halt →
          ∃ (cs : Fin (b + 1) → PNP.BinaryMachine.Config) (w : PNP.SATTimeSpaceTradeoff.Word),
            w = PNP.SATTimeSpaceTradeoff.encodeWaypoints p.length S (List.ofFn cs) ∧
            cs 0 = PNP.BinaryMachine.initial x ∧
            cs ⟨b, Nat.lt_succ_self b⟩ = c_halt)) ∧
    -- (3) Indirect-diagonalization finite-exponent ceiling (`c ≥ 2` cannot break `DTIME_SPACE(n^2, O(1))`):
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧ ¬ (c ^ 2 < c + 1)) ∧
    -- (4) Concrete `TimeSpaceSystem` barrier model realizing `SAT ∈ DTIME_SPACE(n^2, O(1))`:
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 := by
  refine ⟨fun Q Γ _ _ n => ⟨card_lbaConfig (Q := Q) (Γ := Γ) n, lbaConfig_bitwidth_linear Q Γ n⟩,
    fun p x S T hS hST c_halt => ?_,
    fun D c ε a₀ hD hc hε ha => ?_,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩
  · have h := PNP.SATTimeSpaceTradeoff.space_compressed_sigma2_tableau_size p x S T hS hST c_halt
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hstep => ?_⟩
    obtain ⟨cs, w, hw, _, _, h0, hb, _, _⟩ := h.2.2.2.2.mp hstep
    exact ⟨cs, w, hw, h0, hb⟩
  · have h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end SATTimeSpaceBridge

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` Master Kuroda 1964 Atlas Capstone -/

section GrandBarrierCapstone

/-- **Master Capstone (`kuroda64_grand_barrier_atlas_capstone`):**
Integrates the complete formalization of Kuroda (1964) (`CSG = Monotonic = KurodaNF = NLBA`,
computable BFS membership decidability, `REG ⊆ CFL ⊊ CSL = NLBA` with kernel-verified witnesses,
direct `NLBA` → Savitch `O(n²)` midpoint-splitting simulation) with `PNP.GrandBarrierSynthesis`'s
unconditional constructive separations and four-barrier synthesis. -/
theorem kuroda64_grand_barrier_atlas_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Kuroda's Flagship Theorem 1 (`CSG = Monotonic = KurodaNF = NLBA`):
    (∀ (T : Type) [Fintype T] [DecidableEq T] (L : Set (List T)),
      (IsCSL L ↔ IsMonotonicLang L) ∧
      (IsMonotonicLang L ↔ IsKurodaNFLang L) ∧
      (IsKurodaNFLang L ↔ IsNLBALang L) ∧
      (IsCSL L ↔ IsNLBALang L)) ∧
    -- (2) Kuroda's Flagship Theorem 2 (decidability, `CFL ⊆ CSL`, `anbncn ∈ CSL \ CFL`, witnesses):
    ((∀ (T N : Type) [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N]
        (G : KurodaNFGrammar T N), Nonempty (DecidablePred G.lang)) ∧
      (∀ (T : Type) [Fintype T] [DecidableEq T] (L : Language T),
        L.IsContextFree → [] ∉ L → IsCSL L ∧ IsNLBALang L) ∧
      (IsCSL anbncn ∧ IsNLBALang anbncn ∧ ¬ anbncn.IsContextFree) ∧
      ([.a, .b, .c] ∈ anbncnCSG.lang ∧ [.a, .a, .b, .b, .c, .c] ∈ anbncnCSG.lang ∧
        [.a, .b, .c] ∈ (csgToNLBA anbncnCSG).lang ∧ [.a, .b] ∉ (csgToNLBA anbncnCSG).lang)) ∧
    -- (3) Full Chomsky hierarchy `REG ⊆ CFL ⊊ CSL = NLBA` (via `PNP.FiniteAutomata`):
    (∀ (T : Type) [Fintype T] [DecidableEq T] (L : Language T), L.IsRegular → L.IsContextFree) ∧
    -- (4) Direct `NLBA` → Savitch `O(n²)` simulation (via `PNP.CKSAPTimeEqPSPACETheorem`):
    (∀ (Q Γ T : Type) [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (M : NLBA Q Γ T) (w : List T),
      let U : Finset (LBAConfig Q Γ w.length) := Finset.univ
      let W : ℕ := Nat.size (Fintype.card (LBAConfig Q Γ w.length))
      M.accepts w ↔
        (PNP.CKSAlternatingTimeVsSpaceCore.savitchATM
          (PNP.CKSAPTimeEqPSPACETheorem.encEdge (nlbaToATM M w.length) U)
          (PNP.CKSAPTimeEqPSPACETheorem.encGoal (nlbaToATM M w.length) U) W).eval
          (W * (W + 2) + W + 1)
          (.target (PNP.CKSAPTimeEqPSPACETheorem.encode U W (M.initConfig w)) W []) = true) ∧
    -- (5) Live `PNP.GrandBarrierSynthesis` constructive separations & barrier synthesis:
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨fun _ _ _ L => kuroda64_csg_eq_nlba L,
   kuroda64_decidability_and_strict_cfl_separation,
   fun _ _ _ _ h => kuroda64_regular_subset_cfl h,
   fun _ _ _ _ _ _ _ M w => (kuroda64_nlba_savitch_midpoint_simulation M w).1,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandBarrierCapstone

end PNP.LinearBoundedAutomataKuroda64Atlas
