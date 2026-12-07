/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Greib73UniversalCompletenessTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Greibach's Hardest Context-Free Language Atlas: Greibach (1973)

This capstone atlas assembles the four-module formalization of Sheila A. Greibach, *The Hardest
Context-Free Language*, SIAM Journal on Computing 2(4):304–310 (1973),
`doi:10.1137/0202025`, along the chain
`Greib73BinaryDyckAndGNFCore` → `Greib73HardestCFLConstructionCore` →
`Greib73UniversalCompletenessTheorem` → `HardestCFLGreibach73Atlas`, and connects it via five
verified bridges to existing automata, alternating complexity, relativized `PSPACE`, time–space
tradeoff, and barrier-synthesis modules in the repository.

## Pillars

1. **Grammars, GNF, `Dyck₂`, and Machine/Circuit Pullbacks (`PNP.Greib73BinaryDyckAndGNFCore`):**
   - Concrete CFGs (`G73CFG`), sentential equivalence, constructive 2-Greibach Normal Form
     conversion (`toGNF_nonempty`), inductive vs. stack-balanced `Dyck₂`
     (`dyck2_iff_stack_balanced`), fixed-width 3-bit binary code (`binEncodeWord_injective`),
     transducer-product `invHom_preserves_cfl`, concrete off-line read-only-input Turing machine
     `HomTM` with lockstep virtual-head compiler `invHomTM` (`invHom_preserves_time_space`,
     `invHom_preserves_tmPolyTime`, `invHom_preserves_tmLogSpace`,
     `invHom_preserves_tmLinearTime`), and concrete Boolean circuits `BoolCircuit`
     (`invHom_preserves_circuitNC`).
2. **Greibach's `L₀` and GNF-to-Homomorphism Compiler (`PNP.Greib73HardestCFLConstructionCore`):**
   - Exact definition of `hardestCFL` (`L₀`) over 6 symbols and `hardestCFLBin` over `{0, 1}`.
   - Constructive 4-nonterminal CFG `hardestCFL_cfg` proving `greib73_hardestCFL_isCFL`.
   - Exact stack-frame compiler `compileGNFToHom` (and fixed-width padded `compileGNFToFixedBinHom`)
     with bidirectional simulation `greib73_mem_gnf_iff_hom_mem_hardestCFL`.
3. **Universal Completeness, Complexity Collapses & Sharpness
   (`PNP.Greib73UniversalCompletenessTheorem`):**
   - Flagship Theorem 1 (`greib73_hardest_cfl_theorem`): universal inverse-homomorphism
     completeness for every CFL over 6 symbols and over `{0, 1}`.
   - Flagship Theorem 2 (`greib73_complexity_collapse_corollaries`): universal constant-factor
     time/space transfer and exact collapse equivalences for `L`, `DTIME(O(n))`, `P`, and `NC`.
   - Flagship Theorem 3 (`greib73_sharpness_and_concrete_witnesses`): unconditional non-regularity
     of `L₀` and `L₀_bin`, non-universality of `Dyck₂` under inverse homomorphism alone, and
     four kernel-verified `{ aⁿ bⁿ | n ≥ 1 }` witnesses.
4. **Five Cross-Module Bridges (Sections 1–5 of this module):**
   - **Section 1 (`PNP.FiniteAutomata`):** Links `FiniteAutomata.list_language_regular` and
     `FiniteAutomata.compile` to `invHom_preserves_isRegular` and `hardestCFL_not_regular`,
     proving that every finite truncation of `L₀` compiles to an executable DFA while `L₀` and
     `L₀_bin` themselves are neither regular nor finite.
   - **Section 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Constructs an explicit `O(log n)`-space
     CYK alternating machine `cykATM` (`PNP.CKSAlternatingTMCore.ATM`) deciding any pure
     `CNFGrammar` (hence `hardestCFL`, `hardestCFLBin`, and every CFL!) within space
     `3 · Nat.size |w|` and alternation depth `2 · |w|`, placing `L₀` inside
     `LogCFL ⊆ ALOGSPACE = P ⊆ PSPACE` alongside `CKS`'s `alogspace_p_simulations`.
   - **Section 3 (`PNP.SelfReduciblePSPACE`):** Contrasts single-homomorphism universality of `L₀`
     for `CFL` against relativized `PSPACE` universality of `OracleQBF.Sat A` (`TQBF^A`), where
     `no_uniform_qbf_collapsing_solver` refutes any uniform polynomial solver across all
     `QBFCollapsingOracle A`.
   - **Section 4 (`PNP.SATTimeSpaceTradeoff`):** Contrasts the open `O(n)`-time vs. `O(n^ω)`
     recognition complexity of `L₀` (equivalent to all of `CFL` via
     `greib73_cfl_linear_time_iff_L0_linear_time`) against Fortnow–Lipton indirect
     diagonalization lower bounds for `SAT` (`two_round_indirect_diag_contradiction`,
     `indirect_diag_barrier_model`).
   - **Section 5 (`PNP.GrandBarrierSynthesis`):** Synthesizes Greibach's 1973 single-problem
     homomorphism completeness with the repository's unconditional constructive separations and
     the seven-way `SAT ∉ P` equivalence.

## Scope & Open-Problem Notes

- **Empty-word convention:** Because strict GNF grammars generate only nonempty words, Greibach's
  universal reduction takes the form `L \ {[]} = h⁻¹(L₀)` in general, and `L = h⁻¹(L₀ ∪ {ε})`
  whenever `[] ∈ L`. On concrete off-line Turing machines (`HomTM`), patching acceptance on `[]`
  costs strictly `+ 2` transitions and `0` work-tape cells (`inTMTimeSpace_patch_nil`), and on
  concrete Boolean circuits (`BoolCircuit`) it costs `0` overhead (`inCircuitNC_patch_nil`).
- **Open complexity status of `L₀`:** Whether `hardestCFL ∈ L` (`CFL ⊆ DSPACE(log n)`), whether
  `hardestCFLBin ∈ NC¹`, and whether `hardestCFL ∈ DTIME(O(n))` remain major open questions in
  complexity theory; this atlas proves the exact equivalences with all of `CFL` and the explicit
  `O(log n)`-space CYK alternating upper bound (`LogCFL ⊆ ALOGSPACE = P`), while leaving the
  open deterministic `L` and `O(n)`-time questions completely unresolved.
-/

namespace PNP.HardestCFLGreibach73Atlas

open PNP.Greib73BinaryDyckAndGNFCore
open PNP.Greib73HardestCFLConstructionCore
open PNP.Greib73UniversalCompletenessTheorem

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (Finite DFAs vs. Non-Regular `L₀`) -/

/-- No finite word list `words` can recognize `hardestCFL`, since every finite language is
    regular via `PNP.FiniteAutomata.list_language_regular` whereas `hardestCFL` is not regular. -/
theorem hardestCFL_not_finite_list (words : List (List G73Sym)) :
    ¬ (∀ w, hardestCFL w ↔ w ∈ words) := by
  intro hfin
  have hreg : Language.IsRegular ({w : List G73Sym | w ∈ words} : Language G73Sym) :=
    PNP.FiniteAutomata.list_language_regular words
  have heq : ({w : List G73Sym | w ∈ words} : Language G73Sym) =
      ({w : List G73Sym | hardestCFL w} : Language G73Sym) := by
    ext w; exact (hfin w).symm
  rw [heq] at hreg
  exact hardestCFL_not_regular hreg

/-- No finite binary word list can recognize `hardestCFLBin`. -/
theorem hardestCFLBin_not_finite_list (words : List (List Bool)) :
    ¬ (∀ u, hardestCFLBin u ↔ u ∈ words) := by
  intro hfin
  have hreg : Language.IsRegular ({u : List Bool | u ∈ words} : Language Bool) :=
    PNP.FiniteAutomata.list_language_regular words
  have heq : ({u : List Bool | u ∈ words} : Language Bool) =
      ({u : List Bool | hardestCFLBin u} : Language Bool) := by
    ext u; exact (hfin u).symm
  rw [heq] at hreg
  exact hardestCFLBin_not_regular hreg

/-- Any inverse homomorphic pullback of a finite list language compiled by
    `PNP.FiniteAutomata.compile` remains regular. -/
theorem invHom_compile_regular {T₁ T₂ : Type} [DecidableEq T₂]
    (h : T₁ → List T₂) (words : List (List T₂)) :
    Language.IsRegular ({w : List T₁ | homWord h w ∈ (PNP.FiniteAutomata.compile words).accepts} :
      Language T₁) := by
  have hreg : Language.IsRegular (PNP.FiniteAutomata.compile words).accepts := by
    have h1 := PNP.FiniteAutomata.list_language_regular words
    have heq : (PNP.FiniteAutomata.compile words).accepts = {u : List T₂ | u ∈ words} := by
      ext u; exact PNP.FiniteAutomata.compile_accepts words u
    rwa [heq]
  exact invHom_preserves_isRegular h hreg

/-- **Bridge 1 (`bridge_finiteAutomata_nonregular_and_infinite`):**
    Pairs the concrete executable DFA compiler of `PNP.FiniteAutomata` (deciding any finite
    subset of `L₀` witnesses) with the unconditional non-regularity and infinitude of both
    `hardestCFL` and `hardestCFLBin`. -/
theorem bridge_finiteAutomata_nonregular_and_infinite :
    (¬ Language.IsRegular ({w : List G73Sym | hardestCFL w} : Language G73Sym)) ∧
    (¬ Language.IsRegular ({u : List Bool | hardestCFLBin u} : Language Bool)) ∧
    (∀ words : List (List G73Sym), ¬ (∀ w, hardestCFL w ↔ w ∈ words)) ∧
    (∀ words : List (List Bool), ¬ (∀ u, hardestCFLBin u ↔ u ∈ words)) ∧
    (∀ (words : List (List G73Sym)) (w : List G73Sym),
      PNP.FiniteAutomata.decideWord words w = true ↔ w ∈ words) :=
  ⟨hardestCFL_not_regular, hardestCFLBin_not_regular,
   hardestCFL_not_finite_list, hardestCFLBin_not_finite_list,
   PNP.FiniteAutomata.decideWord_iff⟩

/-! ## Section 2: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (`CFL ⊆ LogCFL ⊆ ALOGSPACE = P`) -/

/-- Configuration of the log-space CYK alternating machine for a `CNFGrammar` over `Fin k`:
    either an existential span query `(A, i, j)` or a universal binary-split query
    `(B, C, i, m, j)`. -/
inductive CYKCfg (k : Nat) where
  -- Existential node: verify `A` derives `w[i..j)`.
  | check (A : Fin k) (i j : Nat)
  -- Universal node: verify both `B ⇒ w[i..m)` and `C ⇒ w[m..j)`.
  | split (B C : Fin k) (i m j : Nat)
  deriving DecidableEq

/-- Bit-length space measure of a `CYKCfg`: tracks the binary sizes of the span endpoints
    `(i, j)` (and midpoint `m`), bounded by `3 · Nat.size |w| = O(log |w|)`. -/
def cykSize {k : Nat} : CYKCfg k → Nat
  | .check _ i j => Nat.size i + Nat.size j
  | .split _ _ i m j => Nat.size i + Nat.size m + Nat.size j

/-- Explicit alternating Turing machine (`PNP.CKSAlternatingTMCore.ATM`) executing top-down
    CYK parsing for any pure `CNFGrammar (Fin k) T` on input `w`. -/
def cykATM {k : Nat} {T : Type} [DecidableEq T]
    (G : CNFGrammar (Fin k) T) (w : List T) :
    PNP.CKSAlternatingTMCore.ATM (CYKCfg k) where
  mode
    | .check A i j =>
      if _hlen : j = i + 1 then
        match w[i]? with
        | some a => if (A, a) ∈ G.term then .acc else .rej
        | none => .rej
      else if i + 1 < j then .exist else .rej
    | .split _ _ _ _ _ => .univ
  next
    | .check A i j =>
      if i + 1 < j then
        (G.bin.filter fun r => decide (r.1 = A)).flatMap fun (_, B, C) =>
          (List.range (j - i - 1)).map fun d => .split B C i (i + 1 + d) j
      else []
    | .split B C i m j => [.check B i m, .check C m j]

/-- Helper bounding indices reachable in `cykATM G w` within `[0, w.length]`. -/
private def CYKBounded {k : Nat} (n : Nat) : CYKCfg k → Prop
  | .check _ i j => i ≤ j ∧ j ≤ n
  | .split _ _ i m j => i ≤ m ∧ m ≤ j ∧ j ≤ n

/-- Every reachable configuration from a bounded `CYKCfg` remains bounded by `n`. -/
private theorem cykATM_reach_bounded {k : Nat} {T : Type} [DecidableEq T]
    (G : CNFGrammar (Fin k) T) (w : List T) {n : Nat} :
    ∀ {steps : Nat} {c d : CYKCfg k},
      (cykATM G w).Reach steps c d → CYKBounded n c → CYKBounded n d := by
  intro steps c d hreach
  induction hreach with
  | refl _ => exact id
  | @step c1 c2 c3 _ _ hnext _ ih =>
    intro hc1
    apply ih
    cases c1 with
    | check A i j =>
      simp only [cykATM] at hnext
      split_ifs at hnext with hlt
      · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map,
          List.mem_range] at hnext
        rcases hnext with ⟨⟨A', B, C⟩, _, d0, hd0, rfl⟩
        rcases hc1 with ⟨_, hjn⟩
        exact ⟨by omega, by omega, hjn⟩
      · simp at hnext
    | split B C i m j =>
      simp only [cykATM, List.mem_cons, List.not_mem_nil, or_false] at hnext
      rcases hc1 with ⟨him, hmj, hjn⟩
      rcases hnext with rfl | rfl
      · exact ⟨him, him.trans (hmj.trans hjn) |> fun _ => hmj.trans hjn⟩
      · exact ⟨hmj, hjn⟩

/-- **Logarithmic Alternating Space Bound for CYK (`cykATM_spaceBound`):**
    From the root span `(G.start, 0, |w|)`, every reachable configuration of `cykATM G w` has
    `cykSize ≤ 3 · Nat.size |w| = O(log |w|)`. -/
theorem cykATM_spaceBound {k : Nat} {T : Type} [DecidableEq T]
    (G : CNFGrammar (Fin k) T) (w : List T) :
    (cykATM G w).SpaceBound cykSize (3 * Nat.size w.length) (.check G.start 0 w.length) := by
  intro steps d hreach
  have hb : CYKBounded w.length d :=
    cykATM_reach_bounded G w hreach ⟨Nat.zero_le _, le_refl _⟩
  cases d with
  | check A i j =>
    rcases hb with ⟨hij, hjn⟩
    have h1 : Nat.size i ≤ Nat.size w.length := Nat.size_le_size (hij.trans hjn)
    have h2 : Nat.size j ≤ Nat.size w.length := Nat.size_le_size hjn
    simp only [cykSize]
    omega
  | split B C i m j =>
    rcases hb with ⟨him, hmj, hjn⟩
    have h1 : Nat.size i ≤ Nat.size w.length := Nat.size_le_size (him.trans (hmj.trans hjn))
    have h2 : Nat.size m ≤ Nat.size w.length := Nat.size_le_size (hmj.trans hjn)
    have h3 : Nat.size j ≤ Nat.size w.length := Nat.size_le_size hjn
    simp only [cykSize]
    omega

/-- Slice substring helper `(w.drop i).take (j - i)`. -/
def subSlice {T : Type} (w : List T) (i j : Nat) : List T :=
  (w.drop i).take (j - i)

/-- Length of `subSlice w i j` when `i ≤ j ≤ w.length`. -/
private theorem subSlice_length {T : Type} (w : List T) {i j : Nat}
    (hij : i ≤ j) (hjn : j ≤ w.length) :
    (subSlice w i j).length = j - i := by
  simp only [subSlice, List.length_take, List.length_drop]
  omega

/-- Single-element slice `subSlice w i (i + 1)` equals `[w[i]]`. -/
private theorem subSlice_succ {T : Type} (w : List T) {i : Nat} (hi : i < w.length) :
    subSlice w i (i + 1) = [w[i]'hi] := by
  simp only [subSlice, Nat.add_sub_cancel_left]
  rw [List.drop_eq_getElem_cons hi]
  rfl

/-- Splitting `subSlice w i j` at midpoint `i ≤ m ≤ j`. -/
private theorem subSlice_split {T : Type} (w : List T) {i m j : Nat}
    (him : i ≤ m) (hmj : m ≤ j) :
    subSlice w i m ++ subSlice w m j = subSlice w i j := by
  simp only [subSlice]
  have h1 : m - i + (j - m) = j - i := by omega
  have h2 : w.drop m = (w.drop i).drop (m - i) := by
    rw [List.drop_drop]
    congr 1; omega
  rw [h2, ← h1, List.take_add]

/-- Direct soundness of `cykATM G w` at ANY depth `t`: every accepting game tree yields a
    genuine `CNFDerives G` parse tree. -/
theorem cykATM_eval_sound {k : Nat} {T : Type} [DecidableEq T]
    (G : CNFGrammar (Fin k) T) (w : List T) :
    ∀ (t : Nat) (A : Fin k) (i j : Nat),
      j ≤ w.length →
      (cykATM G w).eval t (.check A i j) = true →
      CNFDerives G A (subSlice w i j) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro A i j hjn hev
    cases t with
    | zero =>
      rw [PNP.CKSAlternatingTMCore.ATM.eval_zero_iff] at hev
      simp only [cykATM] at hev
      split_ifs at hev with hj hgt
      · cases hget : w[i]? with
        | none => simp [hget] at hev
        | some a =>
          simp only [hget] at hev
          split_ifs at hev with ht
          · have hi : i < w.length := by omega
            have ha : w[i]'hi = a := by
              rw [List.getElem?_eq_getElem hi] at hget
              exact Option.some.inj hget
            rw [hj, subSlice_succ w hi, ha]
            exact CNFDerives.term ht
    | succ t1 =>
      by_cases hj : j = i + 1
      · subst hj
        have hi : i < w.length := by omega
        have hmode : (cykATM G w).mode (.check A i (i + 1)) =
            if (A, w[i]'hi) ∈ G.term then .acc else .rej := by
          simp [cykATM, List.getElem?_eq_getElem hi]
        by_cases ht : (A, w[i]'hi) ∈ G.term
        · rw [subSlice_succ w hi]; exact CNFDerives.term ht
        · simp only [ht, ite_false] at hmode
          rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_rej _ hmode] at hev
          cases hev
      · by_cases hgt : i + 1 < j
        · have hmode : (cykATM G w).mode (.check A i j) = .exist := by
            simp [cykATM, hj, hgt]
          rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_exist _ hmode] at hev
          rcases hev with ⟨d, hd, hdev⟩
          simp only [cykATM, hgt, ite_true, List.mem_flatMap, List.mem_filter,
            decide_eq_true_eq, List.mem_map, List.mem_range] at hd
          rcases hd with ⟨⟨A', B, C⟩, ⟨hbin, rfl⟩, d0, hd0, rfl⟩
          cases t1 with
          | zero =>
            rw [PNP.CKSAlternatingTMCore.ATM.eval_zero_iff] at hdev
            simp [cykATM] at hdev
          | succ t2 =>
            rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_univ _
              (show (cykATM G w).mode _ = .univ from rfl)] at hdev
            have hB := ih t2 (by omega) B i (i + 1 + d0) (by omega)
              (hdev (.check B i (i + 1 + d0)) (by simp [cykATM]))
            have hC := ih t2 (by omega) C (i + 1 + d0) j hjn
              (hdev (.check C (i + 1 + d0) j) (by simp [cykATM]))
            rw [← subSlice_split w (i := i) (m := i + 1 + d0) (j := j) (by omega) (by omega)]
            exact CNFDerives.bin hbin hB hC
        · have hmode : (cykATM G w).mode (.check A i j) = .rej := by
            simp [cykATM, hj, hgt]
          rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_rej _ hmode] at hev
          cases hev

/-- Completeness of `cykATM G w`: every CNF derivation of `subSlice w i j` accepts within
    alternation depth `2 * (j - i)`. -/
theorem cykATM_eval_complete {k : Nat} {T : Type} [DecidableEq T]
    (G : CNFGrammar (Fin k) T) (w : List T) :
    ∀ (len : Nat) (A : Fin k) (i j : Nat),
      j - i = len → 1 ≤ len → j ≤ w.length →
      CNFDerives G A (subSlice w i j) →
      (cykATM G w).eval (2 * len) (.check A i j) = true := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro A i j hlen hpos hjn hd
    by_cases h1 : len = 1
    · subst h1
      have hj : j = i + 1 := by omega
      have hi : i < w.length := by omega
      subst hj
      rw [subSlice_succ w hi] at hd
      have hmode : (cykATM G w).mode (.check A i (i + 1)) =
          if (A, w[i]'hi) ∈ G.term then .acc else .rej := by
        simp [cykATM, List.getElem?_eq_getElem hi]
      generalize hs_eq : [w[i]'hi] = s at hd
      cases hd with
      | term ht =>
        have ha : w[i]'hi = _ := (List.cons.inj hs_eq).1
        rw [← ha] at ht
        simp only [ht, ite_true] at hmode
        exact PNP.CKSAlternatingTMCore.ATM.eval_acc (M := cykATM G w) (2 * 1) hmode
      | @bin _ B C u v _ hB hC =>
        have hge1 : ∀ {X s}, CNFDerives G X s → 1 ≤ s.length := by
          intro X s hs
          induction hs with
          | term _ => simp
          | bin _ _ _ ih1 ih2 => simp only [List.length_append]; omega
        have := hge1 hB
        have := hge1 hC
        have htot := congrArg List.length hs_eq
        simp only [List.length_append, List.length_singleton] at htot
        omega
    · have hgt : i + 1 < j := by omega
      have hmode : (cykATM G w).mode (.check A i j) = .exist := by
        simp only [cykATM]
        split_ifs with heq
        · omega
        · rfl
      have h2len : 2 * len = (2 * (len - 1) + 1) + 1 := by omega
      rw [h2len, PNP.CKSAlternatingTMCore.ATM.eval_succ_exist _ hmode]
      generalize hs_eq : subSlice w i j = s at hd
      cases hd with
      | @term _ a _ =>
        have hL := subSlice_length w (i := i) (j := j) (by omega) hjn
        have hL1 := congrArg List.length hs_eq
        simp only [List.length_singleton, hL] at hL1
        omega
      | @bin _ B C u v hbin hB hC =>
        have hge1 : ∀ {X s}, CNFDerives G X s → 1 ≤ s.length := by
          intro X s hs
          induction hs with
          | term _ => simp
          | bin _ _ _ ih1 ih2 => simp only [List.length_append]; omega
        have hu1 : 1 ≤ u.length := hge1 hB
        have hv1 : 1 ≤ v.length := hge1 hC
        have huv_eq : u ++ v = subSlice w i j := hs_eq.symm
        have huv_len : u.length + v.length = len := by
          have := congrArg List.length huv_eq
          rw [List.length_append, subSlice_length w (by omega) hjn] at this
          omega
        let m := i + u.length
        let d0 := u.length - 1
        have hm_eq : i + 1 + d0 = m := by omega
        have hd0 : d0 < j - i - 1 := by omega
        have hsp := subSlice_split w (i := i) (m := m) (j := j) (by omega) (by omega)
        have heq : u ++ v = subSlice w i m ++ subSlice w m j := huv_eq.trans hsp.symm
        have hlu : u.length = (subSlice w i m).length := by
          rw [subSlice_length w (by omega) (by omega)]; omega
        have hu_eq : u = subSlice w i m := (List.append_inj heq hlu).1
        have hv_eq : v = subSlice w m j := (List.append_inj heq hlu).2
        have hB_ev : (cykATM G w).eval (2 * u.length) (.check B i m) = true :=
          ih u.length (by omega) B i m (by omega) hu1 (by omega) (hu_eq ▸ hB)
        have hC_ev : (cykATM G w).eval (2 * v.length) (.check C m j) = true :=
          ih v.length (by omega) C m j (by omega) hv1 hjn (hv_eq ▸ hC)
        have hB_mono := PNP.CKSAlternatingTMCore.ATM.eval_mono_le (cykATM G w)
          (show 2 * u.length ≤ 2 * (len - 1) by omega) hB_ev
        have hC_mono := PNP.CKSAlternatingTMCore.ATM.eval_mono_le (cykATM G w)
          (show 2 * v.length ≤ 2 * (len - 1) by omega) hC_ev
        refine ⟨.split B C i (i + 1 + d0) j, ?_, ?_⟩
        · simp only [cykATM, hgt, ite_true, List.mem_flatMap, List.mem_filter,
            decide_eq_true_eq, List.mem_map, List.mem_range]
          exact ⟨(A, B, C), ⟨hbin, rfl⟩, d0, hd0, rfl⟩
        · rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_univ _
            (show (cykATM G w).mode _ = .univ from rfl)]
          intro c hc
          simp only [cykATM, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · rwa [hm_eq]
          · rwa [hm_eq]

/-- Exact soundness and completeness of the CYK alternating machine `cykATM G w` at depth
    `2 * (j - i)`. -/
theorem cykATM_eval_iff {k : Nat} {T : Type} [DecidableEq T]
    (G : CNFGrammar (Fin k) T) (w : List T) (len : Nat) (A : Fin k) (i j : Nat)
    (hlen : j - i = len) (hpos : 1 ≤ len) (hjn : j ≤ w.length) :
    (cykATM G w).eval (2 * len) (.check A i j) = true ↔ CNFDerives G A (subSlice w i j) :=
  ⟨cykATM_eval_sound G w (2 * len) A i j hjn,
   cykATM_eval_complete G w len A i j hlen hpos hjn⟩

/-- **Bridge 2 (`bridge_cks_hardestCFL_in_logSpace_ATM`):**
    1. Every context-free language `L` (and in particular `hardestCFL` and `hardestCFLBin`) has
       an explicit CNF grammar `G` whose nonempty membership is decided exactly by the
       `O(log n)`-space alternating machine `cykATM G w` at depth `2 · |w|` and space
       `3 · Nat.size |w|`, placing `L₀` inside `LogCFL ⊆ ALOGSPACE`.
    2. Pairs this directly with `PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations`
       (`ALOGSPACE = P`) and `apspace_exptime_simulations` (`APSPACE = EXPTIME`). -/
theorem bridge_cks_hardestCFL_in_logSpace_ATM :
    (∀ {T : Type} [DecidableEq T] (L : List T → Prop), IsCFL L →
      ∃ (k : Nat) (G : CNFGrammar (Fin k) T), ∀ w : List T, w ≠ [] →
        ((cykATM G w).eval (2 * w.length) (.check G.start 0 w.length) = true ↔ L w) ∧
        (cykATM G w).SpaceBound cykSize (3 * Nat.size w.length) (.check G.start 0 w.length)) ∧
    (∃ (k : Nat) (G : CNFGrammar (Fin k) Bool), ∀ w : List Bool, w ≠ [] →
      ((cykATM G w).eval (2 * w.length) (.check G.start 0 w.length) = true ↔ hardestCFLBin w) ∧
      (cykATM G w).SpaceBound cykSize (3 * Nat.size w.length) (.check G.start 0 w.length)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c : ℕ),
        ∀ x : List Bool,
          (L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card)) := by
  have hgen : ∀ {T : Type} [DecidableEq T] (L : List T → Prop), IsCFL L →
      ∃ (k : Nat) (G : CNFGrammar (Fin k) T), ∀ w : List T, w ≠ [] →
        ((cykATM G w).eval (2 * w.length) (.check G.start 0 w.length) = true ↔ L w) ∧
        (cykATM G w).SpaceBound cykSize (3 * Nat.size w.length) (.check G.start 0 w.length) := by
    intro T _ L hL
    rcases hL with ⟨m, G0, hG0⟩
    let C0 := binToCNF (toBinCFG G0)
    let N0 := BinNT (Fin m) G0
    let e : N0 ≃ Fin (Fintype.card N0) := Fintype.equivFin N0
    let G : CNFGrammar (Fin (Fintype.card N0)) T :=
      { start := e C0.start
        term := C0.term.map fun (A, a) => (e A, a)
        bin := C0.bin.map fun (A, B, C) => (e A, e B, e C) }
    have hG_iff : ∀ A w, CNFDerives G (e A) w ↔ CNFDerives C0 A w := by
      intro A w
      constructor
      · intro h
        suffices ∀ X w, CNFDerives G X w → CNFDerives C0 (e.symm X) w by
          simpa using this (e A) w h
        intro X w hX
        induction hX with
        | term ht =>
          simp only [G, List.mem_map] at ht
          rcases ht with ⟨⟨A', a'⟩, hr', heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          simpa using CNFDerives.term hr'
        | bin hb _ _ ih1 ih2 =>
          simp only [G, List.mem_map] at hb
          rcases hb with ⟨⟨A', B', C'⟩, hr', heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          simp only [Equiv.symm_apply_apply] at ih1 ih2 ⊢
          exact CNFDerives.bin hr' ih1 ih2
      · intro h
        induction h with
        | @term A' a' ht =>
          exact CNFDerives.term (List.mem_map.mpr ⟨(A', a'), ht, rfl⟩)
        | @bin A' B' C' _ _ hb _ _ ih1 ih2 =>
          exact CNFDerives.bin (List.mem_map.mpr ⟨(A', B', C'), hb, rfl⟩) ih1 ih2
    refine ⟨Fintype.card N0, G, fun w hw => ?_⟩
    have hpos : 1 ≤ w.length := List.length_pos_of_ne_nil hw
    have hslice : subSlice w 0 w.length = w := by simp [subSlice]
    refine ⟨?_, cykATM_spaceBound G w⟩
    rw [cykATM_eval_iff G w w.length G.start 0 w.length (by omega) hpos (le_refl _), hslice]
    change CNFDerives G (e C0.start) w ↔ L w
    rw [hG_iff, binToCNF_iff]
    change BinDerives (toBinCFG G0) (.orig G0.start) w ∧ w ≠ [] ↔ L w
    rw [toBinCFG_iff]
    exact ⟨fun h => (hG0 w).mp h.1, fun h => ⟨(hG0 w).mpr h, hw⟩⟩
  refine ⟨hgen, hgen hardestCFLBin greib73_hardestCFLBin_isCFL, fun L hL => ?_⟩
  obtain ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, c, _, hsim⟩ :=
    PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1 L hL
  exact ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, c, fun x => (hsim x).1⟩

/-! ## Section 3: Bridge to `PNP.SelfReduciblePSPACE` (Inverse-Hom Universality vs. `TQBF^A`) -/

/-- **Bridge 3 (`bridge_selfReduciblePSPACE_universality_contrast`):**
    Contrasts two canonical universality phenomena:
    1. **CFL (`hardestCFL`):** A single fixed language `L₀` is universal for all of `CFL` via a
       single non-adaptive symbol-by-symbol inverse homomorphism `h⁻¹(L₀)`, transferring any
       polynomial-time decider for `L₀` uniformly to all CFLs (`greib73_cfl_in_P_iff_L0_in_P`).
    2. **Relativized `PSPACE` (`OracleQBF.Sat A`):** The `PSPACE`-complete closure oracle
       `bstarQBF` satisfies `QBFCollapsingOracle bstarQBF`, yet no single uniform oracle machine
       decides `OracleQBF.Sat A` in oracle-dependent polynomial time across all collapsing
       oracles (`no_uniform_qbf_collapsing_solver`). -/
theorem bridge_selfReduciblePSPACE_universality_contrast :
    (IsCFL hardestCFL ∧
      (∀ {T : Type} [DecidableEq T] (L : List T → Prop), IsCFL L →
        ∃ (h : T → List G73Sym), NonErasing h ∧
          (∀ w, (L w ∧ w ≠ []) ↔ invHom h hardestCFL w)) ∧
      ((∀ {T : Type} [Fintype T] [DecidableEq T] (L : List T → Prop), IsCFL L → InTMPolyTime L) ↔
        InTMPolyTime hardestCFL)) ∧
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
          ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
            PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
            (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨⟨greib73_hardestCFL_isCFL,
    fun L hL => by
      obtain ⟨h, hne, hiff, _⟩ := greib73_hardest_cfl_theorem.2.2.2.2.1 L hL
      exact ⟨h, hne, hiff⟩,
    greib73_cfl_in_P_iff_L0_in_P⟩,
   ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩⟩

/-! ## Section 4: Bridge to `PNP.SATTimeSpaceTradeoff` (Linear-Time `L₀` vs. `SAT` Tradeoffs) -/

/-- **Bridge 4 (`bridge_satTimeSpaceTradeoff_contrast`):**
    Juxtaposes two foundational time–space frontiers:
    1. **Greibach's `L₀` frontier:** Recognizing EVERY context-free language in deterministic
       linear time `O(n)` (or logarithmic space `O(log n)`) is equivalent to recognizing the
       single language `hardestCFL` within the same bound — an open frontier between `O(n)` and
       Valiant's `O(n^ω)` matrix-multiplication algorithm.
    2. **Fortnow–Lipton `SAT` time–space frontier:** Inside any `TimeSpaceSystem`, two-round
       indirect diagonalization unconditionally refutes `SAT ∈ DTIME_SPACE(n^c, n^ε)` whenever
       `D^3 · c^2 · (c + ε) < 2`, with an explicit `barrierModel` showing the `c ≥ 2` ceiling. -/
theorem bridge_satTimeSpaceTradeoff_contrast :
    (((∀ {T : Type} [Fintype T] [DecidableEq T] (L : List T → Prop), IsCFL L → InTMLinearTime L) ↔
        InTMLinearTime hardestCFL) ∧
      ((∀ {T : Type} [Fintype T] [DecidableEq T] (L : List T → Prop), IsCFL L → InTMLogSpace L) ↔
        InTMLogSpace hardestCFL)) ∧
    ((∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang) {c ε : ℚ},
        0 ≤ c → 0 ≤ ε →
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
        sys.D ^ 3 * c ^ 2 * (c + ε) < 2 → False) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨greib73_cfl_linear_time_iff_L0_linear_time, greib73_cfl_in_L_iff_L0_in_L⟩,
   ⟨fun {_} sys {_ _} hc hε hsat hexp =>
      PNP.SATTimeSpaceTradeoff.two_round_indirect_diag_contradiction sys hc hε hsat hexp,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` (Grand Completeness & Barrier Atlas) -/

/-- **Bridge 5 (`hardestCFL_greibach73_grand_synthesis`):**
    Grand synthesis unifying Greibach's 1973 hardest context-free language theorem (universal
    inverse-homomorphism completeness over 6 symbols and `{0, 1}`, machine- and circuit-grounded
    collapse equivalences for `L`/`DTIME(O(n))`/`P`/`NC`, unconditional non-regularity, `Dyck₂`
    contrast, and kernel-verified witnesses) with the repository's unconditional constructive
    separations and the seven-way `SAT ∉ P` equivalence. -/
theorem hardestCFL_greibach73_grand_synthesis :
    -- (1) Greibach 1973 Main Theorem (6-symbol and binary alphabets):
    (IsCFL hardestCFL ∧ IsCFL hardestCFLBin ∧
      (∀ {T : Type} [DecidableEq T] (L : List T → Prop), IsCFL L →
        ∃ (h : T → List G73Sym), NonErasing h ∧
          (∀ w, (L w ∧ w ≠ []) ↔ invHom h hardestCFL w))) ∧
    -- (2) Machine- & Circuit-Grounded Collapse Corollaries (`L`, `O(n)`, `P`, `NC`):
    (((∀ {T : Type} [Fintype T] [DecidableEq T] (L : List T → Prop), IsCFL L → InTMLogSpace L) ↔
        InTMLogSpace hardestCFL) ∧
      ((∀ {T : Type} [Fintype T] [DecidableEq T] (L : List T → Prop), IsCFL L → InTMLinearTime L) ↔
        InTMLinearTime hardestCFL) ∧
      ((∀ (L : List Bool → Prop), IsCFL L → InCircuitNC L) ↔ InCircuitNC hardestCFLBin)) ∧
    -- (3) Sharpness (`L₀ ∉ REG`, `Dyck₂` not invHom-universal, concrete `{aⁿ bⁿ}` witnesses):
    ((¬ Language.IsRegular ({w : List G73Sym | hardestCFL w} : Language G73Sym)) ∧
      (∃ L : List Bool → Prop, IsCFL L ∧
        ∀ h : Bool → List Dyck2Sym, ¬ (∀ w, (L w ∧ w ≠ []) ↔ Dyck2 (homWord h w))) ∧
      hardestCFL (homWord anbnHom [true, false]) ∧
      ¬ hardestCFL (homWord anbnHom [true, true, false])) ∧
    -- (4) Grand Barrier Synthesis (`SAT ∉ P` seven-way equivalence):
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : PNP.GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) :=
  ⟨⟨greib73_hardestCFL_isCFL, greib73_hardestCFLBin_isCFL,
    fun L hL => by
      obtain ⟨h, hne, hiff, _⟩ := greib73_hardest_cfl_theorem.2.2.2.2.1 L hL
      exact ⟨h, hne, hiff⟩⟩,
   ⟨greib73_cfl_in_L_iff_L0_in_L, greib73_cfl_linear_time_iff_L0_linear_time,
    greib73_cfl_in_NC_iff_L0Bin_in_NC⟩,
   ⟨hardestCFL_not_regular, dyck2_not_invHom_universal,
    witness_anbn_ab, witness_anbn_not_aab⟩,
   ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.2.2.2.2.2⟩⟩

end PNP.HardestCFLGreibach73Atlas
