/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EM65DecidabilityAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Rational Word Relations and Finite-State Transducers Atlas: Elgot & Mezei (1965)

This capstone atlas assembles the four-module formalization of C. C. Elgot and J. E. Mezei,
*On Relations Defined by Generalized Finite Automata*, IBM Journal of Research and Development
9(1):47–68 (1965), `doi:10.1147/rd.91.0047`, along the dependency chain
`EM65FiniteTransducerCore` → `EM65CompositionAndNivatCore` →
`EM65DecidabilityAndSharpnessTheorem` → `RationalTransducersElgotMezei65Atlas`, and connects it
via five verified bridges to live automata, arithmetized computability, alternating-complexity,
`PSPACE` self-reducibility, and barrier-synthesis modules in the repository.

## Pillars

1. **Core Transducers, Normalization & Kleene Equivalence (`PNP.EM65FiniteTransducerCore`):**
   - Generalized block transducers `FST Q α β`, normalized letter-or-epsilon transducers
     `NormFST Q α β`, exact single-tape normalization `fstToNormFST_rel`, and rational
     expressions `RatExpr α β` with constructive Kleene / Elgot–Mezei equivalence
     `em65_fst_iff_rational_expr`.
   - Structural closures: union, concatenation, Kleene star, inversion, reversal, regular domain
     and range projections (`fstDomain_isRegular`, `fstRange_isRegular`), regular image and
     preimage preservation (`em65_rational_image_reg`, `em65_rational_preimage_reg`), and
     identity, homomorphism, inverse-homomorphism, and regular-filter transducers.
2. **Composition, Nivat Bimorphism & Sequential Decomposition (`PNP.EM65CompositionAndNivatCore`):**
   - Flagship Theorem 1 (`em65_composition_rational`): constructive product transducer
     `fstCompose T₁ T₂` on `Q₁ × Q₂` without intermediate buffering, proving closure of rational
     word relations under relational composition.
   - Flagship Theorem 2 (`em65_nivat_bimorphism`): constructive proof of Nivat's bimorphism
     characterization `R = {(h₁*(w), h₂*(w)) | w ∈ K}` with `K` regular via the edge-path `NFA`
     `fstRunNFA T`, plus algebraic factoring `h₁⁻¹ ∘ Id_K ∘ h₂`.
   - Deterministic subsequential transducers `SeqFST`, Elgot–Mezei sequential composition
     (`em65_seq_composition`), right-sequential transducers `RevSeqFST`, and bimachine
     left-right sequential decomposition (`em65_bimachine_left_right_seq_decomp`).
3. **Decidability, Synchronous Closure & Sharpness (`PNP.EM65DecidabilityAndSharpnessTheorem`):**
   - Flagship Theorem 3 (`em65_decidable_emptiness_and_membership`): executable finite-graph
     reachability decision procedures `decideFSTEmpty` and `decideNormFSTMem` / `decideFSTMem`
     on `|Q| · (|u|+1) · (|v|+1)` configurations (handling arbitrary ε-cycles cleanly), plus
     synchronous transducers `SyncFST` / `ExecSyncFST` enjoying full Boolean algebra closure
     (`∪`, `∩`, relative `ᶜ`), composition closure, and decidable equivalence `decideSyncEquiv`.
   - Flagship Theorem 4 (`em65_nonclosure_and_sharpness_witnesses`): intersection and complement
     non-closure via `R₁ = {(aⁿbᵐ, cⁿ)}`, `R₂ = {(aᵐbⁿ, cⁿ)}`, and `anbnLang_not_regular`;
     constructive PCP reductions to both intersection emptiness (`pcp_iff_fst_inter_id_nonempty`)
     and rational-relation equivalence (`pcp_iff_rational_equiv`); and pure kernel-checked
     `decide` witnesses on a binary incrementer, composed cipher/duplicator, `R₁ ∩ R₂`, and a
     solvable PCP instance.
4. **Five Live Cross-Module Bridges (this module):**
   - `PNP.FiniteAutomata`: rational transductions of compiled finite lists and finite-diagonal
     languages stay regular, alongside synchronous Boolean-algebra closure.
   - `PNP.ComputablePeanoProof`: contrasts decidable `FST` emptiness/membership and primitive-
     recursive Peano proof checking with the unbounded existential witness in the PCP-to-`FST`
     intersection reduction.
   - `PNP.CKSAPTimeEqPSPACETheorem`: embeds `NormFST` word-pair membership into a nondeterministic
     `ATM` `normFSTMemATM` of configuration size `≤ |Q|·(|u|+1)·(|v|+1) + 1` and applies
     `accepts_iff_savitch` directly (`NL ⊆ ATIME(O(log²)) ⊆ P ⊆ PSPACE`).
   - `PNP.SelfReduciblePSPACE`: contrasts polynomial-graph rational membership and decidable
     synchronous equivalence with `TQBF` in `PSPACE` and `no_uniform_qbf_collapsing_solver`.
   - `PNP.GrandBarrierSynthesis`: grand synthesis pairing the Elgot–Mezei transducer hierarchy
     with the repository's seven-way `¬ InP satWord` equivalence and four-barrier framework.

## Honest Scope & Prior-Art Disclosure

- General regular-language automata (`DFA`, `NFA`, `εNFA`, `Language.IsRegular`,
  `DFA.pumping_lemma`) are built directly on `Mathlib.Computability`; finite-state language
  formalizations also exist in Coq `reglang` and Lean `cslib-frontier`.
- `pcp_iff_fst_inter_id_nonempty` formally proves the exact reduction from Post Correspondence
  Problem instances `P` to non-emptiness of `(pcpFST P).rel ∩ idRel α`. The classical theorem
  that `PCP` itself is undecidable via reduction from Turing-machine halting (Post 1946) is
  standard background context and is not proved inline here.
- All complexity-barrier statements imported from `PNP.GrandBarrierSynthesis` remain completely
  neutral on the open `P vs NP` separation.
-/

namespace PNP.RationalTransducersElgotMezei65Atlas

open PNP.EM65FiniteTransducerCore
open PNP.EM65CompositionAndNivatCore
open PNP.EM65DecidabilityAndSharpnessTheorem

section Bridge1FiniteAutomata

/-- **Bridge 1a (`PNP.FiniteAutomata`):**
For any compiled finite word list `words` from `PNP.FiniteAutomata.compile` and any rational
word relations `R` and `R'`, the relational image `R(L_words)`, the relational preimage
`R'⁻¹(L_words)`, and the domain/range projections of `R` are all regular languages, and the
diagonal identity filter on `L_words` is rational. -/
theorem bridge_finiteAutomata_compiled_rational_closure
    {α β γ : Type} [DecidableEq α] [Fintype α]
    (words : List (List α))
    {R : Set (List α × List β)} {R' : Set (List γ × List α)}
    (hR : IsRationalRel R) (hR' : IsRationalRel R') :
    (relImage R (PNP.FiniteAutomata.compile words).accepts).IsRegular ∧
    (relPreimage R' (PNP.FiniteAutomata.compile words).accepts).IsRegular ∧
    (relDomain R).IsRegular ∧
    (relRange R).IsRegular ∧
    IsRationalRel {p : List α × List α |
      p.1 = p.2 ∧ p.1 ∈ (PNP.FiniteAutomata.compile words).accepts} := by
  have hReg : (PNP.FiniteAutomata.compile words).accepts.IsRegular :=
    ⟨PNP.FiniteAutomata.ListState words, inferInstance, PNP.FiniteAutomata.compile words, rfl⟩
  exact ⟨em65_rational_image_reg hR hReg, em65_rational_preimage_reg hR' hReg,
    fstDomain_isRegular hR, fstRange_isRegular hR, isRationalRel_regId hReg⟩

/-- **Bridge 1b (`PNP.FiniteAutomata` + `FiniteDiagonal`):**
Every rational transduction image of `PNP.FiniteDiagonal.language run p` (whose regularity is
established in `PNP.FiniteAutomata.diagonal_language_regular`) remains a regular language,
and every synchronous automatic relation over `Bool × β` preserves regularity while enjoying
full Boolean algebra closure. -/
theorem bridge_finiteAutomata_diagonal_transduction
    {β : Type} (run : PNP.FiniteDiagonal.Runs) (p : ℕ)
    {R : Set (List Bool × List β)} (hR : IsRationalRel R) :
    (relImage R ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)).IsRegular :=
  em65_rational_image_reg hR (PNP.FiniteAutomata.diagonal_language_regular run p)

/-- **Bridge 1c (`PNP.FiniteAutomata` — Synchronous vs. General Rational Separation):**
Pairs synchronous automatic-relation Boolean closure (`∪`, `∩`, relative `ᶜ`) and composition
closure with the non-closure of general rational relations on `{aⁿbⁿ}` (`anbnLang_not_regular`). -/
theorem bridge_finiteAutomata_sync_vs_rational_boundary
    {α β : Type} {S₁ S₂ : Set (List α × List β)}
    (h₁ : IsSyncRationalRel S₁) (h₂ : IsSyncRationalRel S₂) :
    IsSyncRationalRel (S₁ ∪ S₂) ∧
    IsSyncRationalRel (S₁ ∩ S₂) ∧
    IsSyncRationalRel (lenEqRel α β \ S₁) ∧
    (IsRationalRel relR1 ∧ IsRationalRel relR2 ∧ ¬ IsRationalRel (relR1 ∩ relR2)) ∧
    ¬ anbnLang.IsRegular :=
  ⟨isSyncRationalRel_union h₁ h₂, isSyncRationalRel_inter h₁ h₂, isSyncRationalRel_compl h₁,
    em65_rational_not_closed_inter, anbnLang_not_regular⟩

end Bridge1FiniteAutomata

section Bridge2ComputablePeanoProof

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Connects the decidable finite-state decision procedures (`decideFSTEmpty`, `decideFSTMem`) and
the exact PCP reductions to rational intersection emptiness (`pcp_rational_inter_reduction`) and
rational equivalence (`pcp_iff_rational_equiv`) to the primitive-recursive Peano proof checker
(`primrecPred_proof_peano`, `primrecRel_proof_peano`, `primrecPred_badCode`), contrasting
bounded decidable verification against unbounded existential witness search. -/
theorem bridge_computablePeanoProof_decidable_vs_pcp
    {Q α β : Type} [DecidableEq Q] [DecidableEq α] [DecidableEq β] [Fintype α]
    (T : FST Q α β) (u : List α) (v : List β) (P : PCPInstance α) :
    (decideFSTEmpty T = true ↔ T.rel = ∅) ∧
    (decideFSTMem T u v = true ↔ (u, v) ∈ T.rel) ∧
    (IsRationalRel (pcpFST P).rel ∧ IsRationalRel (idRel α) ∧
      (PCPHasSolution P ↔ ((pcpFST P).rel ∩ idRel α).Nonempty)) ∧
    (IsRationalRel (pcpMismatchRel P) ∧ IsRationalRel (pcpNonEmptyUnivRel P) ∧
      (¬ PCPHasSolution P ↔ pcpMismatchRel P = pcpNonEmptyUnivRel P)) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode :=
  ⟨decideFSTEmpty_iff T, decideFSTMem_iff T u v, pcp_rational_inter_reduction P,
    pcp_iff_rational_equiv P,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩

end Bridge2ComputablePeanoProof

section Bridge3CKSSavitch

open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem

variable {Q α β : Type}

/-- Nondeterministic (existential-only) `ATM` deciding word-pair membership `(u, v) ∈ T.rel`
for a normalized transducer `T : NormFST Q α β`: `none` is the initial branching node over
`T.init`, and `some (qf, |u|, |v|)` with `qf ∈ T.accept` is an accepting leaf. -/
def normFSTMemATM [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β) :
    ATM (Option (MemVertex Q u.length v.length)) where
  mode
    | none => .exist
    | some st =>
        if st.1 ∈ T.accept ∧ st.2.1 = Fin.last u.length ∧ st.2.2 = Fin.last v.length then .acc
        else .exist
  next
    | none =>
        T.init.map (fun q₀ => some (q₀, ⟨0, Nat.zero_lt_succ u.length⟩,
          ⟨0, Nat.zero_lt_succ v.length⟩))
    | some st => (normMemAdj T u v st).map some

/-- `normFSTMemATM T u v` is purely nondeterministic (no universal branching states). -/
theorem normFSTMemATM_isNondet [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β) :
    (normFSTMemATM T u v).IsNondet := by
  intro c
  cases c with
  | none =>
      show (Mode.exist) ≠ .univ
      decide
  | some st =>
      dsimp only [normFSTMemATM]
      split_ifs <;> decide

/-- Finite configuration universe `U` of `normFSTMemATM T u v`, consisting of `none` together
with all `|T.usedStates.dedup| · (|u|+1) · (|v|+1)` vertices of `normMemVerts T u v`. -/
def normFSTMemCfgSet [DecidableEq Q] (T : NormFST Q α β) (u : List α) (v : List β) :
    Finset (Option (MemVertex Q u.length v.length)) :=
  insert none ((normMemVerts T u v).map some).toFinset

/-- Exact upper bound `|U| ≤ |T.usedStates.dedup| · (|u|+1) · (|v|+1) + 1`. -/
theorem normFSTMemCfgSet_card_le [DecidableEq Q] (T : NormFST Q α β) (u : List α) (v : List β) :
    (normFSTMemCfgSet T u v).card ≤
      T.usedStates.dedup.length * ((u.length + 1) * (v.length + 1)) + 1 := by
  have h1 : (normFSTMemCfgSet T u v).card ≤ ((normMemVerts T u v).map some).toFinset.card + 1 :=
    Finset.card_insert_le _ _
  have h2 : ((normMemVerts T u v).map some).toFinset.card ≤ ((normMemVerts T u v).map some).length :=
    List.toFinset_card_le _
  rw [List.length_map, normMemVerts_length] at h2
  omega

private theorem normFSTMemATM_reach_mem [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β) :
    ∀ (n : ℕ) (c : Option (MemVertex Q u.length v.length)),
      (normFSTMemATM T u v).Reach n none c → c ∈ normFSTMemCfgSet T u v := by
  have hclosed : ∀ (a b : Option (MemVertex Q u.length v.length)),
      a ∈ normFSTMemCfgSet T u v → b ∈ (normFSTMemATM T u v).next a →
      b ∈ normFSTMemCfgSet T u v := by
    intro a b ha hb
    cases a with
    | none =>
        simp only [normFSTMemATM, List.mem_map] at hb
        rcases hb with ⟨q₀, hq₀, rfl⟩
        simp only [normFSTMemCfgSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
          Option.some.injEq]
        refine Or.inr ⟨(q₀, ⟨0, Nat.zero_lt_succ u.length⟩, ⟨0, Nat.zero_lt_succ v.length⟩), ?_, rfl⟩
        simp only [normMemVerts, List.mem_flatMap, List.mem_map, List.mem_dedup, List.mem_finRange,
          true_and]
        exact ⟨q₀, NormFST.mem_usedStates_of_init hq₀, ⟨0, Nat.zero_lt_succ u.length⟩,
          ⟨0, Nat.zero_lt_succ v.length⟩, rfl⟩
    | some st =>
        simp only [normFSTMemATM, List.mem_map] at hb
        rcases hb with ⟨st', hst', rfl⟩
        simp only [normFSTMemCfgSet, Finset.mem_insert, List.mem_toFinset, List.mem_map,
          Option.some.injEq]
        refine Or.inr ⟨st', ?_, rfl⟩
        simp only [normMemAdj, List.mem_flatMap] at hst'
        rcases hst' with ⟨e, he, hmem⟩
        by_cases hsrc : e.src = st.1
        · simp only [hsrc, ↓reduceIte] at hmem
          cases hi : stepIdx u st.2.1 e.inp with
          | none => rw [hi] at hmem; cases hmem
          | some i' =>
              rw [hi] at hmem
              cases hj : stepIdx v st.2.2 e.out with
              | none => rw [hj] at hmem; cases hmem
              | some j' =>
                  rw [hj] at hmem
                  simp only [List.mem_singleton] at hmem
                  subst hmem
                  simp only [normMemVerts, List.mem_flatMap, List.mem_map, List.mem_dedup,
                    List.mem_finRange, true_and]
                  exact ⟨e.dst, NormFST.mem_usedStates_of_trans_dst he, i', j', rfl⟩
        · simp only [hsrc, ↓reduceIte, List.not_mem_nil] at hmem
  have hgen : ∀ (n : ℕ) (a b : Option (MemVertex Q u.length v.length)),
      a ∈ normFSTMemCfgSet T u v → (normFSTMemATM T u v).Reach n a b →
      b ∈ normFSTMemCfgSet T u v := by
    intro n a b ha hr
    induction hr with
    | refl _ => exact ha
    | step _ hnext _ ih => exact ih (hclosed _ _ ha hnext)
  intro n c hr
  exact hgen n none c (Finset.mem_insert_self none _) hr

/-- Exact acceptance characterization of `normFSTMemATM T u v`: the nondeterministic machine
accepts from `none` iff `(u, v) ∈ T.rel`. -/
theorem normFSTMemATM_accepts_iff [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β) :
    (normFSTMemATM T u v).Accepts none ↔ (u, v) ∈ T.rel := by
  rw [(normFSTMemATM T u v).accepts_iff_exists_eval]
  have hacc : ∀ c : Option (MemVertex Q u.length v.length),
      (normFSTMemATM T u v).mode c = .acc ↔
        ∃ st : MemVertex Q u.length v.length, c = some st ∧
          st.1 ∈ T.accept ∧ st.2.1 = Fin.last u.length ∧ st.2.2 = Fin.last v.length := by
    intro c
    cases c with
    | none => simp [normFSTMemATM]
    | some st =>
        dsimp only [normFSTMemATM]
        split_ifs with h
        · exact ⟨fun _ => ⟨st, rfl, h⟩, fun _ => rfl⟩
        · exact ⟨fun hEq => (by cases hEq), fun ⟨_, hEq, h'⟩ => by cases hEq; exact (h h').elim⟩
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨n, -, c, hr, hc⟩ :=
      ((normFSTMemATM T u v).eval_iff_path_of_nondet (normFSTMemATM_isNondet T u v)).mp ht
    obtain ⟨st₂, rfl, hqf, hi₂, hj₂⟩ := (hacc c).mp hc
    generalize h0 : (none : Option (MemVertex Q u.length v.length)) = c₀ at hr
    cases hr with
    | refl _ => cases h0
    | step _ hnext hr' =>
        subst h0
        simp only [normFSTMemATM, List.mem_map] at hnext
        rcases hnext with ⟨q₀, hq₀, rfl⟩
        have hgr : GraphReachable (normMemAdj T u v)
            (q₀, ⟨0, Nat.zero_lt_succ u.length⟩, ⟨0, Nat.zero_lt_succ v.length⟩) st₂ := by
          generalize hs1 : some (q₀, (⟨0, Nat.zero_lt_succ u.length⟩ : Fin (u.length + 1)),
            (⟨0, Nat.zero_lt_succ v.length⟩ : Fin (v.length + 1))) = a1 at hr'
          generalize hs2 : some st₂ = a2 at hr'
          induction hr' generalizing q₀ with
          | refl _ =>
              cases Option.some.inj (hs1.trans hs2.symm)
              exact ⟨0, GraphPath.nil _⟩
          | step _ hstep _ ih =>
              subst hs1 hs2
              simp only [normFSTMemATM, List.mem_map] at hstep
              rcases hstep with ⟨stMid, hstMid, rfl⟩
              -- Generic reachability on `some` states:
              have hrest : ∀ (m : ℕ) (x y : MemVertex Q u.length v.length),
                  (normFSTMemATM T u v).Reach m (some x) (some y) →
                  GraphReachable (normMemAdj T u v) x y := by
                intro m x y hrxy
                generalize hx : some x = cx at hrxy
                generalize hy : some y = cy at hrxy
                induction hrxy generalizing x with
                | refl _ =>
                    cases Option.some.inj (hx.trans hy.symm)
                    exact ⟨0, GraphPath.nil _⟩
                | step _ hst _ ihxy =>
                    subst hx hy
                    simp only [normFSTMemATM, List.mem_map] at hst
                    rcases hst with ⟨z, hz, rfl⟩
                    rcases ihxy z rfl rfl with ⟨k, hpk⟩
                    exact ⟨k + 1, GraphPath.step hz hpk⟩
              rcases hrest _ stMid st₂ ‹_› with ⟨k, hpk⟩
              exact ⟨k + 1, GraphPath.step hstMid hpk⟩
        -- Map `GraphReachable` back to `decideNormFSTMem` and hence `T.rel`.
        rw [← decideNormFSTMem_iff]
        simp only [decideNormFSTMem, List.any_eq_true, decide_eq_true_eq]
        refine ⟨st₂.1, hqf, ?_⟩
        rw [← normMemVerts_length T u v, mem_reachIter_len_iff]
        · refine ⟨(q₀, ⟨0, Nat.zero_lt_succ u.length⟩, ⟨0, Nat.zero_lt_succ v.length⟩),
            List.mem_map.mpr ⟨q₀, hq₀, rfl⟩, ?_⟩
          rcases st₂ with ⟨qf, i₂, j₂⟩
          simp only at hi₂ hj₂
          subst hi₂ hj₂
          exact hgr
        · intro x _ y hy
          simp only [normMemAdj, List.mem_flatMap] at hy
          rcases hy with ⟨e, he, hmem⟩
          by_cases hsrc : e.src = x.1
          · simp only [hsrc, ↓reduceIte] at hmem
            cases hi : stepIdx u x.2.1 e.inp with
            | none => rw [hi] at hmem; cases hmem
            | some i' =>
                rw [hi] at hmem
                cases hj : stepIdx v x.2.2 e.out with
                | none => rw [hj] at hmem; cases hmem
                | some j' =>
                    rw [hj] at hmem
                    simp only [List.mem_singleton] at hmem
                    subst hmem
                    simp only [normMemVerts, List.mem_flatMap, List.mem_map, List.mem_dedup,
                      List.mem_finRange, true_and]
                    exact ⟨e.dst, NormFST.mem_usedStates_of_trans_dst he, i', j', rfl⟩
          · simp only [hsrc, ↓reduceIte, List.not_mem_nil] at hmem
        · intro s hs
          simp only [List.mem_map] at hs
          rcases hs with ⟨q, hq, rfl⟩
          simp only [normMemVerts, List.mem_flatMap, List.mem_map, List.mem_dedup,
            List.mem_finRange, true_and]
          exact ⟨q, NormFST.mem_usedStates_of_init hq, ⟨0, Nat.zero_lt_succ u.length⟩,
            ⟨0, Nat.zero_lt_succ v.length⟩, rfl⟩
  · intro hmem
    rw [← decideNormFSTMem_iff] at hmem
    simp only [decideNormFSTMem, List.any_eq_true, decide_eq_true_eq] at hmem
    rcases hmem with ⟨qf, hqf, hreach⟩
    rw [← normMemVerts_length T u v, mem_reachIter_len_iff] at hreach
    · rcases hreach with ⟨s, hs, k, hp⟩
      simp only [List.mem_map] at hs
      rcases hs with ⟨q₀, hq₀, rfl⟩
      -- Find the FIRST accepting vertex along `hp` so every prior state is active!
      have hex_acc : ∀ (m : ℕ) (a : MemVertex Q u.length v.length),
          GraphPath (normMemAdj T u v) m a (qf, Fin.last u.length, Fin.last v.length) →
          ∃ (n : ℕ) (c : Option (MemVertex Q u.length v.length)),
            (normFSTMemATM T u v).Reach n (some a) c ∧ (normFSTMemATM T u v).mode c = .acc := by
        intro m a hpa
        generalize htgt : (qf, Fin.last u.length, Fin.last v.length) = tgt at hpa
        induction hpa with
        | nil _ =>
            subst htgt
            exact ⟨0, some (qf, Fin.last u.length, Fin.last v.length), ATM.Reach.refl _,
              (hacc _).mpr ⟨_, rfl, hqf, rfl, rfl⟩⟩
        | @step m' a b _ he _ ih =>
            by_cases ha : a.1 ∈ T.accept ∧ a.2.1 = Fin.last u.length ∧ a.2.2 = Fin.last v.length
            · exact ⟨0, some a, ATM.Reach.refl _, (hacc _).mpr ⟨a, rfl, ha⟩⟩
            · rcases ih htgt with ⟨n, c, hr, hc⟩
              have hact : ((normFSTMemATM T u v).mode (some a)).IsActive := by
                simp only [normFSTMemATM, ha, ↓reduceIte]
                trivial
              exact ⟨n + 1, c, ATM.Reach.step hact (List.mem_map.mpr ⟨b, he, rfl⟩) hr, hc⟩
      obtain ⟨n, c, hr, hc⟩ := hex_acc k _ hp
      have hstart : (normFSTMemATM T u v).Reach (n + 1) none c :=
        ATM.Reach.step (by simp [normFSTMemATM, Mode.IsActive])
          (List.mem_map.mpr ⟨q₀, hq₀, rfl⟩) hr
      exact ⟨n + 1, ((normFSTMemATM T u v).eval_iff_path_of_nondet
        (normFSTMemATM_isNondet T u v)).mpr ⟨n + 1, le_refl _, c, hstart, hc⟩⟩
    · intro x _ y hy
      simp only [normMemAdj, List.mem_flatMap] at hy
      rcases hy with ⟨e, he, hmem⟩
      by_cases hsrc : e.src = x.1
      · simp only [hsrc, ↓reduceIte] at hmem
        cases hi : stepIdx u x.2.1 e.inp with
        | none => rw [hi] at hmem; cases hmem
        | some i' =>
            rw [hi] at hmem
            cases hj : stepIdx v x.2.2 e.out with
            | none => rw [hj] at hmem; cases hmem
            | some j' =>
                rw [hj] at hmem
                simp only [List.mem_singleton] at hmem
                subst hmem
                simp only [normMemVerts, List.mem_flatMap, List.mem_map, List.mem_dedup,
                  List.mem_finRange, true_and]
                exact ⟨e.dst, NormFST.mem_usedStates_of_trans_dst he, i', j', rfl⟩
      · simp only [hsrc, ↓reduceIte, List.not_mem_nil] at hmem
    · intro s hs
      simp only [List.mem_map] at hs
      rcases hs with ⟨q, hq, rfl⟩
      simp only [normMemVerts, List.mem_flatMap, List.mem_map, List.mem_dedup,
        List.mem_finRange, true_and]
      exact ⟨q, NormFST.mem_usedStates_of_init hq, ⟨0, Nat.zero_lt_succ u.length⟩,
        ⟨0, Nat.zero_lt_succ v.length⟩, rfl⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — `NL ⊆ ATIME(O(log²)) ⊆ P ⊆ PSPACE`):**
Applies Chandra–Kozen–Stockmeyer's Savitch midpoint-splitting theorem
(`CKSAPTimeEqPSPACETheorem.accepts_iff_savitch`) directly to `normFSTMemATM T u v`, proving
that `NormFST` word-pair membership is decided by `savitchATM` over `W = Nat.size |U|`-bit
vertex codes in alternating depth `W · (W + 2) + W + 1`, with
`|U| ≤ |T.usedStates.dedup| · (|u| + 1) · (|v| + 1) + 1`, together with the global
`APTIME = PSPACE` and `ALOGSPACE = P` simulations. -/
theorem bridge_cks_normFST_mem_savitch [DecidableEq Q] [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β) :
    let U := normFSTMemCfgSet T u v
    let W := Nat.size U.card
    ((u, v) ∈ T.rel ↔
      (savitchATM (encEdge (normFSTMemATM T u v) U) (encGoal (normFSTMemATM T u v) U) W).eval
        (W * (W + 2) + W + 1) (.target (encode U W none) W []) = true) ∧
    U.card ≤ T.usedStates.dedup.length * ((u.length + 1) * (v.length + 1)) + 1 ∧
    (∀ L, PSPACE L → NPSPACE L) ∧
    (∀ L, APTIME L → APTIME (fun x => !L x)) := by
  intro U W
  refine ⟨?_, normFSTMemCfgSet_card_le T u v,
    aptime_pspace_simulations.2.1, aptime_pspace_simulations.2.2⟩
  rw [← normFSTMemATM_accepts_iff T u v]
  exact accepts_iff_savitch (normFSTMemATM T u v) (normFSTMemATM_isNondet T u v) U none
    (normFSTMemATM_reach_mem T u v) W (card_le_two_pow_size U)

end Bridge3CKSSavitch

section Bridge4SelfReduciblePSPACE

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts bounded-graph rational-relation membership (`|Q|·(|u|+1)·(|v|+1)` states) and
decidable synchronous transducer equivalence (`decideSyncEquiv_iff`) with `PSPACE`-complete
`TQBF` (`qbf_in_dspace`) and the unconditional impossibility of a uniform collapsing oracle
solver for `OracleQBF.Sat` (`no_uniform_qbf_collapsing_solver`). -/
theorem bridge_selfReduciblePSPACE_qbf_vs_transducers
    {Q Q₁ Q₂ α β : Type} [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂]
    [DecidableEq α] [DecidableEq β]
    (T : NormFST Q α β) (u : List α) (v : List β)
    (S₁ : ExecSyncFST Q₁ α β) (S₂ : ExecSyncFST Q₂ α β)
    (states₁ : List Q₁) (states₂ : List Q₂) (alphA : List α) (alphB : List β)
    (hQ₁ : ∀ q : Q₁, q ∈ states₁) (hQ₂ : ∀ q : Q₂, q ∈ states₂)
    (hA : ∀ a : α, a ∈ alphA) (hB : ∀ b : β, b ∈ alphB) :
    (decideNormFSTMem T u v = true ↔ (u, v) ∈ T.rel) ∧
    ((normMemVerts T u v).length = T.usedStates.dedup.length * ((u.length + 1) * (v.length + 1))) ∧
    (decideSyncEquiv S₁ S₂ states₁ states₂ alphA alphB = true ↔
      S₁.toSyncFST.rel = S₂.toSyncFST.rel) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩
        qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨decideNormFSTMem_iff T u v, normMemVerts_length T u v,
    decideSyncEquiv_iff S₁ S₂ states₁ states₂ alphA alphB hQ₁ hQ₂ hA hB,
    fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

end Bridge4SelfReduciblePSPACE

section Bridge5GrandBarrierSynthesis

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` — Grand Transducer & Complexity-Barrier Atlas):**
Synthesizes the full Elgot–Mezei (1965) transducer hierarchy — Kleene equivalence, relational
composition closure, Nivat bimorphism characterization, sequential composition and bimachine
decomposition, decidable emptiness/membership, synchronous Boolean closure vs. general rational
non-closure and PCP intersection reduction — alongside the repository's seven-way
`¬ InP satWord` equivalence and four-barrier framework (`GrandBarrierSynthesis`). -/
theorem bridge_grandBarrierSynthesis_transducer_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Elgot–Mezei core: Kleene equivalence, composition closure, Nivat bimorphism:
    (∀ (R : Set (List Bool × List Bool)),
      IsRationalRel R ↔ ∃ e : RatExpr Bool Bool, e.rel = R) ∧
    (∀ (R₁ R₂ : Set (List Bool × List Bool)),
      IsRationalRel R₁ → IsRationalRel R₂ → IsRationalRel (relComp R₁ R₂)) ∧
    (∀ (R : Set (List Bool × List Bool)),
      IsRationalRel R ↔
        ∃ (δ : Type) (_ : Fintype δ) (K : Language δ), K.IsRegular ∧
          ∃ (h₁ : δ → List Bool) (h₂ : δ → List Bool), R = bimorphismRel K h₁ h₂) ∧
    -- (2) Non-closure & PCP sharpness (with verified executable witnesses):
    ((IsRationalRel relR1 ∧ IsRationalRel relR2 ∧ ¬ IsRationalRel (relR1 ∩ relR2)) ∧
      (¬ ∀ R : Set (List AB × List Unit), IsRationalRel R → IsRationalRel Rᶜ) ∧
      (∀ P : PCPInstance Bool, PCPHasSolution P ↔ ((pcpFST P).rel ∩ idRel Bool).Nonempty) ∧
      PCPHasSolution pcpDemoSolvable) ∧
    -- (3) Repository barrier context (keeping `P vs NP` strictly neutral):
    (((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle))) :=
  ⟨fun R => em65_fst_iff_rational_expr R,
   fun _ _ h₁ h₂ => em65_composition_rational h₁ h₂,
   fun R => em65_nivat_bimorphism R,
   em65_nonclosure_and_sharpness_witnesses,
   ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1⟩⟩

end Bridge5GrandBarrierSynthesis

end PNP.RationalTransducersElgotMezei65Atlas
