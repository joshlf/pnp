/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CaiSivakumarNLDeterminismCore
import PNP.VNLImmermanSzelepcsenyi
import PNP.ConstructiveKarpLipton

/-!
# Inductive Counting, Sparsity, `LSStmt` Compiler, & `GF(2^k)` / Numeric Gadgets

This module provides the `NL = coNL` inductive-counting bridge, sparsity predicates, structured
`LSStmt` compiler, query-packet encoders, and `GF(2^k)` / numeric `LSStmt` utilities consumed
by `PNP.CaiSivakumarNLCollapseTheorem`:

1. **Inductive-Counting `NL = coNL` Certificates & `NLMachine` Bridge (`Section 1`):**
   Defines exact inductive-counting `coNL` certificates (`LayerCountCert`) proving
   `reachIn_coNL_cert_iff` and `stcon_polyEval_streaming_nl_cert`, and bridges directly to
   `PNP.VLVNLSecondOrder.GraphReachIn`, `PNP.VLVNLSecondOrder.NLMachine`, and `inNL_eq_coNL`.
2. **`NLMachine` Zero-Oracle Reconstruction & Sparsity (`Sections 2–3`):**
   Proves `nlMachine_reconstruct_from_sparse_reduction`, defines `IsSparse`, `IsTally`,
   syntactic polynomial lengths `PolyLen`, and concrete `LogSpaceManyOneRed`, proving
   `isTally_implies_isSparse`, `census_filter_le_of_isSparse`, and `logSpaceManyOneRed_refl`.
3. **Structured `LSStmt` → `LSMachine` Compiler & Query-Packet Encoding (`Section 4`):**
   Defines single-exit register programs `LSStmt`, big-step semantics `LSBigStep`, compiler
   soundness (`LSStmt.compile_sound`, `LSStmt.toInL`, `LSStmt.toLogSpaceWitnessable`,
   `lsStmtToNLBitOracle`), `PolyLen.compileStmt`, `stmtBitOf`, and prefix-free query packets
   `encodeTuplePacket` / `decodeTuplePacket` / `stmtTuplePacketBit`.
4. **`GF(2^k)` Arithmetic & Numeric/Bit-Slice `LSStmt` Gadgets (`Sections 5–6`):**
   Implements `stmtGf2Xor`, `stmtPowReg`, `stmtPow2LeCap`, `stmtCountLeading`, `stmtBitsToNat`,
   `stmtCopyBlock`, and `stmtSubLenFrom` with exact `LSBigStep` specifications.
-/

set_option autoImplicit false

namespace PNP.CaiSivakumarSparse

open Polynomial
open PNP.BinaryMachine (Word)
open PNP.VLVNLSecondOrder
open PNP.ConstructiveKarpLipton (wordsOfLen)
open scoped BigOperators

/-! ## Section 1: Inductive-Counting `NL = coNL` Certificates & `NLMachine` Bridge -/

/-- Inductive-counting `NL`/`coNL` certificate for layered reachability up to depth `d`: records
the exact cardinality `counts r` of `{v : Fin n | reachIn G s r v = true}` at each layer `r ≤ d`,
witnessed by explicit reachability walks and distinct-vertex non-reachability enumerations. -/
structure LayerCountCert {n : Nat} (G : DiGraph n) (s : Fin n) (d : Nat) : Type where
  -- Claimed count `|R_r|` of vertices reachable from `s` in `≤ r` steps for each `r ≤ d`.
  counts : Fin (d + 1) → Nat
  -- Base layer count `|R_0| = 1`.
  base_ok : counts ⟨0, Nat.zero_lt_succ d⟩ = 1
  -- Inductive step witness: for every `r < d`, there exist `counts (r + 1)` distinct vertices
  -- reachable in `≤ r + 1` steps, and every vertex not in that set is disjoint from `{u} ∪ N^+(u)`
  -- for a witnessed set of `counts r` distinct vertices reachable in `≤ r` steps.
  step_ok : ∀ (r : Nat) (hr : r < d),
    ∃ (Rcur Rnext : Finset (Fin n)),
      Rcur.card = counts ⟨r, Nat.lt_succ_of_lt hr⟩ ∧
      Rnext.card = counts ⟨r + 1, Nat.succ_lt_succ hr⟩ ∧
      (∀ u ∈ Rcur, ∃ l : List (Fin n), l.length ≤ r ∧ IsWalk G s u l) ∧
      (∀ v ∈ Rnext, ∃ u ∈ Rcur, u = v ∨ G.adj u v = true) ∧
      (∀ v ∉ Rnext, ∀ u ∈ Rcur, u ≠ v ∧ G.adj u v = false)

/-- **Soundness of Inductive-Counting Certificates (`layerCountCert_sound`):** For every layer
`r ≤ d`, `cert.counts r` equals the exact cardinality of `{v | reachIn G s r v = true}`, and any
set `Rcur` of `cert.counts r` witnessed reachable vertices equals `{v | reachIn G s r v = true}`. -/
theorem layerCountCert_sound {n : Nat} {G : DiGraph n} {s : Fin n} {d : Nat}
    (cert : LayerCountCert G s d) :
    ∀ (r : Nat) (hr : r < d + 1),
      cert.counts ⟨r, hr⟩ = (Finset.univ.filter fun v : Fin n => reachIn G s r v = true).card := by
  intro r
  induction r with
  | zero =>
      intro hr
      have hfilt : (Finset.univ.filter fun v : Fin n => reachIn G s 0 v = true) = {s} := by
        ext v
        simp [reachIn]
      rw [hfilt, Finset.card_singleton]
      exact cert.base_ok
  | succ r ih =>
      intro hr
      have hr' : r < d := Nat.lt_of_succ_lt_succ hr
      obtain ⟨Rcur, Rnext, hcard_cur, hcard_next, hcur_walk, hnext_in, hnext_out⟩ :=
        cert.step_ok r hr'
      have hcur_sub : Rcur ⊆ Finset.univ.filter fun u : Fin n => reachIn G s r u = true := by
        intro u hu
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ u, (reachIn_iff_exists_walk G s r u).mpr (hcur_walk u hu)⟩
      have hcur_eq : Rcur = Finset.univ.filter fun u : Fin n => reachIn G s r u = true :=
        Finset.eq_of_subset_of_card_le hcur_sub (by rw [hcard_cur, ih (Nat.lt_succ_of_lt hr')])
      have hnext_eq : Rnext = Finset.univ.filter fun v : Fin n => reachIn G s (r + 1) v = true := by
        ext v
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro hv
          obtain ⟨u, hu_mem, hstep⟩ := hnext_in v hv
          have hu_reach : reachIn G s r u = true := by
            rw [hcur_eq, Finset.mem_filter] at hu_mem
            exact hu_mem.2
          rcases hstep with rfl | hedge
          · exact reachIn_mono G s (Nat.le_succ r) hu_reach
          · exact reachIn_step_edge G s hu_reach hedge
        · intro hv
          by_contra hv_not
          dsimp only [reachIn] at hv
          rw [Bool.or_eq_true, decide_eq_true_eq] at hv
          rcases hv with hv_prev | ⟨u, hu_reach, hedge⟩
          · have hv_cur : v ∈ Rcur := by rw [hcur_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hv_prev⟩
            exact (hnext_out v hv_not v hv_cur).1 rfl
          · have hu_cur : u ∈ Rcur := by rw [hcur_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hu_reach⟩
            have hfalse := (hnext_out v hv_not u hu_cur).2
            rw [hedge] at hfalse
            cases hfalse
      rw [← hnext_eq, hcard_next]

/-- **Completeness of Inductive-Counting Certificates (`layerCountCert_complete`):** Every directed
graph `G`, source `s`, and depth `d` possesses a valid `LayerCountCert G s d`. -/
theorem layerCountCert_complete {n : Nat} (G : DiGraph n) (s : Fin n) (d : Nat) :
    Nonempty (LayerCountCert G s d) := by
  refine ⟨⟨fun r => (Finset.univ.filter fun v : Fin n => reachIn G s r.val v = true).card, ?_, ?_⟩⟩
  · have hfilt : (Finset.univ.filter fun v : Fin n => reachIn G s 0 v = true) = {s} := by
      ext v; simp [reachIn]
    rw [hfilt, Finset.card_singleton]
  · intro r hr
    refine ⟨Finset.univ.filter fun u : Fin n => reachIn G s r u = true,
      Finset.univ.filter fun v : Fin n => reachIn G s (r + 1) v = true, rfl, rfl, ?_, ?_, ?_⟩
    · intro u hu
      exact (reachIn_iff_exists_walk G s r u).mp (Finset.mem_filter.mp hu).2
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      dsimp only [reachIn] at hv'
      rw [Bool.or_eq_true, decide_eq_true_eq] at hv'
      rcases hv' with hv0 | ⟨u, hu, hedge⟩
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩, Or.inl rfl⟩
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, Or.inr hedge⟩
    · intro v hv u hu
      have hu' := (Finset.mem_filter.mp hu).2
      have hv_false : reachIn G s (r + 1) v = false := by
        cases h : reachIn G s (r + 1) v
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩) hv
      refine ⟨?_, ?_⟩
      · intro heq
        subst heq
        have htrue := reachIn_mono G s (Nat.le_succ r) hu'
        rw [htrue] at hv_false; cases hv_false
      · cases hedge : G.adj u v
        · rfl
        · have htrue := reachIn_step_edge G s hu' hedge
          rw [htrue] at hv_false; cases hv_false

/-- Non-reachability certificate certifying `reachIn G s d v = false` using `LayerCountCert` and
an enumeration of `counts d` distinct reachable vertices excluding `v`. -/
def CertifiesNonReach {n : Nat} (G : DiGraph n) (s : Fin n) (d : Nat) (v : Fin n) : Prop :=
  ∃ (cert : LayerCountCert G s d) (R : Finset (Fin n)),
    R.card = cert.counts ⟨d, Nat.lt_succ_self d⟩ ∧
    (∀ u ∈ R, ∃ l : List (Fin n), l.length ≤ d ∧ IsWalk G s u l) ∧
    v ∉ R

/-- **Immerman–Szelepcsényi Layered Certificate Characterization (`reachIn_coNL_cert_iff`):**
`reachIn G s d v = false` holds if and only if `CertifiesNonReach G s d v`. -/
theorem reachIn_coNL_cert_iff {n : Nat} (G : DiGraph n) (s : Fin n) (d : Nat) (v : Fin n) :
    reachIn G s d v = false ↔ CertifiesNonReach G s d v := by
  constructor
  · intro hf
    obtain ⟨cert⟩ := layerCountCert_complete G s d
    refine ⟨cert, Finset.univ.filter fun u : Fin n => reachIn G s d u = true, ?_, ?_, ?_⟩
    · exact (layerCountCert_sound cert d (Nat.lt_succ_self d)).symm
    · intro u hu
      exact (reachIn_iff_exists_walk G s d u).mp (Finset.mem_filter.mp hu).2
    · intro hv
      have ht := (Finset.mem_filter.mp hv).2
      rw [hf] at ht; cases ht
  · rintro ⟨cert, R, hcard, hwalk, hv_not⟩
    have hsub : R ⊆ Finset.univ.filter fun u : Fin n => reachIn G s d u = true := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (reachIn_iff_exists_walk G s d u).mpr (hwalk u hu)⟩
    have heq : R = Finset.univ.filter fun u : Fin n => reachIn G s d u = true :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, layerCountCert_sound cert d (Nat.lt_succ_self d)])
    cases h : reachIn G s d v
    · rfl
    · exfalso
      exact hv_not (by rw [heq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)

/-- **Streaming `NL ∩ coNL` Certification of `P_{reachTranscript}(α) = y`:** Evaluating the
reachability transcript polynomial at `(α, y)` is equivalent to the existence of a per-coordinate
stream of dual `NL` (walk) / `coNL` (inductive-counting) certificates whose 2-register streaming
evaluator yields `y`. -/
theorem stcon_polyEval_streaming_nl_cert {K : Type*} [Semiring K] {n : Nat}
    (G : DiGraph n) (s : Fin n) (α y : K) :
    polyEvalLang (boolToField (K := K) (reachTranscript G s)) (α, y) ↔
      ∃ b : Fin ((n + 1) * n) → Bool,
        (∀ idx : Fin ((n + 1) * n),
          let dv := (layerIdxEquiv n).symm idx
          (b idx = true → ∃ l : List (Fin n), l.length ≤ dv.1.val ∧ IsWalk G s dv.2 l) ∧
          (b idx = false → CertifiesNonReach G s dv.1.val dv.2)) ∧
        streamPolyEval b α = y := by
  constructor
  · intro heval
    refine ⟨reachTranscript G s, fun idx => ?_, ?_⟩
    · constructor
      · intro ht
        exact (reachIn_iff_exists_walk G s _ _).mp ht
      · intro hf
        exact (reachIn_coNL_cert_iff G s _ _).mp hf
    · rw [streamPolyEval_eq_transcriptPoly_eval]
      exact heval
  · rintro ⟨b, hcert, hstream⟩
    have hb : b = reachTranscript G s := by
      funext idx
      rcases Bool.dichotomy (b idx) with hf | ht
      · have hnr := (reachIn_coNL_cert_iff G s _ _).mpr ((hcert idx).2 hf)
        rw [hf]; exact hnr.symm
      · have hr := (reachIn_iff_exists_walk G s _ _).mpr ((hcert idx).1 ht)
        rw [ht]; exact hr.symm
    subst hb
    dsimp only [polyEvalLang]
    rwa [← streamPolyEval_eq_transcriptPoly_eval]

/-- Configuration graph of any `NLMachine` `M` on input word `x`, with `V = M.configCount |x|`
vertices and edge relation `nlStep M.prog M.numRegs (lsRegBound M.spaceExp |x|) x`. -/
def nlConfigGraph (M : NLMachine) (x : Word) : DiGraph (M.configCount x.length) where
  adj u v := nlStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) x u.val v.val

/-- Exact equivalence between `reachIn (nlConfigGraph M x)` and `PNP.VLVNLSecondOrder.NLReachIn`. -/
theorem reachIn_nlConfigGraph_iff (M : NLMachine) (x : Word)
    (hV : 0 < M.configCount x.length) (s : Fin (M.configCount x.length)) :
    ∀ (d : Nat) (v : Fin (M.configCount x.length)),
      reachIn (nlConfigGraph M x) s d v = true ↔ NLReachIn M x d s.val v.val
  | 0, v => by
      dsimp only [reachIn, NLReachIn, GraphReachIn]
      rw [decide_eq_true_eq]
      constructor
      · rintro rfl; exact ⟨v.isLt, rfl⟩
      · rintro ⟨_, h⟩; exact Fin.ext h.symm
  | d + 1, v => by
      dsimp only [reachIn, NLReachIn, GraphReachIn]
      rw [Bool.or_eq_true, decide_eq_true_eq, reachIn_nlConfigGraph_iff M x hV s d v]
      constructor
      · rintro (hprev | ⟨u, hu, hedge⟩)
        · exact Or.inl hprev
        · exact Or.inr ⟨u.val, u.isLt, (reachIn_nlConfigGraph_iff M x hV s d u).mp hu, hedge⟩
      · rintro (hprev | ⟨u, huLt, huReach, hedge⟩)
        · exact Or.inl hprev
        · right
          exact ⟨⟨u, huLt⟩, (reachIn_nlConfigGraph_iff M x hV s d ⟨u, huLt⟩).mpr huReach, hedge⟩

/-- Exact acceptance characterization of any well-formed `NLMachine` via `reachIn` on
`nlConfigGraph M x`. -/
theorem nlAcceptsFrom_zero_iff_reachIn (M : NLMachine) (hM : M.WellFormed) (x : Word) :
    have hV : 0 < M.configCount x.length :=
      Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos M.spaceExp x.length))
    nlAcceptsFrom M x 0 ↔
      ∃ cAcc : Fin (M.configCount x.length),
        reachIn (nlConfigGraph M x) ⟨0, hV⟩ (M.configCount x.length) cAcc = true ∧
        M.isAcceptCfg x.length cAcc.val = true := by
  have hV : 0 < M.configCount x.length :=
    Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos M.spaceExp x.length))
  dsimp only [nlAcceptsFrom]
  constructor
  · rintro ⟨cAcc, hcLt, hreach, hacc⟩
    exact ⟨⟨cAcc, hcLt⟩,
      (reachIn_nlConfigGraph_iff M x hV ⟨0, hV⟩ (M.configCount x.length) ⟨cAcc, hcLt⟩).mpr hreach,
      hacc⟩
  · rintro ⟨cAcc, hreach, hacc⟩
    exact ⟨cAcc.val, cAcc.isLt,
      (reachIn_nlConfigGraph_iff M x hV ⟨0, hV⟩ (M.configCount x.length) cAcc).mp hreach, hacc⟩

/-- **Live Bridge to Published Immerman–Szelepcsényi Theorems:** Combines the repository's
machine-level `inNL_eq_coNL` (`PNP.VLAndVNLWitnessingBase`) and proof-theoretic
`vnl_sigmaB1_closed_under_negation` (`PNP.VNLImmermanSzelepcsenyi`) with our layered certificate
equivalence `reachIn_coNL_cert_iff`. -/
theorem bridge_immerman_szelepcsenyi_nl_conl :
    (∀ L : Word → Bool, InNL L ↔ InNL (fun x => !L x)) ∧
    (∀ L : Word → Bool,
      ProvablyDefinesLangCN .vnl L → ProvablyDefinesLangCN .vnl (fun x => !L x)) ∧
    (∀ (n d : Nat) (G : DiGraph n) (s v : Fin n),
      reachIn G s d v = false ↔ CertifiesNonReach G s d v) :=
  ⟨inNL_eq_coNL, fun _ h => vnl_sigmaB1_closed_under_negation h,
    fun _ d G s v => reachIn_coNL_cert_iff G s d v⟩


/-! ## Section 2: `NLMachine` Zero-Oracle Reconstruction & Sparsity -/
/-- **Zero-Oracle Reconstruction for Arbitrary `NLMachine` Acceptance:** Instantiates
`stcon_reconstruct_from_sparse_reduction` on the configuration graph `nlConfigGraph M x` of any
well-formed `NLMachine` `M`, deciding `nlAcceptsFrom M x 0` without querying `S`. -/
theorem nlMachine_reconstruct_from_sparse_reduction {K W : Type*} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] [DecidableEq W]
    (enumK : List K) (hnd : enumK.Nodup) (hcomp : ∀ x : K, x ∈ enumK)
    (ω : Kˣ) (hω : orderOf ω = Fintype.card Kˣ)
    (M : NLMachine) (hM : M.WellFormed) (x : Word)
    (sBound : Nat)
    (hm : (M.configCount x.length + 1) * M.configCount x.length ≤ Fintype.card Kˣ)
    (f : K × K → W) (S : W → Bool)
    (hred :
      have hV : 0 < M.configCount x.length :=
        Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos M.spaceExp x.length))
      ∀ p : K × K,
        polyEvalLang (boolToField (K := K) (reachTranscript (nlConfigGraph M x) ⟨0, hV⟩)) p ↔
          S (f p) = true)
    (hsparse : ((Finset.univ.image f).filter fun w => S w = true).card ≤ sBound)
    (hcard : sBound * ((M.configCount x.length + 1) * M.configCount x.length - 1) < Fintype.card K) :
    have hV : 0 < M.configCount x.length :=
      Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos M.spaceExp x.length))
    let V := M.configCount x.length
    let candOpt := reconstructUniqueTranscript enumK ω (Fintype.card Kˣ) ((V + 1) * V) f
      (isValidReachTranscript (nlConfigGraph M x) ⟨0, hV⟩)
    candOpt = some (reachTranscript (nlConfigGraph M x) ⟨0, hV⟩) ∧
    (nlAcceptsFrom M x 0 ↔
      candOpt.map (fun b =>
        decide (∃ cAcc : Fin V,
          b (layerIdxEquiv V (⟨V, Nat.lt_succ_self V⟩, cAcc)) = true ∧
          M.isAcceptCfg x.length cAcc.val = true)) = some true) := by
  have hV : 0 < M.configCount x.length :=
    Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos M.spaceExp x.length))
  let V := M.configCount x.length
  have hrec := reconstruct_unique_valid_transcript enumK hnd hcomp ω hω hm
    (reachTranscript (nlConfigGraph M x) ⟨0, hV⟩)
    (isValidReachTranscript (nlConfigGraph M x) ⟨0, hV⟩)
    (isValidReachTranscript_iff (nlConfigGraph M x) ⟨0, hV⟩)
    f S hred hsparse hcard
  refine ⟨hrec, ?_⟩
  rw [hrec, Option.map_some, Option.some.injEq, decide_eq_true_eq]
  simpa only [reachTranscript_apply] using nlAcceptsFrom_zero_iff_reachIn M hM x



/-! ## Section 5: Sparse & Tally Languages, `PolyLen`, & Logspace Many-One Reductions -/

/-- A binary language `S : Word → Bool` is sparse if the number of accepted strings of length `n`
is polynomially bounded: `|S ∩ {0,1}^n| ≤ c * (n + 1) ^ d`. -/
def IsSparse (S : Word → Bool) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, ((wordsOfLen n).filter S).length ≤ c * (n + 1) ^ d

/-- A binary language `T : Word → Bool` is a tally language if every accepted string lies in `1*`. -/
def IsTally (T : Word → Bool) : Prop :=
  ∀ w : Word, T w = true → ∀ b ∈ w, b = true

private theorem wordsOfLen_nodup : ∀ n : Nat, (wordsOfLen n).Nodup
  | 0 => by simp [wordsOfLen]
  | n + 1 => by
      dsimp only [wordsOfLen]
      have ih := wordsOfLen_nodup n
      rw [List.nodup_append]
      refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
        ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
      intro a ha b hb heq
      rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨v, _, rfl⟩
      cases heq

private theorem mem_wordsOfLen_iff : ∀ (n : Nat) (w : Word), w ∈ wordsOfLen n ↔ w.length = n
  | 0, w => by
      dsimp only [wordsOfLen]
      simp only [List.mem_singleton]
      exact ⟨fun h => by rw [h]; rfl, fun h => List.eq_nil_of_length_eq_zero h⟩
  | n + 1, w => by
      dsimp only [wordsOfLen]
      simp only [List.mem_append, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · simp [(mem_wordsOfLen_iff n u).mp hu]
        · simp [(mem_wordsOfLen_iff n u).mp hu]
      · intro hlen
        cases w with
        | nil => simp at hlen
        | cons b tl =>
            have htl : tl ∈ wordsOfLen n := (mem_wordsOfLen_iff n tl).mpr (by simpa using hlen)
            cases b
            · exact Or.inl ⟨tl, htl, rfl⟩
            · exact Or.inr ⟨tl, htl, rfl⟩

/-- Every tally language has census at most `1` at every length `n` and is therefore sparse. -/
theorem isTally_implies_isSparse {T : Word → Bool} (hT : IsTally T) : IsSparse T := by
  refine ⟨1, 0, fun n => ?_⟩
  simp only [Nat.pow_zero, Nat.mul_one]
  have hnd : ((wordsOfLen n).filter T).Nodup := (wordsOfLen_nodup n).filter T
  have hsub : ∀ w ∈ (wordsOfLen n).filter T, w = List.replicate n true := by
    intro w hw
    rw [List.mem_filter] at hw
    have hlen := (mem_wordsOfLen_iff n w).mp hw.1
    exact List.eq_replicate_iff.mpr ⟨hlen, hT w hw.2⟩
  cases hfilt : (wordsOfLen n).filter T with
  | nil => simp
  | cons a rest =>
      have ha : a = List.replicate n true := hsub a (by rw [hfilt]; exact List.mem_cons_self ..)
      cases rest with
      | nil => simp
      | cons b tl =>
          have hb : b = List.replicate n true := hsub b (by rw [hfilt]; simp)
          rw [hfilt, List.nodup_cons] at hnd
          exact absurd (by rw [ha, ← hb]; exact List.mem_cons_self ..) hnd.1

/-- Finset census bound: if `S` is sparse with parameters `(c, d)` and every output of
`f : α → Word` has exact length `L`, then at most `c * (L + 1) ^ d` positive targets occur in
`Finset.univ.image f`. -/
theorem census_filter_le_of_isSparse {α : Type*} [Fintype α] {S : Word → Bool} {c d L : Nat}
    (hS : ∀ n, ((wordsOfLen n).filter S).length ≤ c * (n + 1) ^ d)
    (f : α → Word) (hlen : ∀ a : α, (f a).length = L) :
    ((Finset.univ.image f).filter fun w => S w = true).card ≤ c * (L + 1) ^ d := by
  have hsub : ((Finset.univ.image f).filter fun w => S w = true) ⊆
      ((wordsOfLen L).filter S).toFinset := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rcases Finset.mem_image.mp hw.1 with ⟨a, _, rfl⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨(mem_wordsOfLen_iff L (f a)).mpr (hlen a), hw.2⟩
  calc
    ((Finset.univ.image f).filter fun w => S w = true).card
      ≤ ((wordsOfLen L).filter S).toFinset.card := Finset.card_le_card hsub
    _ ≤ ((wordsOfLen L).filter S).length := List.toFinset_card_le _
    _ ≤ c * (L + 1) ^ d := hS L

/-- Syntactic polynomial length expression closed under addition, multiplication, and composition. -/
inductive PolyLen : Type where
  | var
  | const (c : Nat)
  | add (p q : PolyLen)
  | mul (p q : PolyLen)
  deriving DecidableEq, Repr

/-- Evaluates a `PolyLen` expression at input length `n : Nat`. -/
def PolyLen.eval : PolyLen → Nat → Nat
  | .var, n => n
  | .const c, _ => c
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n

/-- Syntactic composition `(p.comp q).eval n = p.eval (q.eval n)`. -/
def PolyLen.comp : PolyLen → PolyLen → PolyLen
  | .var, q => q
  | .const c, _ => .const c
  | .add p₁ p₂, q => .add (p₁.comp q) (p₂.comp q)
  | .mul p₁ p₂, q => .mul (p₁.comp q) (p₂.comp q)

/-- Exact evaluation semantics of `PolyLen.comp`. -/
theorem PolyLen.eval_comp (p q : PolyLen) (n : Nat) :
    (p.comp q).eval n = p.eval (q.eval n) := by
  induction p with
  | var => rfl
  | const c => rfl
  | add p₁ p₂ ih₁ ih₂ => simp only [PolyLen.comp, PolyLen.eval, ih₁, ih₂]
  | mul p₁ p₂ ih₁ ih₂ => simp only [PolyLen.comp, PolyLen.eval, ih₁, ih₂]

/-- Computes an explicit exponent `k` such that `p.eval n < (n + 2) ^ k` for all `n : Nat`. -/
def PolyLen.boundExp : PolyLen → Nat
  | .var => 1
  | .const c => Nat.log2 c + 1
  | .add p q => max p.boundExp q.boundExp + 1
  | .mul p q => p.boundExp + q.boundExp

/-- Every `PolyLen` is strictly bounded by `lsRegBound p.boundExp n = (n + 2) ^ p.boundExp`. -/
theorem PolyLen.eval_lt_regBound (p : PolyLen) (n : Nat) :
    p.eval n < lsRegBound p.boundExp n := by
  induction p with
  | var =>
      dsimp only [PolyLen.eval, PolyLen.boundExp, lsRegBound]
      rw [Nat.pow_one]; omega
  | const c =>
      dsimp only [PolyLen.eval, PolyLen.boundExp, lsRegBound]
      exact lt_base_pow_succ_log2 c n
  | add p q ihp ihq =>
      dsimp only [PolyLen.eval, PolyLen.boundExp, lsRegBound] at ihp ihq ⊢
      have h1 : p.eval n < (n + 2) ^ max p.boundExp q.boundExp :=
        Nat.lt_of_lt_of_le ihp (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have h2 : q.eval n < (n + 2) ^ max p.boundExp q.boundExp :=
        Nat.lt_of_lt_of_le ihq (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      rw [Nat.pow_succ]
      have hge2 : 2 ≤ n + 2 := by omega
      have hmul : 2 * (n + 2) ^ max p.boundExp q.boundExp ≤
          (n + 2) ^ max p.boundExp q.boundExp * (n + 2) := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hge2
      omega
  | mul p q ihp ihq =>
      dsimp only [PolyLen.eval, PolyLen.boundExp, lsRegBound] at ihp ihq ⊢
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt ihp ihq

/-- Helper bounding any polynomial `C * (n + 2) ^ E` strictly below `lsRegBound K n`. -/
theorem poly_lt_regBound (C E n : Nat) :
    C * (n + 2) ^ E < lsRegBound (Nat.log2 C + 1 + E) n := by
  dsimp only [lsRegBound]
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right (lt_base_pow_succ_log2 C n) (Nat.pow_pos (by omega))

/-- Concrete logspace many-one reduction `A ≤^L_m B`: a length-regular `LogSpaceWitnessable`
function `f : Word → Word` (computed bit-by-bit by a well-formed `LSMachine`) with polynomial
length expression `pl : PolyLen` satisfying `A x = B (f x)` for all `x`. -/
def LogSpaceManyOneRed (A B : Word → Bool) : Prop :=
  ∃ (f : Word → Word) (pl : PolyLen),
    LogSpaceWitnessable f pl.eval ∧ ∀ x : Word, A x = B (f x)

/-- Reflexivity of `LogSpaceManyOneRed`: every language reduces to itself via the identity. -/
theorem logSpaceManyOneRed_refl (A : Word → Bool) : LogSpaceManyOneRed A A := by
  refine ⟨id, .var, ⟨fun _ => rfl, ?_⟩, fun _ => rfl⟩
  let M : LSMachine :=
    { numRegs := 1
      spaceExp := 1
      prog := [.branchInput 0 1 2, .halt true, .halt false] }
  have hM : M.WellFormed := by
    refine ⟨by decide, le_rfl, fun ins hins => ?_⟩
    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl <;> rfl
  refine ⟨M, hM, le_rfl, fun n => by dsimp [PolyLen.eval, lsRegBound]; rw [Nat.pow_one]; omega,
    fun x i hi => ?_⟩
  have hiB : i < lsRegBound 1 x.length := by
    dsimp only [PolyLen.eval] at hi
    dsimp only [lsRegBound]; rw [Nat.pow_one]; omega
  have hvr := validRegs_reg0Init (B := lsRegBound 1 x.length) (r := 1) le_rfl hiB
  have henc := encodeCfg_reg0Init (B := lsRegBound 1 x.length) (r := 1) le_rfl hiB
  cases hb : OracleCircuit.lookup x i
  · have h := lsHaltsWithFrom_of_runState M hM x (pc0 := 0) (by decide) hvr false 1 (by
      simp [M, lsRunState, lsStepState, lsExecInstr, reg0Init, hb])
    change lsHaltsWithFrom M x (encodeCfg (lsRegBound 1 x.length) 1 0 (reg0Init i)) false at h
    rw [henc] at h
    simpa only [id_eq, hb] using h
  · have h := lsHaltsWithFrom_of_runState M hM x (pc0 := 0) (by decide) hvr true 1 (by
      simp [M, lsRunState, lsStepState, lsExecInstr, reg0Init, hb])
    change lsHaltsWithFrom M x (encodeCfg (lsRegBound 1 x.length) 1 0 (reg0Init i)) true at h
    rw [henc] at h
    simpa only [id_eq, hb] using h

/-! ## Section 6: Structured `LSStmt` → `LSMachine` Compiler & Query-Packet Encoding -/

/-- Structured single-exit deterministic `O(log n)`-space register program AST, compiling directly
into `PNP.VLVNLSecondOrder.LSInstr` blocks. -/
inductive LSStmt : Type where
  | skip
  | setConst (dst val : Nat)
  | setLen (dst : Nat)
  | copy (dst src : Nat)
  | inc (dst : Nat)
  | dec (dst : Nat)
  | add (dst a b : Nat)
  | mul (dst a b : Nat)
  | divMod (dstQ dstR a b : Nat)
  | seq (s₁ s₂ : LSStmt)
  | ifEq (a b : Nat) (sT sE : LSStmt)
  | ifLt (a b : Nat) (sT sE : LSStmt)
  | ifInput (idxReg : Nat) (s1 s0 : LSStmt)
  | whileLt (iReg bReg : Nat) (body : LSStmt)
  deriving DecidableEq, Repr

/-- Checks that `s` uses only registers `< r` and writes only to registers `≥ base` (preserving
every caller register `< base`). Requires `1 ≤ r` when branches/loops appear. -/
def LSStmt.valid (r base : Nat) : LSStmt → Bool
  | .skip => true
  | .setConst d _ | .setLen d | .inc d | .dec d =>
      decide (d < r) && decide (base ≤ d)
  | .copy d s =>
      decide (d < r) && decide (s < r) && decide (base ≤ d)
  | .add d a b | .mul d a b =>
      decide (d < r) && decide (a < r) && decide (b < r) && decide (base ≤ d)
  | .divMod q rm a b =>
      decide (q < r) && decide (rm < r) && decide (a < r) && decide (b < r) &&
        decide (base ≤ q) && decide (base ≤ rm)
  | .seq s₁ s₂ => s₁.valid r base && s₂.valid r base
  | .ifEq a b sT sE | .ifLt a b sT sE =>
      decide (1 ≤ r) && decide (a < r) && decide (b < r) && sT.valid r base && sE.valid r base
  | .ifInput idx s1 s0 =>
      decide (1 ≤ r) && decide (idx < r) && s1.valid r base && s0.valid r base
  | .whileLt i b body =>
      decide (1 ≤ r) && decide (i < r) && decide (b < r) && body.valid r base

/-- Monotonicity of `LSStmt.valid` in `r` and antitonicity in `base`. -/
theorem LSStmt.valid_mono {r₁ r₂ b₁ b₂ : Nat} (hr : r₁ ≤ r₂) (hb : b₂ ≤ b₁) :
    ∀ s : LSStmt, s.valid r₁ b₁ = true → s.valid r₂ b₂ = true
  | .skip, _ => rfl
  | .setConst _ _, h | .setLen _, h | .inc _, h | .dec _, h
  | .copy _ _, h | .add _ _ _, h | .mul _ _ _, h | .divMod _ _ _ _, h => by
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; omega
  | .seq s₁ s₂, h => by
      simp only [LSStmt.valid, Bool.and_eq_true] at h ⊢
      exact ⟨s₁.valid_mono hr hb h.1, s₂.valid_mono hr hb h.2⟩
  | .ifEq _ _ sT sE, h | .ifLt _ _ sT sE, h => by
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, sT.valid_mono hr hb h.1.2⟩,
        sE.valid_mono hr hb h.2⟩
  | .ifInput _ s1 s0, h => by
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨by omega, by omega⟩, s1.valid_mono hr hb h.1.2⟩,
        s0.valid_mono hr hb h.2⟩
  | .whileLt _ _ body, h => by
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, body.valid_mono hr hb h.2⟩

/-- Compiles a structured `LSStmt` into a single-exit `List LSInstr` block. -/
def LSStmt.compile : LSStmt → List LSInstr
  | .skip => []
  | .setConst dst val => [.setConst dst val 1]
  | .setLen dst => [.setLen dst 1]
  | .copy dst src => [.copy dst src 1]
  | .inc dst => [.inc dst 1]
  | .dec dst => [.dec dst 1]
  | .add dst a b => [.add dst a b 1]
  | .mul dst a b => [.mul dst a b 1]
  | .divMod q rm a b => [.divMod q rm a b 1]
  | .seq s₁ s₂ => lsSeq s₁.compile s₂.compile
  | .ifEq a b sT sE => lsIfEq a b sT.compile sE.compile
  | .ifLt a b sT sE => lsIfLt a b sT.compile sE.compile
  | .ifInput idx s1 s0 => lsIfInput idx s1.compile s0.compile
  | .whileLt i b body => lsWhileLt i b body.compile

/-- Every valid `LSStmt` compiles to a valid single-exit `LSBlockValid` instruction list. -/
theorem LSStmt.compile_valid {r base : Nat} :
    ∀ s : LSStmt, s.valid r base = true → LSBlockValid r base s.compile
  | .skip, _ => fun _ h => by cases h
  | .setConst d v, h => fun ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨by simp [LSInstr.valid, LSStmt.compile]; omega, rfl, by simp [LSInstr.preservesBelow]; omega⟩
  | .setLen d, h => fun ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨by simp [LSInstr.valid, LSStmt.compile]; omega, rfl, by simp [LSInstr.preservesBelow]; omega⟩
  | .copy d s, h => fun ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨by simp [LSInstr.valid, LSStmt.compile]; omega, rfl, by simp [LSInstr.preservesBelow]; omega⟩
  | .inc d, h => fun ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨by simp [LSInstr.valid, LSStmt.compile]; omega, rfl, by simp [LSInstr.preservesBelow]; omega⟩
  | .dec d, h => fun ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨by simp [LSInstr.valid, LSStmt.compile]; omega, rfl, by simp [LSInstr.preservesBelow]; omega⟩
  | .add d a b, h => fun ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨by simp [LSInstr.valid, LSStmt.compile]; omega, rfl, by simp [LSInstr.preservesBelow]; omega⟩
  | .mul d a b, h => fun ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨by simp [LSInstr.valid, LSStmt.compile]; omega, rfl, by simp [LSInstr.preservesBelow]; omega⟩
  | .divMod q rm a b, h => fun ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨by simp [LSInstr.valid, LSStmt.compile]; omega, rfl, by simp [LSInstr.preservesBelow]; omega⟩
  | .seq s₁ s₂, h => by
      simp only [LSStmt.valid, Bool.and_eq_true] at h
      exact lsBlockValid_seq (s₁.compile_valid h.1) (s₂.compile_valid h.2)
  | .ifEq a b sT sE, h => by
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact lsBlockValid_ifEq h.1.1.1.1 h.1.1.1.2 h.1.1.2
        (sT.compile_valid h.1.2) (sE.compile_valid h.2)
  | .ifLt a b sT sE, h => by
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact lsBlockValid_ifLt h.1.1.1.1 h.1.1.1.2 h.1.1.2
        (sT.compile_valid h.1.2) (sE.compile_valid h.2)
  | .ifInput idx s1 s0, h => by
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact lsBlockValid_ifInput h.1.1.1 h.1.1.2 (s1.compile_valid h.1.2) (s0.compile_valid h.2)
  | .whileLt i b body, h => by
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact lsBlockValid_whileLt h.1.1.1 h.1.1.2 h.1.2 (body.compile_valid h.2)

/-- Big-step operational semantics for `LSStmt` over `r` registers modulo `B` on input word `x`. -/
inductive LSBigStep (r B : Nat) (x : Word) : LSStmt → (Nat → Nat) → (Nat → Nat) → Prop where
  | skip (regs : Nat → Nat) : LSBigStep r B x .skip regs regs
  | setConst (dst val : Nat) (regs : Nat → Nat) :
      LSBigStep r B x (.setConst dst val) regs (updateReg r B regs dst val)
  | setLen (dst : Nat) (regs : Nat → Nat) :
      LSBigStep r B x (.setLen dst) regs (updateReg r B regs dst x.length)
  | copy (dst src : Nat) (regs : Nat → Nat) :
      LSBigStep r B x (.copy dst src) regs (updateReg r B regs dst (regs src))
  | inc (dst : Nat) (regs : Nat → Nat) :
      LSBigStep r B x (.inc dst) regs (updateReg r B regs dst (regs dst + 1))
  | dec (dst : Nat) (regs : Nat → Nat) :
      LSBigStep r B x (.dec dst) regs (updateReg r B regs dst (regs dst - 1))
  | add (dst a b : Nat) (regs : Nat → Nat) :
      LSBigStep r B x (.add dst a b) regs (updateReg r B regs dst (regs a + regs b))
  | mul (dst a b : Nat) (regs : Nat → Nat) :
      LSBigStep r B x (.mul dst a b) regs (updateReg r B regs dst (regs a * regs b))
  | divMod (q rm a b : Nat) (regs : Nat → Nat) :
      LSBigStep r B x (.divMod q rm a b) regs
        (updateReg r B (updateReg r B regs q (if regs b = 0 then 0 else regs a / regs b))
          rm (if regs b = 0 then 0 else regs a % regs b))
  | seq {s₁ s₂ : LSStmt} {rg₀ rg₁ rg₂ : Nat → Nat}
      (h₁ : LSBigStep r B x s₁ rg₀ rg₁) (h₂ : LSBigStep r B x s₂ rg₁ rg₂) :
      LSBigStep r B x (.seq s₁ s₂) rg₀ rg₂
  | ifEqTrue {a b : Nat} {sT sE : LSStmt} {rg₀ rg₁ : Nat → Nat}
      (hc : rg₀ a = rg₀ b) (hT : LSBigStep r B x sT rg₀ rg₁) :
      LSBigStep r B x (.ifEq a b sT sE) rg₀ rg₁
  | ifEqFalse {a b : Nat} {sT sE : LSStmt} {rg₀ rg₁ : Nat → Nat}
      (hc : rg₀ a ≠ rg₀ b) (hE : LSBigStep r B x sE rg₀ rg₁) :
      LSBigStep r B x (.ifEq a b sT sE) rg₀ rg₁
  | ifLtTrue {a b : Nat} {sT sE : LSStmt} {rg₀ rg₁ : Nat → Nat}
      (hc : rg₀ a < rg₀ b) (hT : LSBigStep r B x sT rg₀ rg₁) :
      LSBigStep r B x (.ifLt a b sT sE) rg₀ rg₁
  | ifLtFalse {a b : Nat} {sT sE : LSStmt} {rg₀ rg₁ : Nat → Nat}
      (hc : ¬ rg₀ a < rg₀ b) (hE : LSBigStep r B x sE rg₀ rg₁) :
      LSBigStep r B x (.ifLt a b sT sE) rg₀ rg₁
  | ifInputTrue {idx : Nat} {s1 s0 : LSStmt} {rg₀ rg₁ : Nat → Nat}
      (hc : OracleCircuit.lookup x (rg₀ idx) = true) (h1 : LSBigStep r B x s1 rg₀ rg₁) :
      LSBigStep r B x (.ifInput idx s1 s0) rg₀ rg₁
  | ifInputFalse {idx : Nat} {s1 s0 : LSStmt} {rg₀ rg₁ : Nat → Nat}
      (hc : OracleCircuit.lookup x (rg₀ idx) = false) (h0 : LSBigStep r B x s0 rg₀ rg₁) :
      LSBigStep r B x (.ifInput idx s1 s0) rg₀ rg₁
  | whileDone {i b : Nat} {body : LSStmt} {rg : Nat → Nat}
      (hc : ¬ rg i < rg b) :
      LSBigStep r B x (.whileLt i b body) rg rg
  | whileStep {i b : Nat} {body : LSStmt} {rg₀ rg₁ rg₂ : Nat → Nat}
      (hc : rg₀ i < rg₀ b) (hBody : LSBigStep r B x body rg₀ rg₁)
      (hRest : LSBigStep r B x (.whileLt i b body) rg₁ rg₂) :
      LSBigStep r B x (.whileLt i b body) rg₀ rg₂

/-- `LSBigStep` automatically preserves `ValidRegs B r` whenever `0 < B`. -/
theorem LSBigStep.validRegs {r B : Nat} (hB : 0 < B) {x : Word} {s : LSStmt}
    {rg₀ rg₁ : Nat → Nat} (h : LSBigStep r B x s rg₀ rg₁) (hvr : ValidRegs B r rg₀) :
    ValidRegs B r rg₁ := by
  induction h with
  | skip _ => exact hvr
  | setConst _ _ _ | setLen _ _ | copy _ _ _ | inc _ _ | dec _ _ | add _ _ _ _ | mul _ _ _ _ =>
      exact validRegs_updateReg hB hvr _ _
  | divMod _ _ _ _ _ =>
      exact validRegs_updateReg hB (validRegs_updateReg hB hvr _ _) _ _
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hvr)
  | ifEqTrue _ _ ih | ifEqFalse _ _ ih | ifLtTrue _ _ ih | ifLtFalse _ _ ih
  | ifInputTrue _ _ ih | ifInputFalse _ _ ih => exact ih hvr
  | whileDone _ => exact hvr
  | whileStep _ _ _ ihB ihR => exact ihR (ihB hvr)

/-- Automatic frame preservation: any valid `LSStmt` with `s.valid r base = true` leaves every
register `< base` unchanged across `LSBigStep`. -/
theorem LSBigStep.preservesBelow {r base B : Nat} {x : Word} {s : LSStmt}
    {rg₀ rg₁ : Nat → Nat} (h : LSBigStep r B x s rg₀ rg₁) (hv : s.valid r base = true) :
    ∀ j < base, rg₁ j = rg₀ j := by
  induction h with
  | skip _ => intro _ _; rfl
  | setConst d _ _ | setLen d _ | copy d _ _ | inc d _ | dec d _ | add d _ _ _ | mul d _ _ _ =>
      intro j hj
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact updateReg_ne (by omega) _
  | divMod q rm _ _ _ =>
      intro j hj
      simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [updateReg_ne (by omega), updateReg_ne (by omega)]
  | seq _ _ ih₁ ih₂ =>
      simp only [LSStmt.valid, Bool.and_eq_true] at hv
      intro j hj
      exact (ih₂ hv.2 j hj).trans (ih₁ hv.1 j hj)
  | ifEqTrue _ _ ih | ifLtTrue _ _ ih | ifInputTrue _ _ ih =>
      simp only [LSStmt.valid, Bool.and_eq_true] at hv
      exact ih hv.1.2
  | ifEqFalse _ _ ih | ifLtFalse _ _ ih | ifInputFalse _ _ ih =>
      simp only [LSStmt.valid, Bool.and_eq_true] at hv
      exact ih hv.2
  | whileDone _ => intro _ _; rfl
  | whileStep _ _ _ ihB ihR =>
      simp only [LSStmt.valid, Bool.and_eq_true] at hv
      intro j hj
      exact (ihR (by simp [LSStmt.valid, hv.1, hv.2]) j hj).trans (ihB hv.2 j hj)

/-- **Compiler Soundness (`LSStmt.compile_sound`):** Every `LSBigStep` derivation compiles to a
deterministic `LSReaches` execution of `s.compile` inside any ambient program `P` at offset `off`. -/
theorem LSStmt.compile_sound {r B : Nat} {x : Word} {s : LSStmt} {rg₀ rg₁ : Nat → Nat}
    (h : LSBigStep r B x s rg₀ rg₁) :
    ∀ {P : List LSInstr} {off : Nat},
      LSBlockAt P off s.compile → off + s.compile.length < P.length →
      LSReaches P r B x off rg₀ (off + s.compile.length) rg₁ := by
  induction h with
  | skip rg =>
      intro P off _ _
      exact lsReaches_refl P r B x off rg
  | setConst d v rg =>
      intro P off hAt hEx
      exact lsReaches_setConst hAt hEx
  | setLen d rg =>
      intro P off hAt hEx
      exact lsReaches_setLen hAt hEx
  | copy d src rg =>
      intro P off hAt hEx
      exact lsReaches_copy hAt hEx
  | inc d rg =>
      intro P off hAt hEx
      exact lsReaches_inc hAt hEx
  | dec d rg =>
      intro P off hAt hEx
      dsimp only [LSStmt.compile, List.length_singleton] at hEx ⊢
      exact lsReaches_det1 hAt hEx
        (by simp [LSInstr.shift, LSInstr.mapTarget, lsExecInstr, Nat.add_comm 1 off, hEx])
  | add d a b rg =>
      intro P off hAt hEx
      exact lsReaches_add hAt hEx
  | mul d a b rg =>
      intro P off hAt hEx
      exact lsReaches_mul hAt hEx
  | divMod q rm a b rg =>
      intro P off hAt hEx
      dsimp only [LSStmt.compile, List.length_singleton] at hEx ⊢
      exact lsReaches_det1 hAt hEx
        (by simp [LSInstr.shift, LSInstr.mapTarget, lsExecInstr, Nat.add_comm 1 off, hEx])
  | @seq s₁ s₂ rg₀ rg₁ rg₂ _ _ ih₁ ih₂ =>
      intro P off hAt hEx
      dsimp only [LSStmt.compile] at hAt hEx ⊢
      have hEx1 : off + s₁.compile.length < P.length := by rw [lsSeq_length] at hEx; omega
      have hEx2 : (off + s₁.compile.length) + s₂.compile.length < P.length := by
        rw [lsSeq_length] at hEx; omega
      exact lsReaches_seq (ih₁ (lsBlockAt_seq_left hAt) hEx1) (ih₂ (lsBlockAt_seq_right hAt) hEx2)
  | @ifEqTrue a b sT sE rg₀ rg₁ hc _ ihT =>
      intro P off hAt hEx
      dsimp only [LSStmt.compile] at hAt hEx ⊢
      refine lsReaches_ifEq hAt hEx (fun _ => ?_) (fun hne => absurd hc hne)
      exact ihT (lsBlockAt_if_then hAt) (by rw [lsIfEq_length] at hEx; omega)
  | @ifEqFalse a b sT sE rg₀ rg₁ hc _ ihE =>
      intro P off hAt hEx
      dsimp only [LSStmt.compile] at hAt hEx ⊢
      refine lsReaches_ifEq hAt hEx (fun heq => absurd heq hc) (fun _ => ?_)
      have h := ihE (lsBlockAt_if_else hAt) (by rw [lsIfEq_length] at hEx; omega)
      simpa only [lsIfEq_length, Nat.add_assoc] using h
  | @ifLtTrue a b sT sE rg₀ rg₁ hc _ ihT =>
      intro P off hAt hEx
      dsimp only [LSStmt.compile] at hAt hEx ⊢
      refine lsReaches_ifLt hAt hEx (fun _ => ?_) (fun hge => absurd hc hge)
      exact ihT (lsBlockAt_if_then hAt) (by rw [lsIfLt_length] at hEx; omega)
  | @ifLtFalse a b sT sE rg₀ rg₁ hc _ ihE =>
      intro P off hAt hEx
      dsimp only [LSStmt.compile] at hAt hEx ⊢
      refine lsReaches_ifLt hAt hEx (fun hlt => absurd hlt hc) (fun _ => ?_)
      have h := ihE (lsBlockAt_if_else hAt) (by rw [lsIfLt_length] at hEx; omega)
      simpa only [lsIfLt_length, Nat.add_assoc] using h
  | @ifInputTrue idx s1 s0 rg₀ rg₁ hc _ ih1 =>
      intro P off hAt hEx
      dsimp only [LSStmt.compile] at hAt hEx ⊢
      refine lsReaches_ifInput hAt hEx (fun _ => ?_) (fun h0 => by rw [hc] at h0; cases h0)
      exact ih1 (lsBlockAt_if_then hAt) (by rw [lsIfInput_length] at hEx; omega)
  | @ifInputFalse idx s1 s0 rg₀ rg₁ hc _ ih0 =>
      intro P off hAt hEx
      dsimp only [LSStmt.compile] at hAt hEx ⊢
      refine lsReaches_ifInput hAt hEx (fun h1 => by rw [hc] at h1; cases h1) (fun _ => ?_)
      have h := ih0 (lsBlockAt_if_else hAt) (by rw [lsIfInput_length] at hEx; omega)
      simpa only [lsIfInput_length, Nat.add_assoc] using h
  | @whileDone i b body rg hc =>
      intro P off hAt hEx
      dsimp only [LSStmt.compile] at hAt hEx ⊢
      have h0 : P[off]? = some (.branchLt i b (1 + off) (1 + body.compile.length + 1 + off)) := by
        have := hAt.2 0 (by simp); simpa [lsWhileLt, LSInstr.shift, LSInstr.mapTarget] using this
      refine lsReaches_step ?_
      dsimp only [lsStepState]; rw [h0]; dsimp only [lsExecInstr]
      simp only [hc, ↓reduceIte,
        show 1 + body.compile.length + 1 + off = off + (lsWhileLt i b body.compile).length by
          rw [lsWhileLt_length]; omega, hEx]
  | @whileStep i b body rg₀ rg₁ rg₂ hc _ _ ihB ihR =>
      intro P off hAt hEx
      dsimp only [LSStmt.compile] at hAt hEx ⊢
      have h0 : P[off]? = some (.branchLt i b (1 + off) (1 + body.compile.length + 1 + off)) := by
        have := hAt.2 0 (by simp); simpa [lsWhileLt, LSInstr.shift, LSInstr.mapTarget] using this
      have hback : P[off + 1 + body.compile.length]? = some (lsJump off) := by
        have h1 := hAt.2 (1 + body.compile.length) (by simp)
        rw [show off + (1 + body.compile.length) = off + 1 + body.compile.length by omega] at h1
        let blk := lsWhileLt i b body.compile
        have hget : blk[1 + body.compile.length]'(by simp [blk]) = lsJump 0 := by
          have hq : blk[1 + body.compile.length]? = some (lsJump 0) := by
            dsimp only [blk, lsWhileLt]
            have hpre : ([LSInstr.branchLt i b 1 (1 + body.compile.length + 1)] ++
                body.compile.map (LSInstr.shift 1)).length = 1 + body.compile.length := by
              simp; omega
            rw [List.getElem?_append_right (by omega), hpre, Nat.sub_self, List.getElem?_cons_zero]
          rw [List.getElem?_eq_getElem (by simp [blk]), Option.some.injEq] at hq
          exact hq
        change P[off + 1 + body.compile.length]? =
          some (blk[1 + body.compile.length]'(by simp [blk]) |>.shift off) at h1
        rw [hget] at h1
        simpa [lsJump, LSInstr.shift, LSInstr.mapTarget, Nat.add_comm] using h1
      have hs1 : LSReaches P r B x off rg₀ (off + 1) rg₀ := lsReaches_step (by
        dsimp only [lsStepState]; rw [h0]; dsimp only [lsExecInstr]
        simp only [hc, ↓reduceIte, show 1 + off = off + 1 by omega,
          show off + 1 < P.length by rw [lsWhileLt_length] at hEx; omega])
      have hBstep := ihB (lsBlockAt_whileLt_body hAt) (by rw [lsWhileLt_length] at hEx; omega)
      have hs2 : LSReaches P r B x (off + 1 + body.compile.length) rg₁ off rg₁ := lsReaches_step (by
        dsimp only [lsStepState]; rw [hback]; dsimp only [lsJump, lsExecInstr]
        simp only [show off < P.length by omega, ↓reduceIte])
      have hRest := ihR hAt hEx
      exact lsReaches_trans hs1 (lsReaches_trans hBstep (lsReaches_trans hs2 hRest))

/-- Packages a valid `LSStmt` computing `L x` into `outReg` as a full `InL L` witness
(`PNP.VLVNLSecondOrder.LSMachine`). -/
theorem LSStmt.toInL {r spaceExp outReg tmpReg : Nat} (hk : 1 ≤ spaceExp)
    (hout : outReg < r) (htmp : tmpReg < r) (hne : outReg ≠ tmpReg)
    (s : LSStmt) (hs : s.valid r 0 = true) (L : Word → Bool)
    (hspec : ∀ x : Word, ∃ rg',
      LSBigStep r (lsRegBound spaceExp x.length) x s zeroRegs rg' ∧
      rg' outReg = if L x then 1 else 0) :
    InL L := by
  let M := lsBlockToMachine r spaceExp outReg tmpReg s.compile
  have hval := s.compile_valid hs
  refine ⟨M, lsBlockToMachine_wf hk hout htmp hval, fun x => ?_⟩
  obtain ⟨rg', hstep, houtVal⟩ := hspec x
  have hreach := s.compile_sound hstep (lsBlockAt_toMachine r spaceExp outReg tmpReg s.compile)
    (by simp [lsBlockToMachine])
  rw [Nat.zero_add] at hreach
  have hhalts := lsBlockToMachine_halts hk hout htmp hne hval x
    (validRegs_zeroRegs (lsRegBound_pos spaceExp x.length)) (L x) hreach houtVal
  simpa only [lsHaltsWith, encodeCfg_zero] using hhalts

/-- Packages a valid `LSStmt` computing bit `i` of `G x` from `reg[0] = i` into `outReg` as a
`LogSpaceWitnessable G lenFn` witness. -/
theorem LSStmt.toLogSpaceWitnessable {r spaceExp outReg tmpReg : Nat} (hk : 1 ≤ spaceExp)
    (hr1 : 1 ≤ r) (hout : outReg < r) (htmp : tmpReg < r) (hne : outReg ≠ tmpReg)
    (s : LSStmt) (hs : s.valid r 0 = true) (G : Word → Word) (lenFn : Nat → Nat)
    (hlen : ∀ x : Word, (G x).length = lenFn x.length)
    (hbound : ∀ n : Nat, lenFn n ≤ lsRegBound spaceExp n)
    (hspec : ∀ (x : Word) (i : Nat), i < lenFn x.length →
      ∃ rg', LSBigStep r (lsRegBound spaceExp x.length) x s (reg0Init i) rg' ∧
        rg' outReg = if OracleCircuit.lookup (G x) i then 1 else 0) :
    LogSpaceWitnessable G lenFn := by
  let M := lsBlockToMachine r spaceExp outReg tmpReg s.compile
  have hval := s.compile_valid hs
  refine ⟨hlen, M, lsBlockToMachine_wf hk hout htmp hval, hr1, hbound, fun x i hi => ?_⟩
  have hiB : i < lsRegBound spaceExp x.length := Nat.lt_of_lt_of_le hi (hbound x.length)
  obtain ⟨rg', hstep, houtVal⟩ := hspec x i hi
  have hreach := s.compile_sound hstep (lsBlockAt_toMachine r spaceExp outReg tmpReg s.compile)
    (by simp [lsBlockToMachine])
  rw [Nat.zero_add] at hreach
  have hhalts := lsBlockToMachine_halts hk hout htmp hne hval x
    (validRegs_reg0Init hr1 hiB) (OracleCircuit.lookup (G x) i) hreach houtVal
  simpa only [encodeCfg_reg0Init hr1 hiB] using hhalts

/-- Lifts any valid `LSStmt` computing a Boolean predicate into `outReg` into an `NLBitOracle`
for use inside `nlEvalConnBlock` and `NLMachine` constructions. -/
def lsStmtToNLBitOracle (pred : Word → (Nat → Nat) → Nat → Bool)
    (scratch minExp : Nat)
    (mkStmt : (base idxReg outReg : Nat) → LSStmt)
    (hval : ∀ base idxReg outReg, idxReg < base → outReg < base →
      (mkStmt base idxReg outReg).valid (base + scratch) 0 = true)
    (hspec : ∀ (base idxReg outReg r B : Nat) (x : Word) (regs : Nat → Nat),
      idxReg < base → outReg < base → base + scratch ≤ r →
      lsRegBound minExp x.length ≤ B → ValidRegs B r regs →
      ∃ rg', LSBigStep r B x (mkStmt base idxReg outReg) regs rg' ∧
        rg' outReg = (if pred x regs (regs idxReg) then 1 else 0) ∧
        ∀ j < base, j ≠ outReg → rg' j = regs j) :
    NLBitOracle pred where
  scratch := scratch
  minExp := minExp
  build base idxReg outReg := (mkStmt base idxReg outReg).compile.map NLInstr.det
  valid base idxReg outReg hi ho :=
    nlBlockValid_of_ls ((mkStmt base idxReg outReg).compile_valid (hval base idxReg outReg hi ho))
  sound base idxReg outReg r B x P off k regs cOut hi ho hr hB hvr hAt hSteps hpcOut := by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    let blk := (mkStmt base idxReg outReg).compile
    have hblkVal : LSBlockValid r 0 blk :=
      lsBlockValid_mono hr le_rfl
        ((mkStmt base idxReg outReg).compile_valid (hval base idxReg outReg hi ho))
    have hEx : off + (blk.map NLInstr.det).length < P.length := by
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
      rw [hpcOut] at hpcLt; exact hpcLt
    obtain ⟨rg', hstep, hout, hpres⟩ := hspec base idxReg outReg r B x regs hi ho hr hB hvr
    have hreach : LSReaches (blk ++ [.halt false]) r B x 0 regs blk.length rg' := by
      simpa only [Nat.zero_add] using
        (mkStmt base idxReg outReg).compile_sound hstep (lsBlockAt_haltTail blk)
          (by simp [blk])
    have hdec := nlBlockSteps_det_block_sound hB0 hvr hblkVal hAt hEx hSteps hpcOut hreach
    rw [hdec]
    exact ⟨hout, hpres⟩
  complete base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx := by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    let blk := (mkStmt base idxReg outReg).compile
    have hblkVal : LSBlockValid r 0 blk :=
      lsBlockValid_mono hr le_rfl
        ((mkStmt base idxReg outReg).compile_valid (hval base idxReg outReg hi ho))
    obtain ⟨rg', hstep, hout, hpres⟩ := hspec base idxReg outReg r B x regs hi ho hr hB hvr
    have hreach : LSReaches (blk ++ [.halt false]) r B x 0 regs blk.length rg' := by
      simpa only [Nat.zero_add] using
        (mkStmt base idxReg outReg).compile_sound hstep (lsBlockAt_haltTail blk)
          (by simp [blk])
    obtain ⟨k, hs⟩ := nlBlockSteps_det_block_complete hB0 hvr hblkVal hAt hEx hreach
    exact ⟨k, encodeCfg B r (off + (blk.map NLInstr.det).length) rg',
      by simpa only [blk, List.length_map] using hs, by rw [pcOf_encodeCfg hB0]⟩

/-- Sequential composition of a list of `LSStmt` statements. -/
def stmtSeqList : List LSStmt → LSStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (stmtSeqList rest)

/-- Validity rule for `stmtSeqList`. -/
theorem stmtSeqList_valid {r base : Nat} :
    ∀ ss : List LSStmt, (∀ s ∈ ss, s.valid r base = true) → (stmtSeqList ss).valid r base = true
  | [], _ => rfl
  | [s], h => h s (List.mem_singleton_self s)
  | s :: t :: rest, h => by
      dsimp only [stmtSeqList, LSStmt.valid]
      rw [h s (List.mem_cons_self ..), stmtSeqList_valid (t :: rest)
        (fun u hu => h u (List.mem_cons_of_mem s hu))]
      rfl

/-- Counted loop `for rI = 0 to rBound - 1 do body` (`LSStmt`). -/
def stmtForLt (rI rBound : Nat) (body : LSStmt) : LSStmt :=
  .seq (.setConst rI 0) (.whileLt rI rBound (.seq body (.inc rI)))

/-- Validity rule for `stmtForLt`. -/
theorem stmtForLt_valid {r base rI rBound : Nat}
    (hI1 : rI < r) (hI2 : base ≤ rI) (hB1 : rBound < r)
    {body : LSStmt} (hBody : body.valid r base = true) :
    (stmtForLt rI rBound body).valid r base = true := by
  have hr1 : 1 ≤ r := by omega
  simp [stmtForLt, LSStmt.valid, hI1, hI2, hB1, hr1, hBody]

/-- Induction principle for `stmtForLt`: if `Inv 0 (updateReg r B rg0 rI 0)` holds and each body
iteration advances `Inv i` to `Inv (i + 1)` while preserving `rI` and `rBound`, then the loop
terminates at `Inv (rg0 rBound)`. -/
theorem lsBigStep_forLt {r B rI rBound : Nat} {x : Word} {body : LSStmt}
    (hI : rI < r) (hne : rI ≠ rBound)
    (Inv : Nat → (Nat → Nat) → Prop)
    (rg₀ : Nat → Nat) (hBound_lt : rg₀ rBound < B)
    (hInit : Inv 0 (updateReg r B rg₀ rI 0))
    (hStep : ∀ (i : Nat) (rg : Nat → Nat), i < rg₀ rBound →
      rg rI = i → rg rBound = rg₀ rBound → Inv i rg →
      ∃ rg', LSBigStep r B x body rg rg' ∧
        rg' rI = i ∧ rg' rBound = rg₀ rBound ∧
        Inv (i + 1) (updateReg r B rg' rI (i + 1))) :
    ∃ rgEnd, LSBigStep r B x (stmtForLt rI rBound body) rg₀ rgEnd ∧
      rgEnd rI = rg₀ rBound ∧ rgEnd rBound = rg₀ rBound ∧ Inv (rg₀ rBound) rgEnd := by
  have hBpos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hBound_lt
  have haux : ∀ (rem i : Nat) (rg : Nat → Nat),
      i + rem = rg₀ rBound → rg rI = i → rg rBound = rg₀ rBound → Inv i rg →
      ∃ rgEnd, LSBigStep r B x (.whileLt rI rBound (.seq body (.inc rI))) rg rgEnd ∧
        rgEnd rI = rg₀ rBound ∧ rgEnd rBound = rg₀ rBound ∧ Inv (rg₀ rBound) rgEnd := by
    intro rem
    induction rem with
    | zero =>
        intro i rg hsum hi hb hinv
        have hi_eq : i = rg₀ rBound := by omega
        subst hi_eq
        refine ⟨rg, LSBigStep.whileDone (by rw [hi, hb]; exact Nat.lt_irrefl _), hi, hb, hinv⟩
    | succ rem ih =>
        intro i rg hsum hi hb hinv
        have hilt : i < rg₀ rBound := by omega
        obtain ⟨rg₁, hBody, hi₁, hb₁, hinv₁⟩ := hStep i rg hilt hi hb hinv
        let rg₂ := updateReg r B rg₁ rI (i + 1)
        have hinc : LSBigStep r B x (.inc rI) rg₁ rg₂ := by
          simpa only [rg₂, hi₁] using LSBigStep.inc rI rg₁
        have hi₂ : rg₂ rI = i + 1 := by
          dsimp only [rg₂]; rw [updateReg_same hI, Nat.mod_eq_of_lt (by omega)]
        have hb₂ : rg₂ rBound = rg₀ rBound := by
          dsimp only [rg₂]; rw [updateReg_ne hne.symm, hb₁]
        obtain ⟨rgEnd, hRest, hiE, hbE, hinvE⟩ := ih (i + 1) rg₂ (by omega) hi₂ hb₂ hinv₁
        exact ⟨rgEnd, LSBigStep.whileStep (by rw [hi, hb]; exact hilt)
          (LSBigStep.seq hBody hinc) hRest, hiE, hbE, hinvE⟩
  let rgStart := updateReg r B rg₀ rI 0
  have hi0 : rgStart rI = 0 := by dsimp only [rgStart]; rw [updateReg_same hI, Nat.zero_mod]
  have hb0 : rgStart rBound = rg₀ rBound := by dsimp only [rgStart]; rw [updateReg_ne hne.symm]
  obtain ⟨rgEnd, hLoop, hiE, hbE, hinvE⟩ := haux (rg₀ rBound) 0 rgStart (Nat.zero_add _) hi0 hb0 hInit
  exact ⟨rgEnd, LSBigStep.seq (LSBigStep.setConst rI 0 rg₀) hLoop, hiE, hbE, hinvE⟩

/-- Compiles a `PolyLen` expression into an `LSStmt` reading `n` from `rN` and writing `p.eval n`
into `rOut`, using registers `base .. base + p.scratch - 1` (with `rN < base`, `rOut < base`). -/
def PolyLen.scratch : PolyLen → Nat
  | .var => 0
  | .const _ => 0
  | .add p q => max p.scratch (1 + q.scratch)
  | .mul p q => max p.scratch (1 + q.scratch)

/-- Compiles `p : PolyLen` into an `LSStmt` computing `p.eval (regs rN)` into `rOut`. -/
def PolyLen.compileStmt : PolyLen → (base rN rOut : Nat) → LSStmt
  | .var, _, rN, rOut => .copy rOut rN
  | .const c, _, _, rOut => .setConst rOut c
  | .add p q, base, rN, rOut =>
      stmtSeqList
        [ p.compileStmt base rN rOut,
          .copy base rOut,
          q.compileStmt (base + 1) rN rOut,
          .add rOut base rOut ]
  | .mul p q, base, rN, rOut =>
      stmtSeqList
        [ p.compileStmt base rN rOut,
          .copy base rOut,
          q.compileStmt (base + 1) rN rOut,
          .mul rOut base rOut ]

/-- Structural validity of `PolyLen.compileStmt` (writes only to `rOut` and `≥ base`). -/
theorem PolyLen.compileStmt_valid (p : PolyLen) :
    ∀ {base rN rOut r : Nat}, rN < base → rOut < base → base + p.scratch ≤ r →
      (p.compileStmt base rN rOut).valid r 0 = true := by
  induction p with
  | var =>
      intro base rN rOut r hN hO hr
      simp [PolyLen.compileStmt, LSStmt.valid]; omega
  | const c =>
      intro base rN rOut r hN hO hr
      simp [PolyLen.compileStmt, LSStmt.valid]; omega
  | add p q ihp ihq =>
      intro base rN rOut r hN hO hr
      dsimp only [PolyLen.scratch] at hr
      have h1 : base + p.scratch ≤ r := by omega
      have h2 : (base + 1) + q.scratch ≤ r := by omega
      dsimp only [PolyLen.compileStmt]
      refine stmtSeqList_valid _ ?_
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ihp hN hO h1
      · simp [LSStmt.valid]; omega
      · exact ihq (by omega) (by omega) h2
      · simp [LSStmt.valid]; omega
  | mul p q ihp ihq =>
      intro base rN rOut r hN hO hr
      dsimp only [PolyLen.scratch] at hr
      have h1 : base + p.scratch ≤ r := by omega
      have h2 : (base + 1) + q.scratch ≤ r := by omega
      dsimp only [PolyLen.compileStmt]
      refine stmtSeqList_valid _ ?_
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ihp hN hO h1
      · simp [LSStmt.valid]; omega
      · exact ihq (by omega) (by omega) h2
      · simp [LSStmt.valid]; omega

/-- Exact big-step specification of `PolyLen.compileStmt` whenever `lsRegBound p.boundExp (rg rN) ≤ B`. -/
theorem PolyLen.compileStmt_spec (p : PolyLen) :
    ∀ {base rN rOut r B : Nat} {x : Word} {rg : Nat → Nat},
      rN < base → rOut < base → rN ≠ rOut → base + p.scratch ≤ r →
      lsRegBound p.boundExp (rg rN) ≤ B →
      ∃ rg', LSBigStep r B x (p.compileStmt base rN rOut) rg rg' ∧
        rg' rOut = p.eval (rg rN) ∧
        ∀ j < base, j ≠ rOut → rg' j = rg j := by
  induction p with
  | var =>
      intro base rN rOut r B x rg hN hO _ hr hB
      have hlt : rg rN < B := Nat.lt_of_lt_of_le (PolyLen.eval_lt_regBound .var (rg rN)) hB
      refine ⟨updateReg r B rg rOut (rg rN), LSBigStep.copy rOut rN rg, ?_, ?_⟩
      · rw [updateReg_same (by omega), Nat.mod_eq_of_lt hlt]; rfl
      · intro j _ hne; exact updateReg_ne hne rg
  | const c =>
      intro base rN rOut r B x rg hN hO _ hr hB
      have hlt : c < B := Nat.lt_of_lt_of_le (PolyLen.eval_lt_regBound (.const c) (rg rN)) hB
      refine ⟨updateReg r B rg rOut c, LSBigStep.setConst rOut c rg, ?_, ?_⟩
      · rw [updateReg_same (by omega), Nat.mod_eq_of_lt hlt]; rfl
      · intro j _ hne; exact updateReg_ne hne rg
  | add p q ihp ihq =>
      intro base rN rOut r B x rg hN hO hne hr hB
      dsimp only [PolyLen.scratch] at hr
      have hBp : lsRegBound p.boundExp (rg rN) ≤ B :=
        Nat.le_trans (lsRegBound_mono (by dsimp [PolyLen.boundExp]; omega) _) hB
      have hBq : lsRegBound q.boundExp (rg rN) ≤ B :=
        Nat.le_trans (lsRegBound_mono (by dsimp [PolyLen.boundExp]; omega) _) hB
      obtain ⟨rg₁, hs₁, ho₁, hp₁⟩ := ihp (base := base) (r := r) hN hO hne (by omega) hBp
      let rg₂ := updateReg r B rg₁ base (rg₁ rOut)
      have hlt_p : p.eval (rg rN) < B := Nat.lt_of_lt_of_le (p.eval_lt_regBound _) hBp
      have hrg2_base : rg₂ base = p.eval (rg rN) := by
        dsimp only [rg₂]; rw [updateReg_same (by omega), ho₁, Nat.mod_eq_of_lt hlt_p]
      have hrg2_rN : rg₂ rN = rg rN := by
        dsimp only [rg₂]; rw [updateReg_ne (by omega), hp₁ rN hN hne]
      obtain ⟨rg₃, hs₃, ho₃, hp₃⟩ := ihq (base := base + 1) (r := r) (B := B) (x := x) (rg := rg₂)
        (by omega) (by omega) hne (by omega) (by rw [hrg2_rN]; exact hBq)
      have hrg3_base : rg₃ base = p.eval (rg rN) := by
        rw [hp₃ base (Nat.lt_succ_self base) (by omega), hrg2_base]
      have hlt_sum : p.eval (rg rN) + q.eval (rg rN) < B :=
        Nat.lt_of_lt_of_le ((PolyLen.add p q).eval_lt_regBound (rg rN)) hB
      let rg₄ := updateReg r B rg₃ rOut (rg₃ base + rg₃ rOut)
      refine ⟨rg₄,
        LSBigStep.seq hs₁ (LSBigStep.seq (LSBigStep.copy base rOut rg₁)
          (LSBigStep.seq hs₃ (LSBigStep.add rOut base rOut rg₃))), ?_, ?_⟩
      · dsimp only [rg₄, PolyLen.eval]
        rw [updateReg_same (by omega), hrg3_base, ho₃, hrg2_rN, Nat.mod_eq_of_lt hlt_sum]
      · intro j hj hje
        dsimp only [rg₄]
        rw [updateReg_ne hje, hp₃ j (by omega) hje]
        dsimp only [rg₂]
        rw [updateReg_ne (by omega), hp₁ j hj hje]
  | mul p q ihp ihq =>
      intro base rN rOut r B x rg hN hO hne hr hB
      dsimp only [PolyLen.scratch] at hr
      have hBp : lsRegBound p.boundExp (rg rN) ≤ B :=
        Nat.le_trans (lsRegBound_mono (by dsimp [PolyLen.boundExp]; omega) _) hB
      have hBq : lsRegBound q.boundExp (rg rN) ≤ B :=
        Nat.le_trans (lsRegBound_mono (by dsimp [PolyLen.boundExp]; omega) _) hB
      obtain ⟨rg₁, hs₁, ho₁, hp₁⟩ := ihp (base := base) (r := r) hN hO hne (by omega) hBp
      let rg₂ := updateReg r B rg₁ base (rg₁ rOut)
      have hlt_p : p.eval (rg rN) < B := Nat.lt_of_lt_of_le (p.eval_lt_regBound _) hBp
      have hrg2_base : rg₂ base = p.eval (rg rN) := by
        dsimp only [rg₂]; rw [updateReg_same (by omega), ho₁, Nat.mod_eq_of_lt hlt_p]
      have hrg2_rN : rg₂ rN = rg rN := by
        dsimp only [rg₂]; rw [updateReg_ne (by omega), hp₁ rN hN hne]
      obtain ⟨rg₃, hs₃, ho₃, hp₃⟩ := ihq (base := base + 1) (r := r) (B := B) (x := x) (rg := rg₂)
        (by omega) (by omega) hne (by omega) (by rw [hrg2_rN]; exact hBq)
      have hrg3_base : rg₃ base = p.eval (rg rN) := by
        rw [hp₃ base (Nat.lt_succ_self base) (by omega), hrg2_base]
      have hlt_prod : p.eval (rg rN) * q.eval (rg rN) < B :=
        Nat.lt_of_lt_of_le ((PolyLen.mul p q).eval_lt_regBound (rg rN)) hB
      let rg₄ := updateReg r B rg₃ rOut (rg₃ base * rg₃ rOut)
      refine ⟨rg₄,
        LSBigStep.seq hs₁ (LSBigStep.seq (LSBigStep.copy base rOut rg₁)
          (LSBigStep.seq hs₃ (LSBigStep.mul rOut base rOut rg₃))), ?_, ?_⟩
      · dsimp only [rg₄, PolyLen.eval]
        rw [updateReg_same (by omega), hrg3_base, ho₃, hrg2_rN, Nat.mod_eq_of_lt hlt_prod]
      · intro j hj hje
        dsimp only [rg₄]
        rw [updateReg_ne hje, hp₃ j (by omega) hje]
        dsimp only [rg₂]
        rw [updateReg_ne (by omega), hp₁ j hj hje]

/-- `LSStmt` extracting the `idx`-th binary bit `(val / 2^idx) % 2` into `rOut`, using 4 scratch
registers at `base .. base + 3` (`rVal, rIdx, rOut < base`). -/
def stmtBitOf (base rVal rIdx rOut : Nat) : LSStmt :=
  let rCur := base
  let rI := base + 1
  let rTwo := base + 2
  let rRem := base + 3
  stmtSeqList
    [ .copy rCur rVal,
      .setConst rTwo 2,
      stmtForLt rI rIdx (.divMod rCur rRem rCur rTwo),
      .divMod rCur rOut rCur rTwo ]

/-- Generalized validity of `stmtBitOf` relative to any protected prefix `< minB`. -/
theorem stmtBitOf_valid_above {base rVal rIdx rOut r minB : Nat}
    (hv : rVal < base) (hi : rIdx < base) (ho : rOut < base) (hr : base + 4 ≤ r)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) :
    (stmtBitOf base rVal rIdx rOut).valid r minB = true := by
  dsimp only [stmtBitOf]
  refine stmtSeqList_valid _ ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · exact stmtForLt_valid (by omega) (by omega) (by omega) (by simp [LSStmt.valid]; omega)
  · simp [LSStmt.valid]; omega

/-- Validity of `stmtBitOf`. -/
theorem stmtBitOf_valid {base rVal rIdx rOut r : Nat}
    (hv : rVal < base) (hi : rIdx < base) (ho : rOut < base) (hr : base + 4 ≤ r) :
    (stmtBitOf base rVal rIdx rOut).valid r 0 = true :=
  stmtBitOf_valid_above hv hi ho hr (Nat.zero_le _) (Nat.zero_le _)

/-- Exact big-step specification of `stmtBitOf`: computes `(rg rVal / 2^(rg rIdx)) % 2` into `rOut`. -/
theorem stmtBitOf_spec {base rVal rIdx rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hv : rVal < base) (hi : rIdx < base) (ho : rOut < base) (hr : base + 4 ≤ r)
    (hB3 : 3 ≤ B) (hvr : ValidRegs B r rg) :
    ∃ rg', LSBigStep r B x (stmtBitOf base rVal rIdx rOut) rg rg' ∧
      rg' rOut = (rg rVal / 2 ^ (rg rIdx)) % 2 ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  have hB0 : 0 < B := by omega
  let rCur := base; let rI := base + 1; let rTwo := base + 2; let rRem := base + 3
  let rg₁ := updateReg r B rg rCur (rg rVal)
  let rg₂ := updateReg r B rg₁ rTwo 2
  have hcur2 : rg₂ rCur = rg rVal := by
    dsimp only [rg₂, rg₁]
    rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr rVal).1 (by omega))]
  have htwo2 : rg₂ rTwo = 2 := by
    dsimp only [rg₂]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hidx2 : rg₂ rIdx = rg rIdx := by
    dsimp only [rg₂, rg₁]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
  have hlt_idx : rg₂ rIdx < B := by rw [hidx2]; exact (hvr rIdx).1 (by omega)
  let Inv : Nat → (Nat → Nat) → Prop := fun i st =>
    st rCur = rg rVal / 2 ^ i ∧ st rTwo = 2 ∧ ∀ j < base, st j = rg j
  obtain ⟨rg₃, hLoop, _, _, hInv3⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := rI) (rBound := rIdx) (body := .divMod rCur rRem rCur rTwo)
    (by omega) (by omega) Inv rg₂ hlt_idx
    ⟨by rw [updateReg_ne (by omega), hcur2, Nat.pow_zero, Nat.div_one],
     by rw [updateReg_ne (by omega), htwo2],
     fun j hj => by
       rw [updateReg_ne (by omega)]; dsimp only [rg₂, rg₁]
       rw [updateReg_ne (by omega), updateReg_ne (by omega)]⟩
    (fun i st _ hi_st hb_st ⟨hcur_st, htwo_st, hpres_st⟩ => by
      let st₁ := updateReg r B (updateReg r B st rCur (if st rTwo = 0 then 0 else st rCur / st rTwo))
        rRem (if st rTwo = 0 then 0 else st rCur % st rTwo)
      have hdiv_lt : rg rVal / 2 ^ (i + 1) < B :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ((hvr rVal).1 (by omega))
      refine ⟨st₁, LSBigStep.divMod rCur rRem rCur rTwo st,
        by dsimp only [st₁]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hi_st],
        by dsimp only [st₁]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hb_st],
        ⟨?_, ?_, ?_⟩⟩
      · rw [updateReg_ne (by omega)]
        dsimp only [st₁]
        rw [updateReg_ne (by omega), updateReg_same (by omega), htwo_st]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hcur_st, Nat.div_div_eq_div_mul,
          ← Nat.pow_succ, Nat.mod_eq_of_lt hdiv_lt]
      · rw [updateReg_ne (by omega)]
        dsimp only [st₁]
        rw [updateReg_ne (by omega), updateReg_ne (by omega), htwo_st]
      · intro j hj
        rw [updateReg_ne (by omega)]
        dsimp only [st₁]
        rw [updateReg_ne (by omega), updateReg_ne (by omega), hpres_st j hj])
  let rg₄ := updateReg r B (updateReg r B rg₃ rCur (if rg₃ rTwo = 0 then 0 else rg₃ rCur / rg₃ rTwo))
    rOut (if rg₃ rTwo = 0 then 0 else rg₃ rCur % rg₃ rTwo)
  refine ⟨rg₄,
    LSBigStep.seq (LSBigStep.copy rCur rVal rg)
      (LSBigStep.seq (LSBigStep.setConst rTwo 2 rg₁)
        (LSBigStep.seq hLoop (LSBigStep.divMod rCur rOut rCur rTwo rg₃))), ?_, ?_⟩
  · dsimp only [rg₄]
    rw [updateReg_same (by omega), hInv3.2.1, hInv3.1, hidx2]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by omega))
  · intro j hj hje
    dsimp only [rg₄]
    rw [updateReg_ne hje, updateReg_ne (by omega), hInv3.2.2 j hj]


/-- Lookup at index `i < w` in `natToBits w v` reads bit `(v / 2^i) % 2`. -/
theorem natToBits_lookup {w v i : Nat} (hi : i < w) :
    OracleCircuit.lookup (natToBits w v) i = decide ((v / 2 ^ i) % 2 = 1) := by
  dsimp only [OracleCircuit.lookup, natToBits]
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl


/-- Prefix-free tuple query packet encoding `(x, k, f, r, code)` into a binary word of length
`(2 * r + 2) * k + r + 3 + x.length`:
`1^k 0 ++ bits(k+1, f) ++ 1^r 0 ++ bits(2*r*k, code) ++ x`. -/
def encodeTuplePacket (x : Word) (k f r code : Nat) : Word :=
  List.replicate k true ++ [false] ++ natToBits (k + 1) f ++
    List.replicate r true ++ [false] ++ natToBits (2 * r * k) code ++ x

/-- Exact length of `encodeTuplePacket x k f r code`. -/
theorem encodeTuplePacket_length (x : Word) (k f r code : Nat) :
    (encodeTuplePacket x k f r code).length = (2 * r + 2) * k + r + 3 + x.length := by
  simp only [encodeTuplePacket, List.length_append, List.length_replicate, List.length_singleton,
    natToBits_length]
  ring

/-- Extracts the `r` coordinate pairs `(α_j, y_j)` packed in base `2^k` inside `code`. -/
def unpackPairs (k r code : Nat) : List (Nat × Nat) :=
  (List.range r).map fun j =>
    ((code / (2 ^ k) ^ (2 * j)) % 2 ^ k, (code / (2 ^ k) ^ (2 * j + 1)) % 2 ^ k)

/-- Decodes any binary word into `some (x, k, f, r, pairs)` inverting `encodeTuplePacket`. -/
def decodeTuplePacket (w : Word) : Option (Word × Nat × Nat × Nat × List (Nat × Nat)) :=
  let k := countLeadingOnes w
  if 2 * k + 2 ≤ w.length then
    let f := bitsToNat ((w.drop (k + 1)).take (k + 1))
    let r := countLeadingOnes (w.drop (2 * k + 2))
    if (2 * r + 2) * k + r + 3 ≤ w.length then
      let body := w.drop (2 * k + r + 3)
      let pairs := (List.range r).map fun j =>
        (bitsToNat ((body.drop (2 * j * k)).take k),
         bitsToNat ((body.drop ((2 * j + 1) * k)).take k))
      let x := w.drop ((2 * r + 2) * k + r + 3)
      some (x, k, f, r, pairs)
    else none
  else none

/-- `decodeTuplePacket` is an exact left inverse of `encodeTuplePacket`. -/
theorem decodeTuplePacket_encodeTuplePacket (x : Word) {k f r code : Nat} (hf : f < 2 ^ (k + 1)) :
    decodeTuplePacket (encodeTuplePacket x k f r code) =
      some (x, k, f, r, unpackPairs k r code) := by
  let pkt := encodeTuplePacket x k f r code
  have hk : countLeadingOnes pkt = k := by
    have hrew : pkt = List.replicate k true ++ false ::
        (natToBits (k + 1) f ++ List.replicate r true ++ [false] ++ natToBits (2 * r * k) code ++ x) := by
      simp [pkt, encodeTuplePacket, List.append_assoc]
    rw [hrew]; exact countLeadingOnes_rep_false k _
  have hlen1 : 2 * k + 2 ≤ (encodeTuplePacket x k f r code).length := by
    rw [encodeTuplePacket_length]; nlinarith
  have hdrop2k : (encodeTuplePacket x k f r code).drop (2 * k + 2) =
      List.replicate r true ++ [false] ++ natToBits (2 * r * k) code ++ x := by
    have hrew : encodeTuplePacket x k f r code = (List.replicate k true ++ [false] ++ natToBits (k + 1) f) ++
        (List.replicate r true ++ [false] ++ natToBits (2 * r * k) code ++ x) := by
      simp [encodeTuplePacket, List.append_assoc]
    rw [hrew, List.drop_left' (by simp; omega)]
  have hr : countLeadingOnes ((encodeTuplePacket x k f r code).drop (2 * k + 2)) = r := by
    rw [hdrop2k]
    have hrew : List.replicate r true ++ [false] ++ natToBits (2 * r * k) code ++ x =
        List.replicate r true ++ false :: (natToBits (2 * r * k) code ++ x) := by
      simp [List.append_assoc]
    rw [hrew]; exact countLeadingOnes_rep_false r _
  have hlen2 : (2 * r + 2) * k + r + 3 ≤ (encodeTuplePacket x k f r code).length := by
    rw [encodeTuplePacket_length]; omega
  have hf_dec : bitsToNat (((encodeTuplePacket x k f r code).drop (k + 1)).take (k + 1)) = f := by
    have hrew : encodeTuplePacket x k f r code = (List.replicate k true ++ [false]) ++ (natToBits (k + 1) f ++
        (List.replicate r true ++ [false] ++ natToBits (2 * r * k) code ++ x)) := by
      simp [encodeTuplePacket, List.append_assoc]
    rw [hrew, List.drop_left' (by simp), List.take_left' (by simp),
      bitsToNat_natToBits_mod, Nat.mod_eq_of_lt hf]
  have hbody : (encodeTuplePacket x k f r code).drop (2 * k + r + 3) = natToBits (2 * r * k) code ++ x := by
    have hrew : encodeTuplePacket x k f r code = (List.replicate k true ++ [false] ++ natToBits (k + 1) f ++
        List.replicate r true ++ [false]) ++ (natToBits (2 * r * k) code ++ x) := by
      simp [encodeTuplePacket, List.append_assoc]
    rw [hrew, List.drop_left' (by simp; omega)]
  have hx : (encodeTuplePacket x k f r code).drop ((2 * r + 2) * k + r + 3) = x := by
    have hrew : encodeTuplePacket x k f r code = (List.replicate k true ++ [false] ++ natToBits (k + 1) f ++
        List.replicate r true ++ [false] ++ natToBits (2 * r * k) code) ++ x := rfl
    rw [hrew, List.drop_left' (by simp; ring)]
  dsimp only [decodeTuplePacket]
  rw [show countLeadingOnes (encodeTuplePacket x k f r code) = k from hk]
  simp only [hlen1, ↓reduceIte, hr, hlen2, hf_dec, hbody, hx]
  congr 1; congr 1; congr 1; congr 1; congr 1
  dsimp only [unpackPairs]
  refine List.map_congr_left fun j hj => ?_
  have hjr : j < r := List.mem_range.mp hj
  have h1 : 2 * j * k + k ≤ 2 * r * k := by
    have : (2 * j + 1) * k ≤ 2 * r * k := Nat.mul_le_mul_right k (by omega)
    linarith
  have h2 : (2 * j + 1) * k + k ≤ 2 * r * k := by
    have : (2 * j + 2) * k ≤ 2 * r * k := Nat.mul_le_mul_right k (by omega)
    linarith
  have hslice (s : Nat) (hs : s + k ≤ 2 * r * k) :
      (((natToBits (2 * r * k) code ++ x).drop s).take k) = natToBits k (code / 2 ^ s) := by
    rw [List.drop_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp; omega),
      natToBits_drop_take (2 * r * k) code s k hs]
  rw [hslice (2 * j * k) h1, hslice ((2 * j + 1) * k) h2,
    bitsToNat_natToBits_mod, bitsToNat_natToBits_mod,
    show 2 ^ (2 * j * k) = (2 ^ k) ^ (2 * j) by rw [← Nat.pow_mul, Nat.mul_comm],
    show 2 ^ ((2 * j + 1) * k) = (2 ^ k) ^ (2 * j + 1) by rw [← Nat.pow_mul, Nat.mul_comm]]

/-- Exact lookup formula for `encodeTuplePacket x k f r code` at arbitrary bit index `idx`. -/
theorem encodeTuplePacket_lookup (x : Word) (k f r code idx : Nat) :
    OracleCircuit.lookup (encodeTuplePacket x k f r code) idx =
      if idx < k then true
      else if idx = k then false
      else if idx < 2 * k + 2 then decide ((f / 2 ^ (idx - (k + 1))) % 2 = 1)
      else if idx < 2 * k + 2 + r then true
      else if idx = 2 * k + 2 + r then false
      else if idx < (2 * r + 2) * k + r + 3 then
        decide ((code / 2 ^ (idx - (2 * k + r + 3))) % 2 = 1)
      else OracleCircuit.lookup x (idx - ((2 * r + 2) * k + r + 3)) := by
  have hlookup_app : ∀ (u v : Word) (i : Nat),
      OracleCircuit.lookup (u ++ v) i =
        if i < u.length then OracleCircuit.lookup u i else OracleCircuit.lookup v (i - u.length) := by
    intro u v i; dsimp only [OracleCircuit.lookup]
    split_ifs with hi
    · rw [List.getElem?_append_left hi]
    · rw [List.getElem?_append_right (by omega)]
  dsimp only [encodeTuplePacket]
  rw [hlookup_app, hlookup_app, hlookup_app, hlookup_app, hlookup_app, hlookup_app]
  simp only [List.length_append, List.length_replicate, List.length_singleton, natToBits_length]
  have hlenEq : k + 1 + (k + 1) + r + 1 + 2 * r * k = (2 * r + 2) * k + r + 3 := by ring
  split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  · dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_replicate, ite_eq_left_iff.mpr (by omega)]; rfl
  · dsimp only [OracleCircuit.lookup]; rw [show idx - k = 0 by omega]; rfl
  · rw [natToBits_lookup (by omega)]
  · dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_replicate, ite_eq_left_iff.mpr (by omega)]; rfl
  · dsimp only [OracleCircuit.lookup]; rw [show idx - (k + 1 + (k + 1) + r) = 0 by omega]; rfl
  · rw [natToBits_lookup (by omega)]
    rw [show idx - (k + 1 + (k + 1) + r + 1) = idx - (2 * k + r + 3) by omega]
  · congr 1; omega

/-- Iterated decrement loop `rOff := rOff - rBound`. -/
theorem lsBigStep_decLoop {r B rI rBound rOff : Nat} {x : Word} {rg : Nat → Nat}
    (hI : rI < r) (hOff : rOff < r) (hneIB : rI ≠ rBound) (hneIO : rI ≠ rOff) (hneOB : rOff ≠ rBound)
    (hb_lt : rg rBound < B) (ho_lt : rg rOff < B) :
    ∃ rg', LSBigStep r B x (stmtForLt rI rBound (.dec rOff)) rg rg' ∧
      rg' rOff = rg rOff - rg rBound ∧
      ∀ j, j ≠ rI → j ≠ rOff → rg' j = rg j := by
  let Inv : Nat → (Nat → Nat) → Prop := fun i st =>
    st rOff = rg rOff - i ∧ ∀ j, j ≠ rI → j ≠ rOff → st j = rg j
  obtain ⟨rgEnd, hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := rI) (rBound := rBound) (body := .dec rOff) hI hneIB Inv rg hb_lt
    ⟨by rw [updateReg_ne hneIO.symm, Nat.sub_zero],
     fun j hjI hjO => updateReg_ne hjI rg⟩
    (fun i st _ hi_st hb_st ⟨ho_st, hpres_st⟩ => by
      let st₁ := updateReg r B st rOff (st rOff - 1)
      have hsub_lt : rg rOff - (i + 1) < B := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ho_lt
      refine ⟨st₁, LSBigStep.dec rOff st,
        by dsimp only [st₁]; rw [updateReg_ne hneIO, hi_st],
        by dsimp only [st₁]; rw [updateReg_ne hneOB.symm, hb_st],
        ⟨?_, ?_⟩⟩
      · rw [updateReg_ne hneIO.symm]
        dsimp only [st₁]
        rw [updateReg_same hOff, ho_st, show rg rOff - i - 1 = rg rOff - (i + 1) by omega,
          Nat.mod_eq_of_lt hsub_lt]
      · intro j hjI hjO
        rw [updateReg_ne hjI]
        dsimp only [st₁]
        rw [updateReg_ne hjO, hpres_st j hjI hjO])
  exact ⟨rgEnd, hLoop, hInv.1, hInv.2⟩

private def stmtShiftedBitOf (base rVal rIdx rShift rOut : Nat) : LSStmt :=
  stmtSeqList
    [ .copy (base + 2) rIdx,
      stmtForLt (base + 3) rShift (.dec (base + 2)),
      stmtBitOf (base + 4) rVal (base + 2) rOut ]

private theorem stmtShiftedBitOf_valid_above {base rVal rIdx rShift rOut r minB : Nat}
    (hv : rVal < base) (hi : rIdx < base) (hs : rShift < base + 2)
    (ho : rOut < base) (hr : base + 8 ≤ r) (hmO : minB ≤ rOut) (hmB : minB ≤ base) :
    (stmtShiftedBitOf base rVal rIdx rShift rOut).valid r minB = true := by
  have hbit := stmtBitOf_valid_above (base := base + 4) (rVal := rVal) (rIdx := base + 2) (rOut := rOut)
    (r := r) (minB := minB) (by omega) (by omega) (by omega) (by omega) hmO (by omega)
  dsimp only [stmtShiftedBitOf, stmtSeqList, stmtForLt]
  simp only [LSStmt.valid, hbit, Bool.and_eq_true, decide_eq_true_eq]
  repeat' first | omega | constructor

private theorem stmtShiftedBitOf_spec {base rVal rIdx rShift rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hv : rVal < base) (hi : rIdx < base) (hs : rShift < base + 2)
    (ho : rOut < base) (hr : base + 8 ≤ r) (hB3 : 3 ≤ B) (hvr : ValidRegs B r rg) :
    ∃ rg', LSBigStep r B x (stmtShiftedBitOf base rVal rIdx rShift rOut) rg rg' ∧
      rg' rOut = (if decide ((rg rVal / 2 ^ (rg rIdx - rg rShift)) % 2 = 1) then 1 else 0) ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  have hB0 : 0 < B := by omega
  let t1 := updateReg r B rg (base + 2) (rg rIdx)
  have hvr1 : ValidRegs B r t1 := validRegs_updateReg hB0 hvr _ _
  have ht1_off : t1 (base + 2) = rg rIdx := by
    dsimp only [t1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr rIdx).1 (by omega))]
  have ht1_sh : t1 rShift = rg rShift := by
    dsimp only [t1]; rw [updateReg_ne (by omega)]
  obtain ⟨t2, hdec, ht2_off, ht2_pres⟩ := lsBigStep_decLoop (r := r) (B := B) (x := x)
    (rI := base + 3) (rBound := rShift) (rOff := base + 2) (rg := t1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [ht1_sh]; exact (hvr rShift).1 (by omega))
    (by rw [ht1_off]; exact (hvr rIdx).1 (by omega))
  have hvr2 : ValidRegs B r t2 := hdec.validRegs hB0 hvr1
  obtain ⟨t3, hbit, ht3_out, ht3_pres⟩ := stmtBitOf_spec (base := base + 4) (rVal := rVal)
    (rIdx := base + 2) (rOut := rOut) (r := r) (B := B) (x := x) (rg := t2)
    (by omega) (by omega) (by omega) (by omega) hB3 hvr2
  refine ⟨t3, LSBigStep.seq (LSBigStep.copy (base + 2) rIdx rg) (LSBigStep.seq hdec hbit), ?_, ?_⟩
  · rw [ht3_out, ht2_pres rVal (by omega) (by omega), show t1 rVal = rg rVal from updateReg_ne (by omega) rg,
      ht2_off, ht1_off, ht1_sh]
    have hmod2 : (rg rVal / 2 ^ (rg rIdx - rg rShift)) % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (by omega : (rg rVal / 2 ^ (rg rIdx - rg rShift)) % 2 = 0 ∨
      (rg rVal / 2 ^ (rg rIdx - rg rShift)) % 2 = 1) with h0 | h1'
    · simp [h0]
    · simp [h1']
  · intro j hj hje
    rw [ht3_pres j (by omega) hje, ht2_pres j (by omega) (by omega)]
    exact updateReg_ne (by omega) rg

/-- `LSStmt` reading bit `rg rIdx` of `encodeTuplePacket x (rg rK) (rg rF) (rg rR) (rg rCode)`
into `rOut`, using 8 scratch registers at `base .. base + 7`. -/
def stmtTuplePacketBit (base rK rF rR rCode rIdx rOut : Nat) : LSStmt :=
  let rLo := base
  let rHi := base + 1
  let rOff := base + 2
  let rI := base + 3
  let bX : LSStmt :=
    stmtSeqList
      [ .copy rOff rIdx,
        stmtForLt rI rHi (.dec rOff),
        .ifInput rOff (.setConst rOut 1) (.setConst rOut 0) ]
  let bCode : LSStmt :=
    stmtSeqList
      [ .copy rLo rHi,
        .inc rLo,
        .mul rHi rR rK,
        .add rHi rHi rHi,
        .add rHi rHi rLo,
        .ifLt rIdx rHi (stmtShiftedBitOf base rCode rIdx rLo rOut) bX ]
  let bR : LSStmt :=
    stmtSeqList
      [ .add rHi rHi rR,
        .ifLt rIdx rHi (.setConst rOut 1) (.ifEq rIdx rHi (.setConst rOut 0) bCode) ]
  let bF : LSStmt :=
    stmtSeqList
      [ .copy rLo rK,
        .inc rLo,
        .add rHi rLo rLo,
        .ifLt rIdx rHi (stmtShiftedBitOf base rF rIdx rLo rOut) bR ]
  .ifLt rIdx rK (.setConst rOut 1) (.ifEq rIdx rK (.setConst rOut 0) bF)

/-- Generalized validity of `stmtTuplePacketBit` relative to any protected prefix `< minB`. -/
theorem stmtTuplePacketBit_valid_above {base rK rF rR rCode rIdx rOut r minB : Nat}
    (hK : rK < base) (hF : rF < base) (hR : rR < base) (hC : rCode < base)
    (hI : rIdx < base) (hO : rOut < base) (hr : base + 8 ≤ r)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) :
    (stmtTuplePacketBit base rK rF rR rCode rIdx rOut).valid r minB = true := by
  have hsh (rv : Nat) (hrv : rv < base) :
      (stmtShiftedBitOf base rv rIdx base rOut).valid r minB = true :=
    stmtShiftedBitOf_valid_above hrv hI (by omega) hO hr hmO hmB
  dsimp only [stmtTuplePacketBit, stmtSeqList, stmtForLt]
  simp only [LSStmt.valid, hsh rF hF, hsh rCode hC, Bool.and_eq_true, decide_eq_true_eq]
  repeat' first | omega | constructor

/-- Validity of `stmtTuplePacketBit`. -/
theorem stmtTuplePacketBit_valid {base rK rF rR rCode rIdx rOut r : Nat}
    (hK : rK < base) (hF : rF < base) (hR : rR < base) (hC : rCode < base)
    (hI : rIdx < base) (hO : rOut < base) (hr : base + 8 ≤ r) :
    (stmtTuplePacketBit base rK rF rR rCode rIdx rOut).valid r 0 = true :=
  stmtTuplePacketBit_valid_above hK hF hR hC hI hO hr (Nat.zero_le _) (Nat.zero_le _)

/-- Exact big-step specification of `stmtTuplePacketBit`. -/
theorem stmtTuplePacketBit_spec {base rK rF rR rCode rIdx rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hK : rK < base) (hF : rF < base) (hR : rR < base) (hC : rCode < base)
    (hI : rIdx < base) (hO : rOut < base) (hr : base + 8 ≤ r)
    (hvr : ValidRegs B r rg) (hB : (2 * rg rR + 2) * rg rK + rg rR + 4 ≤ B) :
    ∃ rg', LSBigStep r B x (stmtTuplePacketBit base rK rF rR rCode rIdx rOut) rg rg' ∧
      rg' rOut =
        (if OracleCircuit.lookup (encodeTuplePacket x (rg rK) (rg rF) (rg rR) (rg rCode)) (rg rIdx)
         then 1 else 0) ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  have hB0 : 0 < B := by omega
  have hB3 : 3 ≤ B := by omega
  rw [encodeTuplePacket_lookup]
  dsimp only [stmtTuplePacketBit, stmtSeqList]
  by_cases h1 : rg rIdx < rg rK
  · simp only [h1, ↓reduceIte]
    exact ⟨updateReg r B rg rOut 1, LSBigStep.ifLtTrue h1 (LSBigStep.setConst rOut 1 rg),
      by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)], fun _ _ hne => updateReg_ne hne rg⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : rg rIdx = rg rK
    · simp only [h2, ↓reduceIte]
      exact ⟨updateReg r B rg rOut 0,
        LSBigStep.ifLtFalse h1 (LSBigStep.ifEqTrue h2 (LSBigStep.setConst rOut 0 rg)),
        by rw [updateReg_same (by omega), Nat.zero_mod]; rfl, fun _ _ hne => updateReg_ne hne rg⟩
    · simp only [h2, ↓reduceIte]
      let k := rg rK; let rv := rg rR
      have h2rk : 2 * (rv * k) + (2 * k + rv + 3) = (2 * rv + 2) * k + rv + 3 := by ring
      have hB_eq : 2 * (rv * k) + (2 * k + rv + 3) + 1 ≤ B := by rw [h2rk]; exact hB
      have hrvk_lt : rv * k < B := by omega
      have h2rvk_lt : 2 * (rv * k) < B := by omega
      have h2k_rv_lt : 2 * k + rv + 3 < B := by omega
      let s1 := updateReg r B rg base k
      let s2 := updateReg r B s1 base (s1 base + 1)
      let s3 := updateReg r B s2 (base + 1) (s2 base + s2 base)
      have hs1 : s1 base = k := by
        dsimp only [s1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
      have hs2 : s2 base = k + 1 := by
        dsimp only [s2]; rw [updateReg_same (by omega), hs1, Nat.mod_eq_of_lt (by omega)]
      have hs3_lo : s3 base = k + 1 := by dsimp only [s3]; rw [updateReg_ne (by omega), hs2]
      have hs3_hi : s3 (base + 1) = 2 * k + 2 := by
        dsimp only [s3]; rw [updateReg_same (by omega), hs2, Nat.mod_eq_of_lt (by omega)]; omega
      have hs3_lt : ∀ j < base, s3 j = rg j := fun j hj => by
        dsimp only [s3, s2, s1]
        rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)]
      have hvr3 : ValidRegs B r s3 :=
        validRegs_updateReg hB0 (validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr _ _) _ _) _ _
      by_cases h3 : rg rIdx < 2 * rg rK + 2
      · simp only [h3, ↓reduceIte]
        obtain ⟨u, hu, huO, huP⟩ := stmtShiftedBitOf_spec (base := base) (rVal := rF)
          (rIdx := rIdx) (rShift := base) (rOut := rOut) (r := r) (B := B) (x := x) (rg := s3)
          hF hI (by omega) hO hr hB3 hvr3
        have hc3 : s3 rIdx < s3 (base + 1) := by rw [hs3_lt rIdx hI, hs3_hi]; exact h3
        refine ⟨u, LSBigStep.ifLtFalse h1 (LSBigStep.ifEqFalse h2
          (LSBigStep.seq (LSBigStep.copy base rK rg)
            (LSBigStep.seq (LSBigStep.inc base s1)
              (LSBigStep.seq (LSBigStep.add (base + 1) base base s2)
                (LSBigStep.ifLtTrue hc3 hu))))),
          by rw [huO, hs3_lt rF hF, hs3_lt rIdx hI, hs3_lo],
          fun j hj hje => by rw [huP j hj hje, hs3_lt j hj]⟩
      · simp only [h3, ↓reduceIte]
        have hc3 : ¬ s3 rIdx < s3 (base + 1) := by rw [hs3_lt rIdx hI, hs3_hi]; exact h3
        let s4 := updateReg r B s3 (base + 1) (s3 (base + 1) + s3 rR)
        have hs4_hi : s4 (base + 1) = 2 * k + 2 + rv := by
          dsimp only [s4]
          rw [updateReg_same (by omega), hs3_hi, hs3_lt rR hR, Nat.mod_eq_of_lt (by omega)]
        have hs4_lt : ∀ j < base, s4 j = rg j := fun j hj => by
          dsimp only [s4]; rw [updateReg_ne (by omega), hs3_lt j hj]
        have hvr4 : ValidRegs B r s4 := validRegs_updateReg hB0 hvr3 _ _
        by_cases h4 : rg rIdx < 2 * rg rK + 2 + rg rR
        · simp only [h4, ↓reduceIte]
          have hc4 : s4 rIdx < s4 (base + 1) := by rw [hs4_lt rIdx hI, hs4_hi]; exact h4
          exact ⟨updateReg r B s4 rOut 1,
            LSBigStep.ifLtFalse h1 (LSBigStep.ifEqFalse h2
              (LSBigStep.seq (LSBigStep.copy base rK rg)
                (LSBigStep.seq (LSBigStep.inc base s1)
                  (LSBigStep.seq (LSBigStep.add (base + 1) base base s2)
                    (LSBigStep.ifLtFalse hc3
                      (LSBigStep.seq (LSBigStep.add (base + 1) (base + 1) rR s3)
                        (LSBigStep.ifLtTrue hc4 (LSBigStep.setConst rOut 1 s4)))))))),
            by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)],
            fun j hj hje => by rw [updateReg_ne hje, hs4_lt j hj]⟩
        · simp only [h4, ↓reduceIte]
          have hc4 : ¬ s4 rIdx < s4 (base + 1) := by rw [hs4_lt rIdx hI, hs4_hi]; exact h4
          by_cases h5 : rg rIdx = 2 * rg rK + 2 + rg rR
          · simp only [h5, ↓reduceIte]
            have hc5 : s4 rIdx = s4 (base + 1) := by rw [hs4_lt rIdx hI, hs4_hi]; exact h5
            exact ⟨updateReg r B s4 rOut 0,
              LSBigStep.ifLtFalse h1 (LSBigStep.ifEqFalse h2
                (LSBigStep.seq (LSBigStep.copy base rK rg)
                  (LSBigStep.seq (LSBigStep.inc base s1)
                    (LSBigStep.seq (LSBigStep.add (base + 1) base base s2)
                      (LSBigStep.ifLtFalse hc3
                        (LSBigStep.seq (LSBigStep.add (base + 1) (base + 1) rR s3)
                          (LSBigStep.ifLtFalse hc4
                            (LSBigStep.ifEqTrue hc5 (LSBigStep.setConst rOut 0 s4))))))))),
              by rw [updateReg_same (by omega), Nat.zero_mod]; rfl,
              fun j hj hje => by rw [updateReg_ne hje, hs4_lt j hj]⟩
          · simp only [h5, ↓reduceIte]
            have hc5 : s4 rIdx ≠ s4 (base + 1) := by rw [hs4_lt rIdx hI, hs4_hi]; exact h5
            let s5 := updateReg r B s4 base (s4 (base + 1))
            let s6 := updateReg r B s5 base (s5 base + 1)
            let s7 := updateReg r B s6 (base + 1) (s6 rR * s6 rK)
            let s8 := updateReg r B s7 (base + 1) (s7 (base + 1) + s7 (base + 1))
            let s9 := updateReg r B s8 (base + 1) (s8 (base + 1) + s8 base)
            have hs5_lo : s5 base = 2 * k + 2 + rv := by
              dsimp only [s5]; rw [updateReg_same (by omega), hs4_hi, Nat.mod_eq_of_lt (by omega)]
            have hs6_lo : s6 base = 2 * k + rv + 3 := by
              dsimp only [s6]; rw [updateReg_same (by omega), hs5_lo, Nat.mod_eq_of_lt (by omega)]; omega
            have hs6_lt : ∀ j < base, s6 j = rg j := fun j hj => by
              dsimp only [s6, s5]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hs4_lt j hj]
            have hs7_hi : s7 (base + 1) = rv * k := by
              dsimp only [s7]
              rw [updateReg_same (by omega), hs6_lt rR hR, hs6_lt rK hK, Nat.mod_eq_of_lt hrvk_lt]
            have hs8_hi : s8 (base + 1) = 2 * (rv * k) := by
              dsimp only [s8]; rw [updateReg_same (by omega), hs7_hi, Nat.mod_eq_of_lt (by omega)]; omega
            have hs8_lo : s8 base = 2 * k + rv + 3 := by
              dsimp only [s8, s7]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hs6_lo]
            have hs9_lo : s9 base = 2 * k + rv + 3 := by dsimp only [s9]; rw [updateReg_ne (by omega), hs8_lo]
            have hs9_hi : s9 (base + 1) = (2 * rv + 2) * k + rv + 3 := by
              dsimp only [s9]; rw [updateReg_same (by omega), hs8_hi, hs8_lo, h2rk, Nat.mod_eq_of_lt (by omega)]
            have hs9_lt : ∀ j < base, s9 j = rg j := fun j hj => by
              dsimp only [s9, s8, s7]
              rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega), hs6_lt j hj]
            have hvr9 : ValidRegs B r s9 :=
              validRegs_updateReg hB0 (validRegs_updateReg hB0 (validRegs_updateReg hB0
                (validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr4 _ _) _ _) _ _) _ _) _ _
            by_cases h6 : rg rIdx < (2 * rg rR + 2) * rg rK + rg rR + 3
            · simp only [h6, ↓reduceIte]
              obtain ⟨u, hu, huO, huP⟩ := stmtShiftedBitOf_spec (base := base) (rVal := rCode)
                (rIdx := rIdx) (rShift := base) (rOut := rOut) (r := r) (B := B) (x := x) (rg := s9)
                hC hI (by omega) hO hr hB3 hvr9
              have hc6 : s9 rIdx < s9 (base + 1) := by rw [hs9_lt rIdx hI, hs9_hi]; exact h6
              refine ⟨u, LSBigStep.ifLtFalse h1 (LSBigStep.ifEqFalse h2
                (LSBigStep.seq (LSBigStep.copy base rK rg)
                  (LSBigStep.seq (LSBigStep.inc base s1)
                    (LSBigStep.seq (LSBigStep.add (base + 1) base base s2)
                      (LSBigStep.ifLtFalse hc3
                        (LSBigStep.seq (LSBigStep.add (base + 1) (base + 1) rR s3)
                          (LSBigStep.ifLtFalse hc4
                            (LSBigStep.ifEqFalse hc5
                              (LSBigStep.seq (LSBigStep.copy base (base + 1) s4)
                                (LSBigStep.seq (LSBigStep.inc base s5)
                                  (LSBigStep.seq (LSBigStep.mul (base + 1) rR rK s6)
                                    (LSBigStep.seq (LSBigStep.add (base + 1) (base + 1) (base + 1) s7)
                                      (LSBigStep.seq (LSBigStep.add (base + 1) (base + 1) base s8)
                                        (LSBigStep.ifLtTrue hc6 hu)))))))))))))),
                by rw [huO, hs9_lt rCode hC, hs9_lt rIdx hI, hs9_lo],
                fun j hj hje => by rw [huP j hj hje, hs9_lt j hj]⟩
            · simp only [h6, ↓reduceIte]
              have hc6 : ¬ s9 rIdx < s9 (base + 1) := by rw [hs9_lt rIdx hI, hs9_hi]; exact h6
              let t1 := updateReg r B s9 (base + 2) (s9 rIdx)
              have ht1_off : t1 (base + 2) = rg rIdx := by
                dsimp only [t1]
                rw [updateReg_same (by omega), hs9_lt rIdx hI, Nat.mod_eq_of_lt ((hvr rIdx).1 (by omega))]
              have ht1_hi : t1 (base + 1) = (2 * rv + 2) * k + rv + 3 := by
                dsimp only [t1]; rw [updateReg_ne (by omega), hs9_hi]
              have ht1_lt : ∀ j < base, t1 j = rg j := fun j hj => by
                dsimp only [t1]; rw [updateReg_ne (by omega), hs9_lt j hj]
              obtain ⟨t2, hdec, ht2_off, ht2_pres⟩ := lsBigStep_decLoop (r := r) (B := B) (x := x)
                (rI := base + 3) (rBound := base + 1) (rOff := base + 2) (rg := t1)
                (by omega) (by omega) (by omega) (by omega) (by omega)
                (by rw [ht1_hi]; omega) (by rw [ht1_off]; exact (hvr rIdx).1 (by omega))
              have hlook : t2 (base + 2) = rg rIdx - ((2 * rv + 2) * k + rv + 3) := by
                rw [ht2_off, ht1_off, ht1_hi]
              have hstepX : ∃ u, LSBigStep r B x
                  (.ifInput (base + 2) (.setConst rOut 1) (.setConst rOut 0)) t2 u ∧
                  u rOut = (if OracleCircuit.lookup x (rg rIdx - ((2 * rv + 2) * k + rv + 3)) then 1 else 0) ∧
                  ∀ j < base, j ≠ rOut → u j = t2 j := by
                cases hb : OracleCircuit.lookup x (rg rIdx - ((2 * rv + 2) * k + rv + 3))
                · exact ⟨updateReg r B t2 rOut 0,
                    LSBigStep.ifInputFalse (by rw [hlook]; exact hb) (LSBigStep.setConst rOut 0 t2),
                    by rw [updateReg_same (by omega), Nat.zero_mod]; rfl,
                    fun _ _ hje => updateReg_ne hje t2⟩
                · exact ⟨updateReg r B t2 rOut 1,
                    LSBigStep.ifInputTrue (by rw [hlook]; exact hb) (LSBigStep.setConst rOut 1 t2),
                    by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]; rfl,
                    fun _ _ hje => updateReg_ne hje t2⟩
              obtain ⟨u, hu, huO, huP⟩ := hstepX
              exact ⟨u, LSBigStep.ifLtFalse h1 (LSBigStep.ifEqFalse h2
                (LSBigStep.seq (LSBigStep.copy base rK rg)
                  (LSBigStep.seq (LSBigStep.inc base s1)
                    (LSBigStep.seq (LSBigStep.add (base + 1) base base s2)
                      (LSBigStep.ifLtFalse hc3
                        (LSBigStep.seq (LSBigStep.add (base + 1) (base + 1) rR s3)
                          (LSBigStep.ifLtFalse hc4
                            (LSBigStep.ifEqFalse hc5
                              (LSBigStep.seq (LSBigStep.copy base (base + 1) s4)
                                (LSBigStep.seq (LSBigStep.inc base s5)
                                  (LSBigStep.seq (LSBigStep.mul (base + 1) rR rK s6)
                                    (LSBigStep.seq (LSBigStep.add (base + 1) (base + 1) (base + 1) s7)
                                      (LSBigStep.seq (LSBigStep.add (base + 1) (base + 1) base s8)
                                        (LSBigStep.ifLtFalse hc6
                                          (LSBigStep.seq (LSBigStep.copy (base + 2) rIdx s9)
                                            (LSBigStep.seq hdec hu)))))))))))))))),
                huO, fun j hj hje => by rw [huP j hj hje, ht2_pres j (by omega) (by omega), ht1_lt j hj]⟩


/-! ## Section 7: `GF(2^k)` Arithmetic `LSStmt` Gadgets -/

private def natXorPrefix : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | i + 1, a, b => natXorPrefix i a b + if (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2 then 0 else 2 ^ i

private theorem natXorPrefix_lt : ∀ i a b : Nat, natXorPrefix i a b < 2 ^ i
  | 0, _, _ => by simp [natXorPrefix]
  | i + 1, a, b => by
      have ih := natXorPrefix_lt i a b
      dsimp only [natXorPrefix]
      split_ifs <;> rw [Nat.pow_succ] <;> omega

private theorem natXorPrefix_eq : ∀ i a b : Nat, natXorPrefix i a b = gf2Xor (a % 2 ^ i) (b % 2 ^ i)
  | 0, a, b => by simp [natXorPrefix, gf2Xor, Nat.mod_one]
  | i + 1, a, b => by
      have ih := natXorPrefix_eq i a b
      have hlt : natXorPrefix i a b < 2 ^ i := natXorPrefix_lt i a b
      dsimp only [natXorPrefix, gf2Xor] at ih ⊢
      rw [ih]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [show Nat.xor (a % 2 ^ (i + 1)) (b % 2 ^ (i + 1)) =
            (a % 2 ^ (i + 1)) ^^^ (b % 2 ^ (i + 1)) from rfl, Nat.testBit_xor]
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      let bit : Nat := if (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2 then 0 else 1
      have hLHS : Nat.xor (a % 2 ^ i) (b % 2 ^ i) +
            (if (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2 then 0 else 2 ^ i) =
          Nat.xor (a % 2 ^ i) (b % 2 ^ i) + bit * 2 ^ i := by
        dsimp only [bit]; split_ifs <;> simp
      have hA_split : a % 2 ^ (i + 1) = a % 2 ^ i + ((a / 2 ^ i) % 2) * 2 ^ i := by
        rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ i)]
      have hB_split : b % 2 ^ (i + 1) = b % 2 ^ i + ((b / 2 ^ i) % 2) * 2 ^ i := by
        rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ i)]
      have hdiv_add : ∀ u c : Nat, u < 2 ^ i →
          ((u + c * 2 ^ i) / 2 ^ j) % 2 =
            if j < i then (u / 2 ^ j) % 2 else if j = i then c % 2 else ((u + c * 2 ^ i) / 2 ^ j) % 2 := by
        intro u c hu
        split_ifs with hj1 hj2
        · have hpow : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow, ← Nat.mul_assoc, Nat.mul_comm c (2 ^ j), Nat.mul_assoc,
            Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
          have h2div : 2 ^ (i - j) = 2 * 2 ^ (i - j - 1) := by
            rw [← Nat.pow_succ']; congr 1; omega
          rw [h2div, show c * (2 * 2 ^ (i - j - 1)) = 2 * (c * 2 ^ (i - j - 1)) from by ac_rfl,
            Nat.add_mul_mod_self_left]
        · subst hj2
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hu, Nat.zero_add]
        · rfl
      rw [hLHS, hA_split, hB_split]
      have hx_lt : Nat.xor (a % 2 ^ i) (b % 2 ^ i) < 2 ^ i := by rwa [← ih]
      have ha_lt : a % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hb_lt : b % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.pow_pos (by decide))
      rw [hdiv_add _ bit hx_lt, hdiv_add _ ((a / 2 ^ i) % 2) ha_lt, hdiv_add _ ((b / 2 ^ i) % 2) hb_lt]
      split_ifs with hj1 hj2
      · rw [← Nat.testBit_eq_decide_div_mod_eq, ← Nat.testBit_eq_decide_div_mod_eq,
          ← Nat.testBit_eq_decide_div_mod_eq,
          show Nat.xor (a % 2 ^ i) (b % 2 ^ i) = (a % 2 ^ i) ^^^ (b % 2 ^ i) from rfl,
          Nat.testBit_xor]
      · dsimp only [bit]
        have ha2 : (a / 2 ^ i) % 2 = 0 ∨ (a / 2 ^ i) % 2 = 1 := by omega
        have hb2 : (b / 2 ^ i) % 2 = 0 ∨ (b / 2 ^ i) % 2 = 1 := by omega
        rcases ha2 with h0 | h1 <;> rcases hb2 with h2 | h3 <;> simp_all
      · have hL : Nat.xor (a % 2 ^ i) (b % 2 ^ i) + bit * 2 ^ i < 2 ^ j := by
          have hb1 : bit ≤ 1 := by dsimp only [bit]; split_ifs <;> omega
          have hp : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at hp; exact Nat.lt_of_lt_of_le (by
            have hxx : Nat.xor (a % 2 ^ i) (b % 2 ^ i) < 2 ^ i := hx_lt
            nlinarith) hp
        have hRA : a % 2 ^ i + (a / 2 ^ i) % 2 * 2 ^ i < 2 ^ j := by
          have := Nat.mod_lt a (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ (i + 1))
          have hp : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          linarith [hA_split]
        have hRB : b % 2 ^ i + (b / 2 ^ i) % 2 * 2 ^ i < 2 ^ j := by
          have := Nat.mod_lt b (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ (i + 1))
          have hp : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          linarith [hB_split]
        rw [Nat.div_eq_of_lt hL, Nat.div_eq_of_lt hRA, Nat.div_eq_of_lt hRB]; simp

/-- `LSStmt` computing bitwise XOR `gf2Xor (rg rA) (rg rB)` on `< 2^(rg rW)` inputs into `rOut`,
using `8` scratch registers at `base .. base + 7`. -/
def stmtGf2Xor (base rW rA rB rOut : Nat) : LSStmt :=
  let rI := base; let rPow := base + 1; let rXA := base + 2; let rXB := base + 3
  let rTwo := base + 4; let rBA := base + 5; let rBB := base + 6; let rAcc := base + 7
  stmtSeqList
    [ .setConst rAcc 0, .setConst rPow 1, .setConst rTwo 2,
      .copy rXA rA, .copy rXB rB,
      stmtForLt rI rW
        (stmtSeqList
          [ .divMod rXA rBA rXA rTwo,
            .divMod rXB rBB rXB rTwo,
            .ifEq rBA rBB .skip (.add rAcc rAcc rPow),
            .add rPow rPow rPow ]),
      .copy rOut rAcc ]

/-- Generalized validity of `stmtGf2Xor`. -/
theorem stmtGf2Xor_valid_above {base rW rA rB rOut r minB : Nat}
    (hW : rW < base) (hA : rA < base) (hB : rB < base) (hO : rOut < base) (hr : base + 8 ≤ r)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) :
    (stmtGf2Xor base rW rA rB rOut).valid r minB = true := by
  dsimp only [stmtGf2Xor, stmtSeqList, stmtForLt]
  simp [LSStmt.valid]
  omega

/-- Big-step specification of `stmtGf2Xor`: computes `gf2Xor (rg rA) (rg rB)` into `rOut`. -/
theorem stmtGf2Xor_spec {base rW rA rB rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hW : rW < base) (hA : rA < base) (hB : rB < base) (hO : rOut < base) (hr : base + 8 ≤ r)
    (hvr : ValidRegs B r rg) (hB3 : 3 ≤ B)
    (hABound : rg rA < 2 ^ rg rW) (hBBound : rg rB < 2 ^ rg rW) (hPowB : 2 ^ rg rW < B) :
    ∃ rg', LSBigStep r B x (stmtGf2Xor base rW rA rB rOut) rg rg' ∧
      rg' rOut = gf2Xor (rg rA) (rg rB) ∧ ∀ j < base, j ≠ rOut → rg' j = rg j := by
  have hB0 : 0 < B := by omega
  let rI := base; let rPow := base + 1; let rXA := base + 2; let rXB := base + 3
  let rTwo := base + 4; let rBA := base + 5; let rBB := base + 6; let rAcc := base + 7
  let s1 := updateReg r B rg rAcc 0
  let s2 := updateReg r B s1 rPow 1
  let s3 := updateReg r B s2 rTwo 2
  let s4 := updateReg r B s3 rXA (s3 rA)
  let s5 := updateReg r B s4 rXB (s4 rB)
  have hs5_acc : s5 rAcc = 0 := by
    dsimp only [s5, s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
  have hs5_pow : s5 rPow = 1 := by
    dsimp only [s5, s4, s3, s2]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs5_two : s5 rTwo = 2 := by
    dsimp only [s5, s4, s3]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs5_xa : s5 rXA = rg rA := by
    dsimp only [s5, s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_same (by omega),
      updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      Nat.mod_eq_of_lt ((hvr rA).1 (by omega))]
  have hs5_xb : s5 rXB = rg rB := by
    dsimp only [s5, s4, s3, s2, s1]
    rw [updateReg_same (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_ne (by omega), updateReg_ne (by omega),
      Nat.mod_eq_of_lt ((hvr rB).1 (by omega))]
  have hs5_lt : ∀ j < base, s5 j = rg j := fun j hj => by
    dsimp only [s5, s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_ne (by omega), updateReg_ne (by omega)]
  let Inv : Nat → (Nat → Nat) → Prop := fun i st =>
    st rAcc = natXorPrefix i (rg rA) (rg rB) ∧ st rPow = 2 ^ i ∧
    st rXA = rg rA / 2 ^ i ∧ st rXB = rg rB / 2 ^ i ∧ st rTwo = 2 ∧
    ∀ j < base, st j = rg j
  obtain ⟨s6, hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := rI) (rBound := rW) (body := stmtSeqList
      [ .divMod rXA rBA rXA rTwo, .divMod rXB rBB rXB rTwo,
        .ifEq rBA rBB .skip (.add rAcc rAcc rPow), .add rPow rPow rPow ])
    (by omega) (by omega) Inv s5 (by rw [hs5_lt rW hW]; exact (hvr rW).1 (by omega))
    ⟨by rw [updateReg_ne (by omega), hs5_acc]; rfl,
     by rw [updateReg_ne (by omega), hs5_pow]; rfl,
     by rw [updateReg_ne (by omega), hs5_xa, Nat.pow_zero, Nat.div_one],
     by rw [updateReg_ne (by omega), hs5_xb, Nat.pow_zero, Nat.div_one],
     by rw [updateReg_ne (by omega), hs5_two],
     fun j hj => by rw [updateReg_ne (by omega), hs5_lt j hj]⟩
    (fun i st hilt hi_st _ ⟨hacc, hpow, hxa, hxb, htwo, hlt⟩ => by
      have hw_eq : s5 rW = rg rW := hs5_lt rW hW
      have hilt' : i < rg rW := by rwa [hw_eq] at hilt
      let u1 := updateReg r B (updateReg r B st rXA (if st rTwo = 0 then 0 else st rXA / st rTwo))
        rBA (if st rTwo = 0 then 0 else st rXA % st rTwo)
      let u2 := updateReg r B (updateReg r B u1 rXB (if u1 rTwo = 0 then 0 else u1 rXB / u1 rTwo))
        rBB (if u1 rTwo = 0 then 0 else u1 rXB % u1 rTwo)
      have hu1_two : u1 rTwo = 2 := by
        dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), htwo]
      have hu1_xb : u1 rXB = rg rB / 2 ^ i := by
        dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hxb]
      have hu2_xa : u2 rXA = rg rA / 2 ^ (i + 1) := by
        dsimp only [u2, u1]
        rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
          updateReg_same (by omega), htwo]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hxa, Nat.div_div_eq_div_mul, ← Nat.pow_succ,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ((hvr rA).1 (by omega)))]
      have hu2_xb : u2 rXB = rg rB / 2 ^ (i + 1) := by
        dsimp only [u2]
        rw [updateReg_ne (by omega), updateReg_same (by omega), hu1_two, hu1_xb]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.div_div_eq_div_mul, ← Nat.pow_succ,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ((hvr rB).1 (by omega)))]
      have hu2_ba : u2 rBA = (rg rA / 2 ^ i) % 2 := by
        dsimp only [u2, u1]
        rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), htwo, hxa]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt (rg rA / 2 ^ i) (by decide)) (by omega))
      have hu2_bb : u2 rBB = (rg rB / 2 ^ i) % 2 := by
        dsimp only [u2]
        rw [updateReg_same (by omega), hu1_two, hu1_xb]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt (rg rB / 2 ^ i) (by decide)) (by omega))
      have hu2_acc : u2 rAcc = natXorPrefix i (rg rA) (rg rB) := by
        dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
          updateReg_ne (by omega), updateReg_ne (by omega), hacc]
      have hu2_pow : u2 rPow = 2 ^ i := by
        dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
          updateReg_ne (by omega), updateReg_ne (by omega), hpow]
      have hu2_lt : ∀ j < base, u2 j = rg j := fun j hj => by
        dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
          updateReg_ne (by omega), updateReg_ne (by omega), hlt j hj]
      have hu2_i : u2 rI = i := by
        dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
          updateReg_ne (by omega), updateReg_ne (by omega), hi_st]
      have hu2_w : u2 rW = rg rW := by rw [hu2_lt rW hW]
      have h2i1_le : 2 ^ (i + 1) ≤ 2 ^ rg rW := Nat.pow_le_pow_right (by decide) hilt'
      have hacc1_lt : natXorPrefix (i + 1) (rg rA) (rg rB) < B :=
        lt_trans (natXorPrefix_lt (i + 1) (rg rA) (rg rB)) (lt_of_le_of_lt h2i1_le hPowB)
      have hstep3 : ∃ u3, LSBigStep r B x (.ifEq rBA rBB .skip (.add rAcc rAcc rPow)) u2 u3 ∧
          u3 rAcc = natXorPrefix (i + 1) (rg rA) (rg rB) ∧
          u3 rPow = 2 ^ i ∧ u3 rXA = rg rA / 2 ^ (i + 1) ∧ u3 rXB = rg rB / 2 ^ (i + 1) ∧
          u3 rTwo = 2 ∧ u3 rI = i ∧ u3 rW = rg rW ∧ ∀ j < base, u3 j = rg j := by
        by_cases hbit : (rg rA / 2 ^ i) % 2 = (rg rB / 2 ^ i) % 2
        · refine ⟨u2, LSBigStep.ifEqTrue (by rw [hu2_ba, hu2_bb, hbit]) (LSBigStep.skip u2),
            by dsimp [natXorPrefix]; simp only [hbit, ↓reduceIte, Nat.add_zero]; exact hu2_acc,
            hu2_pow, hu2_xa, hu2_xb, by dsimp only [u2]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hu1_two],
            hu2_i, hu2_w, hu2_lt⟩
        · let u3 := updateReg r B u2 rAcc (u2 rAcc + u2 rPow)
          have hsum_lt : natXorPrefix i (rg rA) (rg rB) + 2 ^ i < B := by
            have h := hacc1_lt
            dsimp only [natXorPrefix] at h
            simpa only [hbit, ↓reduceIte] using h
          refine ⟨u3, LSBigStep.ifEqFalse (by rw [hu2_ba, hu2_bb]; exact hbit) (LSBigStep.add rAcc rAcc rPow u2),
            by dsimp only [u3, natXorPrefix]; simp only [hbit, ↓reduceIte]
               rw [updateReg_same (by omega), hu2_acc, hu2_pow, Nat.mod_eq_of_lt hsum_lt],
            by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_pow],
            by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_xa],
            by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_xb],
            by dsimp only [u3]; rw [updateReg_ne (by omega)]; dsimp only [u2]
               rw [updateReg_ne (by omega), updateReg_ne (by omega), hu1_two],
            by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_i],
            by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_w],
            fun j hj => by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_lt j hj]⟩
      obtain ⟨u3, h3, h3_acc, h3_pow, h3_xa, h3_xb, h3_two, h3_i, h3_w, h3_lt⟩ := hstep3
      let u4 := updateReg r B u3 rPow (u3 rPow + u3 rPow)
      have hpow1_lt : 2 ^ i + 2 ^ i < B := by
        have h := lt_of_le_of_lt h2i1_le hPowB
        rwa [Nat.pow_succ, Nat.mul_two] at h
      have hu4_pow : u4 rPow = 2 ^ (i + 1) := by
        dsimp only [u4]; rw [updateReg_same (by omega), h3_pow, Nat.mod_eq_of_lt hpow1_lt,
          Nat.pow_succ, Nat.mul_two]
      refine ⟨u4,
        LSBigStep.seq (LSBigStep.divMod _ _ _ _ st)
          (LSBigStep.seq (LSBigStep.divMod _ _ _ _ u1) (LSBigStep.seq h3 (LSBigStep.add _ _ _ u3))),
        by dsimp only [u4]; rw [updateReg_ne (by omega), h3_i],
        by rw [hw_eq]; dsimp only [u4]; rw [updateReg_ne (by omega), h3_w],
        ⟨by rw [updateReg_ne (by omega)]; dsimp only [u4]; rw [updateReg_ne (by omega), h3_acc],
         by rw [updateReg_ne (by omega), hu4_pow],
         by rw [updateReg_ne (by omega)]; dsimp only [u4]; rw [updateReg_ne (by omega), h3_xa],
         by rw [updateReg_ne (by omega)]; dsimp only [u4]; rw [updateReg_ne (by omega), h3_xb],
         by rw [updateReg_ne (by omega)]; dsimp only [u4]; rw [updateReg_ne (by omega), h3_two],
         fun j hj => by rw [updateReg_ne (by omega)]; dsimp only [u4]; rw [updateReg_ne (by omega), h3_lt j hj]⟩⟩)
  let s7 := updateReg r B s6 rOut (s6 rAcc)
  refine ⟨s7, LSBigStep.seq (LSBigStep.setConst _ _ rg) (LSBigStep.seq (LSBigStep.setConst _ _ s1)
    (LSBigStep.seq (LSBigStep.setConst _ _ s2) (LSBigStep.seq (LSBigStep.copy _ _ s3)
      (LSBigStep.seq (LSBigStep.copy _ _ s4) (LSBigStep.seq hLoop (LSBigStep.copy rOut rAcc s6)))))), ?_, ?_⟩
  · dsimp only [s7]
    rw [updateReg_same (by omega), hInv.1, hs5_lt rW hW, natXorPrefix_eq,
      Nat.mod_eq_of_lt hABound, Nat.mod_eq_of_lt hBBound,
      Nat.mod_eq_of_lt (lt_trans (gf2Xor_lt_pow hABound hBBound) hPowB)]
  · intro j hj hje
    dsimp only [s7]; rw [updateReg_ne hje, hInv.2.2.2.2.2 j hj]

/-- `LSStmt` computing `gf2MulMod (rg rK) (rg rF) (rg rA) (rg rB)` into `rOut`, using `16`
scratch registers at `base .. base + 15`. -/
def stmtGf2MulMod (base rK rF rPow2K rA rB rOut : Nat) : LSStmt :=
  let rAcc := base; let rCurA := base + 1; let rCurB := base + 2; let rI := base + 3
  let rTwo := base + 4; let rOne := base + 5; let rBit := base + 6; let rK1 := base + 7
  let sub := base + 8
  .seq (stmtSeqList
    [ .setConst rAcc 0, .copy rCurA rA, .copy rCurB rB,
      .setConst rTwo 2, .setConst rOne 1, .copy rK1 rK, .inc rK1 ])
    (.seq (stmtForLt rI rK
      (stmtSeqList
        [ .divMod rCurB rBit rCurB rTwo,
          .ifEq rBit rOne (stmtGf2Xor sub rK1 rAcc rCurA rAcc) .skip,
          .add rCurA rCurA rCurA,
          .ifLt rCurA rPow2K .skip (stmtGf2Xor sub rK1 rCurA rF rCurA) ]))
      (.copy rOut rAcc))

/-- Generalized validity of `stmtGf2MulMod`. -/
theorem stmtGf2MulMod_valid_above {base rK rF rPow2K rA rB rOut r minB : Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base)
    (hA : rA < base) (hB : rB < base) (hO : rOut < base) (hr : base + 16 ≤ r)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) :
    (stmtGf2MulMod base rK rF rPow2K rA rB rOut).valid r minB = true := by
  have hx1 := stmtGf2Xor_valid_above (base := base + 8) (rW := base + 7) (rA := base)
    (rB := base + 1) (rOut := base) (r := r) (minB := minB) (by omega) (by omega) (by omega)
    (by omega) (by omega) hmB (by omega)
  have hx2 := stmtGf2Xor_valid_above (base := base + 8) (rW := base + 7) (rA := base + 1)
    (rB := rF) (rOut := base + 1) (r := r) (minB := minB) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  dsimp only [stmtGf2MulMod, stmtSeqList, stmtForLt]
  simp [LSStmt.valid, hx1, hx2]
  omega

/-- Big-step specification of `stmtGf2MulMod`: computes `gf2MulMod (rg rK) (rg rF) (rg rA) (rg rB)`. -/
theorem stmtGf2MulMod_spec {base rK rF rPow2K rA rB rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base)
    (hA : rA < base) (hB : rB < base) (hO : rOut < base) (hr : base + 16 ≤ r)
    (hvr : ValidRegs B r rg) (hk1 : 1 ≤ rg rK)
    (hPow : rg rPow2K = 2 ^ rg rK) (hf1 : 2 ^ rg rK ≤ rg rF) (hf2 : rg rF < 2 ^ (rg rK + 1))
    (hPow2 : 2 ^ (rg rK + 1) < B) (hABound : rg rA < 2 ^ rg rK) :
    ∃ rg', LSBigStep r B x (stmtGf2MulMod base rK rF rPow2K rA rB rOut) rg rg' ∧
      rg' rOut = gf2MulMod (rg rK) (rg rF) (rg rA) (rg rB) ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  have hB0 : 0 < B := by omega
  have hB3 : 3 ≤ B := by
    have : 4 ≤ 2 ^ (rg rK + 1) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hQ_lt : 2 ^ rg rK < B := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hPow2
  let k := rg rK; let f := rg rF
  let rAcc := base; let rCurA := base + 1; let rCurB := base + 2; let rI := base + 3
  let rTwo := base + 4; let rOne := base + 5; let rBit := base + 6; let rK1 := base + 7
  let sub := base + 8
  let s1 := updateReg r B rg rAcc 0
  let s2 := updateReg r B s1 rCurA (s1 rA)
  let s3 := updateReg r B s2 rCurB (s2 rB)
  let s4 := updateReg r B s3 rTwo 2
  let s5 := updateReg r B s4 rOne 1
  let s6 := updateReg r B s5 rK1 (s5 rK)
  let s7 := updateReg r B s6 rK1 (s6 rK1 + 1)
  have hs7_acc : s7 rAcc = 0 := by
    dsimp only [s7, s6, s5, s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_same (by omega), Nat.zero_mod]
  have hs7_curA : s7 rCurA = rg rA := by
    dsimp only [s7, s6, s5, s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega),
      updateReg_ne (by omega), Nat.mod_eq_of_lt ((hvr rA).1 (by omega))]
  have hs7_curB : s7 rCurB = rg rB := by
    dsimp only [s7, s6, s5, s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_ne (by omega), updateReg_same (by omega),
      updateReg_ne (by omega), updateReg_ne (by omega), Nat.mod_eq_of_lt ((hvr rB).1 (by omega))]
  have hs7_two : s7 rTwo = 2 := by
    dsimp only [s7, s6, s5, s4]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs7_one : s7 rOne = 1 := by
    dsimp only [s7, s6, s5]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs7_k1 : s7 rK1 = k + 1 := by
    have hs6_k1 : s6 rK1 = k := by
      dsimp only [s6, s5, s4, s3, s2, s1]
      rw [updateReg_same (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
        updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
        Nat.mod_eq_of_lt ((hvr rK).1 (by omega))]
    have hk1_lt : k + 1 < B := lt_trans (Nat.lt_pow_self (a := 2) (by decide)) hPow2
    dsimp only [s7]; rw [updateReg_same (by omega), hs6_k1, Nat.mod_eq_of_lt hk1_lt]
  have hs7_lt : ∀ j < base, s7 j = rg j := fun j hj => by
    dsimp only [s7, s6, s5, s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)]
  have hPre : LSBigStep r B x (stmtSeqList
      [ .setConst rAcc 0, .copy rCurA rA, .copy rCurB rB,
        .setConst rTwo 2, .setConst rOne 1, .copy rK1 rK, .inc rK1 ]) rg s7 :=
    LSBigStep.seq (LSBigStep.setConst _ _ rg) (LSBigStep.seq (LSBigStep.copy _ _ s1)
      (LSBigStep.seq (LSBigStep.copy _ _ s2) (LSBigStep.seq (LSBigStep.setConst _ _ s3)
        (LSBigStep.seq (LSBigStep.setConst _ _ s4) (LSBigStep.seq (LSBigStep.copy _ _ s5)
          (LSBigStep.inc _ s6))))))
  have hvr7 : ValidRegs B r s7 := hPre.validRegs hB0 hvr
  let Inv : Nat → (Nat → Nat) → Prop := fun i st =>
    ValidRegs B r st ∧ st rAcc < 2 ^ k ∧ st rCurA < 2 ^ k ∧
    gf2MulModAux k f (k - i) (st rAcc) (st rCurA) (st rCurB) = gf2MulMod k f (rg rA) (rg rB) ∧
    st rTwo = 2 ∧ st rOne = 1 ∧ st rK1 = k + 1 ∧ ∀ j < base, st j = rg j
  obtain ⟨s8, hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := rI) (rBound := rK) (body := stmtSeqList
      [ .divMod rCurB rBit rCurB rTwo,
        .ifEq rBit rOne (stmtGf2Xor sub rK1 rAcc rCurA rAcc) .skip,
        .add rCurA rCurA rCurA,
        .ifLt rCurA rPow2K .skip (stmtGf2Xor sub rK1 rCurA rF rCurA) ])
    (by omega) (by omega) Inv s7 (by rw [hs7_lt rK hK]; exact (hvr rK).1 (by omega))
    ⟨validRegs_updateReg hB0 hvr7 _ _,
     by rw [updateReg_ne (by omega), hs7_acc]; exact Nat.pow_pos (by decide),
     by rw [updateReg_ne (by omega), hs7_curA]; exact hABound,
     by rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
          hs7_acc, hs7_curA, hs7_curB, Nat.sub_zero]; rfl,
     by rw [updateReg_ne (by omega), hs7_two],
     by rw [updateReg_ne (by omega), hs7_one],
     by rw [updateReg_ne (by omega), hs7_k1],
     fun j hj => by rw [updateReg_ne (by omega), hs7_lt j hj]⟩
    (fun i st hilt hi_st hb_st ⟨hvr_st, hacc_lt, hca_lt, haux_eq, htwo, hone, hk1_st, hlt_st⟩ => by
      have hilt' : i < k := by rwa [hs7_lt rK hK] at hilt
      have hkm : k - i = (k - (i + 1)) + 1 := by omega
      let u1 := updateReg r B (updateReg r B st rCurB (if st rTwo = 0 then 0 else st rCurB / st rTwo))
        rBit (if st rTwo = 0 then 0 else st rCurB % st rTwo)
      have hvr_u1 : ValidRegs B r u1 := validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr_st _ _) _ _
      have hu1_bit : u1 rBit = st rCurB % 2 := by
        dsimp only [u1]; rw [updateReg_same (by omega), htwo]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt (st rCurB) (by decide)) (by omega))
      have hu1_cb : u1 rCurB = st rCurB / 2 := by
        dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_same (by omega), htwo]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ((hvr_st rCurB).1 (by omega)))
      have hu1_acc : u1 rAcc = st rAcc := by dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
      have hu1_ca : u1 rCurA = st rCurA := by dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
      have hu1_one : u1 rOne = 1 := by dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hone]
      have hu1_k1 : u1 rK1 = k + 1 := by dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hk1_st]
      have hu1_lt : ∀ j < base, u1 j = rg j := fun j hj => by
        dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hlt_st j hj]
      have h2k_k1 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hstep_xor1 : ∃ u2, LSBigStep r B x (.ifEq rBit rOne (stmtGf2Xor sub rK1 rAcc rCurA rAcc) .skip) u1 u2 ∧
          ValidRegs B r u2 ∧
          u2 rAcc = (if st rCurB % 2 = 1 then gf2Xor (st rAcc) (st rCurA) else st rAcc) ∧
          u2 rAcc < 2 ^ k ∧ u2 rCurA = st rCurA ∧ u2 rCurB = st rCurB / 2 ∧
          u2 rI = i ∧ u2 rK = k ∧ u2 rTwo = 2 ∧ u2 rOne = 1 ∧ u2 rK1 = k + 1 ∧ ∀ j < base, u2 j = rg j := by
        have hmod2 : st rCurB % 2 = 0 ∨ st rCurB % 2 = 1 := by omega
        rcases hmod2 with h0 | h1
        · refine ⟨u1, LSBigStep.ifEqFalse (by rw [hu1_bit, hu1_one, h0]; decide) (LSBigStep.skip u1),
            hvr_u1, by simp [h0, hu1_acc], by rwa [hu1_acc], hu1_ca, hu1_cb,
            by dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hi_st],
            by rw [hu1_lt rK hK],
            by dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), htwo],
            hu1_one, hu1_k1, hu1_lt⟩
        · obtain ⟨u2, hx2, hx2_out, hx2_pres⟩ := stmtGf2Xor_spec (base := sub) (rW := rK1)
            (rA := rAcc) (rB := rCurA) (rOut := rAcc) (r := r) (B := B) (x := x) (rg := u1)
            (by omega) (by omega) (by omega) (by omega) (by omega) hvr_u1 hB3
            (by rw [hu1_k1, hu1_acc]; exact lt_of_lt_of_le hacc_lt h2k_k1)
            (by rw [hu1_k1, hu1_ca]; exact lt_of_lt_of_le hca_lt h2k_k1)
            (by rw [hu1_k1]; exact hPow2)
          refine ⟨u2, LSBigStep.ifEqTrue (by rw [hu1_bit, hu1_one, h1]) hx2, hx2.validRegs hB0 hvr_u1,
            by simp only [h1, ↓reduceIte]; rw [hx2_out, hu1_acc, hu1_ca],
            by rw [hx2_out, hu1_acc, hu1_ca]; exact gf2Xor_lt_pow hacc_lt hca_lt,
            by rw [hx2_pres rCurA (by omega) (by omega), hu1_ca],
            by rw [hx2_pres rCurB (by omega) (by omega), hu1_cb],
            by rw [hx2_pres rI (by omega) (by omega)]; dsimp only [u1]
               rw [updateReg_ne (by omega), updateReg_ne (by omega), hi_st],
            by rw [hx2_pres rK (by omega) (by omega), hu1_lt rK hK],
            by rw [hx2_pres rTwo (by omega) (by omega)]; dsimp only [u1]
               rw [updateReg_ne (by omega), updateReg_ne (by omega), htwo],
            by rw [hx2_pres rOne (by omega) (by omega), hu1_one],
            by rw [hx2_pres rK1 (by omega) (by omega), hu1_k1],
            fun j hj => by rw [hx2_pres j (by omega) (by omega), hu1_lt j hj]⟩
      obtain ⟨u2, h2, hvr_u2, hu2_acc, hu2_acc_lt, hu2_ca, hu2_cb, hu2_i, hu2_k,
        hu2_two, hu2_one, hu2_k1, hu2_lt⟩ := hstep_xor1
      let u3 := updateReg r B u2 rCurA (u2 rCurA + u2 rCurA)
      have h2ca_lt : 2 * st rCurA < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      have hca_add_lt : st rCurA + st rCurA < B :=
        lt_trans (by have := h2ca_lt; dsimp only [k] at this; omega) hPow2
      have hu3_ca : u3 rCurA = 2 * st rCurA := by
        dsimp only [u3]; rw [updateReg_same (by omega), hu2_ca, Nat.mod_eq_of_lt hca_add_lt, Nat.two_mul]
      have hvr_u3 : ValidRegs B r u3 := validRegs_updateReg hB0 hvr_u2 _ _
      have hu3_lt : ∀ j < base, u3 j = rg j := fun j hj => by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_lt j hj]
      have hu3_p2k : u3 rPow2K = 2 ^ k := by rw [hu3_lt rPow2K hP, hPow]
      have hu3_k1 : u3 rK1 = k + 1 := by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_k1]
      have hu3_f : u3 rF = f := hu3_lt rF hF
      have hstep_xor2 : ∃ u4, LSBigStep r B x (.ifLt rCurA rPow2K .skip (stmtGf2Xor sub rK1 rCurA rF rCurA)) u3 u4 ∧
          ValidRegs B r u4 ∧ u4 rCurA = gf2ShiftMod k f (st rCurA) ∧ u4 rCurA < 2 ^ k ∧
          u4 rAcc = u2 rAcc ∧ u4 rCurB = st rCurB / 2 ∧ u4 rI = i ∧ u4 rK = k ∧
          u4 rTwo = 2 ∧ u4 rOne = 1 ∧ u4 rK1 = k + 1 ∧ ∀ j < base, u4 j = rg j := by
        by_cases hshift : 2 * st rCurA < 2 ^ k
        · refine ⟨u3, LSBigStep.ifLtTrue (by rw [hu3_ca, hu3_p2k]; exact hshift) (LSBigStep.skip u3),
            hvr_u3, by simp only [gf2ShiftMod, show ¬(2 ^ k ≤ 2 * st rCurA) by omega, ↓reduceIte]; exact hu3_ca,
            by rw [hu3_ca]; exact hshift,
            by dsimp only [u3]; rw [updateReg_ne (by omega)],
            by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_cb],
            by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_i],
            by rw [hu3_lt rK hK],
            by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_two],
            by dsimp only [u3]; rw [updateReg_ne (by omega), hu2_one],
            hu3_k1, hu3_lt⟩
        · obtain ⟨u4, hx4, hx4_out, hx4_pres⟩ := stmtGf2Xor_spec (base := sub) (rW := rK1)
            (rA := rCurA) (rB := rF) (rOut := rCurA) (r := r) (B := B) (x := x) (rg := u3)
            (by omega) (by omega) (by omega) (by omega) (by omega) hvr_u3 hB3
            (by rw [hu3_k1, hu3_ca]; exact h2ca_lt) (by rw [hu3_k1, hu3_f]; exact hf2)
            (by rw [hu3_k1]; exact hPow2)
          have hsh_lt : gf2Xor (2 * st rCurA) f < 2 ^ k := by
            have hsh := gf2ShiftMod_lt_pow hf1 hf2 hca_lt
            dsimp only [gf2ShiftMod] at hsh
            split_ifs at hsh with hge
            · exact hsh
            · exfalso; dsimp only [k] at *; omega
          refine ⟨u4, LSBigStep.ifLtFalse (by rw [hu3_ca, hu3_p2k]; exact hshift) hx4,
            hx4.validRegs hB0 hvr_u3,
            by simp only [gf2ShiftMod, show 2 ^ k ≤ 2 * st rCurA by omega, ↓reduceIte, hx4_out, hu3_ca, hu3_f],
            by rw [hx4_out, hu3_ca, hu3_f]; exact hsh_lt,
            by rw [hx4_pres rAcc (by omega) (by omega)]; dsimp only [u3]; rw [updateReg_ne (by omega)],
            by rw [hx4_pres rCurB (by omega) (by omega)]; dsimp only [u3]; rw [updateReg_ne (by omega), hu2_cb],
            by rw [hx4_pres rI (by omega) (by omega)]; dsimp only [u3]; rw [updateReg_ne (by omega), hu2_i],
            by rw [hx4_pres rK (by omega) (by omega), hu3_lt rK hK],
            by rw [hx4_pres rTwo (by omega) (by omega)]; dsimp only [u3]; rw [updateReg_ne (by omega), hu2_two],
            by rw [hx4_pres rOne (by omega) (by omega)]; dsimp only [u3]; rw [updateReg_ne (by omega), hu2_one],
            by rw [hx4_pres rK1 (by omega) (by omega), hu3_k1],
            fun j hj => by rw [hx4_pres j (by omega) (by omega), hu3_lt j hj]⟩
      obtain ⟨u4, h4, hvr_u4, hu4_ca, hu4_ca_lt, hu4_acc, hu4_cb, hu4_i, hu4_k,
        hu4_two, hu4_one, hu4_k1, hu4_lt⟩ := hstep_xor2
      refine ⟨u4,
        LSBigStep.seq (LSBigStep.divMod _ _ _ _ st)
          (LSBigStep.seq h2 (LSBigStep.seq (LSBigStep.add _ _ _ u2) h4)),
        hu4_i, by rw [hu4_k, hs7_lt rK hK], validRegs_updateReg hB0 hvr_u4 _ _,
        by rw [updateReg_ne (by omega), hu4_acc]; exact hu2_acc_lt,
        by rw [updateReg_ne (by omega)]; exact hu4_ca_lt,
        by rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
               hu4_acc, hu2_acc, hu4_ca, hu4_cb]
           rw [hkm] at haux_eq; exact haux_eq,
        by rw [updateReg_ne (by omega), hu4_two],
        by rw [updateReg_ne (by omega), hu4_one],
        by rw [updateReg_ne (by omega), hu4_k1],
        fun j hj => by rw [updateReg_ne (by omega), hu4_lt j hj]⟩)
  let s9 := updateReg r B s8 rOut (s8 rAcc)
  refine ⟨s9, LSBigStep.seq hPre (LSBigStep.seq hLoop (LSBigStep.copy rOut rAcc s8)), ?_, ?_⟩
  · have hsub0 : k - s7 rK = 0 := by rw [hs7_lt rK hK, Nat.sub_self]
    have hfin := hInv.2.2.2.1
    rw [hsub0] at hfin
    dsimp only [gf2MulModAux] at hfin
    dsimp only [s9]
    rw [updateReg_same (by omega), hfin, Nat.mod_eq_of_lt (lt_trans (gf2MulMod_lt_pow hf1 hf2 hABound) hQ_lt)]
  · intro j hj hje; dsimp only [s9]; rw [updateReg_ne hje, hInv.2.2.2.2.2.2.2 j hj]

/-- `LSStmt` computing `gf2PowMod (rg rK) (rg rF) (rg rA) (rg rExp)` into `rOut`, using `18`
scratch registers at `base .. base + 17`. -/
def stmtGf2PowMod (base rK rF rPow2K rA rExp rOut : Nat) : LSStmt :=
  let rAcc := base; let rI := base + 1; let sub := base + 2
  stmtSeqList
    [ .setConst rAcc 1,
      stmtForLt rI rExp (stmtGf2MulMod sub rK rF rPow2K rAcc rA rAcc),
      .copy rOut rAcc ]

/-- Generalized validity of `stmtGf2PowMod`. -/
theorem stmtGf2PowMod_valid_above {base rK rF rPow2K rA rExp rOut r minB : Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base)
    (hA : rA < base) (hE : rExp < base) (hO : rOut < base) (hr : base + 18 ≤ r)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) :
    (stmtGf2PowMod base rK rF rPow2K rA rExp rOut).valid r minB = true := by
  have hm := stmtGf2MulMod_valid_above (base := base + 2) (rK := rK) (rF := rF)
    (rPow2K := rPow2K) (rA := base) (rB := rA) (rOut := base) (r := r) (minB := minB)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hmB (by omega)
  dsimp only [stmtGf2PowMod, stmtSeqList, stmtForLt]
  simp [LSStmt.valid, hm]
  omega

/-- Big-step specification of `stmtGf2PowMod`: computes `gf2PowMod (rg rK) (rg rF) (rg rA) (rg rExp)`. -/
theorem stmtGf2PowMod_spec {base rK rF rPow2K rA rExp rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base)
    (hA : rA < base) (hE : rExp < base) (hO : rOut < base) (hr : base + 18 ≤ r)
    (hvr : ValidRegs B r rg) (hk1 : 1 ≤ rg rK)
    (hPow : rg rPow2K = 2 ^ rg rK) (hf1 : 2 ^ rg rK ≤ rg rF) (hf2 : rg rF < 2 ^ (rg rK + 1))
    (hPow2 : 2 ^ (rg rK + 1) < B) :
    ∃ rg', LSBigStep r B x (stmtGf2PowMod base rK rF rPow2K rA rExp rOut) rg rg' ∧
      rg' rOut = gf2PowMod (rg rK) (rg rF) (rg rA) (rg rExp) ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  have hB0 : 0 < B := by omega
  have hQ_lt : 2 ^ rg rK < B := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hPow2
  let k := rg rK; let f := rg rF
  let rAcc := base; let rI := base + 1; let sub := base + 2
  let s1 := updateReg r B rg rAcc 1
  have hs1_acc : s1 rAcc = 1 := by dsimp only [s1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs1_lt : ∀ j < base, s1 j = rg j := fun j hj => by dsimp only [s1]; rw [updateReg_ne (by omega)]
  have hvr1 : ValidRegs B r s1 := validRegs_updateReg hB0 hvr _ _
  let Inv : Nat → (Nat → Nat) → Prop := fun i st =>
    ValidRegs B r st ∧ st rAcc = gf2PowMod k f (rg rA) i ∧ ∀ j < base, st j = rg j
  obtain ⟨s2, hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := rI) (rBound := rExp) (body := stmtGf2MulMod sub rK rF rPow2K rAcc rA rAcc)
    (by omega) (by omega) Inv s1 (by rw [hs1_lt rExp hE]; exact (hvr rExp).1 (by omega))
    ⟨validRegs_updateReg hB0 hvr1 _ _,
     by rw [updateReg_ne (by omega), hs1_acc]; dsimp [gf2PowMod]; simp [show k ≠ 0 by omega],
     fun j hj => by rw [updateReg_ne (by omega), hs1_lt j hj]⟩
    (fun i st _ hi_st hb_st ⟨hvr_st, hacc_eq, hlt_st⟩ => by
      have hpow_lt : st rAcc < 2 ^ k := by rw [hacc_eq]; exact gf2PowMod_lt_pow hk1 hf1 hf2 i
      obtain ⟨st₁, hm, hm_out, hm_pres⟩ := stmtGf2MulMod_spec (base := sub) (rK := rK) (rF := rF)
        (rPow2K := rPow2K) (rA := rAcc) (rB := rA) (rOut := rAcc) (r := r) (B := B) (x := x) (rg := st)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hvr_st (by rw [hlt_st rK hK]; exact hk1)
        (by rw [hlt_st rPow2K hP, hPow, hlt_st rK hK]) (by rw [hlt_st rK hK, hlt_st rF hF]; exact hf1)
        (by rw [hlt_st rK hK, hlt_st rF hF]; exact hf2) (by rw [hlt_st rK hK]; exact hPow2)
        (by rw [hlt_st rK hK]; exact hpow_lt)
      refine ⟨st₁, hm,
        by rw [hm_pres rI (by omega) (by omega), hi_st],
        by rw [hm_pres rExp (by omega) (by omega), hb_st],
        validRegs_updateReg hB0 (hm.validRegs hB0 hvr_st) _ _,
        by rw [updateReg_ne (by omega), hm_out, hlt_st rK hK, hlt_st rF hF, hlt_st rA hA, hacc_eq]; rfl,
        fun j hj => by rw [updateReg_ne (by omega), hm_pres j (by omega) (by omega), hlt_st j hj]⟩)
  let s3 := updateReg r B s2 rOut (s2 rAcc)
  refine ⟨s3, LSBigStep.seq (LSBigStep.setConst rAcc 1 rg) (LSBigStep.seq hLoop (LSBigStep.copy rOut rAcc s2)), ?_, ?_⟩
  · dsimp only [s3]
    rw [updateReg_same (by omega), hInv.2.1, hs1_lt rExp hE,
      Nat.mod_eq_of_lt (lt_trans (gf2PowMod_lt_pow hk1 hf1 hf2 _) hQ_lt)]
  · intro j hj hje; dsimp only [s3]; rw [updateReg_ne hje, hInv.2.2 j hj]

private def gf2NoFactorsMod (k f : Nat) : Bool :=
  decide (1 ≤ k ∧ 2 ^ k ≤ f ∧ f < 2 ^ (k + 1)) &&
    (List.range (2 ^ k)).all fun g =>
      (List.range (2 ^ k)).all fun h => decide (g < 2 ∨ h < 2 ∨ gf2MulMod k f g h ≠ 0)

private theorem gf2NoFactorsMod_eq_true_iff (k f : Nat) :
    gf2NoFactorsMod k f = true ↔
      1 ≤ k ∧ (natToGF2Poly f).natDegree = k ∧ Irreducible (natToGF2Poly f) := by
  dsimp only [gf2NoFactorsMod]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hk, hf1, hf2⟩, hall⟩
    have hdegf := (natToGF2Poly_natDegree_eq_iff k f).mpr ⟨hf1, hf2⟩
    have hf0 : f ≠ 0 := hdegf.2
    have hf_ne : natToGF2Poly f ≠ 0 := mt natToGF2Poly_eq_zero_iff.mp hf0
    let e := finPowEquivAdjoinRoot k f hdegf.1 hf0
    refine ⟨hk, hdegf.1, irreducible_iff.mpr ⟨fun hu => ?_, fun a b hab => ?_⟩⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf_ne)
      have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf_ne)
      have hsum : a.natDegree + b.natDegree = k := by
        rw [← hdegf.1, hab, Polynomial.natDegree_mul ha_ne hb_ne]
      by_cases ha0 : a.natDegree = 0
      · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree ha_ne, ha0]; rfl))
      · by_cases hb0 : b.natDegree = 0
        · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (by rw [Polynomial.degree_eq_natDegree hb_ne, hb0]; rfl))
        · exfalso
          let g := gf2PolyToNat a; let h := gf2PolyToNat b
          have hg_eq : natToGF2Poly g = a := natToGF2Poly_gf2PolyToNat a
          have hh_eq : natToGF2Poly h = b := natToGF2Poly_gf2PolyToNat b
          have hg_lt : g < 2 ^ k := gf2PolyToNat_lt_pow (Or.inr (by omega))
          have hh_lt : h < 2 ^ k := gf2PolyToNat_lt_pow (Or.inr (by omega))
          have hnot1 : ∀ {n : Nat} {p : Polynomial (ZMod 2)}, natToGF2Poly n = p →
              p ≠ 0 → p.natDegree ≠ 0 → ¬ n < 2 := fun {n} {p} hnp hp0 hpd hn2 => by
            have hn0 : n ≠ 0 := fun hz => hp0 (by rw [← hnp, hz, natToGF2Poly_zero])
            have hn1 : n = 1 := by omega
            have hd : (natToGF2Poly n).natDegree = 0 := by rw [natToGF2Poly_natDegree hn0, hn1]; rfl
            rw [hnp] at hd; exact hpd hd
          have hmul := ((hall g hg_lt h hh_lt).resolve_left (hnot1 hg_eq ha_ne ha0)).resolve_left
            (hnot1 hh_eq hb_ne hb0)
          have heq : e ⟨gf2MulMod k f g h, gf2MulMod_lt_pow hf1 hf2 hg_lt⟩ =
              e ⟨0, Nat.pow_pos (by decide)⟩ := by
            change AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly (gf2MulMod k f g h)) =
              AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly 0)
            rw [adjoinRoot_mk_gf2MulMod hh_lt, hg_eq, hh_eq, ← map_mul, ← hab,
              AdjoinRoot.mk_self, natToGF2Poly_zero, map_zero]
          exact hmul (congrArg Fin.val (e.injective heq))
  · rintro ⟨hk, hdeg, hirred⟩
    have hf0 : f ≠ 0 := fun hz => hirred.ne_zero (by rw [hz, natToGF2Poly_zero])
    have hbounds := (natToGF2Poly_natDegree_eq_iff k f).mp ⟨hdeg, hf0⟩
    have : Fact (Irreducible (natToGF2Poly f)) := ⟨hirred⟩
    let e := finPowEquivAdjoinRoot k f hdeg hf0
    refine ⟨⟨hk, hbounds.1, hbounds.2⟩, fun g hg h hh => ?_⟩
    by_cases hg2 : g < 2; · exact Or.inl hg2
    by_cases hh2 : h < 2; · exact Or.inr (Or.inl hh2)
    right; right; intro hzero
    have heq : e ⟨g, hg⟩ * e ⟨h, hh⟩ = 0 := by
      change AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly g) *
        AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly h) = 0
      rw [← adjoinRoot_mk_gf2MulMod hh, hzero, natToGF2Poly_zero, map_zero]
    have hz0 : e ⟨0, Nat.pow_pos (by decide)⟩ = 0 := by
      change AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly 0) = 0; simp
    rcases mul_eq_zero.mp heq with hgz | hhz
    · have : g = 0 := congrArg Fin.val (e.injective (hgz.trans hz0.symm)); omega
    · have : h = 0 := congrArg Fin.val (e.injective (hhz.trans hz0.symm)); omega

/-- Bounded quantifier loop over `i ∈ [0, rg rBound)`: sets `rOut := 1` iff `(∀ i < N, p i)` when
`isAll = true`, or `(∃ i < N, p i)` when `isAll = false` (uses `rTrigger = base`, `rRes = base + 1`). -/
def stmtQuantLt (isAll : Bool) (base rI rBound rOut : Nat) (stepStmt : LSStmt) : LSStmt :=
  let rTrigger := base; let rRes := base + 1
  let initVal := if isAll then 1 else 0; let trigVal := if isAll then 0 else 1
  stmtSeqList [.setConst rTrigger trigVal, .setConst rOut initVal,
    stmtForLt rI rBound (.seq stepStmt (.ifEq rRes rTrigger (.setConst rOut trigVal) .skip))]

/-- Generalized structural validity of `stmtQuantLt`. -/
theorem stmtQuantLt_valid_above {isAll : Bool} {base rI rBound rOut r minB : Nat}
    {stepStmt : LSStmt} (hI : rI < base) (hB : rBound < base) (hO : rOut < base)
    (hmI : minB ≤ rI) (hmO : minB ≤ rOut) (hmB : minB ≤ base) (hr : base + 2 ≤ r)
    (hStep : stepStmt.valid r base = true) :
    (stmtQuantLt isAll base rI rBound rOut stepStmt).valid r minB = true := by
  have hr1 : 1 ≤ r := by omega
  dsimp only [stmtQuantLt]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · have hStepM : stepStmt.valid r minB = true := LSStmt.valid_mono le_rfl hmB _ hStep
    refine stmtForLt_valid (base := minB) (by omega) hmI (by omega) ?_
    dsimp only [LSStmt.valid]
    rw [hStepM]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true, Bool.true_and]
    exact ⟨⟨⟨hr1, by omega⟩, by omega⟩, ⟨by omega, hmO⟩⟩

/-- Big-step specification of `stmtQuantLt`. -/
theorem stmtQuantLt_spec {isAll : Bool} {base rI rBound rOut r B : Nat}
    {x : Word} {rg : Nat → Nat} (stepStmt : LSStmt) {pred : Nat → Bool}
    (hI : rI < base) (hB : rBound < base) (hO : rOut < base)
    (hIO : rI ≠ rOut) (hIB : rI ≠ rBound) (hBO : rBound ≠ rOut) (hr : base + 2 ≤ r)
    (hvr : ValidRegs B r rg) (hB2 : 2 ≤ B) (hBound : rg rBound < B)
    (hStep : ∀ i st, i < rg rBound → ValidRegs B r st → st rI = i →
      (∀ j < base, j ≠ rI → j ≠ rOut → st j = rg j) →
      ∃ st', LSBigStep r B x stepStmt st st' ∧ ValidRegs B r st' ∧
        st' (base + 1) = (if pred i then 1 else 0) ∧ ∀ j < base + 2, j ≠ base + 1 → st' j = st j) :
    let res := if isAll then (List.range (rg rBound)).all pred else (List.range (rg rBound)).any pred
    ∃ rg', LSBigStep r B x (stmtQuantLt isAll base rI rBound rOut stepStmt) rg rg' ∧
      ValidRegs B r rg' ∧ rg' rOut = (if res then 1 else 0) ∧
      ∀ j < base, j ≠ rOut → j ≠ rI → rg' j = rg j := by
  intro res
  have hB0 : 0 < B := by omega
  let rTrigger := base; let rRes := base + 1
  let initVal := if isAll then 1 else 0; let trigVal := if isAll then 0 else 1
  have hltT : trigVal < B := by dsimp only [trigVal]; cases isAll <;> simp <;> omega
  have hltI : initVal < B := by dsimp only [initVal]; cases isAll <;> simp <;> omega
  let s1 := updateReg r B rg rTrigger trigVal; let s2 := updateReg r B s1 rOut initVal
  have hs2_t : s2 rTrigger = trigVal := by
    dsimp only [s2, s1]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt hltT]
  have hs2_o : s2 rOut = initVal := by
    dsimp only [s2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hltI]
  have hs2_lt : ∀ j < base, j ≠ rOut → s2 j = rg j := fun j hj hje => by
    dsimp only [s2, s1]; rw [updateReg_ne hje, updateReg_ne (by omega)]
  have hvr2 : ValidRegs B r s2 := validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr _ _) _ _
  let evalT : Nat → Bool := fun t => if isAll then (List.range t).all pred else (List.range t).any pred
  let Inv : Nat → (Nat → Nat) → Prop := fun t st =>
    ValidRegs B r st ∧ st rTrigger = trigVal ∧ st rOut = (if evalT t then 1 else 0) ∧
    ∀ j < base, j ≠ rOut → j ≠ rI → st j = rg j
  obtain ⟨s3, hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := rI) (rBound := rBound)
    (body := .seq stepStmt (.ifEq rRes rTrigger (.setConst rOut trigVal) .skip))
    (by omega) hIB Inv s2 (by rw [hs2_lt rBound hB hBO]; exact hBound)
    ⟨validRegs_updateReg hB0 hvr2 _ _,
     by rw [updateReg_ne (by omega), hs2_t],
     by rw [updateReg_ne hIO.symm, hs2_o]; cases isAll <;> rfl,
     fun j hj hje hji => by rw [updateReg_ne hji, hs2_lt j hj hje]⟩
    (fun i st hi_lt hi_st hb_st ⟨hvrS, htS, hoS, hltS⟩ => by
      have hi_bd : i < rg rBound := by rwa [hs2_lt rBound hB hBO] at hi_lt
      obtain ⟨st1, hSt1, hvr1, hres1, hp1⟩ := hStep i st hi_bd hvrS hi_st
        (fun j hj hji hjo => hltS j hj hjo hji)
      have hevStep : evalT (i + 1) = if isAll then evalT i && pred i else evalT i || pred i := by
        dsimp only [evalT]; cases isAll <;> simp [List.range_succ]
      have hst1_t : st1 rTrigger = trigVal := by rw [hp1 rTrigger (by omega) (by omega), htS]
      have hst1_lt : ∀ j < base, j ≠ rOut → j ≠ rI → st1 j = rg j :=
        fun j hj hje hji => by rw [hp1 j (by omega) (by omega), hltS j hj hje hji]
      have hFin : ∀ st2,
          LSBigStep r B x (.ifEq rRes rTrigger (.setConst rOut trigVal) .skip) st1 st2 →
          ValidRegs B r st2 → st2 rOut = (if evalT (i + 1) then 1 else 0) →
          (∀ j < base, j ≠ rOut → j ≠ rI → st2 j = rg j) →
          st2 rI = i → st2 rBound = rg rBound → st2 rTrigger = trigVal →
          ∃ st', LSBigStep r B x (.seq stepStmt (.ifEq rRes rTrigger (.setConst rOut trigVal) .skip)) st st' ∧
            st' rI = i ∧ st' rBound = s2 rBound ∧ Inv (i + 1) (updateReg r B st' rI (i + 1)) := by
        intro st2 hIf hvr2 ho2 hp2 hi2 hb2 ht2
        exact ⟨st2, LSBigStep.seq hSt1 hIf, hi2, by rw [hb2, hs2_lt rBound hB hBO],
          validRegs_updateReg hB0 hvr2 _ _, by rw [updateReg_ne (by omega), ht2],
          by rw [updateReg_ne hIO.symm, ho2],
          fun j hj hje hji => by rw [updateReg_ne hji, hp2 j hj hje hji]⟩
      by_cases htrig : pred i = !isAll
      · have heq : st1 rRes = st1 rTrigger := by
          rw [hres1, hst1_t]; dsimp only [trigVal]; cases isAll <;> simp [htrig]
        have ho_eq : (if evalT (i + 1) then 1 else 0) = trigVal := by
          rw [hevStep, htrig]; dsimp only [trigVal]; cases isAll <;> simp
        exact hFin (updateReg r B st1 rOut trigVal)
          (LSBigStep.ifEqTrue heq (LSBigStep.setConst rOut trigVal st1))
          (validRegs_updateReg hB0 hvr1 _ _)
          (by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hltT, ho_eq])
          (fun j hj hje hji => by rw [updateReg_ne hje, hst1_lt j hj hje hji])
          (by rw [updateReg_ne hIO, hp1 rI (by omega) (by omega), hi_st])
          (by rw [updateReg_ne hBO, hp1 rBound (by omega) (by omega), hb_st, hs2_lt rBound hB hBO])
          (by rw [updateReg_ne (by omega), hst1_t])
      · have hp_eq : pred i = isAll := by
          cases hp : pred i <;> cases hi : isAll <;> simp [hp, hi] at htrig ⊢
        have hevSame : evalT (i + 1) = evalT i := by rw [hevStep, hp_eq]; cases isAll <;> simp
        have hne : st1 rRes ≠ st1 rTrigger := by
          rw [hres1, hst1_t]; dsimp only [trigVal]; cases isAll <;> simp [hp_eq]
        exact hFin st1 (LSBigStep.ifEqFalse hne (LSBigStep.skip st1)) hvr1
          (by rw [hp1 rOut (by omega) (by omega), hoS, hevSame])
          hst1_lt (by rw [hp1 rI (by omega) (by omega), hi_st])
          (by rw [hp1 rBound (by omega) (by omega), hb_st, hs2_lt rBound hB hBO]) hst1_t)
  exact ⟨s3, LSBigStep.seq (LSBigStep.setConst _ _ rg) (LSBigStep.seq (LSBigStep.setConst _ _ s1) hLoop),
    hInv.1, by rw [hInv.2.2.1, hs2_lt rBound hB hBO], hInv.2.2.2⟩

/-- `LSStmt` testing whether `rg rF` (`2^k ≤ f < 2^(k+1)`) is irreducible over `𝔽₂`, writing `1`
into `rOut` iff `Irreducible (natToGF2Poly (rg rF))` (uses `25` scratch registers at `base ..`). -/
def stmtGf2IrredTest (base rK rF rPow2K rOut : Nat) : LSStmt :=
  let rTwo := base; let rZero := base + 1; let rG := base + 2
  let rH := base + 5; let rProd := base + 8
  stmtSeqList
    [ .setConst rTwo 2, .setConst rZero 0,
      stmtQuantLt true (base + 3) rG rPow2K rOut
        (.ifLt rG rTwo (.setConst (base + 4) 1)
          (stmtQuantLt true (base + 6) rH rPow2K (base + 4)
            (.ifLt rH rTwo (.setConst (base + 7) 1)
              (.seq (stmtGf2MulMod (base + 9) rK rF rPow2K rG rH rProd)
                (.ifEq rProd rZero (.setConst (base + 7) 0) (.setConst (base + 7) 1)))))) ]

/-- Generalized structural validity of `stmtGf2IrredTest`. -/
theorem stmtGf2IrredTest_valid_above {base rK rF rPow2K rOut r minB : Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base) (hO : rOut < base)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) (hr : base + 25 ≤ r) :
    (stmtGf2IrredTest base rK rF rPow2K rOut).valid r minB = true := by
  have hr1 : 1 ≤ r := by omega
  have hm := stmtGf2MulMod_valid_above (base := base + 9) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := base + 2) (rB := base + 5) (rOut := base + 8) (r := r) (minB := base + 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hInner := stmtQuantLt_valid_above (isAll := true) (base := base + 6) (rI := base + 5)
    (rBound := rPow2K) (rOut := base + 4) (r := r) (minB := base + 3)
    (stepStmt := .ifLt (base + 5) base (.setConst (base + 7) 1)
      (.seq (stmtGf2MulMod (base + 9) rK rF rPow2K (base + 2) (base + 5) (base + 8))
        (.ifEq (base + 8) (base + 1) (.setConst (base + 7) 0) (.setConst (base + 7) 1))))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
      dsimp only [LSStmt.valid]; rw [hm]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
  have hOuter := stmtQuantLt_valid_above (isAll := true) (base := base + 3) (rI := base + 2)
    (rBound := rPow2K) (rOut := rOut) (r := r) (minB := minB)
    (stepStmt := .ifLt (base + 2) base (.setConst (base + 4) 1) _)
    (by omega) (by omega) (by omega) (by omega) hmO (by omega) (by omega) (by
      dsimp only [LSStmt.valid]; rw [hInner]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]; omega)
  dsimp only [stmtGf2IrredTest]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
  · simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
  · exact hOuter

/-- Big-step specification of `stmtGf2IrredTest`. -/
theorem stmtGf2IrredTest_spec {base rK rF rPow2K rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base) (hO : rOut < base)
    (hKO : rK ≠ rOut) (hFO : rF ≠ rOut) (hPO : rPow2K ≠ rOut) (hr : base + 25 ≤ r)
    (hvr : ValidRegs B r rg) (hk1 : 1 ≤ rg rK) (hPow : rg rPow2K = 2 ^ rg rK)
    (hf1 : 2 ^ rg rK ≤ rg rF) (hf2 : rg rF < 2 ^ (rg rK + 1)) (hPow2 : 2 ^ (rg rK + 1) < B) :
    ∃ rg', LSBigStep r B x (stmtGf2IrredTest base rK rF rPow2K rOut) rg rg' ∧
      (rg' rOut = 1 ↔ Irreducible (natToGF2Poly (rg rF))) ∧
      (rg' rOut = 0 ∨ rg' rOut = 1) ∧ ∀ j < base, j ≠ rOut → rg' j = rg j := by
  let k := rg rK; let f := rg rF; let Q := 2 ^ k
  have hB0 : 0 < B := by omega
  have hB3 : 3 ≤ B := by
    have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hQB : Q < B := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hPow2
  let rTwo := base; let rZero := base + 1; let rG := base + 2
  let rH := base + 5; let rProd := base + 8
  let s1 := updateReg r B rg rTwo 2; let s2 := updateReg r B s1 rZero 0
  have hvr2 : ValidRegs B r s2 := validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr _ _) _ _
  have hs2_2 : s2 rTwo = 2 := by
    dsimp only [s2, s1]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt hB3]
  have hs2_z : s2 rZero = 0 := by dsimp only [s2]; rw [updateReg_same (by omega), Nat.zero_mod]
  have hs2_lt : ∀ j < base, s2 j = rg j := fun j hj => by
    dsimp only [s2, s1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
  let checkPair := fun (g h : Nat) => g < 2 ∨ h < 2 ∨ gf2MulMod k f g h ≠ 0
  let inStep : LSStmt := .ifLt rH rTwo (.setConst (base + 7) 1)
    (.seq (stmtGf2MulMod (base + 9) rK rF rPow2K rG rH rProd)
      (.ifEq rProd rZero (.setConst (base + 7) 0) (.setConst (base + 7) 1)))
  let outStep : LSStmt := .ifLt rG rTwo (.setConst (base + 4) 1)
    (stmtQuantLt true (base + 6) rH rPow2K (base + 4) inStep)
  obtain ⟨s3, hLoop, _, ho3, hpres3⟩ := stmtQuantLt_spec (isAll := true) (base := base + 3) (rI := rG)
    (rBound := rPow2K) (rOut := rOut) (r := r) (B := B) (x := x) (rg := s2) outStep
    (pred := fun g => (List.range Q).all fun h => decide (checkPair g h))
    (by omega) (by omega) (by omega) (by omega) (by omega) hPO (by omega)
    hvr2 (by omega) (by rw [hs2_lt rPow2K hP, hPow]; exact hQB)
    (fun g st hgQ hvrS hg_st hltS => by
      have hgQ' : g < Q := by rwa [hs2_lt rPow2K hP, hPow] at hgQ
      have hst_lt : ∀ j < base, j ≠ rOut → st j = rg j :=
        fun j hj hje => by rw [hltS j (by omega) (by omega) hje, hs2_lt j hj]
      have hst2 : st rTwo = 2 := by rw [hltS rTwo (by omega) (by omega) (by omega), hs2_2]
      have hstZ : st rZero = 0 := by rw [hltS rZero (by omega) (by omega) (by omega), hs2_z]
      by_cases hg2 : g < 2
      · have hAll : (List.range Q).all (fun h => decide (checkPair g h)) = true :=
          List.all_eq_true.mpr fun _ _ => decide_eq_true (Or.inl hg2)
        refine ⟨updateReg r B st (base + 4) 1,
          LSBigStep.ifLtTrue (by rw [hg_st, hst2]; exact hg2) (LSBigStep.setConst (base + 4) 1 st),
          validRegs_updateReg hB0 hvrS _ _,
          by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega), hAll]; rfl,
          fun j hj hne => by rw [updateReg_ne hne]⟩
      · obtain ⟨stH, hLoopH, hvrH, hoH, hpresH⟩ := stmtQuantLt_spec (isAll := true)
          (base := base + 6) (rI := rH) (rBound := rPow2K) (rOut := base + 4)
          (r := r) (B := B) (x := x) (rg := st) inStep (pred := fun h => decide (checkPair g h))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hvrS (by omega) (by rw [hst_lt rPow2K hP hPO, hPow]; exact hQB)
          (fun h st2 hhQ hvr2 hh_st hlt2 => by
            have hlt2B : ∀ j < base, j ≠ rOut → st2 j = rg j :=
              fun j hj hje => by rw [hlt2 j (by omega) (by omega) (by omega), hst_lt j hj hje]
            have h2_2 : st2 rTwo = 2 := by rw [hlt2 rTwo (by omega) (by omega) (by omega), hst2]
            have h2_z : st2 rZero = 0 := by rw [hlt2 rZero (by omega) (by omega) (by omega), hstZ]
            have h2_g : st2 rG = g := by rw [hlt2 rG (by omega) (by omega) (by omega), hg_st]
            by_cases hh2 : h < 2
            · have hd : decide (checkPair g h) = true := decide_eq_true (Or.inr (Or.inl hh2))
              refine ⟨updateReg r B st2 (base + 7) 1,
                LSBigStep.ifLtTrue (by rw [hh_st, h2_2]; exact hh2) (LSBigStep.setConst (base + 7) 1 st2),
                validRegs_updateReg hB0 hvr2 _ _,
                by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega), hd]; rfl,
                fun j hj hne => by rw [updateReg_ne hne]⟩
            · obtain ⟨u1, hMul, hMul_o, hMul_p⟩ := stmtGf2MulMod_spec (base := base + 9)
                (rK := rK) (rF := rF) (rPow2K := rPow2K) (rA := rG) (rB := rH) (rOut := rProd)
                (r := r) (B := B) (x := x) (rg := st2)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hvr2
                (by rw [hlt2B rK hK hKO]; exact hk1)
                (by rw [hlt2B rPow2K hP hPO, hlt2B rK hK hKO, hPow])
                (by rw [hlt2B rK hK hKO, hlt2B rF hF hFO]; exact hf1)
                (by rw [hlt2B rK hK hKO, hlt2B rF hF hFO]; exact hf2)
                (by rw [hlt2B rK hK hKO]; exact hPow2)
                (by rw [hlt2B rK hK hKO, h2_g]; exact hgQ')
              have hvr_u1 : ValidRegs B r u1 := hMul.validRegs hB0 hvr2
              have hu1_p : u1 rProd = gf2MulMod k f g h := by
                rw [hMul_o, hlt2B rK hK hKO, hlt2B rF hF hFO, h2_g, hh_st]
              by_cases hmz : gf2MulMod k f g h = 0
              · have heq : u1 rProd = u1 rZero := by
                  rw [hu1_p, hmz, hMul_p rZero (by omega) (by omega), h2_z]
                have hd : decide (checkPair g h) = false :=
                  decide_eq_false (by dsimp only [checkPair]; omega)
                refine ⟨updateReg r B u1 (base + 7) 0,
                  LSBigStep.ifLtFalse (by rw [hh_st, h2_2]; exact hh2)
                    (LSBigStep.seq hMul (LSBigStep.ifEqTrue heq (LSBigStep.setConst (base + 7) 0 u1))),
                  validRegs_updateReg hB0 hvr_u1 _ _,
                  by rw [updateReg_same (by omega), Nat.zero_mod, hd]; rfl,
                  fun j hj hne => by rw [updateReg_ne hne, hMul_p j (by omega) (by omega)]⟩
              · have hne : u1 rProd ≠ u1 rZero := by
                  rw [hu1_p, hMul_p rZero (by omega) (by omega), h2_z]; exact hmz
                have hd : decide (checkPair g h) = true :=
                  decide_eq_true (Or.inr (Or.inr hmz))
                refine ⟨updateReg r B u1 (base + 7) 1,
                  LSBigStep.ifLtFalse (by rw [hh_st, h2_2]; exact hh2)
                    (LSBigStep.seq hMul (LSBigStep.ifEqFalse hne (LSBigStep.setConst (base + 7) 1 u1))),
                  validRegs_updateReg hB0 hvr_u1 _ _,
                  by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega), hd]; rfl,
                  fun j hj hne2 => by rw [updateReg_ne hne2, hMul_p j (by omega) (by omega)]⟩)
        simp only [↓reduceIte] at hoH
        refine ⟨stH, LSBigStep.ifLtFalse (by rw [hg_st, hst2]; exact hg2) hLoopH, hvrH,
          by rw [hoH, hst_lt rPow2K hP hPO, hPow],
          fun j hj hne => hpresH j (by omega) hne (by omega)⟩)
  refine ⟨s3, LSBigStep.seq (LSBigStep.setConst _ _ rg) (LSBigStep.seq (LSBigStep.setConst _ _ s1) hLoop),
    ?_, ?_, fun j hj hje => by rw [hpres3 j (by omega) hje (by omega), hs2_lt j hj]⟩
  · have hAllEq : (List.range Q).all (fun g => (List.range Q).all fun h => decide (checkPair g h)) =
        gf2NoFactorsMod k f := by
      dsimp only [gf2NoFactorsMod, Q, checkPair]; rw [decide_eq_true ⟨hk1, hf1, hf2⟩, Bool.true_and]
    simp only [↓reduceIte] at ho3
    rw [ho3, hs2_lt rPow2K hP, hPow, hAllEq]
    cases hnf : gf2NoFactorsMod k f with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, false_iff]
        intro hirr
        have ht := (gf2NoFactorsMod_eq_true_iff k f).mpr
          ⟨hk1, ((natToGF2Poly_natDegree_eq_iff k f).mpr ⟨hf1, hf2⟩).1, hirr⟩
        rw [hnf] at ht; cases ht
    | true =>
        simp only [↓reduceIte]
        exact ⟨fun _ => ((gf2NoFactorsMod_eq_true_iff k f).mp hnf).2.2, fun _ => trivial⟩
  · rw [ho3]; split_ifs <;> simp

/-- `LSStmt` testing whether `rg rOmega` (`1 ≤ ω < 2^k`) is primitive of order `2^k - 1` modulo
irreducible `rg rF`, writing `1` into `rOut` (uses `25` scratch registers at `base ..`). -/
def stmtGf2PrimOrderTest (base rK rF rPow2K rOmega rOut : Nat) : LSStmt :=
  let rPow2Km1 := base; let rOne := base + 1; let rT := base + 2; let rPow := base + 5
  stmtSeqList
    [ .copy rPow2Km1 rPow2K, .dec rPow2Km1, .setConst rOne 1,
      stmtQuantLt true (base + 3) rT rPow2Km1 rOut
        (.ifLt rT rOne (.setConst (base + 4) 1)
          (.seq (stmtGf2PowMod (base + 6) rK rF rPow2K rOmega rT rPow)
            (.ifEq rPow rOne (.setConst (base + 4) 0) (.setConst (base + 4) 1)))) ]

/-- Generalized structural validity of `stmtGf2PrimOrderTest`. -/
theorem stmtGf2PrimOrderTest_valid_above {base rK rF rPow2K rOmega rOut r minB : Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base) (hOm : rOmega < base) (hO : rOut < base)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) (hr : base + 25 ≤ r) :
    (stmtGf2PrimOrderTest base rK rF rPow2K rOmega rOut).valid r minB = true := by
  have hr1 : 1 ≤ r := by omega
  have hp := stmtGf2PowMod_valid_above (base := base + 6) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := rOmega) (rExp := base + 2) (rOut := base + 5) (r := r) (minB := base + 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hQ := stmtQuantLt_valid_above (isAll := true) (base := base + 3) (rI := base + 2)
    (rBound := base) (rOut := rOut) (r := r) (minB := minB)
    (stepStmt := .ifLt (base + 2) (base + 1) (.setConst (base + 4) 1)
      (.seq (stmtGf2PowMod (base + 6) rK rF rPow2K rOmega (base + 2) (base + 5))
        (.ifEq (base + 5) (base + 1) (.setConst (base + 4) 0) (.setConst (base + 4) 1))))
    (by omega) (by omega) (by omega) (by omega) hmO (by omega) (by omega) (by
      dsimp only [LSStmt.valid]; rw [hp]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]; omega)
  dsimp only [stmtGf2PrimOrderTest]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
  · simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
  · simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
  · exact hQ

/-- Big-step specification of `stmtGf2PrimOrderTest`. -/
theorem stmtGf2PrimOrderTest_spec {base rK rF rPow2K rOmega rOut r B : Nat}
    {x : Word} {rg : Nat → Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base) (hOm : rOmega < base) (hO : rOut < base)
    (hKO : rK ≠ rOut) (hFO : rF ≠ rOut) (hPO : rPow2K ≠ rOut) (hOmO : rOmega ≠ rOut)
    (hr : base + 25 ≤ r) (hvr : ValidRegs B r rg)
    (hk1 : 1 ≤ rg rK) (hPow : rg rPow2K = 2 ^ rg rK)
    (hf1 : 2 ^ rg rK ≤ rg rF) (hf2 : rg rF < 2 ^ (rg rK + 1)) (hPow2 : 2 ^ (rg rK + 1) < B)
    (hirr : Irreducible (natToGF2Poly (rg rF))) (hω1 : 1 ≤ rg rOmega) (hω2 : rg rOmega < 2 ^ rg rK) :
    ∃ rg', LSBigStep r B x (stmtGf2PrimOrderTest base rK rF rPow2K rOmega rOut) rg rg' ∧
      (rg' rOut = 1 ↔
        ∀ (u : (AdjoinRoot (natToGF2Poly (rg rF)))ˣ),
          (u : AdjoinRoot (natToGF2Poly (rg rF))) =
            AdjoinRoot.mk (natToGF2Poly (rg rF)) (natToGF2Poly (rg rOmega)) →
          orderOf u = 2 ^ rg rK - 1) ∧
      (rg' rOut = 0 ∨ rg' rOut = 1) ∧ ∀ j < base, j ≠ rOut → rg' j = rg j := by
  let k := rg rK; let f := rg rF; let ω := rg rOmega; let Q := 2 ^ k
  have hB0 : 0 < B := by omega
  have hB2 : 2 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hQB : Q < B := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hPow2
  let rPow2Km1 := base; let rOne := base + 1; let rT := base + 2; let rPow := base + 5
  let s1 := updateReg r B rg rPow2Km1 (rg rPow2K)
  let s2 := updateReg r B s1 rPow2Km1 (s1 rPow2Km1 - 1)
  let s3 := updateReg r B s2 rOne 1
  have hvr3 : ValidRegs B r s3 :=
    validRegs_updateReg hB0 (validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr _ _) _ _) _ _
  have hs3_p : s3 rPow2Km1 = Q - 1 := by
    have hs1 : s1 rPow2Km1 = Q := by dsimp only [s1]; rw [updateReg_same (by omega), hPow, Nat.mod_eq_of_lt hQB]
    have hs2 : s2 rPow2Km1 = Q - 1 := by
      dsimp only [s2]; rw [updateReg_same (by omega), hs1, Nat.mod_eq_of_lt (by omega)]
    dsimp only [s3]; rw [updateReg_ne (by omega), hs2]
  have hs3_1 : s3 rOne = 1 := by dsimp only [s3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
  have hs3_lt : ∀ j < base, s3 j = rg j := fun j hj => by
    dsimp only [s3, s2, s1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)]
  let bodyP : LSStmt := .ifLt rT rOne (.setConst (base + 4) 1)
    (.seq (stmtGf2PowMod (base + 6) rK rF rPow2K rOmega rT rPow)
      (.ifEq rPow rOne (.setConst (base + 4) 0) (.setConst (base + 4) 1)))
  obtain ⟨s4, hLoop, _, ho4, hpres4⟩ := stmtQuantLt_spec (isAll := true) (base := base + 3) (rI := rT)
    (rBound := rPow2Km1) (rOut := rOut) (r := r) (B := B) (x := x) (rg := s3) bodyP
    (pred := fun t => decide (t = 0 ∨ gf2PowMod k f ω t ≠ 1))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hvr3 hB2 (by rw [hs3_p]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hQB)
    (fun t st _ hvrS ht_st hltS => by
      have hst_lt : ∀ j < base, j ≠ rOut → st j = rg j :=
        fun j hj hje => by rw [hltS j (by omega) (by omega) hje, hs3_lt j hj]
      have hst1 : st rOne = 1 := by rw [hltS rOne (by omega) (by omega) (by omega), hs3_1]
      by_cases ht0 : t = 0
      · have hd : decide (t = 0 ∨ gf2PowMod k f ω t ≠ 1) = true := decide_eq_true (Or.inl ht0)
        refine ⟨updateReg r B st (base + 4) 1,
          LSBigStep.ifLtTrue (by rw [ht_st, hst1, ht0]; decide) (LSBigStep.setConst (base + 4) 1 st),
          validRegs_updateReg hB0 hvrS _ _,
          by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2, hd]; rfl,
          fun j hj hne => by rw [updateReg_ne hne]⟩
      · obtain ⟨u1, hPowS, hPow_o, hPow_p⟩ := stmtGf2PowMod_spec (base := base + 6) (rK := rK)
          (rF := rF) (rPow2K := rPow2K) (rA := rOmega) (rExp := rT) (rOut := rPow)
          (r := r) (B := B) (x := x) (rg := st)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hvrS
          (by rw [hst_lt rK hK hKO]; exact hk1)
          (by rw [hst_lt rPow2K hP hPO, hst_lt rK hK hKO, hPow])
          (by rw [hst_lt rK hK hKO, hst_lt rF hF hFO]; exact hf1)
          (by rw [hst_lt rK hK hKO, hst_lt rF hF hFO]; exact hf2)
          (by rw [hst_lt rK hK hKO]; exact hPow2)
        have hvr_u1 : ValidRegs B r u1 := hPowS.validRegs hB0 hvrS
        have hu1_p : u1 rPow = gf2PowMod k f ω t := by
          rw [hPow_o, hst_lt rK hK hKO, hst_lt rF hF hFO, hst_lt rOmega hOm hOmO, ht_st]
        by_cases hp1 : gf2PowMod k f ω t = 1
        · have heq : u1 rPow = u1 rOne := by rw [hu1_p, hp1, hPow_p rOne (by omega) (by omega), hst1]
          have hd : decide (t = 0 ∨ gf2PowMod k f ω t ≠ 1) = false := decide_eq_false (by omega)
          refine ⟨updateReg r B u1 (base + 4) 0,
            LSBigStep.ifLtFalse (by rw [ht_st, hst1]; omega)
              (LSBigStep.seq hPowS (LSBigStep.ifEqTrue heq (LSBigStep.setConst (base + 4) 0 u1))),
            validRegs_updateReg hB0 hvr_u1 _ _,
            by rw [updateReg_same (by omega), Nat.zero_mod, hd]; rfl,
            fun j hj hne => by rw [updateReg_ne hne, hPow_p j (by omega) (by omega)]⟩
        · have hne : u1 rPow ≠ u1 rOne := by rw [hu1_p, hPow_p rOne (by omega) (by omega), hst1]; exact hp1
          have hd : decide (t = 0 ∨ gf2PowMod k f ω t ≠ 1) = true := decide_eq_true (Or.inr hp1)
          refine ⟨updateReg r B u1 (base + 4) 1,
            LSBigStep.ifLtFalse (by rw [ht_st, hst1]; omega)
              (LSBigStep.seq hPowS (LSBigStep.ifEqFalse hne (LSBigStep.setConst (base + 4) 1 u1))),
            validRegs_updateReg hB0 hvr_u1 _ _,
            by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2, hd]; rfl,
            fun j hj hne2 => by rw [updateReg_ne hne2, hPow_p j (by omega) (by omega)]⟩)
  refine ⟨s4,
    LSBigStep.seq (LSBigStep.copy _ _ rg)
      (LSBigStep.seq (LSBigStep.dec _ s1) (LSBigStep.seq (LSBigStep.setConst _ _ s2) hLoop)),
    ?_, ?_, fun j hj hje => by rw [hpres4 j (by omega) hje (by omega), hs3_lt j hj]⟩
  · have hdeg := ((natToGF2Poly_natDegree_eq_iff k f).mpr ⟨hf1, hf2⟩).1
    have hprimEq : (List.range (Q - 1)).all (fun t => decide (t = 0 ∨ gf2PowMod k f ω t ≠ 1)) =
        gf2IsPrimitive k f ω := by
      dsimp only [gf2IsPrimitive, Q, k, f, ω]; rw [decide_eq_true ⟨hk1, hω1, hω2⟩, Bool.true_and]
    have hω_ne : AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly ω) ≠ 0 := by
      have hf0 : f ≠ 0 := fun h => hirr.ne_zero (by dsimp only [f] at h; rw [h, natToGF2Poly_zero])
      let e := finPowEquivAdjoinRoot k f hdeg hf0
      intro hz
      have hz0 : e ⟨0, Nat.pow_pos (by decide)⟩ = 0 := by
        change AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly 0) = 0; simp
      have hmk : (⟨ω, hω2⟩ : Fin (2 ^ k)) = ⟨0, Nat.pow_pos (by decide)⟩ :=
        e.injective (hz.trans hz0.symm)
      have : ω = 0 := congrArg Fin.val hmk
      omega
    have : Fact (Irreducible (natToGF2Poly f)) := ⟨hirr⟩
    let u0 : (AdjoinRoot (natToGF2Poly f))ˣ := Units.mk0 _ hω_ne
    simp only [↓reduceIte] at ho4
    rw [ho4, hs3_p, hprimEq]; constructor
    · intro h1 u hu
      have hpt : gf2IsPrimitive k f ω = true := by
        by_contra h; simp [h] at h1
      exact (gf2IsPrimitive_eq_true_iff hk1 hdeg hirr hω1 hω2 u hu).mp hpt
    · intro hall
      rw [(gf2IsPrimitive_eq_true_iff hk1 hdeg hirr hω1 hω2 u0 rfl).mpr (hall u0 rfl)]; rfl
  · rw [ho4]; split_ifs <;> simp


/-! ## Section 8: Shared `LSStmt` Numeric & Bit-Slice Utilities -/

/-- Big-step composition across `stmtSeqList (xs ++ ys)` for nonempty statement lists. -/
theorem lsBigStep_seqList_append' {r B : Nat} {x : Word}
    (xs ys : List LSStmt) {rg₀ rg₁ rg₂ : Nat → Nat}
    (hxs : xs ≠ []) (hys : ys ≠ [])
    (h1 : LSBigStep r B x (stmtSeqList xs) rg₀ rg₁)
    (h2 : LSBigStep r B x (stmtSeqList ys) rg₁ rg₂) :
    LSBigStep r B x (stmtSeqList (xs ++ ys)) rg₀ rg₂ := by
  induction xs generalizing rg₀ with
  | nil => exact absurd rfl hxs
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases ys with
          | nil => exact absurd rfl hys
          | cons y ys' => dsimp only [stmtSeqList] at h1 ⊢; exact LSBigStep.seq h1 h2
      | cons b rest' =>
          cases ys with
          | nil => exact absurd rfl hys
          | cons y ys' =>
              dsimp only [stmtSeqList] at h1 ⊢
              cases h1 with
              | seq ha hb => exact LSBigStep.seq ha (ih (by simp) hb)

/-- `LSStmt` computing `(rg rBase) ^ (rg rExp)` into `rOut` (using `2` scratch registers at `base ..`). -/
def stmtPowReg (base rBase rExp rOut : Nat) : LSStmt :=
  stmtSeqList [.setConst rOut 1, stmtForLt base rExp (.mul rOut rOut rBase)]

/-- Generalized structural validity of `stmtPowReg`. -/
theorem stmtPowReg_valid_above {base rBase rExp rOut r minB : Nat}
    (hBa : rBase < base) (hEx : rExp < base) (hO : rOut < base)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) (hr : base + 1 ≤ r) :
    (stmtPowReg base rBase rExp rOut).valid r minB = true := by
  have hr1 : 1 ≤ r := by omega
  dsimp only [stmtPowReg]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp [LSStmt.valid]; omega
  · exact stmtForLt_valid (base := minB) (by omega) hmB (by omega) (by simp [LSStmt.valid]; omega)

/-- Big-step specification of `stmtPowReg`. -/
theorem stmtPowReg_spec {base rBase rExp rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hBa : rBase < base) (hEx : rExp < base) (hO : rOut < base)
    (hBaO : rBase ≠ rOut) (hExO : rExp ≠ rOut) (hr : base + 1 ≤ r)
    (hvr : ValidRegs B r rg) (hB2 : 2 ≤ B) (hPowAll : ∀ i ≤ rg rExp, rg rBase ^ i < B) :
    ∃ rg', LSBigStep r B x (stmtPowReg base rBase rExp rOut) rg rg' ∧
      rg' rOut = rg rBase ^ rg rExp ∧ ∀ j < base, j ≠ rOut → rg' j = rg j := by
  have hB0 : 0 < B := by omega
  let s1 := updateReg r B rg rOut 1
  have hs1_o : s1 rOut = 1 := by dsimp only [s1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
  have hs1_lt : ∀ j < base, j ≠ rOut → s1 j = rg j := fun j _ hne => updateReg_ne hne rg
  let Inv : Nat → (Nat → Nat) → Prop := fun i st => st rOut = rg rBase ^ i ∧ ∀ j < base, j ≠ rOut → st j = rg j
  obtain ⟨s2, hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := base) (rBound := rExp) (body := .mul rOut rOut rBase) (by omega) (by omega) Inv s1
    (by rw [hs1_lt rExp hEx hExO]; exact (hvr rExp).1 (by omega))
    ⟨by rw [updateReg_ne (by omega), hs1_o, Nat.pow_zero],
     fun j hj hje => by rw [updateReg_ne (by omega), hs1_lt j hj hje]⟩
    (fun i st hi hi_rg hb_rg ⟨hoS, hltS⟩ => by
      have hi_lt : i < rg rExp := by rwa [hs1_lt rExp hEx hExO] at hi
      let u := updateReg r B st rOut (st rOut * st rBase)
      have hu_o : u rOut = rg rBase ^ (i + 1) := by
        dsimp only [u]
        rw [updateReg_same (by omega), hoS, hltS rBase hBa hBaO, ← Nat.pow_succ,
          Nat.mod_eq_of_lt (hPowAll (i + 1) (by omega))]
      refine ⟨u, LSBigStep.mul rOut rOut rBase st, by dsimp only [u]; rw [updateReg_ne (by omega), hi_rg],
        by dsimp only [u]; rw [updateReg_ne (by omega), hb_rg], by rw [updateReg_ne (by omega), hu_o],
        fun j hj hje => by dsimp only [u]; rw [updateReg_ne (by omega), updateReg_ne hje, hltS j hj hje]⟩)
  rw [hs1_lt rExp hEx hExO] at hInv
  exact ⟨s2, LSBigStep.seq (LSBigStep.setConst rOut 1 rg) hLoop, hInv.1, hInv.2⟩

/-- `LSStmt` computing `if 2 ^ (rg rExp) ≤ rg rCap then 2 ^ (rg rExp) else 0` into `rOut`
without overflowing modulus `B` (provided `2 * rg rCap + 1 < B`; uses `4` scratch registers). -/
def stmtPow2LeCap (base rExp rCap rOut : Nat) : LSStmt :=
  let rI := base; let rTwo := base + 1; let rOk := base + 2; let rLim := base + 3
  stmtSeqList
    [ .setConst rOut 1, .setConst rTwo 2, .setConst rOk 1, .copy rLim rCap, .inc rLim,
      stmtForLt rI rExp
        (.ifEq rOk rTwo
          .skip
          (.seq (.mul rOut rOut rTwo)
            (.ifLt rOut rLim .skip (.seq (.setConst rOut 0) (.setConst rOk 2))))),
      .ifLt rOut rLim .skip (.setConst rOut 0) ]

/-- Generalized structural validity of `stmtPow2LeCap`. -/
theorem stmtPow2LeCap_valid_above {base rExp rCap rOut r minB : Nat}
    (hEx : rExp < base) (hCa : rCap < base) (hO : rOut < base)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) (hr : base + 4 ≤ r) :
    (stmtPow2LeCap base rExp rCap rOut).valid r minB = true := by
  have hr1 : 1 ≤ r := by omega
  dsimp only [stmtPow2LeCap]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · refine stmtForLt_valid (base := minB) (by omega) hmB (by omega) ?_
    simp [LSStmt.valid, hr1]; omega
  · simp [LSStmt.valid, hr1]; omega

/-- Big-step specification of `stmtPow2LeCap`. -/
theorem stmtPow2LeCap_spec {base rExp rCap rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hEx : rExp < base) (hCa : rCap < base) (hO : rOut < base)
    (hExO : rExp ≠ rOut) (hCaO : rCap ≠ rOut) (hr : base + 4 ≤ r)
    (hvr : ValidRegs B r rg) (hCap2 : 2 * rg rCap + 1 < B) (hB3 : 3 ≤ B) :
    ∃ rg', LSBigStep r B x (stmtPow2LeCap base rExp rCap rOut) rg rg' ∧
      rg' rOut = (if 2 ^ rg rExp ≤ rg rCap then 2 ^ rg rExp else 0) ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  let C := rg rCap; have hB0 : 0 < B := by omega
  let rI := base; let rTwo := base + 1; let rOk := base + 2; let rLim := base + 3
  let s1 := updateReg r B rg rOut 1; let s2 := updateReg r B s1 rTwo 2
  let s3 := updateReg r B s2 rOk 1; let s4 := updateReg r B s3 rLim (s3 rCap)
  let s5 := updateReg r B s4 rLim (s4 rLim + 1)
  have hs5_o : s5 rOut = 1 := by
    dsimp only [s5, s4, s3, s2, s1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs5_2 : s5 rTwo = 2 := by
    dsimp only [s5, s4, s3, s2]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs5_ok : s5 rOk = 1 := by
    dsimp only [s5, s4, s3]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs5_lim : s5 rLim = C + 1 := by
    dsimp only [s5, s4, s3, s2, s1]; rw [updateReg_same (by omega), updateReg_same (by omega),
      updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne hCaO,
      Nat.mod_eq_of_lt ((hvr rCap).1 (by omega)), Nat.mod_eq_of_lt (by omega)]
  have hs5_lt : ∀ j < base, j ≠ rOut → s5 j = rg j := fun j hj hne => by
    dsimp only [s5, s4, s3, s2, s1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne hne]
  have hPre : LSBigStep r B x
      (stmtSeqList [.setConst rOut 1, .setConst rTwo 2, .setConst rOk 1, .copy rLim rCap, .inc rLim])
      rg s5 :=
    .seq (.setConst _ _ rg) (.seq (.setConst _ _ s1) (.seq (.setConst _ _ s2) (.seq (.copy _ _ s3) (.inc rLim s4))))
  let Inv : Nat → (Nat → Nat) → Prop := fun i st => st rTwo = 2 ∧ st rLim = C + 1 ∧
    (if 2 ^ i ≤ C ∨ (i = 0 ∧ C = 0) then st rOk = 1 ∧ st rOut = 2 ^ i else st rOk = 2 ∧ st rOut = 0) ∧
    ∀ j < base, j ≠ rOut → st j = rg j
  obtain ⟨s6, hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x) (rI := rI) (rBound := rExp)
    (body := .ifEq rOk rTwo .skip
      (.seq (.mul rOut rOut rTwo) (.ifLt rOut rLim .skip (.seq (.setConst rOut 0) (.setConst rOk 2)))))
    (by omega) (by omega) Inv s5 (by rw [hs5_lt rExp hEx hExO]; exact (hvr rExp).1 (by omega))
    ⟨by rw [updateReg_ne (by omega), hs5_2], by rw [updateReg_ne (by omega), hs5_lim],
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 ^ 0 ≤ C ∨ (0 = 0 ∧ C = 0))),
          updateReg_ne (by omega), hs5_ok, updateReg_ne (by omega), hs5_o, Nat.pow_zero]; exact ⟨rfl, rfl⟩,
      fun j hj hne => by rw [updateReg_ne (by omega), hs5_lt j hj hne]⟩
    (fun i st _ hi_rg hb_rg ⟨h2S, hlimS, hstI, hltS⟩ => by
      by_cases hpow : 2 ^ i ≤ C ∨ (i = 0 ∧ C = 0)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpow)] at hstI
        have hneOk : st rOk ≠ st rTwo := by rw [hstI.1, h2S]; omega
        let u1 := updateReg r B st rOut (st rOut * st rTwo)
        have hmul_lt : 2 ^ (i + 1) < B := by
          rw [Nat.pow_succ]; rcases hpow with h | ⟨rfl, _⟩ <;> [omega; (rw [Nat.pow_zero]; omega)]
        have hu1_o : u1 rOut = 2 ^ (i + 1) := by
          dsimp only [u1]; rw [updateReg_same (by omega), hstI.2, h2S, ← Nat.pow_succ, Nat.mod_eq_of_lt hmul_lt]
        have hu1_lt : ∀ j < base, j ≠ rOut → u1 j = rg j := fun j hj hne => by
          dsimp only [u1]; rw [updateReg_ne hne, hltS j hj hne]
        by_cases hpow1 : 2 ^ (i + 1) ≤ C
        · refine ⟨u1, .ifEqFalse hneOk (.seq (.mul _ _ _ st) (.ifLtTrue (by
              change u1 rOut < u1 rLim; rw [hu1_o]
              dsimp only [u1]; rw [updateReg_ne (by omega), hlimS]; omega) (.skip u1))),
            by dsimp only [u1]; rw [updateReg_ne (by omega), hi_rg],
            by dsimp only [u1]; rw [updateReg_ne (by omega), hb_rg],
            ⟨by dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), h2S],
             by dsimp only [u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hlimS],
             by rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hpow1)), updateReg_ne (by omega),
                  show u1 rOk = 1 by dsimp only [u1]; rw [updateReg_ne (by omega), hstI.1],
                  updateReg_ne (by omega), hu1_o]; exact ⟨rfl, rfl⟩,
             fun j hj hne => by rw [updateReg_ne (by omega), hu1_lt j hj hne]⟩⟩
        · let u2 := updateReg r B u1 rOut 0; let u3 := updateReg r B u2 rOk 2
          refine ⟨u3, .ifEqFalse hneOk (.seq (.mul _ _ _ st) (.ifLtFalse (by
                change ¬ u1 rOut < u1 rLim; rw [hu1_o]
                dsimp only [u1]; rw [updateReg_ne (by omega), hlimS]; omega)
              (.seq (.setConst rOut 0 u1) (.setConst rOk 2 u2)))),
            by dsimp only [u3, u2, u1]; rw [updateReg_ne (by omega),
                updateReg_ne (by omega), updateReg_ne (by omega), hi_rg],
            by dsimp only [u3, u2, u1]; rw [updateReg_ne (by omega),
                updateReg_ne (by omega), updateReg_ne hExO, hb_rg],
            ⟨by dsimp only [u3, u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
                updateReg_ne (by omega), updateReg_ne (by omega), h2S],
             by dsimp only [u3, u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
                updateReg_ne (by omega), updateReg_ne (by omega), hlimS],
             by rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (2 ^ (i + 1) ≤ C ∨ (i + 1 = 0 ∧ C = 0)))),
                  updateReg_ne (by omega), updateReg_ne (by omega)]
                dsimp only [u3, u2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega),
                  updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]; exact ⟨rfl, rfl⟩,
             fun j hj hne => by dsimp only [u3, u2]; rw [updateReg_ne (by omega),
                updateReg_ne (by omega), updateReg_ne hne, hu1_lt j hj hne]⟩⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpow)] at hstI
        have hnot1 : ¬ (2 ^ (i + 1) ≤ C ∨ (i + 1 = 0 ∧ C = 0)) := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : i ≤ i + 1); omega
        exact ⟨st, .ifEqTrue (by rw [hstI.1, h2S]) (.skip st), hi_rg, hb_rg,
          ⟨by rw [updateReg_ne (by omega), h2S], by rw [updateReg_ne (by omega), hlimS],
           by rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), updateReg_ne (by omega),
                updateReg_ne (by omega), hstI.1, hstI.2]; exact ⟨rfl, rfl⟩,
           fun j hj hne => by rw [updateReg_ne (by omega), hltS j hj hne]⟩⟩)
  rw [hs5_lt rExp hEx hExO] at hInv; dsimp only [Inv] at hInv
  have hMk : ∀ s6', LSBigStep r B x (.ifLt rOut rLim .skip (.setConst rOut 0)) s6 s6' →
      s6' rOut = (if 2 ^ rg rExp ≤ C then 2 ^ rg rExp else 0) → (∀ j < base, j ≠ rOut → s6' j = rg j) →
      ∃ rg', LSBigStep r B x (stmtPow2LeCap base rExp rCap rOut) rg rg' ∧
        rg' rOut = (if 2 ^ rg rExp ≤ rg rCap then 2 ^ rg rExp else 0) ∧ ∀ j < base, j ≠ rOut → rg' j = rg j :=
    fun s6' hIf hO' hP' => ⟨s6', lsBigStep_seqList_append'
      [.setConst rOut 1, .setConst rTwo 2, .setConst rOk 1, .copy rLim rCap, .inc rLim]
      [stmtForLt rI rExp _, .ifLt rOut rLim .skip (.setConst rOut 0)] (by simp) (by simp) hPre (.seq hLoop hIf),
      hO', hP'⟩
  by_cases hpowE : 2 ^ rg rExp ≤ C
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hpowE))] at hInv
    exact hMk s6 (.ifLtTrue (by rw [hInv.2.2.1.2, hInv.2.1]; omega) (.skip s6))
      (by rw [hInv.2.2.1.2, ite_eq_left_of_eq_true _ _ (eq_true hpowE)]) hInv.2.2.2
  · by_cases hltL : s6 rOut < s6 rLim
    · have hs6_0 : s6 rOut = 0 := by
        by_cases hEC : rg rExp = 0 ∧ C = 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hEC))] at hInv
          rw [hInv.2.2.1.2, hInv.2.1, hEC.1, hEC.2] at hltL; omega
        · rw [ite_eq_right_of_eq_false _ _
            (eq_false (by omega : ¬ (2 ^ rg rExp ≤ C ∨ (rg rExp = 0 ∧ C = 0))))] at hInv
          exact hInv.2.2.1.2
      exact hMk s6 (.ifLtTrue hltL (.skip s6)) (by rw [hs6_0, ite_eq_right_of_eq_false _ _ (eq_false hpowE)]) hInv.2.2.2
    · exact hMk (updateReg r B s6 rOut 0) (.ifLtFalse hltL (.setConst rOut 0 s6))
        (by rw [updateReg_same (by omega), Nat.zero_mod, ite_eq_right_of_eq_false _ _ (eq_false hpowE)])
        (fun j hj hne => by rw [updateReg_ne hne, hInv.2.2.2 j hj hne])

/-- Counts maximal prefix of bits equal to `wantBit` in `w` starting at `off` up to `< lim`. -/
def countLeadingWant (wantBit : Bool) (w : Word) (off lim : Nat) : Nat :=
  if off < lim then
    if OracleCircuit.lookup w off == wantBit then
      countLeadingWant wantBit w (off + 1) lim + 1
    else 0
  else 0
termination_by lim - off

/-- Generic equivalence between `countLeadingWant` and any prefix-counting list fold. -/
theorem countLeadingWant_eq_aux (wantBit : Bool) (x : Word) (f : Word → Nat)
    (hNil : f [] = 0)
    (hCons : ∀ b tl, f (b :: tl) = if b == wantBit then f tl + 1 else 0) :
    ∀ off ≤ x.length, countLeadingWant wantBit x off x.length = f (x.drop off) := fun off _ => by
  have hAux : ∀ rem off, off + rem = x.length → countLeadingWant wantBit x off x.length = f (x.drop off) := by
    intro rem; induction rem with
    | zero => intro off _; rw [show off = x.length by omega, List.drop_length, hNil]; unfold countLeadingWant; simp
    | succ rem ih =>
        intro off _; unfold countLeadingWant
        have hol : off < x.length := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hol), List.drop_eq_getElem_cons hol, hCons]
        have hlk : OracleCircuit.lookup x off = x[off] := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hol, Option.getD_some]
        rw [hlk]; cases hx : x[off] <;> cases wantBit <;> simp [ih (off + 1) (by omega)]
  exact hAux (x.length - off) off (by omega)

/-- `countLeadingWant true x off x.length = countLeadingOnes (x.drop off)`. -/
theorem countLeadingWant_true_eq (x : Word) :
    ∀ off ≤ x.length, countLeadingWant true x off x.length = countLeadingOnes (x.drop off) :=
  countLeadingWant_eq_aux true x countLeadingOnes (by simp [countLeadingOnes]) fun b tl => by
    cases b <;> simp [countLeadingOnes]


/-- `LSStmt` counting `countLeadingWant wantBit x (rg rOff) (rg rLim)` into `rOut`
(uses `3` scratch registers at `base ..`). -/
def stmtCountLeading (wantBit : Bool) (base rOff rLim rOut : Nat) : LSStmt :=
  let rPos := base; let rRun := base + 1; let rOne := base + 2
  let stepYes := .seq (.inc rOut) (.inc rPos)
  let stepNo := .seq (.setConst rRun 0) (.copy rPos rLim)
  stmtSeqList
    [ .copy rPos rOff, .setConst rOut 0, .setConst rRun 1, .setConst rOne 1,
      .whileLt rPos rLim
        (.ifEq rRun rOne
          (.ifInput rPos (if wantBit then stepYes else stepNo) (if wantBit then stepNo else stepYes))
          (.copy rPos rLim)) ]

/-- Generalized structural validity of `stmtCountLeading`. -/
theorem stmtCountLeading_valid_above {wantBit : Bool} {base rOff rLim rOut r minB : Nat}
    (hOf : rOff < base) (hLi : rLim < base) (hO : rOut < base)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) (hr : base + 3 ≤ r) :
    (stmtCountLeading wantBit base rOff rLim rOut).valid r minB = true := by
  have hr1 : 1 ≤ r := by omega
  dsimp only [stmtCountLeading]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · cases wantBit <;> dsimp only [LSStmt.valid] <;> simp [LSStmt.valid, hr1] <;> omega

/-- Big-step specification of `stmtCountLeading`. -/
theorem stmtCountLeading_spec {wantBit : Bool} {base rOff rLim rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hOf : rOff < base) (hLi : rLim < base) (hO : rOut < base)
    (hLiO : rLim ≠ rOut) (hr : base + 3 ≤ r) (hvr : ValidRegs B r rg) (hB2 : 2 ≤ B) (hLe : rg rOff ≤ rg rLim) :
    ∃ rg', LSBigStep r B x (stmtCountLeading wantBit base rOff rLim rOut) rg rg' ∧
      rg' rOut = countLeadingWant wantBit x (rg rOff) (rg rLim) ∧ ∀ j < base, j ≠ rOut → rg' j = rg j := by
  have hB0 : 0 < B := by omega
  let rPos := base; let rRun := base + 1; let rOne := base + 2; let lim := rg rLim
  have hlimB : lim < B := (hvr rLim).1 (by omega)
  let s1 := updateReg r B rg rPos (rg rOff); let s2 := updateReg r B s1 rOut 0
  let s3 := updateReg r B s2 rRun 1; let s4 := updateReg r B s3 rOne 1
  have hs4_lt : ∀ j < base, j ≠ rOut → s4 j = rg j := fun j _ hne => by
    dsimp only [s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne hne, updateReg_ne (by omega)]
  have hPre : LSBigStep r B x
      (stmtSeqList [.copy rPos rOff, .setConst rOut 0, .setConst rRun 1, .setConst rOne 1]) rg s4 :=
    .seq (.copy _ _ rg) (.seq (.setConst _ _ s1) (.seq (.setConst _ _ s2) (.setConst _ _ s3)))
  let stepYes := LSStmt.seq (.inc rOut) (.inc rPos); let stepNo := LSStmt.seq (.setConst rRun 0) (.copy rPos rLim)
  let body := LSStmt.ifEq rRun rOne
    (.ifInput rPos (if wantBit then stepYes else stepNo) (if wantBit then stepNo else stepYes)) (.copy rPos rLim)
  have hLoop : ∀ (rem pos acc : Nat) (st : Nat → Nat),
      pos + rem = lim → pos ≤ lim → st rPos = pos → st rLim = lim → st rOut = acc →
      acc + countLeadingWant wantBit x pos lim ≤ lim → st rRun = 1 → st rOne = 1 →
      (∀ j < base, j ≠ rOut → st j = rg j) →
      ∃ rg', LSBigStep r B x (.whileLt rPos rLim body) st rg' ∧
        rg' rOut = acc + countLeadingWant wantBit x pos lim ∧ ∀ j < base, j ≠ rOut → rg' j = rg j := by
    intro rem; induction rem with
    | zero =>
        intro pos acc st _ _ hps hls hos _ _ _ hltS
        rw [show pos = lim by omega] at hps ⊢; unfold countLeadingWant; simp only [lt_irrefl, ↓reduceIte, Nat.add_zero]
        exact ⟨st, .whileDone (by rw [hps, hls]; exact lt_irrefl _), hos, hltS⟩
    | succ rem ih =>
        intro pos acc st _ hpl hps hls hos hbd hrn ho1 hltS
        have hlt : st rPos < st rLim := by rw [hps, hls]; omega
        have heqRun : st rRun = st rOne := by rw [hrn, ho1]
        have hMatchYes : ∀ b, OracleCircuit.lookup x (st rPos) = b → b = wantBit →
            LSBigStep r B x (.ifInput rPos (if wantBit then stepYes else stepNo)
                (if wantBit then stepNo else stepYes))
              st (updateReg r B (updateReg r B st rOut (st rOut + 1)) rPos
                (updateReg r B st rOut (st rOut + 1) rPos + 1)) →
            ∃ rg', LSBigStep r B x (.whileLt rPos rLim body) st rg' ∧
              rg' rOut = acc + countLeadingWant wantBit x pos lim ∧ ∀ j < base, j ≠ rOut → rg' j = rg j := by
          intro b hxk hbw hIf
          have hcw : countLeadingWant wantBit x pos lim =
              countLeadingWant wantBit x (pos + 1) lim + 1 := by
            conv_lhs => unfold countLeadingWant
            split_ifs with h1 h2
            · rfl
            · exact absurd (by rw [← hps, hxk, hbw, beq_self_eq_true]) h2
            · omega
          rw [hcw] at hbd
          let u1 := updateReg r B st rOut (st rOut + 1); let u2 := updateReg r B u1 rPos (u1 rPos + 1)
          have hu1_o : u1 rOut = acc + 1 := by
            dsimp only [u1]; rw [updateReg_same (by omega), hos, Nat.mod_eq_of_lt (by omega)]
          have hu1_p : u1 rPos = pos := by dsimp only [u1]; rw [updateReg_ne (by omega), hps]
          obtain ⟨rg', hRest, hoR, hltR⟩ := ih (pos + 1) (acc + 1) u2 (by omega) (by omega)
            (by dsimp only [u2]; rw [updateReg_same (by omega), hu1_p, Nat.mod_eq_of_lt (by omega)])
            (by dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hls])
            (by dsimp only [u2]; rw [updateReg_ne (by omega), hu1_o]) (by omega)
            (by dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hrn])
            (by dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), ho1])
            (fun j hj hne => by dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne hne, hltS j hj hne])
          exact ⟨rg', .whileStep hlt (.ifEqTrue heqRun hIf) hRest, by rw [hoR, hcw]; omega, hltR⟩
        have hMatchNo : ∀ b, OracleCircuit.lookup x (st rPos) = b → b ≠ wantBit →
            LSBigStep r B x (.ifInput rPos (if wantBit then stepYes else stepNo)
                (if wantBit then stepNo else stepYes))
              st (updateReg r B (updateReg r B st rRun 0) rPos (updateReg r B st rRun 0 rLim)) →
            ∃ rg', LSBigStep r B x (.whileLt rPos rLim body) st rg' ∧
              rg' rOut = acc + countLeadingWant wantBit x pos lim ∧ ∀ j < base, j ≠ rOut → rg' j = rg j := by
          intro b hxk hne hIf
          have hcw : countLeadingWant wantBit x pos lim = 0 := by
            conv_lhs => unfold countLeadingWant
            split_ifs with h1 h2
            · rw [← hps, hxk, beq_iff_eq] at h2; exact absurd h2 hne
            · rfl
            · rfl
          let u1 := updateReg r B st rRun 0; let u2 := updateReg r B u1 rPos (u1 rLim)
          have hu2_p : u2 rPos = u2 rLim := by
            dsimp only [u2, u1]; rw [updateReg_ne (by omega : rLim ≠ rPos), updateReg_same (by omega),
              updateReg_ne (by omega : rLim ≠ rRun), hls, Nat.mod_eq_of_lt hlimB]
          exact ⟨u2, .whileStep hlt (.ifEqTrue heqRun hIf)
              (.whileDone (by change ¬ u2 rPos < u2 rLim; rw [hu2_p]; exact lt_irrefl _)),
            by dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hos, hcw, Nat.add_zero],
            fun j hj hne' => by
              dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hltS j hj hne']⟩
        cases hxk : OracleCircuit.lookup x (st rPos) <;> cases hw : wantBit
        · subst hw
          exact hMatchYes false hxk rfl (.ifInputFalse hxk (.seq (.inc rOut st) (.inc rPos _)))
        · subst hw
          exact hMatchNo false hxk Bool.false_ne_true
            (.ifInputFalse hxk (.seq (.setConst rRun 0 st) (.copy rPos rLim _)))
        · subst hw
          exact hMatchNo true hxk (by decide)
            (.ifInputTrue hxk (.seq (.setConst rRun 0 st) (.copy rPos rLim _)))
        · subst hw
          exact hMatchYes true hxk rfl (.ifInputTrue hxk (.seq (.inc rOut st) (.inc rPos _)))
  have hcw_le : countLeadingWant wantBit x (rg rOff) lim ≤ lim - rg rOff := by
    have hAux : ∀ rem pos, pos + rem = lim → pos ≤ lim → countLeadingWant wantBit x pos lim ≤ rem := by
      intro rem; induction rem with
      | zero => intro pos _ _; rw [show pos = lim by omega]; unfold countLeadingWant; simp
      | succ rem ih =>
          intro pos _ _; unfold countLeadingWant; split_ifs
          all_goals (try have := ih (pos + 1) (by omega) (by omega))
          all_goals omega
    exact hAux (lim - rg rOff) (rg rOff) (by omega) hLe
  obtain ⟨rg', hLoopS, hoR, hltR⟩ := hLoop (lim - rg rOff) (rg rOff) 0 s4 (by omega) hLe
    (by dsimp only [s4, s3, s2, s1]
        rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
          updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr rOff).1 (by omega))])
    (hs4_lt rLim hLi hLiO)
    (by dsimp only [s4, s3, s2]
        rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod])
    (by omega) (by dsimp only [s4, s3]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt hB2])
    (by dsimp only [s4]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]) hs4_lt
  exact ⟨rg', lsBigStep_seqList_append' [.copy rPos rOff, .setConst rOut 0, .setConst rRun 1, .setConst rOne 1]
      [.whileLt rPos rLim body] (by simp) (by simp) hPre hLoopS, by rw [hoR, Nat.zero_add], hltR⟩

/-- `LSStmt` decoding `rg rLen` bits starting at `rg rOff` (LSB first) into `rOut`
matching `bitsToNat ((x.drop (rg rOff)).take (rg rLen))` (uses `5` scratch registers). -/
def stmtBitsToNat (base rOff rLen rOut : Nat) : LSStmt :=
  let rI := base; let rPow := base + 1; let rPos := base + 2; let rTwo := base + 3
  let rTmp := base + 4
  stmtSeqList
    [ .setConst rOut 0, .setConst rPow 1, .copy rPos rOff, .setConst rTwo 2,
      stmtForLt rI rLen
        (stmtSeqList
          [ .ifInput rPos (.add rOut rOut rPow) .skip,
            .mul rTmp rPow rTwo,
            .copy rPow rTmp,
            .inc rPos ]) ]

/-- Generalized structural validity of `stmtBitsToNat`. -/
theorem stmtBitsToNat_valid_above {base rOff rLen rOut r minB : Nat}
    (hOf : rOff < base) (hLn : rLen < base) (hO : rOut < base)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) (hr : base + 5 ≤ r) :
    (stmtBitsToNat base rOff rLen rOut).valid r minB = true := by
  have hr1 : 1 ≤ r := by omega
  dsimp only [stmtBitsToNat]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · refine stmtForLt_valid (base := minB) (by omega) hmB (by omega) ?_
    refine stmtSeqList_valid _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl <;> simp [LSStmt.valid, hr1] <;> omega

private theorem bitsToNat_take_succ (w : Word) (off i : Nat) :
    bitsToNat ((w.drop off).take (i + 1)) =
      bitsToNat ((w.drop off).take i) +
        (if OracleCircuit.lookup w (off + i) then 2 ^ i else 0) := by
  by_cases hi : off + i < w.length
  · have hi_d : i < (w.drop off).length := by rw [List.length_drop]; omega
    rw [List.take_succ_eq_append_getElem hi_d]
    have haux : ∀ u : Word, ∀ b : Bool,
        bitsToNat (u ++ [b]) = bitsToNat u + (if b then 2 ^ u.length else 0) := by
      intro u; induction u with
      | nil => intro b; cases b <;> simp [bitsToNat]
      | cons a tl ih =>
          intro b; rw [List.cons_append]; dsimp only [bitsToNat]
          rw [ih b, List.length_cons, Nat.pow_succ]; cases a <;> cases b <;> simp <;> ring
    rw [haux, List.length_take, min_eq_left (Nat.le_of_lt hi_d), List.getElem_drop]
    have hlk : OracleCircuit.lookup w (off + i) = w[off + i] := by
      dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hlk]
  · have hge : (w.drop off).length ≤ i := by rw [List.length_drop]; omega
    have hlk : OracleCircuit.lookup w (off + i) = false := by
      dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_none (by omega), Option.getD_none]
    rw [List.take_of_length_le hge, List.take_of_length_le (Nat.le_succ_of_le hge), hlk]
    simp

private theorem bitsToNat_lt_pow' : ∀ u : Word, bitsToNat u < 2 ^ u.length
  | [] => by simp [bitsToNat]
  | b :: tl => by
      have ih := bitsToNat_lt_pow' tl
      dsimp only [bitsToNat]; rw [List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Big-step specification of `stmtBitsToNat`. -/
theorem stmtBitsToNat_spec {base rOff rLen rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hOf : rOff < base) (hLn : rLen < base) (hO : rOut < base)
    (hOfO : rOff ≠ rOut) (hLnO : rLen ≠ rOut) (hr : base + 5 ≤ r)
    (hvr : ValidRegs B r rg) (hB3 : 3 ≤ B) (hPosB : rg rOff + rg rLen < B) (hPowB : 2 ^ (rg rLen) ≤ B) :
    ∃ rg', LSBigStep r B x (stmtBitsToNat base rOff rLen rOut) rg rg' ∧
      rg' rOut = bitsToNat ((x.drop (rg rOff)).take (rg rLen)) ∧ ∀ j < base, j ≠ rOut → rg' j = rg j := by
  have hB0 : 0 < B := by omega
  let rI := base; let rPow := base + 1; let rPos := base + 2; let rTwo := base + 3; let rTmp := base + 4
  let s1 := updateReg r B rg rOut 0; let s2 := updateReg r B s1 rPow 1
  let s3 := updateReg r B s2 rPos (s2 rOff); let s4 := updateReg r B s3 rTwo 2
  have hs4_lt : ∀ j < base, j ≠ rOut → s4 j = rg j := fun j _ hne => by
    dsimp only [s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne hne]
  have hs4_o : s4 rOut = 0 := by
    dsimp only [s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_same (by omega), Nat.zero_mod]
  have hs4_pw : s4 rPow = 1 := by
    dsimp only [s4, s3, s2]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs4_ps : s4 rPos = rg rOff := by
    dsimp only [s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_same (by omega), updateReg_ne (by omega),
      updateReg_ne hOfO, Nat.mod_eq_of_lt ((hvr rOff).1 (by omega))]
  have hs4_2 : s4 rTwo = 2 := by dsimp only [s4]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
  have hPre : LSBigStep r B x
      (stmtSeqList [.setConst rOut 0, .setConst rPow 1, .copy rPos rOff, .setConst rTwo 2]) rg s4 :=
    .seq (.setConst _ _ rg) (.seq (.setConst _ _ s1) (.seq (.copy _ _ s2) (.setConst _ _ s3)))
  let Inv : Nat → (Nat → Nat) → Prop := fun i st => st rOut = bitsToNat ((x.drop (rg rOff)).take i) ∧
    st rPow = (2 ^ i) % B ∧ st rPos = rg rOff + i ∧ st rTwo = 2 ∧ ∀ j < base, j ≠ rOut → st j = rg j
  obtain ⟨s5, hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x) (rI := rI) (rBound := rLen)
    (body := stmtSeqList [.ifInput rPos (.add rOut rOut rPow) .skip, .mul rTmp rPow rTwo, .copy rPow rTmp, .inc rPos])
    (by omega) (by omega) Inv s4 (by rw [hs4_lt rLen hLn hLnO]; exact (hvr rLen).1 (by omega))
    ⟨by rw [updateReg_ne (by omega), hs4_o]; simp [bitsToNat],
     by rw [updateReg_ne (by omega), hs4_pw, Nat.pow_zero, Nat.mod_eq_of_lt (by omega)],
     by rw [updateReg_ne (by omega), hs4_ps, Nat.add_zero],
     by rw [updateReg_ne (by omega), hs4_2], fun j hj hne => by rw [updateReg_ne (by omega), hs4_lt j hj hne]⟩
    (fun i st hi hi_rg hb_rg ⟨hoS, hpwS, hpsS, h2S, hltS⟩ => by
      have hi_lt : i < rg rLen := by rwa [hs4_lt rLen hLn hLnO] at hi
      have hpw_eq : st rPow = 2 ^ i := by
        rw [hpwS, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hi_lt) hPowB)]
      have hacc1_lt : bitsToNat ((x.drop (rg rOff)).take (i + 1)) < B := by
        have := bitsToNat_lt_pow' ((x.drop (rg rOff)).take (i + 1))
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (List.length_take_le (i + 1) (x.drop (rg rOff)))
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : i + 1 ≤ rg rLen); omega
      obtain ⟨u1, hS1, ho1, hpw1, hps1, h21, hlt1, hi1, hl1⟩ :
          ∃ u1, LSBigStep r B x (.ifInput rPos (.add rOut rOut rPow) .skip) st u1 ∧
            u1 rOut = bitsToNat ((x.drop (rg rOff)).take (i + 1)) ∧ u1 rPow = 2 ^ i ∧ u1 rPos = rg rOff + i ∧
            u1 rTwo = 2 ∧ (∀ j < base, j ≠ rOut → u1 j = rg j) ∧ u1 rI = st rI ∧ u1 rLen = st rLen := by
        cases hlk : OracleCircuit.lookup x (st rPos)
        · exact ⟨st, .ifInputFalse hlk (.skip st),
            by rw [hoS, bitsToNat_take_succ, ← hpsS, hlk]; simp, hpw_eq, hpsS, h2S, hltS, rfl, rfl⟩
        · let u1 := updateReg r B st rOut (st rOut + st rPow)
          refine ⟨u1, .ifInputTrue hlk (.add _ _ _ st), ?_,
            by dsimp only [u1]; rw [updateReg_ne (by omega), hpw_eq],
            by dsimp only [u1]; rw [updateReg_ne (by omega), hpsS],
            by dsimp only [u1]; rw [updateReg_ne (by omega), h2S],
            fun j hj hne => by dsimp only [u1]; rw [updateReg_ne hne, hltS j hj hne],
            by dsimp only [u1]; rw [updateReg_ne (by omega)], by dsimp only [u1]; rw [updateReg_ne (by omega)]⟩
          dsimp only [u1]; rw [updateReg_same (by omega), hoS, hpw_eq, bitsToNat_take_succ, ← hpsS, hlk]
          simp only [↓reduceIte]; exact Nat.mod_eq_of_lt (by simpa [bitsToNat_take_succ, ← hpsS, hlk] using hacc1_lt)
      let u2 := updateReg r B u1 rTmp (u1 rPow * u1 rTwo)
      let u3 := updateReg r B u2 rPow (u2 rTmp); let u4 := updateReg r B u3 rPos (u3 rPos + 1)
      have hu2_tmp : u2 rTmp = (2 ^ (i + 1)) % B := by
        dsimp only [u2]; rw [updateReg_same (by omega), hpw1, h21, ← Nat.pow_succ]
      have hu3_pw : u3 rPow = (2 ^ (i + 1)) % B := by
        dsimp only [u3]; rw [updateReg_same (by omega), hu2_tmp, Nat.mod_mod]
      have hu4_ps : u4 rPos = rg rOff + (i + 1) := by
        dsimp only [u4, u3, u2]; rw [updateReg_same (by omega), updateReg_ne (by omega),
          updateReg_ne (by omega), hps1, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
      have hu4_eq1 : ∀ j, j ≠ rPos → j ≠ rPow → j ≠ rTmp → u4 j = u1 j := fun j ha hb hc => by
        dsimp only [u4, u3, u2]; rw [updateReg_ne ha, updateReg_ne hb, updateReg_ne hc]
      exact ⟨u4, .seq hS1 (.seq (.mul _ _ _ u1) (.seq (.copy _ _ u2) (.inc _ u3))),
        by rw [hu4_eq1 rI (by omega) (by omega) (by omega), hi1, hi_rg],
        by rw [hu4_eq1 rLen (by omega) (by omega) (by omega), hl1, hb_rg],
        ⟨by rw [updateReg_ne (by omega), hu4_eq1 rOut (by omega) (by omega) (by omega), ho1],
         by rw [updateReg_ne (by omega)]; dsimp only [u4]; rw [updateReg_ne (by omega), hu3_pw],
         by rw [updateReg_ne (by omega), hu4_ps],
         by rw [updateReg_ne (by omega), hu4_eq1 rTwo (by omega) (by omega) (by omega), h21],
         fun j hj hne => by rw [updateReg_ne (by omega), hu4_eq1 j (by omega) (by omega) (by omega), hlt1 j hj hne]⟩⟩)
  rw [hs4_lt rLen hLn hLnO] at hInv
  exact ⟨s5, lsBigStep_seqList_append' [.setConst rOut 0, .setConst rPow 1, .copy rPos rOff, .setConst rTwo 2]
      [stmtForLt rI rLen _] (by simp) (by simp) hPre hLoop, hInv.1, hInv.2.2.2.2⟩


/-- `LSStmt` copying `k` contiguous registers `src .. src + k - 1` into `dst .. dst + k - 1`. -/
def stmtCopyBlock (dst src : Nat) : Nat → LSStmt
  | 0 => .skip
  | k + 1 => .seq (.copy dst src) (stmtCopyBlock (dst + 1) (src + 1) k)

/-- Generalized structural validity of `stmtCopyBlock`. -/
theorem stmtCopyBlock_valid_above {r minB : Nat} :
    ∀ k dst src, dst + k ≤ r → src + k ≤ r → minB ≤ dst →
      (stmtCopyBlock dst src k).valid r minB = true
  | 0, _, _, _, _, _ => rfl
  | k + 1, dst, src, hd, hs, hm => by
      dsimp only [stmtCopyBlock, LSStmt.valid]
      rw [stmtCopyBlock_valid_above k (dst + 1) (src + 1) (by omega) (by omega) (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]; omega

/-- Big-step specification of `stmtCopyBlock` when `dst ..` and `src ..` are disjoint. -/
theorem stmtCopyBlock_spec {r B : Nat} {x : Word} (hB : 0 < B) :
    ∀ k dst src (rg : Nat → Nat),
      dst + k ≤ r → src + k ≤ r → (src + k ≤ dst ∨ dst + k ≤ src) → ValidRegs B r rg →
      ∃ rg', LSBigStep r B x (stmtCopyBlock dst src k) rg rg' ∧
        (∀ i < k, rg' (dst + i) = rg (src + i)) ∧
        ∀ j, (j < dst ∨ dst + k ≤ j) → rg' j = rg j
  | 0, _, _, rg, _, _, _, _ =>
      ⟨rg, LSBigStep.skip rg, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | k + 1, dst, src, rg, hd, hs, hsep, hvr => by
      let s1 := updateReg r B rg dst (rg src)
      have hs1_d : s1 dst = rg src := by
        dsimp only [s1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr src).1 (by omega))]
      have hs1_ne : ∀ j, j ≠ dst → s1 j = rg j := fun j hj => updateReg_ne hj rg
      obtain ⟨rg', hrest, hcp, hpres⟩ := stmtCopyBlock_spec hB k (dst + 1) (src + 1) s1
        (by omega) (by omega) (by omega) (validRegs_updateReg hB hvr _ _)
      refine ⟨rg', LSBigStep.seq (LSBigStep.copy dst src rg) hrest, fun i hi => ?_, fun j hj => ?_⟩
      · cases i with
        | zero =>
            rw [Nat.add_zero, hpres dst (Or.inl (by omega)), hs1_d, Nat.add_zero]
        | succ i' =>
            simpa only [show dst + (i' + 1) = dst + 1 + i' by omega,
              show src + (i' + 1) = src + 1 + i' by omega] using
              (hcp i' (by omega)).trans (hs1_ne (src + 1 + i') (by omega))
      · rcases hj with hlt | hge
        · rw [hpres j (Or.inl (by omega)), hs1_ne j (by omega)]
        · rw [hpres j (Or.inr (by omega)), hs1_ne j (by omega)]


/-- `LSStmt` computing `x.length - rg rOff` into `rOut` using loop register `rI`. -/
def stmtSubLenFrom (rI rOff rOut : Nat) : LSStmt :=
  .seq (.setLen rOut) (stmtForLt rI rOff (.dec rOut))

/-- Generalized structural validity of `stmtSubLenFrom`. -/
theorem stmtSubLenFrom_valid_above {r minB rI rOff rOut : Nat}
    (h1 : rI < r) (h2 : rOff < r) (h3 : rOut < r)
    (hm1 : minB ≤ rI) (hm3 : minB ≤ rOut) :
    (stmtSubLenFrom rI rOff rOut).valid r minB = true := by
  dsimp only [stmtSubLenFrom, LSStmt.valid]
  rw [stmtForLt_valid (base := minB) h1 hm1 h2 (by simp [LSStmt.valid]; omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]; omega

/-- Big-step specification of `stmtSubLenFrom`. -/
theorem stmtSubLenFrom_spec {r B rI rOff rOut : Nat} {x : Word} {rg : Nat → Nat}
    (h1 : rI < r) (h2 : rOff < r) (h3 : rOut < r) (h12 : rI ≠ rOff) (h13 : rI ≠ rOut) (h23 : rOff ≠ rOut)
    (hvr : ValidRegs B r rg) (hXB : x.length < B) (hle : rg rOff ≤ x.length) :
    ∃ rg', LSBigStep r B x (stmtSubLenFrom rI rOff rOut) rg rg' ∧
      rg' rOut = x.length - rg rOff ∧ ∀ j, j ≠ rI → j ≠ rOut → rg' j = rg j := by
  let s1 := updateReg r B rg rOut x.length
  have hs1_o : s1 rOut = x.length := by dsimp only [s1]; rw [updateReg_same h3, Nat.mod_eq_of_lt hXB]
  have hs1_off : s1 rOff = rg rOff := by dsimp only [s1]; rw [updateReg_ne h23]
  obtain ⟨rg', hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := rI) (rBound := rOff) (body := .dec rOut) h1 h12
    (fun t st => st rOut = x.length - t ∧ ∀ j, j ≠ rI → j ≠ rOut → st j = rg j) s1
    (by rw [hs1_off]; exact (hvr rOff).1 h2)
    ⟨by rw [updateReg_ne h13.symm, hs1_o, Nat.sub_zero],
      fun j hj1 hj2 => by dsimp only [s1]; rw [updateReg_ne hj1, updateReg_ne hj2]⟩
    (fun t st ht hi hb ⟨hoS, hltS⟩ => by
      have htx : t < rg rOff := by rwa [hs1_off] at ht
      let u := updateReg r B st rOut (st rOut - 1)
      refine ⟨u, LSBigStep.dec rOut st, by dsimp only [u]; rw [updateReg_ne h13, hi],
        by dsimp only [u]; rw [updateReg_ne h23, hb],
        ⟨by dsimp only [u]; rw [updateReg_ne h13.symm, updateReg_same h3, hoS,
            Nat.mod_eq_of_lt (by omega), show x.length - t - 1 = x.length - (t + 1) by omega],
          fun j hj1 hj2 => by dsimp only [u]; rw [updateReg_ne hj1, updateReg_ne hj2, hltS j hj1 hj2]⟩⟩)
  rw [hs1_off] at hInv
  exact ⟨rg', LSBigStep.seq (LSBigStep.setLen _ _) hLoop, hInv.1, hInv.2⟩


end PNP.CaiSivakumarSparse
