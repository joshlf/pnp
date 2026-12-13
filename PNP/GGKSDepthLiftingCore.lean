/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.BracketFormulaCore
import PNP.GGKSResolutionLifting
import PNP.MonotoneCircuitFromResolutionLB

/-!
# Bracket Bisection Refutation (`Theorem 3`), Depth-Preserving GGKS Lifting, & Compilers (`GMRS25`)

This module formalizes the upper-bound refutation (`Theorem 3`) and depth-preserving monotone
lifting / composition pipeline from Göös, Maystre, Risse, & Sokolov
(*Supercritical Tradeoffs for Monotone Circuits*, STOC 2025, `arXiv:2411.14268v1`,
`https://doi.org/10.1145/3717823.3718229`):

1. **Section 1 — `Theorem 3` (`brCNF_width_upper_bound`):**
   - Implements the `O(log n)`-memory bisection refutation over `wideBrCNF n` via `widthTreeResolveAt`
     and an explicit base-`B` well-founded DAG memoizer over `NonTautological` clauses of
     index-width `O(log n)` and size `n^{O(log n)}`, compiled via `wideToNarrow_dagRes`
     (`Proposition 5`) into `DAGResProof (brCNF n)` of width `O(log n)` and size `n^{O(log n)}`.
2. **Section 2 — Monotone Circuit Depth & `RectDAG.depth` Preservation:**
   - Defines computable `MonotoneCircuit.depth` and `RectDAG.depth`, proving `D.depth ≤ C.depth + 1`
     for `monotoneCircuit_to_rectDAG_sep` and `depth` invariance under `RectDAG.mapRelation`.
3. **Section 3 — Depth-Preserving GGKS Lifting (`ggks_rectDAG_width_and_depth_simulation`, `[GMRS25-E4]`):**
   - Re-derives the `GGKSResolutionLifting` width simulation (untouched) on top of its public `aliceCarve_spec`,
     `bobCleanup_spec`, `cleanupAt`, `extraChildCoords`, and `root_aliceCarve_single` API with a depth-tracked
     derivability calculus (`Der`, `der_tree`), proving `π.width ≤ 3 * d` and
     `π.depth ≤ (2 * d + 2) * (D.depth + 2)` for every `RectDAG` `D` with `4 * D.size ≤ M ^ d`.
4. **Section 4 — Direct `C_0` Monotone Compiler & `Claim 20` Composed Resolution Compiler (`[GMRS25-0BB]`):**
   - Compiles any `Π_0 : DAGResProof F` bottom-up into a well-formed `MonotoneCircuit` `C_0` of size
     `≤ 2 * Π_0.size * m ^ (Π_0.width + 1)` separating `aliceEnc` from `bobEnc`
     (`exists_resProof_monotoneCircuit`, `resProofToMonotoneCircuit`), and into a refutation of the composed
     formula `composedIndCNF F t` (`F ∘ Ind_t^N`) of size `≤ Π_0.size * (t ^ Π_0.width * (2 * t + 2)) + 1`
     (`Claim 20`, `resProof_to_composedIndCNF`).

All results depend only on the axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace PNP.GGKSDepthLiftingCore

open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.TreeCPDensityCore
open PNP.BracketFormulaCore
open PNP.RectangleDAGCore
open PNP.BoundedDepthFregeAndInterpolation
open PNP.GGKSResolutionLifting
open PNP.MonotoneCircuitFromResolutionLB

/-! ## Section 1: `Theorem 3` (`O(log n)`-Width, `n^{O(log n)}`-Size `DAGRes` Upper Bound) -/

/-- Partial bit clause on `Fin (symBits n)` bits `acc` at position `i` forbidding `bits`. -/
def symClauseBits {n : Nat} (i : Fin n) (bits : Fin (symBits n) → Bool)
    (acc : List (Fin (symBits n))) : Clause (wideNumVars n) :=
  acc.map fun k => ⟨wideVar i k, !(bits k)⟩

/-- Full bit clause at position `i` forbidding symbol `σ : BracketSym n`. -/
def symClause {n : Nat} (i : Fin n) (σ : BracketSym n) : Clause (wideNumVars n) :=
  symClauseBits i (encBit σ) (List.finRange (symBits n))
private theorem mem_symClauseBits_iff {n : Nat} (i : Fin n) (bits : Fin (symBits n) → Bool)
    (acc : List (Fin (symBits n))) (l : Lit (wideNumVars n)) :
    l ∈ symClauseBits i bits acc ↔ ∃ k ∈ acc, l = ⟨wideVar i k, !(bits k)⟩ := by
  dsimp only [symClauseBits]; rw [List.mem_map]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩
private theorem symClauseBits_idx {n : Nat} (i : Fin n) (bits : Fin (symBits n) → Bool)
    (acc : List (Fin (symBits n))) {l : Lit (wideNumVars n)}
    (hl : l ∈ symClauseBits i bits acc) : wideVarIdx l.var = i := by
  obtain ⟨k, _, rfl⟩ := (mem_symClauseBits_iff i bits acc l).mp hl; exact wideVarIdx_wideVar i k
private theorem nonTautological_base_symClauseBits {n : Nat} (i : Fin n)
    (bits : Fin (symBits n) → Bool) (acc : List (Fin (symBits n)))
    (base : Clause (wideNumVars n)) (hbase_nt : ClauseNonTautological base)
    (hbase_av : ∀ l ∈ base, wideVarIdx l.var ≠ i) :
    ClauseNonTautological (base ++ symClauseBits i bits acc) := fun v ⟨ht, hf⟩ => by
  rcases List.mem_append.mp ht with ht1 | ht2 <;> rcases List.mem_append.mp hf with hf1 | hf2
  · exact hbase_nt v ⟨ht1, hf1⟩
  · exact hbase_av _ ht1 (by have h := symClauseBits_idx i bits acc hf2; exact h)
  · exact hbase_av _ hf1 (by have h := symClauseBits_idx i bits acc ht2; exact h)
  · obtain ⟨k₁, _, h1⟩ := (mem_symClauseBits_iff i bits acc _).mp ht2
    obtain ⟨k₂, _, h2⟩ := (mem_symClauseBits_iff i bits acc _).mp hf2
    obtain ⟨_, rfl⟩ := wideVar_inj (by
      have h1v := congrArg Lit.var h1; have h2v := congrArg Lit.var h2; dsimp at h1v h2v; exact h1v.symm.trans h2v)
    have hs1 := congrArg Lit.sign h1; have hs2 := congrArg Lit.sign h2; dsimp at hs1 hs2
    cases hbk : bits k₁ <;> simp [hbk] at hs1 hs2
private theorem singleMask_toClause_sub_symClauseBits {n : Nat} (i : Fin n) (m : SingleMask n)
    (bits : Fin (symBits n) → Bool) (hf : m.evalBits bits = false) :
    ∀ l ∈ m.toClause i, l ∈ symClauseBits i bits (List.finRange (symBits n)) := fun l hl => by
  obtain ⟨k, hvar, hbit⟩ := (mem_singleMask_toClause_iff i m l).mp hl
  have hk_not : ¬ ((Nat.testBit m.pos.val k.val && bits k) ||
      (Nat.testBit m.neg.val k.val && !bits k)) = true := fun htrue => by
    have hev : m.evalBits bits = true := List.any_eq_true.mpr ⟨k, List.mem_finRange k, htrue⟩; rw [hev] at hf; cases hf
  refine (mem_symClauseBits_iff i bits (List.finRange (symBits n)) l).mpr ⟨k, List.mem_finRange k, ?_⟩
  rcases l with ⟨v, (_ | _)⟩ <;> dsimp only at hvar hbit <;> subst hvar
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbit; cases hb : bits k with
    | false => exact False.elim (hk_not (by simp [hbit, hb]))
    | true => simp
  · simp only [↓reduceIte] at hbit; cases hb : bits k with
    | false => simp
    | true => exact False.elim (hk_not (by simp [hbit, hb]))
private theorem wideAxioms_parts_maskOfPattern {n : Nat} (ax : WideAxiom n) (hax : ax ∈ wideAxioms n) :
    ∀ p ∈ ax.parts, ∃ pat : Fin (symBits n) → Option Bool, p.2 = maskOfPattern n pat := fun p hp => by
  have singleMem : ∀ {q : Fin n × SingleMask n} (pat : Fin (symBits n) → Option Bool),
      p ∈ [q] → q.2 = maskOfPattern n pat → ∃ pat', p.2 = maskOfPattern n pat' := fun pat hp' hq => by
    obtain rfl := List.mem_singleton.mp hp'; exact ⟨pat, hq⟩
  have pairMem : ∀ {q₁ q₂ : Fin n × SingleMask n} (p₁ p₂ : Fin (symBits n) → Option Bool),
      p ∈ [q₁, q₂] → q₁.2 = maskOfPattern n p₁ → q₂.2 = maskOfPattern n p₂ → ∃ pat', p.2 = maskOfPattern n pat' :=
    fun p₁ p₂ hp' h1 h2 => (List.mem_cons.mp hp').elim (fun e => e ▸ ⟨p₁, h1⟩) (fun hm => singleMem p₂ hm h2)
  dsimp only [wideAxioms] at hax; simp only [List.mem_append] at hax
  rcases hax with ((((((h | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact singleMem _ hp rfl
  · cases n with | zero => simp [invalidPtrAxioms] at h | succ _ =>
      obtain ⟨_, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨_, _, hb⟩ := List.mem_filterMap.mp hi
      split_ifs at hb; rw [← Option.some.inj hb] at hp; exact singleMem _ hp rfl
  · cases n with | zero => simp [a1Axioms] at h | succ _ =>
      rcases List.mem_append.mp h with h1 | h2 <;>
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by assumption) <;> exact singleMem _ hp rfl
  · obtain ⟨_, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; exact singleMem _ hp rfl
  · obtain ⟨_, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨_, _, hj⟩ := List.mem_flatMap.mp hi
    split_ifs at hj; cases hj; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hj; exact pairMem _ _ hp rfl rfl
  · obtain ⟨_, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨_, _, hj⟩ := List.mem_flatMap.mp hi
    split_ifs at hj; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hj; exact pairMem _ _ hp rfl rfl; cases hj
  · obtain ⟨_, _, hi⟩ := List.mem_flatMap.mp h; obtain ⟨_, _, hi'⟩ := List.mem_flatMap.mp hi
    obtain ⟨_, _, hj⟩ := List.mem_flatMap.mp hi'; obtain ⟨_, _, hj'⟩ := List.mem_filterMap.mp hj
    split_ifs at hj'; rw [← Option.some.inj hj'] at hp; rcases List.mem_cons.mp hp with rfl | hp; exact ⟨_, rfl⟩
    rcases List.mem_cons.mp hp with rfl | hp; exact ⟨_, rfl⟩; exact pairMem _ _ hp rfl rfl
  · obtain ⟨_, _, hi⟩ := List.mem_flatMap.mp h; split_ifs at hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; exact pairMem _ _ hp rfl rfl; cases hi
private theorem wideAxioms_nonTautological {n : Nat} (ax : WideAxiom n) (hax : ax ∈ wideAxioms n) :
    ClauseNonTautological ax.toClause := fun v ⟨ht, hf⟩ => by
  dsimp only [WideAxiom.toClause] at ht hf
  obtain ⟨p₁, hp₁, hl₁⟩ := List.mem_flatMap.mp ht; obtain ⟨p₂, hp₂, hl₂⟩ := List.mem_flatMap.mp hf
  obtain ⟨k₁, hv₁, hb₁⟩ := (mem_singleMask_toClause_iff p₁.1 p₁.2 _).mp hl₁
  obtain ⟨k₂, hv₂, hb₂⟩ := (mem_singleMask_toClause_iff p₂.1 p₂.2 _).mp hl₂
  dsimp only at hv₁ hv₂ hb₁ hb₂; obtain ⟨hp_fst, rfl⟩ := wideVar_inj (hv₁.symm.trans hv₂); have hp_eq : p₁ = p₂ := by
    obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp hp₁; obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp hp₂
    have hi_eq : i₁ = i₂ := by
      let fs := ax.parts.map Prod.fst; have hnd := List.nodup_iff_getElem?_ne_getElem?.mp ax.nodup_idx
      by_contra hne; have hi1 : i₁ < fs.length := by simpa [fs] using hi₁
      have hi2 : i₂ < fs.length := (by simpa [fs] using hi₂); have hsame : fs[i₁]? = fs[i₂]? := by
        dsimp only [fs]; rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂, hget₁, hget₂, Option.map_some, Option.map_some, hp_fst]
      exact (Nat.lt_or_gt_of_ne hne).elim (fun h => absurd hsame (hnd i₁ i₂ h hi2))
        (fun h => absurd hsame.symm (hnd i₂ i₁ h hi1))
    subst hi_eq; rw [← hget₁, hget₂]
  subst hp_eq; obtain ⟨pat, hpat⟩ := wideAxioms_parts_maskOfPattern ax hax p₁ hp₁
  simp only [↓reduceIte, Bool.false_eq_true] at hb₁ hb₂; rw [hpat] at hb₁ hb₂
  rw [(maskOfPattern_bits pat k₁).1] at hb₁; rw [(maskOfPattern_bits pat k₁).2] at hb₂
  cases hp : pat k₁ with | none => simp [hp] at hb₁ | some bv => cases bv <;> simp [hp] at hb₁ hb₂
private theorem wideClauseIndices_base_symClauseBits {n : Nat} (i : Fin n) (bits : Fin (symBits n) → Bool)
    (acc : List (Fin (symBits n))) (base : Clause (wideNumVars n)) :
    ∀ j ∈ wideClauseIndices (base ++ symClauseBits i bits acc), j = i ∨ j ∈ wideClauseIndices base := by
  intro j hj; obtain ⟨l, hl, rfl⟩ := (mem_wideClauseIndices_iff _ j).mp hj; rcases List.mem_append.mp hl with hb | hs
  · exact Or.inr ((mem_wideClauseIndices_iff base _).mpr ⟨l, hb, rfl⟩)
  · exact Or.inl (symClauseBits_idx i bits acc hs)
private theorem wideClauseIndexWidth_base_symClauseBits_le {n : Nat} (i : Fin n) (bits : Fin (symBits n) → Bool)
    (acc : List (Fin (symBits n))) (base : Clause (wideNumVars n)) :
    wideClauseIndexWidth (base ++ symClauseBits i bits acc) ≤ wideClauseIndexWidth base + 1 := by
  have hle := nodup_length_le_of_subset _ (i :: wideClauseIndices base) (nodup_dedupEq _) fun j hj =>
    (wideClauseIndices_base_symClauseBits i bits acc base j hj).elim (fun e => e ▸ List.mem_cons_self)
      (List.mem_cons_of_mem i)
  simp only [wideClauseIndexWidth, List.length_cons] at hle ⊢; exact hle
private theorem wideAx_toClause_sub {n : Nat} (ax : WideAxiom n) (target : Clause (wideNumVars n))
    (hparts : ∀ p ∈ ax.parts, ∃ bits : Fin (symBits n) → Bool, p.2.evalBits bits = false ∧
      ∀ l ∈ symClauseBits p.1 bits (List.finRange (symBits n)), l ∈ target) :
    ∀ l ∈ ax.toClause, l ∈ target := fun _ hl => by
  obtain ⟨p, hp, hlp⟩ := List.mem_flatMap.mp hl; obtain ⟨bits, hev, hsub⟩ := hparts p hp
  exact hsub _ (singleMask_toClause_sub_symClauseBits p.1 p.2 bits hev _ hlp)
private theorem wideAx_indexWidth_le {n : Nat} (ax : WideAxiom n) : wideClauseIndexWidth ax.toClause ≤ 4 := by
  have hsub : ∀ j ∈ wideClauseIndices ax.toClause, j ∈ ax.parts.map Prod.fst := fun j hj => by
    obtain ⟨l, hl, rfl⟩ := (mem_wideClauseIndices_iff _ j).mp hj; obtain ⟨p, hp, hlp⟩ := List.mem_flatMap.mp hl
    obtain ⟨k, hvar, _⟩ := (mem_singleMask_toClause_iff p.1 p.2 l).mp hlp
    rw [hvar, wideVarIdx_wideVar]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
  exact Nat.le_trans (Nat.le_trans (nodup_length_le_of_subset _ _ (nodup_dedupEq _) hsub) (by simp)) ax.len_le
private theorem widePushInv {n W : Nat} {cnf : CNF (wideNumVars n)} {b b' : DAGResBuilder cnf}
    {s : DAGResStep (wideNumVars n)} (heq : b'.steps = b.steps ++ [s])
    (hw : ∀ st ∈ b.steps, wideClauseIndexWidth st.clause ≤ W)
    (hnt : ∀ st ∈ b.steps, ClauseNonTautological st.clause)
    (hsw : wideClauseIndexWidth s.clause ≤ W) (hsnt : ClauseNonTautological s.clause) :
    (∀ st ∈ b'.steps, wideClauseIndexWidth st.clause ≤ W) ∧
    (∀ st ∈ b'.steps, ClauseNonTautological st.clause) :=
  ⟨fun st h => (List.mem_append.mp (heq ▸ h)).elim (hw st) (fun h1 => (List.mem_singleton.mp h1) ▸ hsw),
   fun st h => (List.mem_append.mp (heq ▸ h)).elim (hnt st) (fun h1 => (List.mem_singleton.mp h1) ▸ hsnt)⟩
private def deriveFromWideAxiom {n : Nat} (W : Nat) (hW4 : 4 ≤ W) (b : DAGResBuilder (wideBrCNF n))
    (hb_w : ∀ st ∈ b.steps, wideClauseIndexWidth st.clause ≤ W)
    (hb_nt : ∀ st ∈ b.steps, ClauseNonTautological st.clause)
    (ax : WideAxiom n) (hax : ax ∈ wideAxioms n) (target : Clause (wideNumVars n))
    (ht_w : wideClauseIndexWidth target ≤ W) (ht_nt : ClauseNonTautological target)
    (hsub : ∀ l ∈ ax.toClause, l ∈ target) :
    { p : DAGResBuilder (wideBrCNF n) × Nat // p.1.steps.length ≤ b.steps.length + 2 ∧
      (∀ (i : Nat) (cl : Clause (wideNumVars n)), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some target ∧ (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧
      (∀ st ∈ p.1.steps, ClauseNonTautological st.clause) } := by
  obtain ⟨⟨b₁, iAx⟩, heq1, _, hmono1, hget1⟩ :=
    b.push (.axiomClause ax.toClause) (decide_eq_true (List.mem_map.mpr ⟨ax, hax, rfl⟩))
  obtain ⟨⟨b₂, iOut⟩, heq2, _, hmono2, hget2⟩ := b₁.push (.weaken iAx target) (by
    dsimp only [DAGResStep.isValid]; rw [hget1]; exact List.all_eq_true.mpr fun l hl => decide_eq_true (hsub l hl))
  obtain ⟨hb₁_w, hb₁_nt⟩ := widePushInv heq1 hb_w hb_nt
    (Nat.le_trans (wideAx_indexWidth_le ax) hW4) (wideAxioms_nonTautological ax hax)
  obtain ⟨hb₂_w, hb₂_nt⟩ := widePushInv heq2 hb₁_w hb₁_nt ht_w ht_nt
  exact ⟨(b₂, iOut), by rw [heq2, heq1]; simp only [List.length_append, List.length_singleton]; omega,
    fun i cl hi => hmono2 i cl (hmono1 i cl hi), hget2, hb₂_w, hb₂_nt⟩

/-- Three-bit bracket-kind value decoded from `bits ⟨0..2⟩`. -/
def bitsKindVal (n : Nat) (bits : Fin (symBits n) → Bool) : Nat :=
  (if bits ⟨0, by dsimp [symBits, ptrBits]; omega⟩ then 1 else 0) +
  (if bits ⟨1, by dsimp [symBits, ptrBits]; omega⟩ then 2 else 0) +
  (if bits ⟨2, by dsimp [symBits, ptrBits]; omega⟩ then 4 else 0)

/-- Pointer value decoded from `bits ⟨3..⟩` via bitwise OR. -/
def bitsPtrVal (n : Nat) (bits : Fin (symBits n) → Bool) : Nat :=
  (List.finRange (ptrBits n)).foldl (fun acc q =>
    acc ||| if bits ⟨3 + q.val, by dsimp [symBits]; omega⟩ then 2 ^ q.val else 0) 0

/-- Decode `symBits n` bits into a valid `BracketSym n`, returning `none` if `kind ≥ 6` or `ptr ≥ n`. -/
def bitsToSymOpt (n : Nat) (bits : Fin (symBits n) → Bool) : Option (BracketSym n) :=
  if hk : bitsKindVal n bits < 6 then
    if hp : bitsPtrVal n bits < n then some ⟨BracketKind.ofFin6 ⟨bitsKindVal n bits, hk⟩, ⟨bitsPtrVal n bits, hp⟩⟩
    else none
  else none
private theorem foldl_ptrOr_lt (n : Nat) (bits : Fin (symBits n) → Bool) :
    ∀ (qs : List (Fin (ptrBits n))) (init : Nat), init < 2 ^ ptrBits n →
      qs.foldl (fun acc r => acc ||| if bits ⟨3 + r.val, by dsimp [symBits]; omega⟩ then 2 ^ r.val else 0) init <
        2 ^ ptrBits n
  | [], _, hinit => hinit
  | r :: rs, init, hinit => by
      simp only [List.foldl_cons]; apply foldl_ptrOr_lt
      by_cases hb : bits ⟨3 + r.val, by dsimp [symBits]; omega⟩ = true
      · simp only [hb, ↓reduceIte]; exact Nat.or_lt_two_pow hinit (Nat.pow_lt_pow_right (by omega) r.isLt)
      · have hbf := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact Nat.or_lt_two_pow hinit (Nat.two_pow_pos _)
private theorem bitsPtrVal_lt (n : Nat) (bits : Fin (symBits n) → Bool) : bitsPtrVal n bits < 2 ^ ptrBits n :=
  foldl_ptrOr_lt n bits (List.finRange (ptrBits n)) 0 (Nat.two_pow_pos _)
private theorem foldl_ptrOr_testBit (n : Nat) (bits : Fin (symBits n) → Bool) (j : Nat) :
    ∀ (qs : List (Fin (ptrBits n))) (init : Nat),
      Nat.testBit (qs.foldl (fun acc r =>
        acc ||| if bits ⟨3 + r.val, by dsimp [symBits]; omega⟩ then 2 ^ r.val else 0) init) j =
        (Nat.testBit init j || qs.any fun r => decide (r.val = j) && bits ⟨3 + r.val, by dsimp [symBits]; omega⟩)
  | [], init => by simp [Bool.or_false]
  | r :: rs, init => by
      simp only [List.foldl_cons, List.any_cons]; rw [foldl_ptrOr_testBit, Nat.testBit_or]
      by_cases hb : bits ⟨3 + r.val, by dsimp [symBits]; omega⟩ = true
      · simp only [hb, ↓reduceIte, Nat.testBit_two_pow, Bool.and_true]
        cases Nat.testBit init j <;> cases decide (r.val = j) <;>
          cases (rs.any fun x => decide (x.val = j) && bits ⟨3 + x.val, by dsimp [symBits]; omega⟩) <;> rfl
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.or_false,
          Bool.and_false, Bool.false_or]
private theorem bitsPtrVal_testBit (n : Nat) (bits : Fin (symBits n) → Bool) (q : Fin (ptrBits n)) :
    Nat.testBit (bitsPtrVal n bits) q.val = bits ⟨3 + q.val, by dsimp [symBits]; omega⟩ := by
  dsimp only [bitsPtrVal]
  rw [foldl_ptrOr_testBit n bits q.val (List.finRange (ptrBits n)) 0, Nat.zero_testBit, Bool.false_or]
  cases hbq : bits ⟨3 + q.val, by dsimp [symBits]; omega⟩
  · apply Bool.eq_false_iff.mpr; intro htrue
    obtain ⟨r, _, hr⟩ := List.any_eq_true.mp htrue; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have hrq : r = q := Fin.ext hr.1; rw [hrq, hbq] at hr; cases hr.2
  · rw [List.any_eq_true]; exact ⟨q, List.mem_finRange q, by simp [hbq]⟩
private theorem testBit_top_iff {x L : Nat} (hx : x < 2 ^ (L + 1)) :
    Nat.testBit x L = decide (2 ^ L ≤ x) := by
  have hd : x / 2 ^ L < 2 := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_succ]); rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hge : 2 ^ L ≤ x
  · have h1 : x / 2 ^ L = 1 := (by have := Nat.div_pos hge (Nat.two_pow_pos L); omega); simp [h1, hge]
  · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge hge)]; simp [hge]
private def gtDiffBit : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | L' + 1, a, b =>
      if Nat.testBit b L' = true ∧ Nat.testBit a L' = false then L' else gtDiffBit L' (a % 2 ^ L') (b % 2 ^ L')
private theorem gtDiffBit_spec : ∀ (L a b : Nat), a < 2 ^ L → b < 2 ^ L → a < b →
    gtDiffBit L a b < L ∧ Nat.testBit b (gtDiffBit L a b) = true ∧ Nat.testBit a (gtDiffBit L a b) = false ∧
      ∀ j, gtDiffBit L a b < j → j < L → Nat.testBit b j = Nat.testBit a j
  | 0, _, _, _, _, hab => by omega
  | L' + 1, a, b, ha, hb, hab => by
      dsimp only [gtDiffBit]; split_ifs with hdiff
      · exact ⟨Nat.lt_succ_self L', hdiff.1, hdiff.2, fun _ _ _ => by omega⟩
      · have haTop := testBit_top_iff ha; have hbTop := testBit_top_iff hb
        have heq_top : Nat.testBit b L' = Nat.testBit a L' := by
          cases hbL : Nat.testBit b L' <;> cases haL : Nat.testBit a L'
          · rfl
          · rw [hbTop, decide_eq_false_iff_not] at hbL; rw [haTop, decide_eq_true_eq] at haL; omega
          · exact absurd ⟨hbL, haL⟩ hdiff
          · rfl
        have hdiv : a / 2 ^ L' = b / 2 ^ L' := by
          by_cases hga : 2 ^ L' ≤ a <;> by_cases hgb : 2 ^ L' ≤ b
          · have ha1 := Nat.div_pos hga (Nat.two_pow_pos L')
            have ha2 := Nat.div_lt_of_lt_mul (show a < 2 ^ L' * 2 by rw [← Nat.pow_succ]; exact ha)
            have hb1 := Nat.div_pos hgb (Nat.two_pow_pos L')
            have hb2 := Nat.div_lt_of_lt_mul (show b < 2 ^ L' * 2 by rw [← Nat.pow_succ]; exact hb); omega
          · rw [haTop, hbTop] at heq_top; simp [hga, hgb] at heq_top
          · rw [haTop, hbTop] at heq_top; simp [hga, hgb] at heq_top
          · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge hga), Nat.div_eq_of_lt (Nat.lt_of_not_ge hgb)]
        have hmod_lt : a % 2 ^ L' < b % 2 ^ L' := by
          have := Nat.div_add_mod a (2 ^ L'); have := Nat.div_add_mod b (2 ^ L'); rw [hdiv] at *; omega
        obtain ⟨hk, hbk, hak, hall⟩ := gtDiffBit_spec L' (a % 2 ^ L') (b % 2 ^ L')
          (Nat.mod_lt _ (Nat.two_pow_pos L')) (Nat.mod_lt _ (Nat.two_pow_pos L')) hmod_lt
        rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and] at hbk hak
        refine ⟨Nat.lt_succ_of_lt hk, hbk, hak, fun j hj1 hj2 => ?_⟩; by_cases hjL : j = L'
        · subst hjL; exact heq_top
        · have hjLt : j < L' := (by omega); have h := hall j hj1 hjLt
          rwa [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
            decide_eq_true hjLt, Bool.true_and, Bool.true_and] at h
private def bitsToSymOpt_none_invalid : ∀ {n : Nat} (_ : 1 ≤ n) (i : Fin n) (bits : Fin (symBits n) → Bool),
    bitsToSymOpt n bits = none → { ax : WideAxiom n // ax ∈ wideAxioms n ∧ ∀ p ∈ ax.parts,
      ∃ bits' : Fin (symBits n) → Bool, p.2.evalBits bits' = false ∧
      ∀ l ∈ symClauseBits p.1 bits' (List.finRange (symBits n)), l ∈ symClauseBits i bits (List.finRange (symBits n)) }
  | 0, hn, _, _, _ => by omega
  | m + 1, _, i, bits, hnone => by
      dsimp only [bitsToSymOpt] at hnone; by_cases hk : bitsKindVal (m + 1) bits < 6
      · simp only [hk, ↓reduceDIte] at hnone; by_cases hp : bitsPtrVal (m + 1) bits < m + 1; simp [hp] at hnone
        have hspec := gtDiffBit_spec (ptrBits (m + 1)) m (bitsPtrVal (m + 1) bits)
          (Nat.lt_trans (Nat.lt_succ_self m) (lt_two_pow_ptrBits (m + 1))) (bitsPtrVal_lt (m + 1) bits) (by omega)
        let b : Fin (ptrBits (m + 1)) := ⟨gtDiffBit (ptrBits (m + 1)) m (bitsPtrVal (m + 1) bits), hspec.1⟩
        let pat : Fin (symBits (m + 1)) → Option Bool := fun t => if t.val < 3 then none else
          let q := t.val - 3; if b.val < q then some (Nat.testBit m q) else if q = b.val then some true else none
        refine ⟨⟨[(i, maskOfPattern (m + 1) pat)], by simp, by simp⟩,
          List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
          List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_right _ <| List.mem_flatMap.mpr
            ⟨i, List.mem_finRange i, List.mem_filterMap.mpr ⟨b, List.mem_finRange b, by simp [b, hspec.2.2.1, pat]⟩⟩,
          fun p hp_mem => ?_⟩
        obtain rfl := List.mem_singleton.mp hp_mem
        refine ⟨bits, (maskOfPattern_evalBits_eq_false pat bits).mpr fun t bv ht => ?_, fun _ h => h⟩
        dsimp only [pat] at ht; by_cases h3 : t.val < 3; simp [h3] at ht
        simp only [h3, ↓reduceIte] at ht; have ht_lt : t.val < symBits (m + 1) := t.isLt; dsimp only [symBits] at ht_lt
        by_cases hbq : b.val < t.val - 3
        · simp only [hbq, ↓reduceIte, Option.some.injEq] at ht; subst ht
          have hev := bitsPtrVal_testBit (m + 1) bits ⟨t.val - 3, by omega⟩
          have hb_eq : bits ⟨3 + (⟨t.val - 3, by omega⟩ : Fin (ptrBits (m + 1))).val,
              by dsimp only [symBits]; omega⟩ = bits t := congrArg bits (Fin.ext (by dsimp only; omega))
          rw [hb_eq] at hev; rw [← hev, hspec.2.2.2 (t.val - 3) hbq (by omega)]
        · simp only [hbq, ↓reduceIte] at ht; by_cases hqb : t.val - 3 = b.val
          · simp only [hqb, ↓reduceIte, Option.some.injEq] at ht; subst ht
            have hev := bitsPtrVal_testBit (m + 1) bits b
            have hb_eq : bits ⟨3 + b.val, by dsimp only [symBits]; omega⟩ = bits t :=
              congrArg bits (Fin.ext (by dsimp only; omega))
            rw [hb_eq] at hev; rw [← hev]; exact hspec.2.1
          · simp [hqb] at ht
      · have h12 : bits ⟨1, by dsimp [symBits, ptrBits]; omega⟩ = true ∧
            bits ⟨2, by dsimp [symBits, ptrBits]; omega⟩ = true := by
          dsimp only [bitsKindVal] at hk; cases hb0 : bits ⟨0, by dsimp [symBits, ptrBits]; omega⟩ <;>
          cases hb1 : bits ⟨1, by dsimp [symBits, ptrBits]; omega⟩ <;>
          cases hb2 : bits ⟨2, by dsimp [symBits, ptrBits]; omega⟩ <;>
          simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hk <;>
          first | exact False.elim (by omega) | exact ⟨rfl, rfl⟩
        let pat : Fin (symBits (m + 1)) → Option Bool := fun t => if t.val = 1 ∨ t.val = 2 then some true else none
        refine ⟨⟨[(i, maskOfPattern (m + 1) pat)], by simp, by simp⟩,
          List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
          List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
            List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
          fun p hp_mem => ?_⟩
        obtain rfl := List.mem_singleton.mp hp_mem
        refine ⟨bits, (maskOfPattern_evalBits_eq_false pat bits).mpr fun t bv ht => ?_, fun _ h => h⟩
        dsimp only [pat] at ht; by_cases h12t : t.val = 1 ∨ t.val = 2
        · simp only [h12t, ↓reduceIte, Option.some.injEq] at ht; subst ht
          exact h12t.elim (fun e => (Fin.ext e : t = ⟨1, by dsimp [symBits, ptrBits]; omega⟩) ▸ h12.1)
            (fun e => (Fin.ext e : t = ⟨2, by dsimp [symBits, ptrBits]; omega⟩) ▸ h12.2)
        · simp [h12t] at ht
private theorem bitsToSymOpt_some_encBit {n : Nat} (bits : Fin (symBits n) → Bool)
    (σ : BracketSym n) (hs : bitsToSymOpt n bits = some σ) : ∀ k : Fin (symBits n), encBit σ k = bits k := by
  dsimp only [bitsToSymOpt] at hs; split_ifs at hs with hk hp; cases hs; intro k; dsimp only [encBit]
  split_ifs with hlt
  · rw [BracketKind.toFin6_ofFin6]; dsimp only [bitsKindVal] at hk ⊢
    have h0 : 0 < symBits n := by dsimp [symBits, ptrBits]; omega
    have h1 : 1 < symBits n := by dsimp [symBits, ptrBits]; omega
    have h2 : 2 < symBits n := by dsimp [symBits, ptrBits]; omega
    have h012 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    cases hb0 : bits ⟨0, h0⟩ <;> cases hb1 : bits ⟨1, h1⟩ <;> cases hb2 : bits ⟨2, h2⟩ <;>
    · rw [hb1, hb2] at hk
      first | exact absurd hk (by decide)
            | (rcases h012 with hkv | hkv | hkv <;>
              [ (rw [show k = ⟨0, h0⟩ from Fin.ext hkv, hb0]);
                (rw [show k = ⟨1, h1⟩ from Fin.ext hkv, hb1]);
                (rw [show k = ⟨2, h2⟩ from Fin.ext hkv, hb2]) ] <;>
              (simp <;> decide))
  · have hk_lt : k.val < symBits n := k.isLt; dsimp only [symBits] at hk_lt; have hq : k.val - 3 < ptrBits n := by omega
    change Nat.testBit (bitsPtrVal n bits) (⟨k.val - 3, hq⟩ : Fin _).val = bits k
    rw [bitsPtrVal_testBit]; exact congrArg bits (Fin.ext (by dsimp only; omega))
private def widthTreeResolveAt {n : Nat} (hn : 1 ≤ n) (i : Fin n) (W perLeaf : Nat)
    (hW4 : 4 ≤ W) (b0 : DAGResBuilder (wideBrCNF n)) (base : Clause (wideNumVars n))
    (hbase_nt : ClauseNonTautological base) (hbase_av : ∀ l ∈ base, wideVarIdx l.var ≠ i)
    (hbase_iw : wideClauseIndexWidth base + 1 ≤ W)
    (onSym : ∀ (σ : BracketSym n) (bCur : DAGResBuilder (wideBrCNF n)),
      (∀ (j : Nat) (cl : Clause (wideNumVars n)), b0.clauses[j]? = some cl → bCur.clauses[j]? = some cl) →
      (∀ st ∈ bCur.steps, wideClauseIndexWidth st.clause ≤ W) → (∀ st ∈ bCur.steps, ClauseNonTautological st.clause) →
      { p : DAGResBuilder (wideBrCNF n) × Nat // p.1.steps.length ≤ bCur.steps.length + perLeaf ∧
        (∀ (j : Nat) (cl : Clause (wideNumVars n)), bCur.clauses[j]? = some cl → p.1.clauses[j]? = some cl) ∧
        (∃ cL, p.1.clauses[p.2]? = some cL ∧ ∀ l ∈ cL, l ∈ base ++ symClause i σ) ∧
        (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧ (∀ st ∈ p.1.steps, ClauseNonTautological st.clause) })
    (rem acc : List (Fin (symBits n))) (bits : Fin (symBits n) → Bool)
    (hrem_nd : rem.Nodup) (hacc_nd : acc.Nodup) (hdisj : ∀ k ∈ rem, k ∉ acc) (hcov : ∀ k, k ∈ rem ∨ k ∈ acc)
    (b : DAGResBuilder (wideBrCNF n))
    (hb0 : ∀ (j : Nat) (cl : Clause (wideNumVars n)), b0.clauses[j]? = some cl → b.clauses[j]? = some cl)
    (hb_w : ∀ st ∈ b.steps, wideClauseIndexWidth st.clause ≤ W)
    (hb_nt : ∀ st ∈ b.steps, ClauseNonTautological st.clause) :
    { p : DAGResBuilder (wideBrCNF n) × Nat //
      p.1.steps.length ≤ b.steps.length + 2 ^ rem.length * (max 2 (perLeaf + 1) + 1) - 1 ∧
      (∀ (j : Nat) (cl : Clause (wideNumVars n)), b.clauses[j]? = some cl → p.1.clauses[j]? = some cl) ∧
      p.1.clauses[p.2]? = some (base ++ symClauseBits i bits acc) ∧
      (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧ (∀ st ∈ p.1.steps, ClauseNonTautological st.clause) } :=
  match rem with
  | [] => by
      have hall_acc : ∀ l ∈ symClauseBits i bits (List.finRange (symBits n)), l ∈ symClauseBits i bits acc :=
        fun l hl => by
          obtain ⟨k, _, rfl⟩ := (mem_symClauseBits_iff i bits (List.finRange (symBits n)) l).mp hl
          rcases hcov k with hm | hm; cases hm; exact (mem_symClauseBits_iff i bits acc _).mpr ⟨k, hm, rfl⟩
      have ht_nt := nonTautological_base_symClauseBits i bits acc base hbase_nt hbase_av
      have ht_iw := Nat.le_trans (wideClauseIndexWidth_base_symClauseBits_le i bits acc base) hbase_iw
      cases hdec : bitsToSymOpt n bits with
      | none =>
          obtain ⟨ax, hax, hparts⟩ := bitsToSymOpt_none_invalid hn i bits hdec
          obtain ⟨⟨b', outIdx⟩, hlen, hmono, hget, hw, hnt⟩ := deriveFromWideAxiom W hW4 b hb_w hb_nt ax hax
            (base ++ symClauseBits i bits acc) ht_iw ht_nt (wideAx_toClause_sub ax _ fun p hp =>
              let ⟨bits', hev, hsub'⟩ := hparts p hp
              ⟨bits', hev, fun l hl => List.mem_append_right base (hall_acc l (hsub' l hl))⟩)
          exact ⟨(b', outIdx), by simp only [List.length_nil, Nat.pow_zero, Nat.one_mul] at hlen ⊢; omega,
            hmono, hget, hw, hnt⟩
      | some σ =>
          have henc := bitsToSymOpt_some_encBit bits σ hdec
          obtain ⟨⟨b₁, i₁⟩, hlen1, hmono1, hcL_ex, hw1, hnt1⟩ := onSym σ b hb0 hb_w hb_nt
          have hval : (DAGResStep.weaken i₁ (base ++ symClauseBits i bits acc)).isValid
              (wideBrCNF n) b₁.clauses = true := by
            obtain ⟨cL, hcL_get, hcL_sub⟩ := hcL_ex; dsimp only [DAGResStep.isValid]; rw [hcL_get]
            exact List.all_eq_true.mpr fun l hl => decide_eq_true <| (List.mem_append.mp (hcL_sub l hl)).elim
              (List.mem_append_left _) fun hs => by
                obtain ⟨k, hk, rfl⟩ := (mem_symClauseBits_iff i (encBit σ) _ _).mp hs
                exact List.mem_append_right _ (hall_acc _
                  (by rw [henc k]; exact (mem_symClauseBits_iff i bits _ _).mpr ⟨k, hk, rfl⟩))
          obtain ⟨⟨b₂, i₂⟩, heq2, _, hmono2, hget2⟩ := b₁.push (.weaken i₁ (base ++ symClauseBits i bits acc)) hval
          obtain ⟨hw2, hnt2⟩ := widePushInv heq2 hw1 hnt1 ht_iw ht_nt
          exact ⟨(b₂, i₂), by
            rw [heq2, List.length_append, List.length_singleton]
            simp only [List.length_nil, Nat.pow_zero, Nat.one_mul] at hlen1 ⊢; omega,
            fun j cl hj => hmono2 j cl (hmono1 j cl hj), hget2, hw2, hnt2⟩
  | k :: ks => by
      obtain ⟨hk_ks, hks_nd⟩ := List.nodup_cons.mp hrem_nd; have hk_acc : k ∉ acc := hdisj k List.mem_cons_self
      have hdisj' : ∀ r ∈ ks, r ∉ k :: acc := fun r hr hmem =>
        (List.mem_cons.mp hmem).elim (fun e => hk_ks (e ▸ hr)) (hdisj r (List.mem_cons_of_mem k hr))
      have hcov' : ∀ r, r ∈ ks ∨ r ∈ k :: acc := fun r => (hcov r).elim
        (fun hr => (List.mem_cons.mp hr).elim (fun e => Or.inr (e ▸ List.mem_cons_self)) Or.inl)
        (fun ha => Or.inr (List.mem_cons_of_mem k ha))
      obtain ⟨⟨b₁, iL⟩, hlen1, hmono1, hget1, hw1, hnt1⟩ := widthTreeResolveAt hn i W perLeaf hW4 b0 base hbase_nt
        hbase_av hbase_iw onSym ks (k :: acc) (fun r => if r = k then false else bits r) hks_nd
        (List.nodup_cons.mpr ⟨hk_acc, hacc_nd⟩) hdisj' hcov' b hb0 hb_w hb_nt
      obtain ⟨⟨b₂, iR⟩, hlen2, hmono2, hget2, hw2, hnt2⟩ := widthTreeResolveAt hn i W perLeaf hW4 b0 base hbase_nt
        hbase_av hbase_iw onSym ks (k :: acc) (fun r => if r = k then true else bits r) hks_nd
        (List.nodup_cons.mpr ⟨hk_acc, hacc_nd⟩) hdisj' hcov' b₁ (fun j cl hj => hmono1 j cl (hb0 j cl hj)) hw1 hnt1
      dsimp only at hlen1 hlen2 hmono1 hmono2 hget1 hget2 hw1 hw2 hnt1 hnt2
      have hcEq : ∀ bv, symClauseBits i (fun r => if r = k then bv else bits r) (k :: acc) =
          ⟨wideVar i k, !bv⟩ :: symClauseBits i bits acc := fun bv => by
        dsimp only [symClauseBits]; rw [List.map_cons]; simp only [↓reduceIte]
        congr 1; exact List.map_congr_left fun r hr => by simp [show r ≠ k from fun h => hk_acc (h ▸ hr)]
      have hcF := hcEq false; have hcT := hcEq true; simp only [Bool.not_false, Bool.not_true] at hcF hcT
      have hsub : ∀ bv cS, cS = base ++ symClauseBits i (fun r => if r = k then bv else bits r) (k :: acc) →
          symClauseBits i (fun r => if r = k then bv else bits r) (k :: acc) =
            ⟨wideVar i k, !bv⟩ :: symClauseBits i bits acc →
          ∀ l ∈ cS, l = ⟨wideVar i k, !bv⟩ ∨ l ∈ base ++ symClauseBits i bits acc := fun bv cS => by
        rintro rfl hcs l hl; rcases List.mem_append.mp hl with hb | hs
        · exact Or.inr (List.mem_append_left _ hb)
        · rw [hcs] at hs; exact (List.mem_cons.mp hs).elim Or.inl (fun hr => Or.inr (List.mem_append_right _ hr))
      obtain ⟨⟨b₃, iOut⟩, heq3, _, hmono3, hget3⟩ :=
        b₂.push (.resolve (wideVar i k) iL iR (base ++ symClauseBits i bits acc)) (by
          dsimp only [DAGResStep.isValid]; rw [hmono2 iL _ hget1, hget2]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          exact ⟨⟨⟨List.mem_append_right _ (hcF ▸ List.mem_cons_self),
            List.mem_append_right _ (hcT ▸ List.mem_cons_self)⟩, hsub false _ rfl (hcEq false)⟩,
            hsub true _ rfl (hcEq true)⟩)
      have hpow_pos : 1 ≤ 2 ^ ks.length * (max 2 (perLeaf + 1) + 1) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      have h2pow : 2 ^ (k :: ks).length * (max 2 (perLeaf + 1) + 1) =
          2 * (2 ^ ks.length * (max 2 (perLeaf + 1) + 1)) := by
        simp only [List.length_cons, Nat.pow_succ]; rw [Nat.mul_comm (2 ^ ks.length) 2, Nat.mul_assoc]
      obtain ⟨hw3, hnt3⟩ := widePushInv heq3 hw2 hnt2
        (Nat.le_trans (wideClauseIndexWidth_base_symClauseBits_le i bits acc base) hbase_iw)
        (nonTautological_base_symClauseBits i bits acc base hbase_nt hbase_av)
      exact ⟨(b₃, iOut), by rw [heq3, List.length_append, List.length_singleton, h2pow]; omega,
        fun j cl hj => hmono3 j cl (hmono2 j cl (hmono1 j cl hj)), hget3, hw3, hnt3⟩
termination_by rem.length

/-! ## Section 1B: `Theorem 3` (`brCNF_width_upper_bound`) via Memoized Bisection & `Prop 5` -/

private def ptr_ne_diffBit {n : Nat} {x y : Fin n} (hne : x ≠ y) :
    { b : Fin (ptrBits n) // Nat.testBit x.val b.val ≠ Nat.testBit y.val b.val } :=
  let hx := lt_trans x.isLt (lt_two_pow_ptrBits n); let hy := lt_trans y.isLt (lt_two_pow_ptrBits n)
  if hlt : x.val < y.val then
    ⟨⟨gtDiffBit (ptrBits n) x.val y.val, (gtDiffBit_spec (ptrBits n) x.val y.val hx hy hlt).1⟩, by
      have h := gtDiffBit_spec (ptrBits n) x.val y.val hx hy hlt; simp [h.2.1, h.2.2.1]⟩
  else
    let hgt : y.val < x.val := by have : x.val ≠ y.val := fun h => hne (Fin.ext h); omega
    ⟨⟨gtDiffBit (ptrBits n) y.val x.val, (gtDiffBit_spec (ptrBits n) y.val x.val hy hx hgt).1⟩, by
      have h := gtDiffBit_spec (ptrBits n) y.val x.val hy hx hgt; simp [h.2.1, h.2.2.1]⟩
private theorem encBit_kindPat {n : Nat} (σ : BracketSym n) (bk : BracketKind) (hk : bk = σ.kind) :
    ∀ t b, kindPat (n := n) bk t = some b → encBit σ t = b := fun t b h => by
  dsimp only [kindPat] at h; split_ifs at h with hlt; obtain rfl := Option.some.inj h; subst hk; simp [encBit, hlt]
private theorem encBit_ptrPat {n : Nat} (σ : BracketSym n) (j : Fin n) (hp : j = σ.ptr) :
    ∀ t b, ptrPat (n := n) j t = some b → encBit σ t = b := fun t b h => by
  dsimp only [ptrPat] at h; split_ifs at h with hlt; obtain rfl := Option.some.inj h; subst hp; simp [encBit, hlt]
private theorem encBit_symPat {n : Nat} (σ : BracketSym n) (bk : BracketKind) (j : Fin n)
    (hk : bk = σ.kind) (hp : j = σ.ptr) : ∀ t b, symPat (n := n) bk j t = some b → encBit σ t = b := by
  intro t b h; dsimp only [symPat, encBit] at h ⊢; subst hk; subst hp
  split_ifs at h with hlt <;> obtain rfl := Option.some.inj h <;> simp [hlt]
private abbrev CloseAx (n : Nat) (target : Clause (wideNumVars n)) : Type :=
  { ax : WideAxiom n // ax ∈ wideAxioms n ∧ ∀ p ∈ ax.parts, ∃ τ : BracketSym n,
    (∀ l ∈ symClause p.1 τ, l ∈ target) ∧
    ∃ pat : Fin (symBits n) → Option Bool, p.2 = maskOfPattern n pat ∧ ∀ k bv, pat k = some bv → encBit τ k = bv }
private def closeFromWideAxiomEntries {n : Nat} (W : Nat) (hW4 : 4 ≤ W) (b : DAGResBuilder (wideBrCNF n))
    (hb_w : ∀ st ∈ b.steps, wideClauseIndexWidth st.clause ≤ W)
    (hb_nt : ∀ st ∈ b.steps, ClauseNonTautological st.clause)
    (ax : WideAxiom n) (hax : ax ∈ wideAxioms n) (target : Clause (wideNumVars n))
    (ht_w : wideClauseIndexWidth target ≤ W) (ht_nt : ClauseNonTautological target)
    (hparts : ∀ p ∈ ax.parts, ∃ σ : BracketSym n, (∀ l ∈ symClause p.1 σ, l ∈ target) ∧
      ∃ pat : Fin (symBits n) → Option Bool, p.2 = maskOfPattern n pat ∧
      ∀ k bv, pat k = some bv → encBit σ k = bv) :
    { p : DAGResBuilder (wideBrCNF n) × Nat // p.1.steps.length ≤ b.steps.length + 2 ∧
      (∀ (i : Nat) (cl : Clause (wideNumVars n)), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some target ∧ (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧
      (∀ st ∈ p.1.steps, ClauseNonTautological st.clause) } :=
  deriveFromWideAxiom W hW4 b hb_w hb_nt ax hax target ht_w ht_nt
    (wideAx_toClause_sub ax target fun p hp => by
      obtain ⟨σ, hsub, pat, hpat, hev⟩ := hparts p hp
      exact ⟨encBit σ, hpat ▸ (maskOfPattern_evalBits_eq_false pat (encBit σ)).mpr hev, hsub⟩)
private def wideAx_a1Start {n : Nat} (hn : 1 ≤ n) (σ : BracketSym n)
    (hk : σ.kind ∈ [.tBlue, .lBlue, .rRed, .rBlue]) :
    { ax : WideAxiom n // ax ∈ wideAxioms n ∧ ∀ p ∈ ax.parts, ∃ pat : Fin (symBits n) → Option Bool,
      p.1 = ⟨0, hn⟩ ∧ p.2 = maskOfPattern n pat ∧ ∀ k bv, pat k = some bv → encBit σ k = bv } :=
  ⟨⟨[(⟨0, hn⟩, maskOfPattern n (kindPat σ.kind))], by simp, by simp⟩,
    by dsimp only [wideAxioms]; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨σ.kind, hk, rfl⟩))))))),
    fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact ⟨_, rfl, rfl, encBit_kindPat σ σ.kind rfl⟩⟩
private def wideAx_a1End {n : Nat} (hn : 1 ≤ n) (σ : BracketSym n)
    (hk : σ.kind ∈ [.tRed, .lRed, .rRed, .lBlue]) :
    { ax : WideAxiom n // ax ∈ wideAxioms n ∧ ∀ p ∈ ax.parts, ∃ pat : Fin (symBits n) → Option Bool,
      p.1 = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∧ p.2 = maskOfPattern n pat ∧
      ∀ k bv, pat k = some bv → encBit σ k = bv } :=
  ⟨⟨[(⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, maskOfPattern n (kindPat σ.kind))], by simp, by simp⟩,
    by dsimp only [wideAxioms]; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨σ.kind, hk, rfl⟩))))))),
    fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact ⟨_, rfl, rfl, encBit_kindPat σ σ.kind rfl⟩⟩
private def wideAx_a2Self {n : Nat} (i : Fin n) (σ : BracketSym n)
    (hk : σ.kind ∈ [.lRed, .lBlue, .rRed, .rBlue]) (hptr : σ.ptr = i) :
    { ax : WideAxiom n // ax ∈ wideAxioms n ∧ ∀ p ∈ ax.parts, ∃ pat : Fin (symBits n) → Option Bool,
      p.1 = i ∧ p.2 = maskOfPattern n pat ∧ ∀ k bv, pat k = some bv → encBit σ k = bv } :=
  ⟨⟨[(i, maskOfPattern n (symPat σ.kind i))], by simp, by simp⟩,
    by dsimp only [wideAxioms]; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨σ.kind, hk, rfl⟩⟩))))),
    fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact ⟨_, rfl, rfl, encBit_symPat σ σ.kind i rfl hptr.symm⟩⟩
private def wideAx_a2MatchOrdered {n : Nat} (u v : Fin n) (σu σv : BracketSym n)
    (hlt : u.val < v.val) (hpu : σu.ptr = v) (hpv : σv.ptr = u) (hm : isMatchingPairKind σu.kind σv.kind = false) :
    { ax : WideAxiom n // ax ∈ wideAxioms n ∧ ∀ p ∈ ax.parts, ∃ pat : Fin (symBits n) → Option Bool,
      ((p.1 = u ∧ ∀ k bv, pat k = some bv → encBit σu k = bv) ∨
       (p.1 = v ∧ ∀ k bv, pat k = some bv → encBit σv k = bv)) ∧ p.2 = maskOfPattern n pat } :=
  ⟨⟨[(u, maskOfPattern n (symPat σu.kind v)), (v, maskOfPattern n (symPat σv.kind u))],
    by simp, by simp [Fin.ne_of_lt hlt]⟩,
    by dsimp only [wideAxioms]; simp only [List.mem_append]; refine Or.inl (Or.inl (Or.inr ?_))
       refine List.mem_flatMap.mpr ⟨u, List.mem_finRange _, List.mem_flatMap.mpr ⟨v, List.mem_finRange _, ?_⟩⟩
       rw [dite_eq_left_of_eq_true (eq_true hlt)]
       exact List.mem_map.mpr ⟨(σu.kind, σv.kind), List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨σu.kind,
         mem_allBracketKinds _, List.mem_map.mpr ⟨σv.kind, mem_allBracketKinds _, rfl⟩⟩, by simp [hm]⟩, rfl⟩,
    fun p hp => (List.mem_cons.mp hp).elim
      (fun e => e ▸ ⟨_, Or.inl ⟨rfl, encBit_symPat σu σu.kind v rfl hpu.symm⟩, rfl⟩)
      fun hp2 => (List.mem_singleton.mp hp2) ▸ ⟨_, Or.inr ⟨rfl, encBit_symPat σv σv.kind u rfl hpv.symm⟩, rfl⟩⟩
private def wideAx_a2Pair {n : Nat} (i j : Fin n) (σi σj : BracketSym n) (hne : i ≠ j) (hpi : σi.ptr = j)
    (hfail : σj.ptr ≠ i ∨ (i.val < j.val ∧ isMatchingPairKind σi.kind σj.kind = false) ∨
      (j.val < i.val ∧ isMatchingPairKind σj.kind σi.kind = false)) :
    { ax : WideAxiom n // ax ∈ wideAxioms n ∧ ∀ p ∈ ax.parts, ∃ pat : Fin (symBits n) → Option Bool,
      ((p.1 = i ∧ ∀ k bv, pat k = some bv → encBit σi k = bv) ∨
       (p.1 = j ∧ ∀ k bv, pat k = some bv → encBit σj k = bv)) ∧ p.2 = maskOfPattern n pat } :=
  if hji : σj.ptr = i then
    if hij : i.val < j.val then
      wideAx_a2MatchOrdered i j σi σj hij hpi hji
        (hfail.elim (absurd hji) (fun h => h.elim And.right (fun h' => by omega)))
    else
      let hjli : j.val < i.val := by have : i.val ≠ j.val := fun h => hne (Fin.ext h); omega
      let ⟨ax, hax, hp⟩ := wideAx_a2MatchOrdered j i σj σi hjli hji hpi
        (hfail.elim (absurd hji) (fun h => h.elim (fun h' => by omega) And.right))
      ⟨ax, hax, fun p h => let ⟨pat, h1, h2⟩ := hp p h; ⟨pat, h1.elim Or.inr Or.inl, h2⟩⟩
  else
    let ⟨b, hbit⟩ := ptr_ne_diffBit hji
    let patJ : Fin (symBits n) → Option Bool := fun k =>
      if k.val = 3 + b.val then some (!Nat.testBit i.val b.val) else none
    ⟨⟨[(i, maskOfPattern n (ptrPat j)), (j, maskOfPattern n patJ)], by simp, by simp [hne]⟩,
      by dsimp only [wideAxioms]; simp only [List.mem_append]; refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
         refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_flatMap.mpr ⟨j, List.mem_finRange _, ?_⟩⟩
         rw [dite_eq_right_of_eq_false (eq_false hne)]; exact List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩,
      fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ ⟨_, Or.inl ⟨rfl, encBit_ptrPat σi j hpi.symm⟩, rfl⟩)
        fun hp2 => (List.mem_singleton.mp hp2) ▸ ⟨patJ, Or.inr ⟨rfl, fun t bv ht => by
          dsimp only [patJ] at ht; split_ifs at ht with heq; obtain rfl := Option.some.inj ht; dsimp only [encBit]
          have h3 : ¬(t.val < 3) := (by omega); have hsub : t.val - 3 = b.val := (by omega)
          simp only [h3, ↓reduceIte, hsub]
          cases h1 : Nat.testBit σj.ptr.val b.val <;> cases h2 : Nat.testBit i.val b.val <;>
            first | rfl | exact False.elim (hbit (h1.trans h2.symm))⟩, rfl⟩⟩
private def wideAx_a3Cross {n : Nat} (i₁ i₂ j₁ j₂ : Fin n) (σi1 σi2 σj1 σj2 : BracketSym n)
    (hord : i₁.val < i₂.val ∧ i₂.val < j₁.val ∧ j₁.val < j₂.val)
    (hp1 : σi1.ptr = j₁) (hp2 : σi2.ptr = j₂) (hp3 : σj1.ptr = i₁) (hp4 : σj2.ptr = i₂) :
    { ax : WideAxiom n // ax ∈ wideAxioms n ∧ ∀ p ∈ ax.parts, ∃ pat : Fin (symBits n) → Option Bool,
      ((p.1 = i₁ ∧ ∀ k bv, pat k = some bv → encBit σi1 k = bv) ∨
       (p.1 = i₂ ∧ ∀ k bv, pat k = some bv → encBit σi2 k = bv) ∨
       (p.1 = j₁ ∧ ∀ k bv, pat k = some bv → encBit σj1 k = bv) ∨
       (p.1 = j₂ ∧ ∀ k bv, pat k = some bv → encBit σj2 k = bv)) ∧ p.2 = maskOfPattern n pat } :=
  ⟨⟨[(i₁, maskOfPattern n (ptrPat j₁)), (i₂, maskOfPattern n (ptrPat j₂)),
      (j₁, maskOfPattern n (ptrPat i₁)), (j₂, maskOfPattern n (ptrPat i₂))],
    by simp, by simp [Fin.ne_of_lt hord.1, Fin.ne_of_lt (Nat.lt_trans hord.1 hord.2.1),
      Fin.ne_of_lt (Nat.lt_trans hord.1 (Nat.lt_trans hord.2.1 hord.2.2)), Fin.ne_of_lt hord.2.1,
      Fin.ne_of_lt (Nat.lt_trans hord.2.1 hord.2.2), Fin.ne_of_lt hord.2.2]⟩,
    by dsimp only [wideAxioms]; simp only [List.mem_append]; refine Or.inl (Or.inr ?_)
       refine List.mem_flatMap.mpr ⟨i₁, List.mem_finRange _, List.mem_flatMap.mpr ⟨i₂, List.mem_finRange _,
         List.mem_flatMap.mpr ⟨j₁, List.mem_finRange _, List.mem_filterMap.mpr ⟨j₂, List.mem_finRange _, ?_⟩⟩⟩⟩
       rw [dite_eq_left_of_eq_true (eq_true hord)],
    fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp; exact ⟨_, Or.inl ⟨rfl, encBit_ptrPat σi1 j₁ hp1.symm⟩, rfl⟩
      rcases List.mem_cons.mp hp with rfl | hp; exact ⟨_, Or.inr (Or.inl ⟨rfl, encBit_ptrPat σi2 j₂ hp2.symm⟩), rfl⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨rfl, encBit_ptrPat σj1 i₁ hp3.symm⟩)), rfl⟩
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨_, Or.inr (Or.inr (Or.inr ⟨rfl, encBit_ptrPat σj2 i₂ hp4.symm⟩)), rfl⟩⟩
private def wideAx_a4Adj {n : Nat} (i j : Fin n) (σi σj : BracketSym n)
    (hadj : i.val + 1 = j.val) (hforb : isForbiddenAdjKind σi.kind σj.kind = true) :
    { ax : WideAxiom n // ax ∈ wideAxioms n ∧ ∀ p ∈ ax.parts, ∃ pat : Fin (symBits n) → Option Bool,
      ((p.1 = i ∧ ∀ k bv, pat k = some bv → encBit σi k = bv) ∨
       (p.1 = j ∧ ∀ k bv, pat k = some bv → encBit σj k = bv)) ∧ p.2 = maskOfPattern n pat } :=
  let hj_lt : i.val + 1 < n := by rw [hadj]; exact j.isLt
  let j' : Fin n := ⟨i.val + 1, hj_lt⟩
  ⟨⟨[(i, maskOfPattern n (kindPat σi.kind)), (j', maskOfPattern n (kindPat σj.kind))],
    by simp, by simp [Fin.ne_of_lt (show i.val < j'.val by simp [j'])]⟩,
    by dsimp only [wideAxioms]; simp only [List.mem_append]; refine Or.inr ?_
       refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _, ?_⟩; rw [dite_eq_left_of_eq_true (eq_true hj_lt)]
       exact List.mem_map.mpr ⟨(σi.kind, σj.kind), List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨σi.kind,
         mem_allBracketKinds _, List.mem_map.mpr ⟨σj.kind, mem_allBracketKinds _, rfl⟩⟩, hforb⟩, rfl⟩,
    fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ ⟨_, Or.inl ⟨rfl, encBit_kindPat σi σi.kind rfl⟩, rfl⟩)
      fun hp2 => (List.mem_singleton.mp hp2) ▸ ⟨_, Or.inr ⟨Fin.ext hadj, encBit_kindPat σj σj.kind rfl⟩, rfl⟩⟩
private def wideAx_a2Pair_close {n : Nat} (i j : Fin n) (σi σj : BracketSym n) (target : Clause (wideNumVars n))
    (hsub_i : ∀ l ∈ symClause i σi, l ∈ target) (hsub_j : ∀ l ∈ symClause j σj, l ∈ target)
    (hne : i ≠ j) (hpi : σi.ptr = j)
    (hfail : σj.ptr ≠ i ∨ (i.val < j.val ∧ isMatchingPairKind σi.kind σj.kind = false) ∨
      (j.val < i.val ∧ isMatchingPairKind σj.kind σi.kind = false)) : CloseAx n target :=
  let ⟨ax, hax, hp⟩ := wideAx_a2Pair i j σi σj hne hpi hfail
  ⟨ax, hax, fun p h => by
    rcases hp p h with ⟨pat, ⟨rfl, h⟩ | ⟨rfl, h⟩, hp'⟩
    · exact ⟨σi, hsub_i, pat, hp', h⟩
    · exact ⟨σj, hsub_j, pat, hp', h⟩⟩
private def wideAx_a3Cross_close {n : Nat} (i₁ i₂ j₁ j₂ : Fin n) (σi1 σi2 σj1 σj2 : BracketSym n)
    (target : Clause (wideNumVars n)) (h1 : ∀ l ∈ symClause i₁ σi1, l ∈ target)
    (h2 : ∀ l ∈ symClause i₂ σi2, l ∈ target) (h3 : ∀ l ∈ symClause j₁ σj1, l ∈ target)
    (h4 : ∀ l ∈ symClause j₂ σj2, l ∈ target) (hord : i₁.val < i₂.val ∧ i₂.val < j₁.val ∧ j₁.val < j₂.val)
    (hp1 : σi1.ptr = j₁) (hp2 : σi2.ptr = j₂) (hp3 : σj1.ptr = i₁) (hp4 : σj2.ptr = i₂) : CloseAx n target :=
  let ⟨ax, hax, hparts⟩ := wideAx_a3Cross i₁ i₂ j₁ j₂ σi1 σi2 σj1 σj2 hord hp1 hp2 hp3 hp4
  ⟨ax, hax, fun p hp => by rcases hparts p hp with ⟨pat, h | h | h | h, hpat⟩
                           · exact ⟨σi1, h.1 ▸ h1, pat, hpat, h.2⟩
                           · exact ⟨σi2, h.1 ▸ h2, pat, hpat, h.2⟩
                           · exact ⟨σj1, h.1 ▸ h3, pat, hpat, h.2⟩
                           · exact ⟨σj2, h.1 ▸ h4, pat, hpat, h.2⟩⟩
private def wideAx_a2CloseNot {n : Nat} (i q : Fin n) (hne : i ≠ q) (σ τ τ₀ : BracketSym n)
    (hptr : σ.ptr = q) (hτ0 : τ ≠ τ₀) (hτ0_ptr : τ₀.ptr = i)
    (hkFail : τ.kind ≠ τ₀.kind → (i.val < q.val ∧ isMatchingPairKind σ.kind τ.kind = false) ∨
      (q.val < i.val ∧ isMatchingPairKind τ.kind σ.kind = false))
    (target : Clause (wideNumVars n)) (hi : ∀ l ∈ symClause i σ, l ∈ target) (hq : ∀ l ∈ symClause q τ, l ∈ target) :
    CloseAx n target :=
  if hp : τ.ptr = i then
    wideAx_a2Pair_close i q σ τ target hi hq hne hptr (Or.inr (hkFail fun hk => hτ0 (by
      cases τ; cases τ₀; dsimp only at hk hp hτ0_ptr; subst hk; rw [hp, hτ0_ptr])))
  else wideAx_a2Pair_close i q σ τ target hi hq hne hptr (Or.inl hp)
private def symEntriesClause {n : Nat} (entries : List (Fin n × BracketSym n)) : Clause (wideNumVars n) :=
  entries.flatMap fun p => symClause p.1 p.2
private theorem mem_symClause_sub_symEntries {n : Nat} (entries : List (Fin n × BracketSym n))
    {i : Fin n} {σ : BracketSym n} (h : (i, σ) ∈ entries) : ∀ l ∈ symClause i σ, l ∈ symEntriesClause entries :=
  fun _ hl => List.mem_flatMap.mpr ⟨(i, σ), h, hl⟩
private theorem symEntriesClause_avoid {n : Nat} (entries : List (Fin n × BracketSym n)) {i : Fin n}
    (hi : i ∉ entries.map Prod.fst) : ∀ l ∈ symEntriesClause entries, wideVarIdx l.var ≠ i := fun _ hl heq => by
  obtain ⟨p, hp, hlp⟩ := List.mem_flatMap.mp hl; rw [symClauseBits_idx p.1 (encBit p.2) _ hlp] at heq
  exact hi (List.mem_map.mpr ⟨p, hp, heq⟩)
private theorem symEntriesClause_nonTautological {n : Nat} (entries : List (Fin n × BracketSym n))
    (hnd : (entries.map Prod.fst).Nodup) : ClauseNonTautological (symEntriesClause entries) := by
  induction entries with | nil => intro _ ⟨h, _⟩; cases h | cons p ps ih =>
    obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
    have hnt := nonTautological_base_symClauseBits p.1 (encBit p.2) (List.finRange (symBits n))
      (symEntriesClause ps) (ih hps_nd) (symEntriesClause_avoid ps hp_not)
    have sw : ∀ l ∈ symEntriesClause (p :: ps), l ∈ symEntriesClause ps ++ symClause p.1 p.2 := fun l hl =>
      (List.mem_append.mp hl).elim (fun h => List.mem_append_right _ h) (fun h => List.mem_append_left _ h)
    exact fun v ⟨ht, hf⟩ => hnt v ⟨sw _ ht, sw _ hf⟩
private theorem symEntriesClause_indexWidth_le {n : Nat} (entries : List (Fin n × BracketSym n)) :
    wideClauseIndexWidth (symEntriesClause entries) ≤ entries.length := by
  have hsub : ∀ j ∈ wideClauseIndices (symEntriesClause entries), j ∈ entries.map Prod.fst := fun j hj => by
    obtain ⟨l, hl, rfl⟩ := (mem_wideClauseIndices_iff _ j).mp hj; obtain ⟨p, hp, hlp⟩ := List.mem_flatMap.mp hl
    exact List.mem_map.mpr ⟨p, hp, (symClauseBits_idx p.1 (encBit p.2) _ hlp).symm⟩
  simpa [wideClauseIndexWidth, wideClauseIndices, List.length_map] using
    nodup_length_le_of_subset _ (entries.map Prod.fst) (nodup_dedupEq _) hsub
private structure BiFrame (n : Nat) where
  a : Fin n
  symA : BracketSym n
  b : Fin n
  symB : BracketSym n
  deriving DecidableEq
private structure BiState (n : Nat) where
  r0 : Fin n × BracketSym n
  rN : Fin n × BracketSym n
  frames : List (BiFrame n)
  deriving DecidableEq
private def frameValid {n : Nat} (f : BiFrame n) : Prop :=
  f.a.val < f.b.val ∧ (f.symA.kind = .tRed ∨ f.symA.kind = .rRed) ∧
  (f.symB.kind = .tBlue ∨ f.symB.kind = .lBlue)
private def childFrameValid {n : Nat} (fc fp : BiFrame n) : Prop :=
  let m := (fp.a.val + fp.b.val) / 2
  2 ≤ fp.b.val - fp.a.val ∧
  ((fc.a = fp.a ∧ fc.symA = fp.symA ∧ fc.b.val ≤ m ∧
      (fc.b.val = m ∨ (fc.symB.kind = .lBlue ∧ m ≤ fc.symB.ptr.val))) ∨
   (fc.b = fp.b ∧ fc.symB = fp.symB ∧ m ≤ fc.a.val ∧
      (fc.a.val = m ∨ (fc.symA.kind = .rRed ∧ fc.symA.ptr.val ≤ m))))
private def framesChainValid {n : Nat} : List (BiFrame n) → Prop
  | [] => False
  | [f] => frameValid f
  | fc :: fp :: rest => frameValid fc ∧ childFrameValid fc fp ∧ framesChainValid (fp :: rest)
private def rootValid {n : Nat} (r0 rN : Fin n × BracketSym n) (bot : BiFrame n) : Prop :=
  have h0n : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r0.1.isLt
  2 ≤ n ∧ r0.1.val = 0 ∧ rN.1.val = n - 1 ∧
  (r0.2.kind = .tRed ∨ r0.2.kind = .lRed) ∧ (rN.2.kind = .tBlue ∨ rN.2.kind = .rBlue) ∧
  (r0.2.kind = .tRed → bot.a = r0.1 ∧ bot.symA = r0.2) ∧
  (r0.2.kind = .lRed → 0 < r0.2.ptr.val ∧ r0.2.ptr.val + 1 < n ∧
    bot.a = r0.2.ptr ∧ bot.symA = ⟨.rRed, ⟨0, h0n⟩⟩) ∧
  (rN.2.kind = .tBlue → bot.b = rN.1 ∧ bot.symB = rN.2) ∧
  (rN.2.kind = .rBlue → 0 < rN.2.ptr.val ∧ rN.2.ptr.val + 1 < n ∧
    bot.b = rN.2.ptr ∧ bot.symB = ⟨.lBlue, ⟨n - 1, Nat.sub_lt h0n Nat.one_pos⟩⟩)
private def biStateValid {n : Nat} (S : BiState n) : Prop :=
  framesChainValid S.frames ∧ ∃ (hne : S.frames ≠ []), rootValid S.r0 S.rN (S.frames.getLast hne)
private def framesEntriesAux {n : Nat} : List (BiFrame n) → List (Fin n × BracketSym n)
  | [] => []
  | [f] => [(f.a, f.symA), (f.b, f.symB)]
  | fc :: fp :: rest => (if fc.a = fp.a then (fc.b, fc.symB) else (fc.a, fc.symA)) :: framesEntriesAux (fp :: rest)
private def stateEntries {n : Nat} (S : BiState n) : List (Fin n × BracketSym n) :=
  (if S.r0.2.kind = .lRed then [S.r0] else []) ++
  (if S.rN.2.kind = .rBlue then [S.rN] else []) ++ framesEntriesAux S.frames
private theorem childFrameValid_halves {n : Nat} {fc fp : BiFrame n}
    (_hc : frameValid fc) (hcp : childFrameValid fc fp) :
    fc.b.val - fc.a.val ≤ (fp.b.val - fp.a.val + 1) / 2 := by
  rcases hcp with ⟨_, ⟨ha, _, _, _⟩ | ⟨hb, _, _, _⟩⟩ <;>
    [have := congrArg Fin.val ha; have := congrArg Fin.val hb] <;> omega
private theorem framesChain_length_le {n : Nat} : ∀ (fs : List (BiFrame n)), framesChainValid fs →
    ∀ (bot : BiFrame n), (∀ hne : fs ≠ [], fs.getLast hne = bot) →
      fs.length ≤ Nat.clog 2 (bot.b.val - bot.a.val) + 1 := by
  have hpow : ∀ (l : List (BiFrame n)), framesChainValid l → ∀ tp b0, l.head? = some tp →
      (∀ h : l ≠ [], l.getLast h = b0) →
      2 ^ (l.length - 1) * (tp.b.val - tp.a.val - 1) ≤ b0.b.val - b0.a.val - 1 := by
    intro l hl; induction l with | nil => exact False.elim hl | cons x xs ihx => cases xs with
      | nil => intro _ _ ht hb; obtain rfl := Option.some.inj ht; have := hb (List.cons_ne_nil _ _)
               simp at this; subst this; simp
      | cons y ys =>
          intro _ b0 ht hb; obtain rfl := Option.some.inj ht; obtain ⟨hx, hxy, hys⟩ := hl
          have hrec := ihx hys y b0 rfl (fun h => by simpa [List.getLast_cons h] using hb (List.cons_ne_nil _ _))
          have h1 : 2 * (x.b.val - x.a.val - 1) ≤ y.b.val - y.a.val - 1 := by
            have := childFrameValid_halves hx hxy; have := hx.1; have := hxy.1; omega
          rw [show (x :: y :: ys).length - 1 = ((y :: ys).length - 1) + 1 by simp, Nat.pow_succ]
          have hmul := Nat.mul_le_mul_left (2 ^ ((y :: ys).length - 1)) h1
          have : 2 ^ ((y :: ys).length - 1) * 2 * (x.b.val - x.a.val - 1) =
              2 ^ ((y :: ys).length - 1) * (2 * (x.b.val - x.a.val - 1)) := by ring
          omega
  intro fs hch bot hbot; cases fs with | nil => exact False.elim hch | cons hd tl => cases tl with
    | nil => simp
    | cons y ys =>
        obtain ⟨_, hcp, hys⟩ := hch; have hm := hpow (y :: ys) hys y bot rfl
          (fun h => by simpa [List.getLast_cons h] using hbot (List.cons_ne_nil _ _))
        have hmul1 := Nat.mul_le_mul_left (2 ^ ((y :: ys).length - 1))
          (by have := hcp.1; omega : 1 ≤ y.b.val - y.a.val - 1)
        rw [Nat.mul_one] at hmul1; by_cases hlog : Nat.clog 2 (bot.b.val - bot.a.val) ≤ (y :: ys).length - 1
        · exfalso; have h1 := Nat.le_pow_clog (by decide : 1 < 2) (bot.b.val - bot.a.val)
          have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hlog
          have h3 := Nat.le_trans hmul1 hm; have hpos : 0 < 2 ^ ((y :: ys).length - 1) := Nat.two_pow_pos _; omega
        · simp only [List.length_cons] at hlog ⊢; omega
private theorem biStateValid_frames_len {n : Nat} {S : BiState n} (hS : biStateValid S) :
    S.frames.length ≤ Nat.clog 2 n + 1 := by
  obtain ⟨hch, hne, _⟩ := hS
  exact Nat.le_trans (framesChain_length_le S.frames hch (S.frames.getLast hne) (fun _ => rfl))
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (by have := (S.frames.getLast hne).b.isLt; omega)) 1)
private theorem framesEntriesAux_spec {n : Nat} : ∀ (fs : List (BiFrame n)), framesChainValid fs →
    ∀ (hd : BiFrame n), fs.head? = some hd →
      (framesEntriesAux fs).length ≤ fs.length + 1 ∧ ((framesEntriesAux fs).map Prod.fst).Nodup ∧
      (∀ p ∈ framesEntriesAux fs, p.1.val ≤ hd.a.val ∨ hd.b.val ≤ p.1.val) ∧
      (∀ f ∈ fs, (f.a, f.symA) ∈ framesEntriesAux fs ∧ (f.b, f.symB) ∈ framesEntriesAux fs) ∧
      (∀ f_bot (hne : fs ≠ []), fs.getLast hne = f_bot →
        ∀ p ∈ framesEntriesAux fs, f_bot.a.val ≤ p.1.val ∧ p.1.val ≤ f_bot.b.val) := by
  intro fs; induction fs with | nil => exact False.elim | cons fc rest ih => cases rest with
    | nil =>
        intro hch _ hhd; obtain rfl := Option.some.inj hhd; have hfab : fc.a.val < fc.b.val := hch.1
        refine ⟨by simp [framesEntriesAux], by simp [framesEntriesAux, Fin.ne_of_lt hfab],
          fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ Or.inl le_rfl)
            (fun h2 => (List.mem_singleton.mp h2) ▸ Or.inr le_rfl),
          fun f hf => (List.mem_singleton.mp hf) ▸ by simp [framesEntriesAux],
          fun _ _ hfb p hp => by
            simp at hfb; subst hfb; rcases List.mem_cons.mp hp with rfl | h2; exact ⟨le_rfl, Nat.le_of_lt hfab⟩
            obtain rfl := List.mem_singleton.mp h2; exact ⟨Nat.le_of_lt hfab, le_rfl⟩⟩
    | cons fp tl =>
        intro ⟨hfc, hcp, htail⟩ _ hhd; obtain rfl := Option.some.inj hhd
        obtain ⟨hlen_t, hnd_t, hout_t, hmem_t, hbot_t⟩ := ih htail fp rfl
        have hlt_fc : fc.a.val < fc.b.val := hfc.1; dsimp only [framesEntriesAux]
        have hfp_a := (hmem_t fp List.mem_cons_self).1; have hfp_b := (hmem_t fp List.mem_cons_self).2
        have hbot_tail : ∀ fbot (hfb : (fc :: fp :: tl).getLast (List.cons_ne_nil _ _) = fbot),
            (fp :: tl).getLast (List.cons_ne_nil _ _) = fbot := fun fbot hfb => by
          simpa [List.getLast_cons (List.cons_ne_nil fp tl)] using hfb
        rcases hcp with ⟨_, ⟨ha, hsa, hbm, _⟩ | ⟨hb, hsb, hma, _⟩⟩
        · have : fc.a.val = fp.a.val := congrArg Fin.val ha; have hfp_lt : fc.b.val < fp.b.val := by have := hbm; omega
          rw [show (if fc.a = fp.a then (fc.b, fc.symB) else (fc.a, fc.symA)) = (fc.b, fc.symB) by simp [ha]]
          have hnot : fc.b ∉ (framesEntriesAux (fp :: tl)).map Prod.fst := fun hm => by
            obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm; rcases hout_t p hp with h1 | h2 <;> (rw [hpeq] at *; omega)
          refine ⟨by show _ + 1 ≤ (fp :: tl).length + 2; exact Nat.succ_le_succ hlen_t,
            by simp only [List.map_cons]; exact List.nodup_cons.mpr ⟨hnot, hnd_t⟩,
            fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ Or.inr le_rfl)
              fun hpt => (hout_t p hpt).elim (fun h1 => Or.inl (ha ▸ h1)) (fun h2 => Or.inr (by omega)),
            fun f hf => (List.mem_cons.mp hf).elim
              (fun e => by subst e; exact ⟨List.mem_cons_of_mem _ (ha ▸ hsa ▸ hfp_a), List.mem_cons_self⟩)
              (fun hft => ⟨List.mem_cons_of_mem _ (hmem_t f hft).1, List.mem_cons_of_mem _ (hmem_t f hft).2⟩),
            fun fbot _ hfb p hp => (List.mem_cons.mp hp).elim (fun e => by
              subst e; have h1 := hbot_t fbot (List.cons_ne_nil _ _) (hbot_tail fbot hfb) (fp.a, fp.symA) hfp_a
              have h2 := hbot_t fbot (List.cons_ne_nil _ _) (hbot_tail fbot hfb) (fp.b, fp.symB) hfp_b
              dsimp only at h1 h2 ⊢; omega) (hbot_t fbot (List.cons_ne_nil _ _) (hbot_tail fbot hfb) p)⟩
        · have : fc.b.val = fp.b.val := congrArg Fin.val hb
          have hfp_lt : fp.a.val < fc.a.val := by have := hma; have := fp.a.isLt; omega
          rw [show (if fc.a = fp.a then (fc.b, fc.symB) else (fc.a, fc.symA)) = (fc.a, fc.symA) by
            simp [Fin.ne_of_gt hfp_lt]]
          have hnot : fc.a ∉ (framesEntriesAux (fp :: tl)).map Prod.fst := fun hm => by
            obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm; rcases hout_t p hp with h1 | h2 <;> (rw [hpeq] at *; omega)
          refine ⟨by show _ + 1 ≤ (fp :: tl).length + 2; exact Nat.succ_le_succ hlen_t,
            by simp only [List.map_cons]; exact List.nodup_cons.mpr ⟨hnot, hnd_t⟩,
            fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ Or.inl le_rfl)
              fun hpt => (hout_t p hpt).elim (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (hb ▸ h2)),
            fun f hf => (List.mem_cons.mp hf).elim
              (fun e => by subst e; exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (hb ▸ hsb ▸ hfp_b)⟩)
              (fun hft => ⟨List.mem_cons_of_mem _ (hmem_t f hft).1, List.mem_cons_of_mem _ (hmem_t f hft).2⟩),
            fun fbot _ hfb p hp => (List.mem_cons.mp hp).elim (fun e => by
              subst e; have h1 := hbot_t fbot (List.cons_ne_nil _ _) (hbot_tail fbot hfb) (fp.a, fp.symA) hfp_a
              have h2 := hbot_t fbot (List.cons_ne_nil _ _) (hbot_tail fbot hfb) (fp.b, fp.symB) hfp_b
              dsimp only at h1 h2 ⊢; omega) (hbot_t fbot (List.cons_ne_nil _ _) (hbot_tail fbot hfb) p)⟩
private theorem stateEntries_spec {n : Nat} {S : BiState n} (hS : biStateValid S) :
    (stateEntries S).length ≤ Nat.clog 2 n + 4 ∧ ((stateEntries S).map Prod.fst).Nodup ∧
    (∀ f ∈ S.frames, (f.a, f.symA) ∈ stateEntries S ∧ (f.b, f.symB) ∈ stateEntries S) ∧
    (S.r0 ∈ stateEntries S) ∧ (S.rN ∈ stateEntries S) := by
  have hframes_len := biStateValid_frames_len hS
  obtain ⟨hch, hne, h2, hr0v, hrNv, hr0k, hrNk, hr0t, hr0l, hrNt, hrNr⟩ := hS
  obtain ⟨hlen_f, hnd_f, _, hmem_f, hbot_f⟩ := framesEntriesAux_spec S.frames hch _ (List.head?_eq_some_head hne)
  have hbot_in := hbot_f (S.frames.getLast hne) hne rfl; have hlen_le : (stateEntries S).length ≤ Nat.clog 2 n + 4 := by
    dsimp only [stateEntries]; rw [List.length_append, List.length_append]
    have : (if S.r0.2.kind = .lRed then [S.r0] else []).length ≤ 1 := by split_ifs <;> simp
    have : (if S.rN.2.kind = .rBlue then [S.rN] else []).length ≤ 1 := (by split_ifs <;> simp); omega
  have hnd : ((stateEntries S).map Prod.fst).Nodup := by
    dsimp only [stateEntries]; rw [List.map_append, List.map_append]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨by split_ifs <;> simp, by split_ifs <;> simp, ?_⟩, hnd_f, ?_⟩
    · intro x hx y hy heq; split_ifs at hx <;> simp at hx; split_ifs at hy <;> simp at hy; subst hx hy
      have : S.r0.1.val = S.rN.1.val := congrArg Fin.val heq; omega
    · intro x hx y hy heq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; rcases List.mem_append.mp hx with h0x | hNx
      · by_cases h0 : S.r0.2.kind = .lRed <;> simp [h0] at h0x; subst h0x
        have := (hr0l h0).1; have := congrArg Fin.val (hr0l h0).2.2.1; have := hbot_in p hp
        have := congrArg Fin.val heq; omega
      · by_cases hN : S.rN.2.kind = .rBlue <;> simp [hN] at hNx; subst hNx
        have := (hrNr hN).2.1; have := congrArg Fin.val (hrNr hN).2.2.1; have := hbot_in p hp
        have := congrArg Fin.val heq; omega
  have hmem_all : ∀ f ∈ S.frames, (f.a, f.symA) ∈ stateEntries S ∧ (f.b, f.symB) ∈ stateEntries S :=
    fun f hf => ⟨List.mem_append_right _ (hmem_f f hf).1, List.mem_append_right _ (hmem_f f hf).2⟩
  refine ⟨hlen_le, hnd, hmem_all, ?_, ?_⟩
  · rcases hr0k with ht | hl
    · obtain ⟨ha, hsa⟩ := hr0t ht; have hm := (hmem_all _ (List.getLast_mem hne)).1; rwa [ha, hsa] at hm
    · exact List.mem_append_left _ (List.mem_append_left _ (by simp [hl]))
  · rcases hrNk with ht | hr'
    · obtain ⟨hb, hsb⟩ := hrNt ht; have hm := (hmem_all _ (List.getLast_mem hne)).2; rwa [hb, hsb] at hm
    · exact List.mem_append_left _ (List.mem_append_right _ (by simp [hr']))
private def frameDigit {n : Nat} (fc fp : BiFrame n) : Nat :=
  let m := (fp.a.val + fp.b.val) / 2; let margin := if fc.b < fp.b then 2 * (fc.b.val - fp.a.val)
    else if fc.symA.kind = .rRed ∧ fp.a.val ≤ fc.symA.ptr.val ∧ fc.symA.ptr.val ≤ m then
      2 * (fc.symA.ptr.val - fp.a.val) + 1
    else 2 * (m - fp.a.val) + 1
  margin * (n + 1) + (fc.b.val - fc.a.val)
private def digitsVal (base : Nat) (maxLen : Nat) : List Nat → Nat
  | [] => let rec pads : Nat → Nat | 0 => 0 | k + 1 => pads k * base + (base - 1); pads maxLen
  | d :: ds => match maxLen with | 0 => 0 | k + 1 => d * base ^ k + digitsVal base k ds
private theorem digitsVal_lt_pow {base : Nat} (hb : 2 ≤ base) :
    ∀ (k : Nat) (ds : List Nat), (∀ d ∈ ds, d < base) → digitsVal base k ds < base ^ k
  | 0, [], _ => by simp [digitsVal, digitsVal.pads]
  | 0, _ :: _, _ => by simp [digitsVal]
  | k + 1, [], _ => by
      suffices h : ∀ m : Nat, digitsVal.pads base m < base ^ m from h (k + 1)
      intro m; induction m with
      | zero => simp [digitsVal.pads]
      | succ m ihm =>
          dsimp only [digitsVal.pads]; rw [Nat.pow_succ]
          have hmul : (digitsVal.pads base m + 1) * base ≤ base ^ m * base := Nat.mul_le_mul_right base ihm
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  | k + 1, d :: ds, hlt => by
      dsimp only [digitsVal]; have := hlt d List.mem_cons_self
      have := digitsVal_lt_pow hb k ds fun x hx => hlt x (List.mem_cons_of_mem d hx)
      rw [Nat.pow_succ, Nat.mul_comm (base ^ k) base]; nlinarith
private theorem digitsVal_strict_lt_of_prefix {base : Nat} (hb : 2 ≤ base) :
    ∀ (k : Nat) (xs ys : List Nat), xs.length ≤ k → ys.length ≤ k →
      (∀ d ∈ xs, d < base) → (∀ d ∈ ys, d < base) →
      (∃ (pref : List Nat) (x y : Nat) (xt yt : List Nat), xs = pref ++ x :: xt ∧ ys = pref ++ y :: yt ∧ x < y) →
      digitsVal base k xs < digitsVal base k ys
  | 0, xs, _, hx, _, _, _, ⟨_, _, _, _, _, h1, _⟩ => by rw [h1] at hx; simp at hx
  | k + 1, xs, ys, hx, hy, hbx, hby, ⟨pref, x, y, xt, yt, h1, h2, hxy⟩ => by
      cases pref with
      | nil =>
          simp only [List.nil_append] at h1 h2; subst h1 h2; dsimp only [digitsVal]
          have := digitsVal_lt_pow hb k xt fun d hd => hbx d (List.mem_cons_of_mem _ hd)
          have := hby y List.mem_cons_self; have : 0 < base ^ k := Nat.pow_pos (by omega); nlinarith
      | cons p ps =>
          simp only [List.cons_append] at h1 h2; subst h1 h2; dsimp only [digitsVal]
          rw [List.length_cons, List.length_append] at hx hy
          have := digitsVal_strict_lt_of_prefix hb k (ps ++ x :: xt) (ps ++ y :: yt)
            (by rw [List.length_append]; simp only [List.length_cons] at hx ⊢; omega)
            (by rw [List.length_append]; simp only [List.length_cons] at hy ⊢; omega)
            (fun d hd => hbx d (List.mem_cons_of_mem _ hd)) (fun d hd => hby d (List.mem_cons_of_mem _ hd))
            ⟨ps, x, y, xt, yt, rfl, rfl, hxy⟩
          omega
private theorem digitsVal_strict_lt_push {base : Nat} (hb : 2 ≤ base) :
    ∀ (k : Nat) (xs : List Nat) (d : Nat), xs.length < k → (∀ x ∈ xs, x < base) → d < base - 1 →
      digitsVal base k (xs ++ [d]) < digitsVal base k xs
  | 0, _, _, h, _, _ => by omega
  | k + 1, [], d, _, _, hd => by
      simp only [List.nil_append, digitsVal]; have := digitsVal_lt_pow hb k [] (fun _ h => by cases h)
      have hpad : ∀ m : Nat, digitsVal.pads base m = base ^ m - 1 := fun m => by
        induction m with | zero => rfl | succ m ihm =>
          dsimp only [digitsVal.pads]; rw [ihm, Nat.pow_succ]; have hpos : 1 ≤ base ^ m := Nat.pow_pos (by omega)
          zify [hpos, show 1 ≤ base by omega, show 1 ≤ base ^ m * base from Nat.mul_pos hpos (by omega)]; ring
      rw [hpad (k + 1), Nat.pow_succ, hpad k]
      have hmul1 : (d + 1) * base ^ k ≤ (base - 1) * base ^ k := Nat.mul_le_mul_right _ (by omega)
      have h_eq : (base - 1) * base ^ k + base ^ k = base ^ k * base := by
        rw [Nat.mul_comm (base ^ k) base, ← Nat.succ_mul]; congr 1; omega
      have : 1 ≤ base ^ k := Nat.pow_pos (by omega); rw [Nat.add_mul, Nat.one_mul] at hmul1; omega
  | k + 1, x :: xs, d, hlen, hbx, hd => by
      simp only [List.cons_append, digitsVal]
      exact Nat.add_lt_add_left (digitsVal_strict_lt_push hb k xs d (by simp at hlen; omega)
        (fun y hy => hbx y (List.mem_cons_of_mem _ hy)) hd) _
private def frameDigitsAux {n : Nat} : List (BiFrame n) → List Nat
  | [] | [_] => []
  | fc :: fp :: rest => frameDigit fc fp :: frameDigitsAux (fp :: rest)
private def bisectMeasure (n : Nat) (S : BiState n) : Nat :=
  digitsVal ((2 * n + 2) * (n + 1) + 2) (Nat.clog 2 n + 2) (frameDigitsAux S.frames).reverse
private theorem frameDigit_lt {n : Nat} {fc fp : BiFrame n}
    (_hfc : frameValid fc) (_hcp : childFrameValid fc fp) : frameDigit fc fp < (2 * n + 2) * (n + 1) + 1 := by
  dsimp only [frameDigit]; have : fc.b.val - fc.a.val < n + 1 := by have := fc.b.isLt; omega
  have hmarg : (if fc.b < fp.b then 2 * (fc.b.val - fp.a.val)
      else if fc.symA.kind = .rRed ∧ fp.a.val ≤ fc.symA.ptr.val ∧ fc.symA.ptr.val ≤ (fp.a.val + fp.b.val) / 2 then
        2 * (fc.symA.ptr.val - fp.a.val) + 1 else 2 * ((fp.a.val + fp.b.val) / 2 - fp.a.val) + 1) ≤ 2 * n + 1 := by
    split_ifs <;> [have := fc.b.isLt; have := fc.symA.ptr.isLt; have := fp.b.isLt] <;> omega
  nlinarith
private theorem mul_add_lt_mul {a b k B : Nat} (ha : a < B) (hb : b < k) : a * k + b < B * k := by
  rw [Nat.lt_iff_add_one_le] at ha; have hm := Nat.mul_le_mul_right k ha; rw [Nat.add_mul, Nat.one_mul] at hm; omega
private theorem mul_add_inj {B a₁ b₁ a₂ b₂ : Nat} (hb1 : b₁ < B) (hb2 : b₂ < B)
    (h : a₁ * B + b₁ = a₂ * B + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  exact ⟨ha, by rw [ha] at h; omega⟩
private def symCode (n : Nat) (σ : BracketSym n) : Nat := σ.kind.toFin6.val * n + σ.ptr.val
private theorem symCode_lt {n : Nat} (σ : BracketSym n) : symCode n σ < 6 * n :=
  mul_add_lt_mul σ.kind.toFin6.isLt σ.ptr.isLt
private theorem symCode_inj {n : Nat} {σ₁ σ₂ : BracketSym n} (h : symCode n σ₁ = symCode n σ₂) : σ₁ = σ₂ := by
  obtain ⟨hk, hp⟩ := mul_add_inj σ₁.ptr.isLt σ₂.ptr.isLt h; have hk' : σ₁.kind = σ₂.kind := by
    rw [← BracketKind.ofFin6_toFin6 σ₁.kind, ← BracketKind.ofFin6_toFin6 σ₂.kind, Fin.ext hk]
  cases σ₁; cases σ₂; dsimp at hk' hp; rw [hk', Fin.ext hp]
private def frameCode (n : Nat) (f : BiFrame n) : Nat :=
  (f.a.val * (6 * n) + symCode n f.symA) * (6 * n * n) + (f.b.val * (6 * n) + symCode n f.symB)
private theorem frameCode_lt {n : Nat} (f : BiFrame n) : frameCode n f < 36 * n ^ 4 := by
  have h1 : frameCode n f < 6 * n * n * (6 * n * n) :=
    mul_add_lt_mul (mul_add_lt_mul f.a.isLt (symCode_lt f.symA) |>.trans_eq (Nat.mul_comm _ n |>.symm ▸ by ring))
      (mul_add_lt_mul f.b.isLt (symCode_lt f.symB) |>.trans_eq (by ring))
  exact h1.trans_eq (by ring)
private theorem frameCode_inj {n : Nat} {f₁ f₂ : BiFrame n} (h : frameCode n f₁ = frameCode n f₂) : f₁ = f₂ := by
  have hbnd : ∀ x : Fin n, ∀ σ : BracketSym n, x.val * (6 * n) + symCode n σ < 6 * n * n := fun x σ =>
    (mul_add_lt_mul x.isLt (symCode_lt σ)).trans_eq (by ring)
  obtain ⟨hpA, hpB⟩ := mul_add_inj (hbnd f₁.b f₁.symB) (hbnd f₂.b f₂.symB) h
  obtain ⟨ha, hsA⟩ := mul_add_inj (symCode_lt f₁.symA) (symCode_lt f₂.symA) hpA
  obtain ⟨hb, hsB⟩ := mul_add_inj (symCode_lt f₁.symB) (symCode_lt f₂.symB) hpB
  cases f₁; cases f₂; dsimp only at ha hsA hb hsB; rw [Fin.ext ha, Fin.ext hb, symCode_inj hsA, symCode_inj hsB]
private def listCode (B : Nat) : List Nat → Nat | [] => 0 | x :: xs => listCode B xs * B + (x + 1)
private theorem listCode_lt {B : Nat} (hB : 2 ≤ B) :
    ∀ (xs : List Nat), (∀ x ∈ xs, x + 1 < B) → listCode B xs < B ^ xs.length
  | [], _ => by simp [listCode]
  | x :: xs, hx => (mul_add_lt_mul (listCode_lt hB xs fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (hx x List.mem_cons_self)).trans_eq (by rw [List.length_cons, Nat.pow_succ])
private theorem listCode_inj {B : Nat} : ∀ (xs ys : List Nat), (∀ x ∈ xs, x + 1 < B) → (∀ y ∈ ys, y + 1 < B) →
    listCode B xs = listCode B ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, hy, h => by dsimp only [listCode] at h; have := hy y List.mem_cons_self; omega
  | x :: _, [], hx, _, h => by dsimp only [listCode] at h; have := hx x List.mem_cons_self; omega
  | x :: xs, y :: ys, hx, hy, h => by
      obtain ⟨hdiv, hxy⟩ := mul_add_inj (hx x List.mem_cons_self) (hy y List.mem_cons_self) h
      rw [show x = y by omega, listCode_inj xs ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz)) hdiv]
private def stateCode (n : Nat) (S : BiState n) : Nat :=
  let B := 36 * n ^ 4 + 2
  ((listCode B (S.frames.map (frameCode n)) * (6 * n * n) + (S.r0.1.val * (6 * n) + symCode n S.r0.2)) *
    (6 * n * n) + (S.rN.1.val * (6 * n) + symCode n S.rN.2))
private theorem stateCode_lt {n : Nat} (_hn : 2 ≤ n) {S : BiState n} (hS : biStateValid S) :
    stateCode n S < (36 * n ^ 4 + 2) ^ (Nat.clog 2 n + 3) := by
  let B := 36 * n ^ 4 + 2; let A := 6 * n * n
  have hcF : listCode B (S.frames.map (frameCode n)) < B ^ (Nat.clog 2 n + 1) := by
    have h1 := listCode_lt (by omega : 2 ≤ B) (S.frames.map (frameCode n)) fun x hx => by
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; have := frameCode_lt f; omega
    rw [List.length_map] at h1; exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (biStateValid_frames_len hS))
  have hr : ∀ x : Fin n, ∀ σ : BracketSym n, x.val * (6 * n) + symCode n σ < A := fun x σ =>
    (mul_add_lt_mul x.isLt (symCode_lt σ)).trans_eq (by dsimp [A]; ring)
  have h2 : stateCode n S < B ^ (Nat.clog 2 n + 1) * (A * A) :=
    (mul_add_lt_mul (mul_add_lt_mul hcF (hr S.r0.1 S.r0.2)) (hr S.rN.1 S.rN.2)).trans_eq (by rw [Nat.mul_assoc])
  have hsq : A * A = 36 * n ^ 4 := by dsimp [A]; ring
  have hAB : A * A ≤ B * B := Nat.le_trans (by dsimp [B]; omega) (Nat.le_mul_of_pos_right B (by omega))
  exact lt_of_lt_of_le h2 (by
    rw [show Nat.clog 2 n + 3 = (Nat.clog 2 n + 1) + 2 from by omega, Nat.pow_add B (Nat.clog 2 n + 1) 2, Nat.pow_two]
    exact Nat.mul_le_mul_left _ hAB)
private theorem stateCode_inj {n : Nat} {S₁ S₂ : BiState n} (h : stateCode n S₁ = stateCode n S₂) : S₁ = S₂ := by
  have hbnd : ∀ x : Fin n, ∀ σ : BracketSym n, x.val * (6 * n) + symCode n σ < 6 * n * n := fun x σ =>
    (mul_add_lt_mul x.isLt (symCode_lt σ)).trans_eq (by ring)
  obtain ⟨hA, hcN⟩ := mul_add_inj (hbnd S₁.rN.1 S₁.rN.2) (hbnd S₂.rN.1 S₂.rN.2) h
  obtain ⟨hF, hc0⟩ := mul_add_inj (hbnd S₁.r0.1 S₁.r0.2) (hbnd S₂.r0.1 S₂.r0.2) hA
  have hfs := List.map_injective_iff.mpr (fun _ _ e => frameCode_inj e) <|
    listCode_inj _ _ (fun x hx => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; have := frameCode_lt f; omega)
      (fun y hy => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy; have := frameCode_lt f; omega) hF
  obtain ⟨hr0_1, hr0_2⟩ := mul_add_inj (symCode_lt S₁.r0.2) (symCode_lt S₂.r0.2) hc0
  obtain ⟨hrN_1, hrN_2⟩ := mul_add_inj (symCode_lt S₁.rN.2) (symCode_lt S₂.rN.2) hcN
  cases S₁; cases S₂; dsimp only at hr0_1 hr0_2 hrN_1 hrN_2 hfs
  rw [Prod.ext (Fin.ext hr0_1) (symCode_inj hr0_2), Prod.ext (Fin.ext hrN_1) (symCode_inj hrN_2), hfs]
private abbrev MemoIn (n W : Nat) (Pm : Nat × Nat → Prop)
    (b : DAGResBuilder (wideBrCNF n)) (m : List (Nat × Nat)) : Prop :=
  (∀ st ∈ b.steps, wideClauseIndexWidth st.clause ≤ W) ∧ (∀ st ∈ b.steps, ClauseNonTautological st.clause) ∧
  (m.map Prod.fst).Nodup ∧ (∀ p ∈ m, p.1 < (36 * n ^ 4 + 2) ^ (Nat.clog 2 n + 3)) ∧
  (∀ p ∈ m, ∀ S' : BiState n, biStateValid S' → stateCode n S' = p.1 →
    b.clauses[p.2]? = some (symEntriesClause (stateEntries S'))) ∧
  (∀ p ∈ m, Pm p)
private abbrev MemoStep (n W : Nat) (Pm : Nat × Nat → Prop)
    (b0 : DAGResBuilder (wideBrCNF n)) (m0 : List (Nat × Nat))
    (b1 : DAGResBuilder (wideBrCNF n)) (m1 : List (Nat × Nat)) : Prop :=
  m0.length ≤ m1.length ∧ (∀ p ∈ m0, p ∈ m1) ∧
  (∀ (j : Nat) (cl : Clause (wideNumVars n)), b0.clauses[j]? = some cl → b1.clauses[j]? = some cl) ∧
  MemoIn n W Pm b1 m1
private abbrev MemoClauseRes (n W bound : Nat) (Pm : Nat × Nat → Prop)
    (b0 : DAGResBuilder (wideBrCNF n)) (m0 : List (Nat × Nat)) (tgt : Clause (wideNumVars n)) : Type :=
  { r : DAGResBuilder (wideBrCNF n) × List (Nat × Nat) × Nat //
    r.1.steps.length ≤ b0.steps.length + (r.2.1.length - m0.length) * (900 * n ^ 2) + bound ∧
    (∃ cL, r.1.clauses[r.2.2]? = some cL ∧ ∀ l ∈ cL, l ∈ tgt) ∧ MemoStep n W Pm b0 m0 r.1 r.2.1 }
private abbrev MemoStateRes (n W : Nat) (S : BiState n)
    (b0 : DAGResBuilder (wideBrCNF n)) (m0 : List (Nat × Nat)) : Type :=
  { r : DAGResBuilder (wideBrCNF n) × List (Nat × Nat) × Nat //
    r.1.steps.length ≤ b0.steps.length + (r.2.1.length - m0.length) * (900 * n ^ 2) ∧
    r.1.clauses[r.2.2]? = some (symEntriesClause (stateEntries S)) ∧
    MemoStep n W (fun p => p ∈ m0 ∨ ∃ S' : BiState n,
      biStateValid S' ∧ stateCode n S' = p.1 ∧ bisectMeasure n S' ≤ bisectMeasure n S) b0 m0 r.1 r.2.1 }
private theorem memoIn_mono {n W : Nat} {Pm₁ Pm₂ : Nat × Nat → Prop} {b1 b2 : DAGResBuilder (wideBrCNF n)}
    {m : List (Nat × Nat)} (h : MemoIn n W Pm₁ b1 m)
    (hmo : ∀ (j : Nat) (cl : Clause (wideNumVars n)), b1.clauses[j]? = some cl → b2.clauses[j]? = some cl)
    (hw : ∀ st ∈ b2.steps, wideClauseIndexWidth st.clause ≤ W)
    (hnt : ∀ st ∈ b2.steps, ClauseNonTautological st.clause) (hpm : ∀ p ∈ m, Pm₁ p → Pm₂ p) :
    MemoIn n W Pm₂ b2 m :=
  ⟨hw, hnt, h.2.2.1, h.2.2.2.1, fun p hp S' hS' heq => hmo _ _ (h.2.2.2.2.1 p hp S' hS' heq),
    fun p hp => hpm p hp (h.2.2.2.2.2 p hp)⟩
private theorem memoStep_static {n W : Nat} {Pm₁ Pm₂ : Nat × Nat → Prop}
    {b0 b1 b2 : DAGResBuilder (wideBrCNF n)} {m0 m1 : List (Nat × Nat)}
    (h1 : MemoStep n W Pm₁ b0 m0 b1 m1)
    (hmo : ∀ (j : Nat) (cl : Clause (wideNumVars n)), b1.clauses[j]? = some cl → b2.clauses[j]? = some cl)
    (hw : ∀ st ∈ b2.steps, wideClauseIndexWidth st.clause ≤ W)
    (hnt : ∀ st ∈ b2.steps, ClauseNonTautological st.clause) (hpm : ∀ p ∈ m1, Pm₁ p → Pm₂ p) :
    MemoStep n W Pm₂ b0 m0 b2 m1 :=
  ⟨h1.1, h1.2.1, fun j cl hj => hmo j cl (h1.2.2.1 j cl hj), memoIn_mono h1.2.2.2 hmo hw hnt hpm⟩
private theorem find_fst_eq {α β : Type*} [BEq α] [LawfulBEq α] {xs : List (α × β)} {q a : α} {b : β}
    (h : xs.find? (fun p => p.1 == q) = some (a, b)) : a = q :=
  eq_of_beq (List.find?_some (p := fun p : α × β => p.1 == q) h)
private def findEntry? {n : Nat} (es : List (Fin n × BracketSym n)) (q : Fin n) :
    { σ : BracketSym n // (q, σ) ∈ es } ⊕ { _u : Unit // q ∉ es.map Prod.fst } :=
  match hf : es.find? (fun p => p.1 == q) with
  | some (_, σ) => Sum.inl ⟨σ, find_fst_eq hf ▸ List.mem_of_find?_eq_some hf⟩
  | none => Sum.inr ⟨(), fun hm => by
      obtain ⟨e, he, hee⟩ := List.mem_map.mp hm
      have hfn := List.find?_eq_none.mp hf e he; simp [hee] at hfn⟩
private def fold_resolveSyms_memo {n : Nat} {W : Nat} (hW4 : 4 ≤ W) (perSym : Nat) (Pm : Nat × Nat → Prop)
    (b : DAGResBuilder (wideBrCNF n)) (memo : List (Nat × Nat)) (entries : List (Fin n × BracketSym n))
    (i : Fin n) (hi : i ∉ entries.map Prod.fst) (hW : entries.length + 1 ≤ W) (hnd : (entries.map Prod.fst).Nodup)
    (syms : List (BracketSym n))
    (stepFn : ∀ (σ : BracketSym n) (bCur : DAGResBuilder (wideBrCNF n)) (mCur : List (Nat × Nat)),
      MemoIn n W Pm bCur mCur → MemoClauseRes n W perSym Pm bCur mCur (symEntriesClause entries ++ symClause i σ))
    (hIn : MemoIn n W Pm b memo) :
    { out : DAGResBuilder (wideBrCNF n) × List (Nat × Nat) × List (BracketSym n × Nat) //
      out.1.steps.length ≤ b.steps.length + (out.2.1.length - memo.length) * (900 * n ^ 2) + syms.length * perSym ∧
      (∀ σ ∈ syms, ∃ idx, (σ, idx) ∈ out.2.2) ∧
      (∀ pr ∈ out.2.2,
        ∃ cL, out.1.clauses[pr.2]? = some cL ∧ ∀ l ∈ cL, l ∈ symEntriesClause entries ++ symClause i pr.1) ∧
      MemoStep n W Pm b memo out.1 out.2.1 } :=
  match syms with
  | [] => ⟨(b, memo, []), by simp, (fun _ h => by cases h), (fun _ h => by cases h),
      le_rfl, (fun _ h => h), (fun _ _ h => h), hIn⟩
  | σ :: rest => by
      obtain ⟨⟨b₁, m₁, idx⟩, hl1, hc1, hs1⟩ := stepFn σ b memo hIn; obtain ⟨⟨b₂, m₂, pairs⟩, hl2, hcov2, hpr2, hs2⟩ :=
        fold_resolveSyms_memo hW4 perSym Pm b₁ m₁ entries i hi hW hnd rest stepFn hs1.2.2.2
      dsimp only at hl1 hl2
      refine ⟨(b₂, m₂, (σ, idx) :: pairs), ?_, fun σ' hσ' => ?_, fun pr hpr => ?_,
        le_trans hs1.1 hs2.1, fun p hp => hs2.2.1 p (hs1.2.1 p hp),
        fun j cl hj => hs2.2.2.1 j cl (hs1.2.2.1 j cl hj), hs2.2.2.2⟩
      · have hlen12 : (m₂.length - m₁.length) * (900 * n ^ 2) + (m₁.length - memo.length) * (900 * n ^ 2) =
            (m₂.length - memo.length) * (900 * n ^ 2) := by
          rw [← Nat.add_mul]; congr 1; exact Nat.sub_add_sub_cancel hs2.1 hs1.1
        have hres := Nat.add_mul rest.length 1 perSym; rw [Nat.one_mul] at hres
        change b₂.steps.length ≤ b.steps.length + (m₂.length - memo.length) * (900 * n ^ 2) +
          (rest.length + 1) * perSym
        rw [hres]
        calc b₂.steps.length ≤ b₁.steps.length + (m₂.length - m₁.length) * (900 * n ^ 2) + rest.length * perSym := hl2
          _ ≤ b.steps.length + ((m₂.length - m₁.length) * (900 * n ^ 2) + (m₁.length - memo.length) * (900 * n ^ 2)) +
              (rest.length * perSym + perSym) := by omega
          _ = b.steps.length + (m₂.length - memo.length) * (900 * n ^ 2) +
              (rest.length * perSym + perSym) := by rw [hlen12]
      · rcases List.mem_cons.mp hσ' with rfl | hrest
        · exact ⟨idx, List.mem_cons_self⟩
        · obtain ⟨idx', hm'⟩ := hcov2 σ' hrest; exact ⟨idx', List.mem_cons_of_mem _ hm'⟩
      · rcases List.mem_cons.mp hpr with rfl | hrest
        · obtain ⟨cL, hcL, hsubL⟩ := hc1; exact ⟨cL, hs2.2.2.1 idx cL hcL, hsubL⟩
        · exact hpr2 pr hrest
private def resolveAtEntry {n : Nat} (hn : 1 ≤ n) (W perLeaf : Nat) (hW4 : 4 ≤ W)
    (b0 : DAGResBuilder (wideBrCNF n)) (entries : List (Fin n × BracketSym n))
    (q : Fin n) (hq : q ∉ entries.map Prod.fst) (hW : entries.length + 1 ≤ W) (hnd : (entries.map Prod.fst).Nodup)
    (onOther : ∀ τ : BracketSym n, { p : Nat × Clause (wideNumVars n) //
        b0.clauses[p.1]? = some p.2 ∧ ∀ l ∈ p.2, l ∈ symEntriesClause entries ++ symClause q τ } ⊕
      CloseAx n (symEntriesClause entries ++ symClause q τ))
    (hpl : ∀ τ, match onOther τ with | .inl _ => True | .inr _ => 2 ≤ perLeaf)
    (hb_w : ∀ st ∈ b0.steps, wideClauseIndexWidth st.clause ≤ W)
    (hb_nt : ∀ st ∈ b0.steps, ClauseNonTautological st.clause) :
    { p : DAGResBuilder (wideBrCNF n) × Nat //
      p.1.steps.length ≤ b0.steps.length + (max 2 (perLeaf + 1) + 1) * (16 * max 1 n) ∧
      (∀ (j : Nat) (cl : Clause (wideNumVars n)), b0.clauses[j]? = some cl → p.1.clauses[j]? = some cl) ∧
      p.1.clauses[p.2]? = some (symEntriesClause entries) ∧
      (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧
      (∀ st ∈ p.1.steps, ClauseNonTautological st.clause) } := by
  let onSym : ∀ (τ : BracketSym n) (bCur : DAGResBuilder (wideBrCNF n)),
      (∀ (j : Nat) (cl : Clause (wideNumVars n)), b0.clauses[j]? = some cl → bCur.clauses[j]? = some cl) →
      (∀ st ∈ bCur.steps, wideClauseIndexWidth st.clause ≤ W) → (∀ st ∈ bCur.steps, ClauseNonTautological st.clause) →
      { p : DAGResBuilder (wideBrCNF n) × Nat // p.1.steps.length ≤ bCur.steps.length + perLeaf ∧
        (∀ (j : Nat) (cl : Clause (wideNumVars n)), bCur.clauses[j]? = some cl → p.1.clauses[j]? = some cl) ∧
        (∃ cL, p.1.clauses[p.2]? = some cL ∧ ∀ l ∈ cL, l ∈ symEntriesClause entries ++ symClause q τ) ∧
        (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧
        (∀ st ∈ p.1.steps, ClauseNonTautological st.clause) } := fun τ bCur hmono0 hwCur hntCur => by
    have hpt := hpl τ; match hm : onOther τ with
    | .inl ⟨(idx, cL), hcL, hsub⟩ =>
        exact ⟨(bCur, idx), Nat.le_add_right _ _, fun _ _ h => h, ⟨cL, hmono0 _ _ hcL, hsub⟩, hwCur, hntCur⟩
    | .inr ⟨ax, hax, hparts⟩ =>
        have h2 : 2 ≤ perLeaf := by rw [hm] at hpt; exact hpt
        obtain ⟨⟨b', outIdx⟩, hlen, hmono, hget, hw, hnt⟩ := closeFromWideAxiomEntries W hW4 bCur hwCur hntCur ax hax
          (symEntriesClause ((q, τ) :: entries)) (Nat.le_trans (symEntriesClause_indexWidth_le _) (by simpa using hW))
          (symEntriesClause_nonTautological _ (List.nodup_cons.mpr ⟨hq, hnd⟩))
          (fun p hp => let ⟨η, hsub, pat, hpat, hev⟩ := hparts p hp
            ⟨η, fun l hl => (List.mem_append.mp (hsub l hl)).elim (List.mem_append_right _) (List.mem_append_left _),
              pat, hpat, hev⟩)
        exact ⟨(b', outIdx), Nat.le_trans hlen (Nat.add_le_add_left h2 _), hmono, ⟨_, hget, fun l hl =>
          (List.mem_append.mp hl).elim (List.mem_append_right _) (List.mem_append_left _)⟩, hw, hnt⟩
  obtain ⟨⟨b', outIdx⟩, hlen, hmono, hget, hw, hnt⟩ := widthTreeResolveAt hn q W perLeaf hW4 b0
    (symEntriesClause entries) (symEntriesClause_nonTautological entries hnd) (symEntriesClause_avoid entries hq)
    (Nat.le_trans (Nat.add_le_add_right (symEntriesClause_indexWidth_le entries) 1) hW) onSym
    (List.finRange (symBits n)) [] (fun _ => false) (List.nodup_finRange _) List.nodup_nil
    (fun _ _ h => List.not_mem_nil.elim h) (fun k => Or.inl (List.mem_finRange k)) b0 (fun _ _ h => h) hb_w hb_nt
  have h2pow : 2 ^ (List.finRange (symBits n)).length ≤ 16 * max 1 n := by
    rw [List.length_finRange]; exact two_pow_symBits_le n
  have hmul := Nat.mul_le_mul_right (max 2 (perLeaf + 1) + 1) h2pow; rw [Nat.mul_comm (16 * max 1 n)] at hmul
  rw [show symEntriesClause entries ++ symClauseBits q (fun _ => false) [] = symEntriesClause entries by
    simp [symClauseBits]] at hget
  exact ⟨(b', outIdx), by omega, hmono, hget, hw, hnt⟩
private def resolveAllAt {n : Nat} (hn : 1 ≤ n) (W : Nat) (hW4 : 4 ≤ W)
    (b0 : DAGResBuilder (wideBrCNF n)) (entries : List (Fin n × BracketSym n))
    (i : Fin n) (hi : i ∉ entries.map Prod.fst) (hW : entries.length + 1 ≤ W)
    (hnd : (entries.map Prod.fst).Nodup) (pairs : List (BracketSym n × Nat))
    (hex : ∀ σ : BracketSym n, ∃ idx, (σ, idx) ∈ pairs)
    (hpr : ∀ pr ∈ pairs, ∃ cL, b0.clauses[pr.2]? = some cL ∧ ∀ l ∈ cL, l ∈ symEntriesClause entries ++ symClause i pr.1)
    (hb_w : ∀ st ∈ b0.steps, wideClauseIndexWidth st.clause ≤ W)
    (hb_nt : ∀ st ∈ b0.steps, ClauseNonTautological st.clause) :
    { p : DAGResBuilder (wideBrCNF n) × Nat // p.1.steps.length ≤ b0.steps.length + 48 * max 1 n ∧
      (∀ (j : Nat) (cl : Clause (wideNumVars n)), b0.clauses[j]? = some cl → p.1.clauses[j]? = some cl) ∧
      p.1.clauses[p.2]? = some (symEntriesClause entries) ∧ (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧
      (∀ st ∈ p.1.steps, ClauseNonTautological st.clause) } :=
  let lookupPair : ∀ σ : BracketSym n, { p : Nat × Clause (wideNumVars n) //
      b0.clauses[p.1]? = some p.2 ∧ ∀ l ∈ p.2, l ∈ symEntriesClause entries ++ symClause i σ } := fun σ =>
    match hf : pairs.find? (fun p => p.1 == σ) with
    | some pr => match hc0 : b0.clauses[pr.2]? with
      | some cL => ⟨(pr.2, cL), hc0, fun l hl => by
          obtain ⟨cL', hcL', hsub⟩ := hpr pr (List.mem_of_find?_eq_some hf)
          rw [hc0] at hcL'; cases Option.some.inj hcL'; rw [← find_fst_eq hf]; exact hsub l hl⟩
      | none => False.elim <| by
          obtain ⟨cL', hcL', _⟩ := hpr pr (List.mem_of_find?_eq_some hf); rw [hcL'] at hc0; cases hc0
    | none => False.elim <| by obtain ⟨idx, hm⟩ := hex σ; have := List.find?_eq_none.mp hf (σ, idx) hm; simp at this
  let ⟨r, hlen, hmo, hget, hw, hnt⟩ :=
    resolveAtEntry hn W 0 hW4 b0 entries i hi hW hnd (fun σ => .inl (lookupPair σ)) (fun _ => trivial) hb_w hb_nt
  ⟨r, Nat.le_trans hlen (by rw [show max 2 (0 + 1) + 1 = 3 by decide]; omega), hmo, hget, hw, hnt⟩
private def resolveAllStatic {n : Nat} (hn : 1 ≤ n) (W : Nat) (hW4 : 4 ≤ W)
    (b0 : DAGResBuilder (wideBrCNF n)) (entries : List (Fin n × BracketSym n))
    (i : Fin n) (hi : i ∉ entries.map Prod.fst) (hW : entries.length + 1 ≤ W)
    (hnd : (entries.map Prod.fst).Nodup)
    (stepAx : ∀ σ : BracketSym n, CloseAx n (symEntriesClause entries ++ symClause i σ))
    (hb_w : ∀ st ∈ b0.steps, wideClauseIndexWidth st.clause ≤ W)
    (hb_nt : ∀ st ∈ b0.steps, ClauseNonTautological st.clause) :
    { p : DAGResBuilder (wideBrCNF n) × Nat // p.1.steps.length ≤ b0.steps.length + 64 * max 1 n ∧
      (∀ (j : Nat) (cl : Clause (wideNumVars n)), b0.clauses[j]? = some cl → p.1.clauses[j]? = some cl) ∧
      p.1.clauses[p.2]? = some (symEntriesClause entries) ∧ (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧
      (∀ st ∈ p.1.steps, ClauseNonTautological st.clause) } :=
  let ⟨r, hlen, hmo, hget, hw, hnt⟩ :=
    resolveAtEntry hn W 2 hW4 b0 entries i hi hW hnd (fun σ => .inr (stepAx σ)) (fun _ => le_rfl) hb_w hb_nt
  ⟨r, Nat.le_trans hlen (by rw [show max 2 (2 + 1) + 1 = 4 by decide]; omega), hmo, hget, hw, hnt⟩
private theorem symEntriesClause_subset_cons {n : Nat} (i : Fin n) (σ : BracketSym n)
    (es es' : List (Fin n × BracketSym n)) (hsub : ∀ p ∈ es', p = (i, σ) ∨ p ∈ es) :
    ∀ l ∈ symEntriesClause es', l ∈ symEntriesClause es ++ symClause i σ := fun _ hl => by
  obtain ⟨p, hp, hlp⟩ := List.mem_flatMap.mp hl
  exact (hsub p hp).elim (fun e => List.mem_append_right _ (by rw [e] at hlp; exact hlp))
    (fun h => List.mem_append_left _ (mem_symClause_sub_symEntries es h _ hlp))
private theorem frameDigitsAux_length {n : Nat} : ∀ (fs : List (BiFrame n)), (frameDigitsAux fs).length = fs.length - 1
  | [] | [_] => rfl | _ :: fp :: rest => by simp [frameDigitsAux, frameDigitsAux_length (fp :: rest)]
private theorem frameDigitsAux_lt_base {n : Nat} :
    ∀ (fs : List (BiFrame n)), framesChainValid fs → ∀ d ∈ frameDigitsAux fs, d < (2 * n + 2) * (n + 1) + 1
  | [], h => False.elim h | [_], _ => fun _ h => False.elim (by cases h)
  | fc :: fp :: rest, ⟨hfc, hcp, htail⟩ => fun d hd => (List.mem_cons.mp hd).elim
      (fun e => e ▸ frameDigit_lt hfc hcp) (frameDigitsAux_lt_base (fp :: rest) htail d)
private theorem frameDigitsAux_split {n : Nat} :
    ∀ (pref : List (BiFrame n)) (f_cut fp : BiFrame n) (rest : List (BiFrame n)),
    ∃ pd, frameDigitsAux (pref ++ f_cut :: fp :: rest) = pd ++ frameDigit f_cut fp :: frameDigitsAux (fp :: rest)
  | [], _, _, _ => ⟨[], rfl⟩ | [x], f_cut, fp, rest => ⟨[frameDigit x f_cut], rfl⟩
  | x :: y :: xs, f_cut, fp, rest => let ⟨pd, hpd⟩ := frameDigitsAux_split (y :: xs) f_cut fp rest
      ⟨frameDigit x y :: pd, by
        change frameDigit x y :: frameDigitsAux ((y :: xs) ++ f_cut :: fp :: rest) =
          frameDigit x y :: (pd ++ frameDigit f_cut fp :: frameDigitsAux (fp :: rest)); rw [hpd]⟩
private theorem framesChain_suffix {n : Nat} :
    ∀ (pref : List (BiFrame n)) (f_cut fp : BiFrame n) (rest : List (BiFrame n)),
    framesChainValid (pref ++ f_cut :: fp :: rest) → framesChainValid (f_cut :: fp :: rest)
  | [], _, _, _, h => h | [_], _, _, _, h => h.2.2
  | _ :: p :: ps, f_cut, fp, rest, h => framesChain_suffix (p :: ps) f_cut fp rest h.2.2
private theorem bisectMeasure_push_lt {n : Nat} {S : BiState n} (hS : biStateValid S)
    (newF : BiFrame n) (hnew : frameValid newF) (hcp : childFrameValid newF (S.frames.head hS.2.choose)) :
    bisectMeasure n { S with frames := newF :: S.frames } < bisectMeasure n S := by
  let base := (2 * n + 2) * (n + 1) + 2; obtain ⟨hd, tl, hfs⟩ := List.exists_cons_of_ne_nil hS.2.choose
  rw [show S.frames.head hS.2.choose = hd by simp [hfs]] at hcp; dsimp only [bisectMeasure]
  rw [show frameDigitsAux (newF :: S.frames) = frameDigit newF hd :: frameDigitsAux S.frames by rw [hfs]; rfl,
    List.reverse_cons]; have hfl := biStateValid_frames_len hS
  refine digitsVal_strict_lt_push (by omega : 2 ≤ base) (Nat.clog 2 n + 2) _ (frameDigit newF hd)
    (by rw [List.length_reverse, frameDigitsAux_length]; omega)
    (fun d h => lt_trans (frameDigitsAux_lt_base S.frames hS.1 d (List.mem_reverse.mp h)) (by omega))
    (by have := frameDigit_lt hnew hcp; omega)
private theorem bisectMeasure_replace_lt {n : Nat} {S : BiState n} (hS : biStateValid S)
    (pref : List (BiFrame n)) (f_cut fp : BiFrame n) (rest : List (BiFrame n))
    (hs_eq : S.frames = pref ++ f_cut :: fp :: rest) (newTop : BiFrame n) (hnew : frameValid newTop)
    (hcp_new : childFrameValid newTop fp) (hdig_lt : frameDigit newTop fp < frameDigit f_cut fp) :
    bisectMeasure n { S with frames := newTop :: fp :: rest } < bisectMeasure n S := by
  let base := (2 * n + 2) * (n + 1) + 2; have hch_new : framesChainValid (newTop :: fp :: rest) :=
    ⟨hnew, hcp_new, (framesChain_suffix pref f_cut fp rest (hs_eq ▸ hS.1)).2.2⟩
  obtain ⟨pd, hpd⟩ := frameDigitsAux_split pref f_cut fp rest
  have hrev1 : (frameDigitsAux (newTop :: fp :: rest)).reverse =
      (frameDigitsAux (fp :: rest)).reverse ++ [frameDigit newTop fp] := by rw [frameDigitsAux, List.reverse_cons]
  have hrev2 : (frameDigitsAux S.frames).reverse =
      (frameDigitsAux (fp :: rest)).reverse ++ frameDigit f_cut fp :: pd.reverse := by
    rw [hs_eq, hpd, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
  dsimp only [bisectMeasure]; rw [hrev1, hrev2]; have hfl := biStateValid_frames_len hS
  have hlen1 : ((frameDigitsAux (fp :: rest)).reverse ++ [frameDigit newTop fp]).length ≤ Nat.clog 2 n + 2 := by
    rw [← hrev1, List.length_reverse, frameDigitsAux_length]
    have : (newTop :: fp :: rest).length ≤ S.frames.length := (by rw [hs_eq, List.length_append]; simp); omega
  have hlen2 : ((frameDigitsAux (fp :: rest)).reverse ++ frameDigit f_cut fp :: pd.reverse).length ≤
      Nat.clog 2 n + 2 := by rw [← hrev2, List.length_reverse, frameDigitsAux_length]; omega
  refine digitsVal_strict_lt_of_prefix (by omega : 2 ≤ base) (Nat.clog 2 n + 2) _ _ hlen1 hlen2
    (fun d hd => by
      rw [← hrev1] at hd; exact lt_trans (frameDigitsAux_lt_base _ hch_new d (List.mem_reverse.mp hd)) (by omega))
    (fun d hd => by
      rw [← hrev2] at hd; exact lt_trans (frameDigitsAux_lt_base S.frames hS.1 d (List.mem_reverse.mp hd)) (by omega))
    ⟨(frameDigitsAux (fp :: rest)).reverse, frameDigit newTop fp, frameDigit f_cut fp,
      [], pd.reverse, rfl, rfl, hdig_lt⟩
private theorem stateEntries_push_sub {n : Nat} (S : BiState n) (hS : biStateValid S)
    (mid : Fin n) (σ : BracketSym n) (newF : BiFrame n)
    (hnew : (newF.a = (S.frames.head hS.2.choose).a ∧ newF.symA = (S.frames.head hS.2.choose).symA ∧
             newF.b = mid ∧ newF.symB = σ) ∨
            (newF.b = (S.frames.head hS.2.choose).b ∧ newF.symB = (S.frames.head hS.2.choose).symB ∧
             newF.a = mid ∧ newF.symA = σ)) :
    ∀ p ∈ stateEntries { S with frames := newF :: S.frames }, p = (mid, σ) ∨ p ∈ stateEntries S := fun p hp => by
  dsimp only [stateEntries] at hp ⊢
  rcases List.mem_append.mp hp with h12 | h3; exact Or.inr (List.mem_append_left _ h12)
  obtain ⟨hd, tl, hfs⟩ := List.exists_cons_of_ne_nil hS.2.choose
  rw [show S.frames.head hS.2.choose = hd by simp [hfs]] at hnew; rw [hfs] at h3 ⊢
  dsimp only [framesEntriesAux] at h3; rcases List.mem_cons.mp h3 with rfl | hrest
  · by_cases heq : newF.a = hd.a
    · simp only [heq, ↓reduceIte]; rcases hnew with ⟨_, _, rfl, rfl⟩ | ⟨hb, hsb, rfl, rfl⟩
      · exact Or.inl rfl
      · have hsym := (framesEntriesAux_spec (hd :: tl) (hfs ▸ hS.1) hd rfl).2.2.2.1 hd List.mem_cons_self
        rw [← hb, ← hsb] at hsym; exact Or.inr (List.mem_append_right _ hsym.2)
    · simp only [heq, ↓reduceIte]; rcases hnew with ⟨ha, _, _, _⟩ | ⟨_, _, rfl, rfl⟩
      · exact absurd ha heq
      · exact Or.inl rfl
  · exact Or.inr (List.mem_append_right _ hrest)
private theorem stateEntries_replace_sub {n : Nat} (S : BiState n) (hS : biStateValid S)
    (pref : List (BiFrame n)) (f_cut fp : BiFrame n) (rest : List (BiFrame n))
    (hs_eq : S.frames = pref ++ f_cut :: fp :: rest) (pNew : Fin n) (σNew : BracketSym n) (newTop : BiFrame n)
    (hnew : (newTop.a = fp.a ∧ newTop.symA = fp.symA ∧ newTop.b = pNew ∧ newTop.symB = σNew) ∨
            (newTop.b = fp.b ∧ newTop.symB = fp.symB ∧ newTop.a = pNew ∧ newTop.symA = σNew)) :
    ∀ p ∈ stateEntries { S with frames := newTop :: fp :: rest },
      p = (pNew, σNew) ∨ p ∈ stateEntries S := fun p hp => by
  dsimp only [stateEntries] at hp ⊢
  rcases List.mem_append.mp hp with h12 | h3; exact Or.inr (List.mem_append_left _ h12)
  have hmem_tail : ∀ y ∈ framesEntriesAux (fp :: rest), y ∈ framesEntriesAux S.frames := by
    have hsub : ∀ l y, y ∈ framesEntriesAux (fp :: rest) →
        y ∈ framesEntriesAux (l ++ f_cut :: fp :: rest) := fun l => by
      induction l with | nil => exact fun _ hy => List.mem_cons_of_mem _ hy | cons _ tl ih =>
        intro y hy; cases tl with
        | nil => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
        | cons _ _ => exact List.mem_cons_of_mem _ (ih y hy)
    intro y hy; rw [hs_eq]; exact hsub pref y hy
  dsimp only [framesEntriesAux] at h3; rcases List.mem_cons.mp h3 with rfl | hrest
  · by_cases heq : newTop.a = fp.a
    · simp only [heq, ↓reduceIte]; rcases hnew with ⟨_, _, rfl, rfl⟩ | ⟨hb, hsb, rfl, rfl⟩
      · exact Or.inl rfl
      · have hsym := ((framesEntriesAux_spec _ (framesChain_suffix pref f_cut fp rest (hs_eq ▸ hS.1)).2.2
          fp rfl).2.2.2.1 fp List.mem_cons_self).2
        rw [← hb, ← hsb] at hsym; exact Or.inr (List.mem_append_right _ (hmem_tail _ hsym))
    · simp only [heq, ↓reduceIte]; rcases hnew with ⟨ha, _, _, _⟩ | ⟨_, _, rfl, rfl⟩
      · exact absurd ha heq
      · exact Or.inl rfl
  · exact Or.inr (List.mem_append_right _ (hmem_tail p hrest))
private theorem entries_outside_top {n : Nat} {S : BiState n} (hS : biStateValid S)
    {fc : BiFrame n} (hhead : S.frames.head hS.2.choose = fc) :
    ∀ p ∈ stateEntries S, p.1.val ≤ fc.a.val ∨ fc.b.val ≤ p.1.val := fun p hp => by
  obtain ⟨hch, hne, _, hr0v, hrNv, _, _, _, _⟩ := hS
  have hsp := framesEntriesAux_spec S.frames hch fc (List.head?_eq_some_head hne |>.trans (congrArg some hhead))
  have hbot_in := hsp.2.2.2.2 (S.frames.getLast hne) hne rfl; have hfc_r := hsp.2.2.2.1 fc (hhead ▸ List.head_mem hne)
  have := (hbot_in _ hfc_r.1).2; have := (hbot_in _ hfc_r.2).1; dsimp only [stateEntries] at hp
  rcases List.mem_append.mp hp with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · split_ifs at h1 <;> simp at h1; subst h1; left; omega
    · split_ifs at h2 <;> simp at h2; subst h2; right; omega
  · exact hsp.2.2.1 p h3
private theorem framesEntriesAux_side_kinds {n : Nat} : ∀ (fs : List (BiFrame n)), framesChainValid fs →
    ∀ (hd : BiFrame n), fs.head? = some hd → ∀ p ∈ framesEntriesAux fs,
      (p.1.val ≤ hd.a.val → p.2.kind = .tRed ∨ p.2.kind = .rRed) ∧
      (hd.b.val ≤ p.1.val → p.2.kind = .tBlue ∨ p.2.kind = .lBlue)
  | [], h, _, _, _, _ => False.elim h
  | [fc], hch, _, hhd, p, hp => by
      obtain rfl := Option.some.inj hhd; have := hch.1; rcases List.mem_cons.mp hp with rfl | h2
      · exact ⟨fun _ => hch.2.1, fun h => by dsimp only at h ⊢; omega⟩
      · obtain rfl := List.mem_singleton.mp h2; exact ⟨fun h => by dsimp only at h ⊢; omega, fun _ => hch.2.2⟩
  | fc :: fp :: tl, ⟨hfc, hcp, htail⟩, _, hhd, p, hp => by
      obtain rfl := Option.some.inj hhd; have ih' := framesEntriesAux_side_kinds (fp :: tl) htail fp rfl p
      have hspec := (framesEntriesAux_spec (fp :: tl) htail fp rfl).2.2.1 p; have hlt_fc : fc.a.val < fc.b.val := hfc.1
      have hlt_fp : fp.a.val < fp.b.val := by cases tl with | nil => exact htail.1 | cons _ _ => exact htail.1.1
      rcases hcp with ⟨_, ⟨ha, _, _, _⟩ | ⟨hb, _, hma, _⟩⟩
      · dsimp only [framesEntriesAux] at hp; rw [show (if fc.a = fp.a then (fc.b, fc.symB) else (fc.a, fc.symA)) =
          (fc.b, fc.symB) by simp [ha]] at hp
        have : fc.a.val = fp.a.val := congrArg Fin.val ha; rcases List.mem_cons.mp hp with rfl | hpt
        · exact ⟨fun h => by dsimp only at h; omega, fun _ => hfc.2.2⟩
        · exact ⟨fun h => (ih' hpt).1 (by omega), fun h => (hspec hpt).elim (fun h1 => by exfalso; omega) (ih' hpt).2⟩
      · have hlt_a : fp.a.val < fc.a.val := by have := hma; have := fp.a.isLt; omega
        dsimp only [framesEntriesAux] at hp; rw [show (if fc.a = fp.a then (fc.b, fc.symB) else (fc.a, fc.symA)) =
          (fc.a, fc.symA) by simp [Fin.ne_of_gt hlt_a]] at hp
        have : fc.b.val = fp.b.val := congrArg Fin.val hb; rcases List.mem_cons.mp hp with rfl | hpt
        · exact ⟨fun _ => hfc.2.1, fun h => by dsimp only at h; omega⟩
        · exact ⟨fun h => (hspec hpt).elim (ih' hpt).1 (fun h2 => by exfalso; omega), fun h => (ih' hpt).2 (by omega)⟩
private theorem stateEntries_side_kinds {n : Nat} {S : BiState n} (hS : biStateValid S)
    {fc : BiFrame n} (hhead : S.frames.head hS.2.choose = fc) {p : Fin n × BracketSym n} (hp : p ∈ stateEntries S) :
    (p.1.val ≤ fc.a.val → p.2.kind ≠ .lBlue) ∧ (fc.b.val ≤ p.1.val → p.2.kind ≠ .rRed) := by
  obtain ⟨hch, hne, _, hr0v, hrNv, _, _, _, _⟩ := hS
  have hhd := List.head?_eq_some_head hne |>.trans (congrArg some hhead)
  have hfe := framesEntriesAux_side_kinds S.frames hch fc hhd; have hsp := framesEntriesAux_spec S.frames hch fc hhd
  have hbot_in := hsp.2.2.2.2 (S.frames.getLast hne) hne rfl; have hfc_r := hsp.2.2.2.1 fc (hhead ▸ List.head_mem hne)
  have hfc_val : frameValid fc := by
    obtain ⟨hd, tl, hfs⟩ := List.exists_cons_of_ne_nil hne; have hch' : framesChainValid (hd :: tl) := hfs ▸ hch
    exact (by simpa [hfs] using hhead : hd = fc) ▸ (by cases tl with | nil => exact hch' | cons _ _ => exact hch'.1)
  have := hbot_in _ hfc_r.1; have := hbot_in _ hfc_r.2; dsimp only [stateEntries] at hp
  rcases List.mem_append.mp hp with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · by_cases h0 : S.r0.2.kind = .lRed <;> simp [h0] at h1; subst h1
      exact ⟨fun _ he => absurd he (by rw [h0]; decide), fun h => by exfalso; have := hfc_val.1; omega⟩
    · by_cases hN : S.rN.2.kind = .rBlue <;> simp [hN] at h2; subst h2
      exact ⟨fun h => by exfalso; have := hfc_val.1; have := fc.b.isLt; omega,
        fun _ he => absurd he (by rw [hN]; decide)⟩
  · exact ⟨fun h he => by rcases (hfe p h3).1 h with hk | hk <;> simp [hk] at he,
      fun h he => by rcases (hfe p h3).2 h with hk | hk <;> simp [hk] at he⟩
private theorem biStateValid_push {n : Nat} {S : BiState n} (hS : biStateValid S)
    (newF : BiFrame n) (hnew : frameValid newF) (hcp : childFrameValid newF (S.frames.head hS.2.choose)) :
    biStateValid { S with frames := newF :: S.frames } := by
  obtain ⟨f, _, hfs⟩ := List.exists_cons_of_ne_nil hS.2.choose
  rw [show S.frames.head hS.2.choose = f by simp [hfs]] at hcp
  refine ⟨by rw [hfs]; exact ⟨hnew, hcp, hfs ▸ hS.1⟩, List.cons_ne_nil _ _, ?_⟩
  rw [List.getLast_cons hS.2.choose]; exact hS.2.choose_spec
private theorem biStateValid_replace {n : Nat} {S : BiState n} (hS : biStateValid S)
    (pref : List (BiFrame n)) (f_cut fp : BiFrame n) (rest : List (BiFrame n))
    (hs_eq : S.frames = pref ++ f_cut :: fp :: rest) (newTop : BiFrame n)
    (hnew : frameValid newTop) (hcp : childFrameValid newTop fp) (htail : framesChainValid (fp :: rest)) :
    biStateValid { S with frames := newTop :: fp :: rest } := by
  refine ⟨⟨hnew, hcp, htail⟩, List.cons_ne_nil _ _, ?_⟩
  have hgl_congr : ∀ (l₁ l₂ : List (BiFrame n)), l₁ = l₂ → ∀ h1 h2, l₁.getLast h1 = l₂.getLast h2 := by
    rintro _ _ rfl _ _; rfl
  have hbot_ex : ∀ (l : List (BiFrame n)) (hne1 : (l ++ f_cut :: fp :: rest) ≠ []) (hne2 : fp :: rest ≠ []),
      (l ++ f_cut :: fp :: rest).getLast hne1 = (fp :: rest).getLast hne2 := fun l => by
    induction l with | nil => intro _ hne2; simp [List.getLast_cons hne2] | cons _ as ih =>
      intro _ hne2; have hne' : as ++ f_cut :: fp :: rest ≠ [] := by simp
      exact (List.getLast_cons hne').trans (ih hne' hne2)
  rw [List.getLast_cons (List.cons_ne_nil fp rest), ← hbot_ex pref (by simp) (List.cons_ne_nil fp rest),
    ← hgl_congr S.frames (pref ++ f_cut :: fp :: rest) hs_eq hS.2.choose (by simp)]
  exact hS.2.choose_spec
private def findJumpFrameL {n : Nat} (q : Fin n) :
    ∀ (fs : List (BiFrame n)), framesChainValid fs → ∀ (hd : BiFrame n), fs.head? = some hd →
      hd.b.val < q.val → (∀ f ∈ fs, q ≠ f.a ∧ q ≠ f.b) →
      { bot : BiFrame n // ∀ h : fs ≠ [], fs.getLast h = bot ∧ bot.b.val < q.val } ⊕
      { d : List (BiFrame n) × BiFrame n × BiFrame n × List (BiFrame n) //
        fs = d.1 ++ d.2.1 :: d.2.2.1 :: d.2.2.2 ∧ d.2.1.b.val < q.val ∧ q.val < d.2.2.1.b.val }
  | [], h, _, _, _, _ => False.elim h
  | [fbot], _, _, hhd, hlt, _ => by obtain rfl := Option.some.inj hhd; exact Sum.inl ⟨fbot, fun _ => ⟨rfl, hlt⟩⟩
  | fc :: fp :: rest, ⟨_, _, htail⟩, _, hhd, hlt, hne => by
      obtain rfl := Option.some.inj hhd
      by_cases hq : q.val < fp.b.val; exact Sum.inr ⟨([], fc, fp, rest), rfl, hlt, hq⟩
      have hne_fp := (hne fp (List.mem_cons_of_mem _ List.mem_cons_self)).2
      have hlt_fp : fp.b.val < q.val := by have : q.val ≠ fp.b.val := fun h => hne_fp (Fin.ext h); omega
      match findJumpFrameL q (fp :: rest) htail fp rfl hlt_fp (fun f hf => hne f (List.mem_cons_of_mem _ hf)) with
      | .inl ⟨bot, hbot⟩ => exact Sum.inl ⟨bot, fun _ => by
          simpa [List.getLast_cons (List.cons_ne_nil fp rest)] using hbot (List.cons_ne_nil fp rest)⟩
      | .inr ⟨(pref, fc', fp', r'), heq, h1, h2⟩ => exact Sum.inr ⟨(fc :: pref, fc', fp', r'), by simp [heq], h1, h2⟩
private def findJumpFrameR {n : Nat} (q : Fin n) :
    ∀ (fs : List (BiFrame n)), framesChainValid fs → ∀ (hd : BiFrame n), fs.head? = some hd →
      q.val < hd.a.val → (∀ f ∈ fs, q ≠ f.a ∧ q ≠ f.b) →
      { bot : BiFrame n // ∀ h : fs ≠ [], fs.getLast h = bot ∧ q.val < bot.a.val } ⊕
      { d : List (BiFrame n) × BiFrame n × BiFrame n × List (BiFrame n) //
        fs = d.1 ++ d.2.1 :: d.2.2.1 :: d.2.2.2 ∧ d.2.2.1.a.val < q.val ∧ q.val < d.2.1.a.val }
  | [], h, _, _, _, _ => False.elim h
  | [fbot], _, _, hhd, hlt, _ => by obtain rfl := Option.some.inj hhd; exact Sum.inl ⟨fbot, fun _ => ⟨rfl, hlt⟩⟩
  | fc :: fp :: rest, ⟨_, _, htail⟩, _, hhd, hlt, hne => by
      obtain rfl := Option.some.inj hhd
      by_cases hq : fp.a.val < q.val; exact Sum.inr ⟨([], fc, fp, rest), rfl, hq, hlt⟩
      have hne_fp := (hne fp (List.mem_cons_of_mem _ List.mem_cons_self)).1
      have hlt_fp : q.val < fp.a.val := by have : q.val ≠ fp.a.val := fun h => hne_fp (Fin.ext h); omega
      match findJumpFrameR q (fp :: rest) htail fp rfl hlt_fp (fun f hf => hne f (List.mem_cons_of_mem _ hf)) with
      | .inl ⟨bot, hbot⟩ => exact Sum.inl ⟨bot, fun _ => by
          simpa [List.getLast_cons (List.cons_ne_nil fp rest)] using hbot (List.cons_ne_nil fp rest)⟩
      | .inr ⟨(pref, fc', fp', r'), heq, h1, h2⟩ => exact Sum.inr ⟨(fc :: pref, fc', fp', r'), by simp [heq], h1, h2⟩
private def closeAtQueryWithRec {n : Nat} (hn : 1 ≤ n) (W : Nat) (hW4 : 4 ≤ W)
    (b₁ : DAGResBuilder (wideBrCNF n)) (es1 : List (Fin n × BracketSym n))
    (q : Fin n) (hq : q ∉ es1.map Prod.fst) (hW1 : es1.length + 1 ≤ W) (hes1_nd : (es1.map Prod.fst).Nodup)
    (idxRec : Nat) (cRec : Clause (wideNumVars n)) (hget1 : b₁.clauses[idxRec]? = some cRec) (τ₀ : BracketSym n)
    (hrec_sub : ∀ l ∈ cRec, l ∈ symEntriesClause es1 ++ symClause q τ₀)
    (mkClose : ∀ τ, τ ≠ τ₀ → CloseAx n (symEntriesClause es1 ++ symClause q τ))
    (hw1 : ∀ st ∈ b₁.steps, wideClauseIndexWidth st.clause ≤ W)
    (hnt1 : ∀ st ∈ b₁.steps, ClauseNonTautological st.clause) :
    { p : DAGResBuilder (wideBrCNF n) × Nat // p.1.steps.length ≤ b₁.steps.length + 64 * max 1 n ∧
      (∀ (j : Nat) (cl : Clause (wideNumVars n)), b₁.clauses[j]? = some cl → p.1.clauses[j]? = some cl) ∧
      p.1.clauses[p.2]? = some (symEntriesClause es1) ∧ (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧
      (∀ st ∈ p.1.steps, ClauseNonTautological st.clause) } :=
  let onOther : ∀ τ : BracketSym n, { p : Nat × Clause (wideNumVars n) //
      b₁.clauses[p.1]? = some p.2 ∧ ∀ l ∈ p.2, l ∈ symEntriesClause es1 ++ symClause q τ } ⊕
      CloseAx n (symEntriesClause es1 ++ symClause q τ) := fun τ =>
    if hτ : τ = τ₀ then .inl ⟨(idxRec, cRec), hget1, fun l hl => hτ ▸ hrec_sub l hl⟩ else .inr (mkClose τ hτ)
  let ⟨r, hlen, hmo, hget, hw, hnt⟩ := resolveAtEntry hn W 2 hW4 b₁ es1 q hq hW1 hes1_nd onOther
    (fun τ => by cases onOther τ <;> first | exact trivial | exact le_rfl) hw1 hnt1
  ⟨r, Nat.le_trans hlen (by rw [show max 2 (2 + 1) + 1 = 4 by decide]; omega), hmo, hget, hw, hnt⟩
private def finishBisectMemo {n W : Nat} (hn2 : 2 ≤ n) (S : BiState n) (hS : biStateValid S)
    (b : DAGResBuilder (wideBrCNF n)) (memo : List (Nat × Nat))
    (bFin : DAGResBuilder (wideBrCNF n)) (mFin : List (Nat × Nat)) (outIdx : Nat)
    (hlenFin : bFin.steps.length ≤ b.steps.length + (mFin.length - memo.length) * (900 * n ^ 2) + 816 * n ^ 2)
    (hgetFin : bFin.clauses[outIdx]? = some (symEntriesClause (stateEntries S)))
    (hnot_mFin : stateCode n S ∉ mFin.map Prod.fst)
    (hsFin : MemoStep n W (fun p => p ∈ memo ∨ ∃ S' : BiState n,
      biStateValid S' ∧ stateCode n S' = p.1 ∧ bisectMeasure n S' < bisectMeasure n S) b memo bFin mFin) :
    MemoStateRes n W S b memo :=
  let mOut := (stateCode n S, outIdx) :: mFin
  let hlenOut : bFin.steps.length ≤ b.steps.length + (mOut.length - memo.length) * (900 * n ^ 2) := by
    have h8 : 816 * n ^ 2 ≤ 900 * n ^ 2 := Nat.mul_le_mul_right _ (by decide)
    have hl : mOut.length - memo.length = (mFin.length - memo.length) + 1 := by simp [mOut]; omega
    rw [hl, Nat.add_mul, Nat.one_mul]; omega
  ⟨(bFin, mOut, outIdx), hlenOut, hgetFin, by simp only [mOut, List.length_cons]; omega,
    fun p hp => List.mem_cons_of_mem _ (hsFin.2.1 p hp), hsFin.2.2.1, hsFin.2.2.2.1, hsFin.2.2.2.2.1,
    List.nodup_cons.mpr ⟨hnot_mFin, hsFin.2.2.2.2.2.1⟩,
    fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ stateCode_lt hn2 hS) (hsFin.2.2.2.2.2.2.1 p),
    fun p hp S' hS' heq => (List.mem_cons.mp hp).elim
      (fun e => by subst e; dsimp only at heq; rcases stateCode_inj heq with rfl; exact hgetFin)
      (fun hr => hsFin.2.2.2.2.2.2.2.1 p hr S' hS' heq),
    fun p hp => (List.mem_cons.mp hp).elim (fun e => Or.inr ⟨S, hS, by simp [e], le_rfl⟩)
      (fun hr => (hsFin.2.2.2.2.2.2.2.2 p hr).elim Or.inl fun ⟨S', hS', hs, hlt⟩ => Or.inr ⟨S', hS', hs, le_of_lt hlt⟩)⟩
private theorem framesChain_head_bounds {n : Nat} : ∀ (fs : List (BiFrame n)), framesChainValid fs →
    ∀ (hd f : BiFrame n), fs.head? = some hd → f ∈ fs → f.a.val ≤ hd.a.val ∧ hd.b.val ≤ f.b.val
  | [], h, _, _, _, _ => False.elim h
  | [x], _, _, f, hhd, hf => by
      obtain rfl := Option.some.inj hhd; obtain rfl := List.mem_singleton.mp hf; exact ⟨le_rfl, le_rfl⟩
  | x :: y :: xs, ⟨_, hxy, hys⟩, _, f, hhd, hf => by
      obtain rfl := Option.some.inj hhd
      have hy_val : frameValid y := by cases xs with | nil => exact hys | cons _ _ => exact hys.1
      have hxy_b : y.a.val ≤ x.a.val ∧ x.b.val ≤ y.b.val := hxy.2.elim
        (fun ⟨ha, _⟩ => ⟨by rw [ha], by have := hy_val.1; omega⟩)
        (fun ⟨hb, _⟩ => ⟨by have := hy_val.1; omega, by rw [hb]⟩)
      exact (List.mem_cons.mp hf).elim (fun e => e ▸ ⟨le_rfl, le_rfl⟩) fun hm =>
        let ih := framesChain_head_bounds (y :: xs) hys y f rfl hm; ⟨by omega, by omega⟩
private def closeCrossAux {n : Nat} (hn : 1 ≤ n) (W : Nat) (hW4 : 4 ≤ W) (bC : DAGResBuilder (wideBrCNF n))
    (entries : List (Fin n × BracketSym n)) (m q r : Fin n) (τ₀ τ : BracketSym n)
    (hesm_nd : (((m, τ) :: entries).map Prod.fst).Nodup) (hW : entries.length + 3 ≤ W)
    (hq_not : q ∉ ((m, τ) :: entries).map Prod.fst) (hm_ne : m ≠ r) (hq_ne : q ≠ r)
    (mkCross : ∀ (σr : BracketSym n) (target : Clause (wideNumVars n)), (∀ l ∈ symClause r σr, l ∈ target) →
      (∀ l ∈ symEntriesClause ((q, τ₀) :: (m, τ) :: entries), l ∈ target) → CloseAx n target)
    (hwC : ∀ st ∈ bC.steps, wideClauseIndexWidth st.clause ≤ W)
    (hntC : ∀ st ∈ bC.steps, ClauseNonTautological st.clause) :
    { p : DAGResBuilder (wideBrCNF n) × Nat // p.1.steps.length ≤ bC.steps.length + 64 * max 1 n ∧
      (∀ (j : Nat) (cl : Clause (wideNumVars n)), bC.clauses[j]? = some cl → p.1.clauses[j]? = some cl) ∧
      p.1.clauses[p.2]? = some (symEntriesClause ((q, τ₀) :: (m, τ) :: entries)) ∧
      (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧ (∀ st ∈ p.1.steps, ClauseNonTautological st.clause) } :=
  let esm := (m, τ) :: entries; let esq := (q, τ₀) :: esm
  have hesq_nd : (esq.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hq_not, hesm_nd⟩
  have hesq_nt := symEntriesClause_nonTautological esq hesq_nd
  have hesq_iw : wideClauseIndexWidth (symEntriesClause esq) ≤ W :=
    Nat.le_trans (symEntriesClause_indexWidth_le esq) (by simp [esq, esm]; omega)
  match findEntry? entries r with
  | .inl ⟨σr, hm_r⟩ =>
      let ⟨ax, hax, hp⟩ := mkCross σr (symEntriesClause esq)
        (mem_symClause_sub_symEntries esq (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm_r))) (fun _ h => h)
      let ⟨⟨b', outIdx⟩, hl', hm', hg', hw', hnt'⟩ :=
        closeFromWideAxiomEntries W hW4 bC hwC hntC ax hax (symEntriesClause esq) hesq_iw hesq_nt hp
      ⟨(b', outIdx), Nat.le_trans hl' (by omega), hm', hg', hw', hnt'⟩
  | .inr ⟨_, hr_not_es⟩ =>
      have hr_not : r ∉ esq.map Prod.fst := fun hm => by
        simp only [esq, esm, List.map_cons, List.mem_cons] at hm
        rcases hm with hq' | hm' | hrest; exact hq_ne hq'.symm; exact hm_ne hm'.symm; exact hr_not_es hrest
      resolveAllStatic hn W hW4 bC esq r hr_not (by simp [esq, esm]; omega) hesq_nd
        (fun σr => mkCross σr (symEntriesClause esq ++ symClause r σr)
          (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_left _ h)) hwC hntC
private def closeCrossLOrR {n : Nat} (hn : 1 ≤ n) (W : Nat) (hW4 : 4 ≤ W)
    (bC : DAGResBuilder (wideBrCNF n)) (entries : List (Fin n × BracketSym n))
    (m q : Fin n) (τ : BracketSym n) (f_cut : BiFrame n) (r : Fin n) (isLeft : Bool)
    (hesm_nd : (((m, τ) :: entries).map Prod.fst).Nodup) (hW : entries.length + 3 ≤ W)
    (hm_in : (m, τ) ∈ (m, τ) :: entries) (hq_not : q ∉ ((m, τ) :: entries).map Prod.fst)
    (hf_in : (if isLeft then (f_cut.b, f_cut.symB) else (f_cut.a, f_cut.symA)) ∈ entries)
    (hord : if isLeft then m.val < f_cut.b.val ∧ f_cut.b.val < q.val ∧ q.val < r.val
            else r.val < q.val ∧ q.val < f_cut.a.val ∧ f_cut.a.val < m.val)
    (hτ : τ.ptr = q) (hf_ptr : (if isLeft then f_cut.symB else f_cut.symA).ptr = r)
    (_hf_k : (if isLeft then f_cut.symB else f_cut.symA).kind = if isLeft then .lBlue else .rRed)
    (hwC : ∀ st ∈ bC.steps, wideClauseIndexWidth st.clause ≤ W)
    (hntC : ∀ st ∈ bC.steps, ClauseNonTautological st.clause) :
    { p : DAGResBuilder (wideBrCNF n) × Nat // p.1.steps.length ≤ bC.steps.length + 64 * max 1 n ∧
      (∀ (j : Nat) (cl : Clause (wideNumVars n)), bC.clauses[j]? = some cl → p.1.clauses[j]? = some cl) ∧
      p.1.clauses[p.2]? = some (symEntriesClause ((q, ⟨if isLeft then .rRed else .lBlue, m⟩) :: (m, τ) :: entries)) ∧
      (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧ ∀ st ∈ p.1.steps, ClauseNonTautological st.clause } := by
  let τ₀ : BracketSym n := ⟨if isLeft then .rRed else .lBlue, m⟩; let esq := (q, τ₀) :: (m, τ) :: entries; cases isLeft
  · refine closeCrossAux hn W hW4 bC entries m q r τ₀ τ hesm_nd hW hq_not
      (Fin.ne_of_gt (Nat.lt_trans hord.1 (Nat.lt_trans hord.2.1 hord.2.2))) (Fin.ne_of_gt hord.1)
      (fun σr target hr_in hsub_q => if hs : σr = ⟨.lRed, f_cut.a⟩ then
        wideAx_a3Cross_close r q f_cut.a m σr τ₀ f_cut.symA τ target hr_in
          (fun _ hl => hsub_q _ (mem_symClause_sub_symEntries esq List.mem_cons_self _ hl))
          (fun _ hl => hsub_q _ (mem_symClause_sub_symEntries esq
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf_in)) _ hl))
          (fun _ hl => hsub_q _ (mem_symClause_sub_symEntries esq (List.mem_cons_of_mem _ hm_in) _ hl))
          hord (by rw [hs]) rfl hf_ptr hτ
        else wideAx_a2CloseNot f_cut.a r (Fin.ne_of_gt (Nat.lt_trans hord.1 hord.2.1)) f_cut.symA σr
          ⟨.lRed, f_cut.a⟩ hf_ptr hs rfl
          (fun _ => Or.inr ⟨Nat.lt_trans hord.1 hord.2.1, by cases htk : σr.kind <;> simp_all [isMatchingPairKind]⟩)
          target (fun _ hl => hsub_q _ (mem_symClause_sub_symEntries esq
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf_in)) _ hl)) hr_in) hwC hntC
  · refine closeCrossAux hn W hW4 bC entries m q r τ₀ τ hesm_nd hW hq_not
      (Fin.ne_of_lt (Nat.lt_trans hord.1 (Nat.lt_trans hord.2.1 hord.2.2))) (Fin.ne_of_lt hord.2.2)
      (fun σr target hr_in hsub_q => if hs : σr = ⟨.rBlue, f_cut.b⟩ then
        wideAx_a3Cross_close m f_cut.b q r τ f_cut.symB τ₀ σr target
          (fun _ hl => hsub_q _ (mem_symClause_sub_symEntries esq (List.mem_cons_of_mem _ hm_in) _ hl))
          (fun _ hl => hsub_q _ (mem_symClause_sub_symEntries esq
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf_in)) _ hl))
          (fun _ hl => hsub_q _ (mem_symClause_sub_symEntries esq List.mem_cons_self _ hl))
          hr_in hord hτ hf_ptr rfl (by rw [hs])
        else wideAx_a2CloseNot f_cut.b r (Fin.ne_of_lt (Nat.lt_trans hord.2.1 hord.2.2)) f_cut.symB σr
          ⟨.rBlue, f_cut.b⟩ hf_ptr hs rfl
          (fun _ => Or.inl ⟨Nat.lt_trans hord.2.1 hord.2.2, by cases htk : σr.kind <;> simp_all [isMatchingPairKind]⟩)
          target (fun _ hl => hsub_q _ (mem_symClause_sub_symEntries esq
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf_in)) _ hl)) hr_in) hwC hntC
private theorem ite_pos_eq {α : Type*} {P : Prop} [d : Decidable P] {a b : α} (h : P) :
    @ite α P d a b = a := by cases d with | isTrue _ => rfl | isFalse hn => exact absurd h hn
private def memoCloseStatic {n : Nat} (W bound : Nat) (hW4 : 4 ≤ W) (h2bd : 2 ≤ bound) {Pm : Nat × Nat → Prop}
    (entries esm : List (Fin n × BracketSym n)) (m : Fin n) (τ : BracketSym n)
    (hesm_iw : wideClauseIndexWidth (symEntriesClause esm) ≤ W)
    (hesm_nt : ClauseNonTautological (symEntriesClause esm))
    (hesm_sub : ∀ l ∈ symEntriesClause esm, l ∈ symEntriesClause entries ++ symClause m τ)
    {bC : DAGResBuilder (wideBrCNF n)} {mC : List (Nat × Nat)} (hIn : MemoIn n W Pm bC mC)
    (ax : WideAxiom n) (hax : ax ∈ wideAxioms n)
    (hp : ∀ p ∈ ax.parts, ∃ σ : BracketSym n, (∀ l ∈ symClause p.1 σ, l ∈ symEntriesClause esm) ∧
      ∃ pat : Fin (symBits n) → Option Bool, p.2 = maskOfPattern n pat ∧ ∀ k bv, pat k = some bv → encBit σ k = bv) :
    MemoClauseRes n W bound Pm bC mC (symEntriesClause entries ++ symClause m τ) := by
  obtain ⟨⟨b', idx'⟩, hl', hm', hg', hw', hnt'⟩ :=
    closeFromWideAxiomEntries W hW4 bC hIn.1 hIn.2.1 ax hax (symEntriesClause esm) hesm_iw hesm_nt hp
  dsimp only at hl' hm' hg' hw' hnt'
  exact ⟨(b', mC, idx'), by simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]; omega,
    ⟨_, hg', hesm_sub⟩, ⟨le_rfl, fun _ h => h, hm', memoIn_mono hIn hm' hw' hnt' fun _ _ h => h⟩⟩
private def memoCloseSingleAx {n : Nat} (W bound : Nat) (hW4 : 4 ≤ W) (h2bd : 2 ≤ bound) {Pm : Nat × Nat → Prop}
    (entries esm : List (Fin n × BracketSym n)) (m pos : Fin n) (τ σ : BracketSym n)
    (hesm_iw : wideClauseIndexWidth (symEntriesClause esm) ≤ W) (hesm_nt : ClauseNonTautological (symEntriesClause esm))
    (hesm_sub : ∀ l ∈ symEntriesClause esm, l ∈ symEntriesClause entries ++ symClause m τ)
    (hpos_in : ∀ l ∈ symClause pos σ, l ∈ symEntriesClause esm)
    {bC : DAGResBuilder (wideBrCNF n)} {mC : List (Nat × Nat)} (hIn : MemoIn n W Pm bC mC)
    (axRes : { ax : WideAxiom n // ax ∈ wideAxioms n ∧ ∀ p ∈ ax.parts, ∃ pat : Fin (symBits n) → Option Bool,
      p.1 = pos ∧ p.2 = maskOfPattern n pat ∧ ∀ k bv, pat k = some bv → encBit σ k = bv }) :
    MemoClauseRes n W bound Pm bC mC (symEntriesClause entries ++ symClause m τ) :=
  memoCloseStatic W bound hW4 h2bd entries esm m τ hesm_iw hesm_nt hesm_sub hIn axRes.1 axRes.2.1
    fun p hp => let ⟨pat, h1, h2, h3⟩ := axRes.2.2 p hp; ⟨σ, h1 ▸ hpos_in, pat, h2, h3⟩
private def memoCloseDyn {n : Nat} (hn : 1 ≤ n) (W bound : Nat) (hW4 : 4 ≤ W) (hbd : 64 * n ≤ bound)
    {Pm : Nat × Nat → Prop} (entries esm : List (Fin n × BracketSym n)) (m q : Fin n) (τ : BracketSym n)
    (hq : q ∉ esm.map Prod.fst) (hW : esm.length + 1 ≤ W) (hnd : (esm.map Prod.fst).Nodup)
    (hesm_sub : ∀ l ∈ symEntriesClause esm, l ∈ symEntriesClause entries ++ symClause m τ)
    {bC : DAGResBuilder (wideBrCNF n)} {mC : List (Nat × Nat)} (hIn : MemoIn n W Pm bC mC)
    (stepAx : ∀ σq : BracketSym n, CloseAx n (symEntriesClause esm ++ symClause q σq)) :
    MemoClauseRes n W bound Pm bC mC (symEntriesClause entries ++ symClause m τ) := by
  obtain ⟨⟨b', idx'⟩, hl', hm', hg', hw', hnt'⟩ := resolveAllStatic hn W hW4 bC esm q hq hW hnd stepAx hIn.1 hIn.2.1
  dsimp only at hl' hm' hg' hw' hnt'; rw [max_eq_right hn] at hl'
  exact ⟨(b', mC, idx'), by simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]; omega,
    ⟨_, hg', hesm_sub⟩, ⟨le_rfl, fun _ h => h, hm', memoIn_mono hIn hm' hw' hnt' fun _ _ h => h⟩⟩
private def memoCloseRec {n W : Nat} (hn : 1 ≤ n) (hW4 : 4 ≤ W) (S S' : BiState n)
    (hdec : bisectMeasure n S' < bisectMeasure n S) (entries esm : List (Fin n × BracketSym n))
    (m q : Fin n) (τ τ₀ : BracketSym n) (hq : q ∉ esm.map Prod.fst) (hW : esm.length + 1 ≤ W)
    (hnd : (esm.map Prod.fst).Nodup)
    (hesm_sub : ∀ l ∈ symEntriesClause esm, l ∈ symEntriesClause entries ++ symClause m τ)
    (hrec_sub : ∀ l ∈ symEntriesClause (stateEntries S'), l ∈ symEntriesClause esm ++ symClause q τ₀)
    (mkCloseNot : ∀ σ, σ ≠ τ₀ → CloseAx n (symEntriesClause esm ++ symClause q σ))
    {bC : DAGResBuilder (wideBrCNF n)} {mC : List (Nat × Nat)} (recOut : MemoStateRes n W S' bC mC) :
    MemoClauseRes n W (128 * n) (fun p => p ∈ mC ∨ ∃ S'' : BiState n,
      biStateValid S'' ∧ stateCode n S'' = p.1 ∧ bisectMeasure n S'' < bisectMeasure n S)
      bC mC (symEntriesClause entries ++ symClause m τ) := by
  obtain ⟨⟨b₁, m₁, idxRec⟩, hl1, hg1, hs1⟩ := recOut
  obtain ⟨⟨b₂, outIdx⟩, hl2, hm2, hg2, hw2, hnt2⟩ := closeAtQueryWithRec hn W hW4 b₁ esm q hq hW hnd idxRec
    (symEntriesClause (stateEntries S')) hg1 τ₀ hrec_sub mkCloseNot hs1.2.2.2.1 hs1.2.2.2.2.1
  dsimp only at hl1 hl2 hm2 hg2 hw2 hnt2; rw [max_eq_right hn] at hl2
  exact ⟨(b₂, m₁, outIdx), by dsimp only; omega, ⟨_, hg2, hesm_sub⟩,
    memoStep_static hs1 hm2 hw2 hnt2 fun _ _ hpm => hpm.elim Or.inl
      fun ⟨S'', hS'', hs, hle⟩ => Or.inr ⟨S'', hS'', hs, lt_of_le_of_lt hle hdec⟩⟩
private def memoCloseCross {n W : Nat} (hn : 1 ≤ n) (hW4 : 4 ≤ W) {Pm : Nat × Nat → Prop}
    (entries esm : List (Fin n × BracketSym n)) (m q : Fin n) (τ τ₀ : BracketSym n)
    (hq : q ∉ esm.map Prod.fst) (hW : esm.length + 1 ≤ W) (hnd : (esm.map Prod.fst).Nodup)
    (hesm_sub : ∀ l ∈ symEntriesClause esm, l ∈ symEntriesClause entries ++ symClause m τ)
    (mkCloseNot : ∀ σ, σ ≠ τ₀ → CloseAx n (symEntriesClause esm ++ symClause q σ))
    {bC : DAGResBuilder (wideBrCNF n)} {mC : List (Nat × Nat)} (hIn : MemoIn n W Pm bC mC)
    (c1 : { p : DAGResBuilder (wideBrCNF n) × Nat // p.1.steps.length ≤ bC.steps.length + 64 * max 1 n ∧
      (∀ (j : Nat) (cl : Clause (wideNumVars n)), bC.clauses[j]? = some cl → p.1.clauses[j]? = some cl) ∧
      p.1.clauses[p.2]? = some (symEntriesClause ((q, τ₀) :: esm)) ∧
      (∀ st ∈ p.1.steps, wideClauseIndexWidth st.clause ≤ W) ∧ (∀ st ∈ p.1.steps, ClauseNonTautological st.clause) }) :
    MemoClauseRes n W (128 * n) Pm bC mC (symEntriesClause entries ++ symClause m τ) := by
  obtain ⟨⟨b₁, idxRec⟩, hl1, hm1, hg1, hw1, hnt1⟩ := c1
  obtain ⟨⟨b₂, outIdx⟩, hl2, hm2, hg2, hw2, hnt2⟩ := closeAtQueryWithRec hn W hW4 b₁ esm q hq hW hnd idxRec
    (symEntriesClause ((q, τ₀) :: esm)) hg1 τ₀
    (fun _ hl => (List.mem_append.mp hl).elim (List.mem_append_right _) (List.mem_append_left _))
    mkCloseNot hw1 hnt1
  dsimp only at hl1 hl2 hm1 hm2 hg1 hg2 hw1 hw2 hnt1 hnt2; rw [max_eq_right hn] at hl1 hl2
  exact ⟨(b₂, mC, outIdx), by simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]; omega, ⟨_, hg2, hesm_sub⟩,
    ⟨le_rfl, fun _ h => h, fun j cl hj => hm2 j cl (hm1 j cl hj),
      memoIn_mono hIn (fun j cl hj => hm2 j cl (hm1 j cl hj)) hw2 hnt2 fun _ _ h => h⟩⟩
private def bisectDispatchPtr {n : Nat} (W : Nat) (hW4 : 4 ≤ W) {Pm : Nat × Nat → Prop}
    (entries : List (Fin n × BracketSym n)) (m q : Fin n) (τ : BracketSym n)
    (hm_not : m ∉ entries.map Prod.fst) (hnd_e : (entries.map Prod.fst).Nodup) (hW_e : entries.length + 3 ≤ W)
    {bC : DAGResBuilder (wideBrCNF n)} {mC : List (Nat × Nat)} (hIn : MemoIn n W Pm bC mC)
    (hmq : m ≠ q) (hq_ptr : τ.ptr = q) (hbd : 2 ≤ 128 * n)
    (hknown : ∀ σq, (q, σq) ∈ entries → (m.val < q.val ∧ isMatchingPairKind τ.kind σq.kind = false) ∨
      (q.val < m.val ∧ isMatchingPairKind σq.kind τ.kind = false))
    (onFree : q ∉ entries.map Prod.fst → q ∉ ((m, τ) :: entries).map Prod.fst →
      MemoClauseRes n W (128 * n) Pm bC mC (symEntriesClause entries ++ symClause m τ)) :
    MemoClauseRes n W (128 * n) Pm bC mC (symEntriesClause entries ++ symClause m τ) :=
  let esm := (m, τ) :: entries; have hnd : (esm.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hm_not, hnd_e⟩
  have hnt := symEntriesClause_nonTautological esm hnd
  have hiw : wideClauseIndexWidth (symEntriesClause esm) ≤ W :=
    Nat.le_trans (symEntriesClause_indexWidth_le esm) (by simp only [esm, List.length_cons]; omega)
  have hsub : ∀ l ∈ symEntriesClause esm, l ∈ symEntriesClause entries ++ symClause m τ :=
    fun _ hl => (List.mem_append.mp hl).elim (List.mem_append_right _) (List.mem_append_left _)
  match findEntry? entries q with
  | .inl ⟨σq, hmem_q⟩ =>
      let ⟨ax, hax, hp⟩ := wideAx_a2Pair_close m q τ σq (symEntriesClause esm)
        (mem_symClause_sub_symEntries esm List.mem_cons_self)
        (mem_symClause_sub_symEntries esm (List.mem_cons_of_mem _ hmem_q)) hmq hq_ptr (Or.inr (hknown σq hmem_q))
      memoCloseStatic W (128 * n) hW4 hbd entries esm m τ hiw hnt hsub hIn ax hax hp
  | .inr ⟨_, hq_not_es⟩ => onFree hq_not_es fun hm => by
      simp only [List.map_cons, List.mem_cons] at hm; exact hm.elim hmq.symm hq_not_es
private def bisectStep (isLeft : Bool) (n : Nat) (hn1 : 1 ≤ n) (W : Nat) (hW4 : 4 ≤ W)
    (S : BiState n) (hS : biStateValid S) (fc : BiFrame n) (hfc_eq : S.frames.head hS.2.choose = fc)
    (hfc_hd : S.frames.head? = some fc) (hfc_val : frameValid fc)
    (hfc_ep_in : (if isLeft then (fc.b, fc.symB) else (fc.a, fc.symA)) ∈ stateEntries S)
    (hfc_2 : 2 ≤ fc.b.val - fc.a.val) (hnd_e : ((stateEntries S).map Prod.fst).Nodup)
    (hmem_all : ∀ f ∈ S.frames, (f.a, f.symA) ∈ stateEntries S ∧ (f.b, f.symB) ∈ stateEntries S)
    (hr_in : (if isLeft then S.rN else S.r0) ∈ stateEntries S) (hW_e : (stateEntries S).length + 3 ≤ W)
    (m : Fin n) (hm_not : m ∉ (stateEntries S).map Prod.fst)
    (hm_bnd : fc.a.val < m.val ∧ m.val < fc.b.val) (hm_eq : m.val = (fc.a.val + fc.b.val) / 2)
    (hf_ne_entries : ∀ {q : Fin n}, q ∉ (stateEntries S).map Prod.fst → ∀ f ∈ S.frames, q ≠ f.a ∧ q ≠ f.b)
    (τ : BracketSym n) (hkτ : τ.kind = if isLeft then .lRed else .rBlue)
    (bC : DAGResBuilder (wideBrCNF n)) (mC : List (Nat × Nat)) (hIn : MemoIn n W (fun _ => True) bC mC)
    (recBuild : ∀ (S' : BiState n), biStateValid S' → bisectMeasure n S' < bisectMeasure n S →
      ∀ (b0 : DAGResBuilder (wideBrCNF n)) (m0 : List (Nat × Nat)),
        MemoIn n W (fun _ => True) b0 m0 → MemoStateRes n W S' b0 m0) :
    MemoClauseRes n W (128 * n) (fun p => p ∈ mC ∨ ∃ S'' : BiState n,
      biStateValid S'' ∧ stateCode n S'' = p.1 ∧ bisectMeasure n S'' < bisectMeasure n S)
      bC mC (symEntriesClause (stateEntries S) ++ symClause m τ) := by
  let entries := stateEntries S; let esm := (m, τ) :: entries
  have hW_esm : esm.length + 1 ≤ W := by simp [esm, entries]; omega
  have hesm_nd : (esm.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hm_not, hnd_e⟩
  have hesm_nt := symEntriesClause_nonTautological esm hesm_nd
  have hesm_iw : wideClauseIndexWidth (symEntriesClause esm) ≤ W :=
    Nat.le_trans (symEntriesClause_indexWidth_le esm) (by simp only [esm, entries, List.length_cons]; omega)
  have hesm_sub : ∀ l ∈ symEntriesClause esm, l ∈ symEntriesClause entries ++ symClause m τ :=
    fun _ hl => (List.mem_append.mp hl).elim (List.mem_append_right _) (List.mem_append_left _)
  have h2_128 : 2 ≤ 128 * n := by omega
  let hInLt : MemoIn n W (fun p => p ∈ mC ∨ ∃ S'' : BiState n,
      biStateValid S'' ∧ stateCode n S'' = p.1 ∧ bisectMeasure n S'' < bisectMeasure n S) bC mC :=
    memoIn_mono hIn (fun _ _ h => h) hIn.1 hIn.2.1 (fun _ hp _ => Or.inl hp)
  let q := τ.ptr
  if hqm : q = m then
    exact memoCloseSingleAx W (128 * n) hW4 h2_128 entries esm m m τ τ hesm_iw hesm_nt hesm_sub
      (mem_symClause_sub_symEntries esm List.mem_cons_self) hInLt
      (wideAx_a2Self m τ (by cases isLeft <;> simp at hkτ <;> simp [hkτ]) hqm)
  else
    let closeBad := fun (hne : m ≠ q) (hbad : ∀ σq : BracketSym n,
        (m.val < q.val ∧ isMatchingPairKind τ.kind σq.kind = false) ∨
        (q.val < m.val ∧ isMatchingPairKind σq.kind τ.kind = false)) (hq_not : q ∉ esm.map Prod.fst) =>
      memoCloseDyn hn1 W (128 * n) hW4 (by omega) entries esm m q τ hq_not hW_esm hesm_nd hesm_sub hInLt fun σq =>
        wideAx_a2Pair_close m q τ σq (symEntriesClause esm ++ symClause q σq)
          (fun _ hl => List.mem_append_left _ (mem_symClause_sub_symEntries esm List.mem_cons_self _ hl))
          (fun _ hl => List.mem_append_right _ hl) hne rfl (Or.inr (hbad σq))
    cases isLeft with
    | true =>
        if hq_lt : q.val < m.val then
          exact bisectDispatchPtr W hW4 entries m q τ hm_not hnd_e hW_e hInLt (Ne.symm hqm) rfl h2_128
            (fun σq _ => Or.inr ⟨hq_lt, by cases σq.kind <;> simp [isMatchingPairKind, hkτ]⟩)
            (fun _ => closeBad (Fin.ne_of_gt hq_lt) fun σq =>
              Or.inr ⟨hq_lt, by cases σq.kind <;> simp [isMatchingPairKind, hkτ]⟩)
        else
          have hmq : m.val < q.val := by have : q.val ≠ m.val := fun h => hqm (Fin.ext h); omega
          refine bisectDispatchPtr W hW4 entries m q τ hm_not hnd_e hW_e hInLt (Fin.ne_of_lt hmq) rfl h2_128
            (fun σq hmem_q => by
              have hqb : fc.b.val ≤ q.val :=
                (entries_outside_top hS hfc_eq (q, σq) hmem_q).elim (fun h1 => by dsimp only at h1; omega) id
              have hneq := (stateEntries_side_kinds hS hfc_eq hmem_q).2 hqb
              exact Or.inl ⟨hmq, by cases hk : σq.kind <;> simp_all [isMatchingPairKind]⟩) fun hq_not_es hq_not => ?_
          let τ₀ : BracketSym n := ⟨.rRed, m⟩
          let mkCloseNot : ∀ σq, σq ≠ τ₀ → CloseAx n (symEntriesClause esm ++ symClause q σq) := fun σq hne =>
            wideAx_a2CloseNot m q (Fin.ne_of_lt hmq) τ σq τ₀ rfl hne rfl (fun hk => Or.inl ⟨hmq, by
              dsimp only [τ₀] at hk
              cases hsk : σq.kind <;> first | exact absurd hsk hk | simp [isMatchingPairKind, hkτ]⟩)
              (symEntriesClause esm ++ symClause q σq)
              (fun _ hl => List.mem_append_left _ (mem_symClause_sub_symEntries esm List.mem_cons_self _ hl))
              (fun _ hl => List.mem_append_right _ hl)
          if hqb : q.val < fc.b.val then
            let newF : BiFrame n := ⟨q, τ₀, fc.b, fc.symB⟩
            have hnew_v : frameValid newF := ⟨hqb, Or.inr rfl, hfc_val.2.2⟩; have hcp : childFrameValid newF fc :=
              ⟨hfc_2, Or.inr ⟨rfl, rfl, by dsimp [newF]; omega, Or.inr ⟨rfl, by dsimp [newF, τ₀]; exact hm_eq.le⟩⟩⟩
            let S' : BiState n := { S with frames := newF :: S.frames }
            have hS' := biStateValid_push hS newF hnew_v (hfc_eq.symm ▸ hcp)
            have hdec := bisectMeasure_push_lt hS newF hnew_v (hfc_eq.symm ▸ hcp)
            exact memoCloseRec hn1 hW4 S S' hdec entries esm m q τ τ₀ hq_not hW_esm hesm_nd hesm_sub
              (symEntriesClause_subset_cons q τ₀ esm (stateEntries S') fun p hp =>
                (stateEntries_push_sub S hS q τ₀ newF (Or.inr (hfc_eq ▸ ⟨rfl, rfl, rfl, rfl⟩)) p hp).elim
                  Or.inl (fun hs => Or.inr (List.mem_cons_of_mem _ hs))) mkCloseNot (recBuild S' hS' hdec bC mC hIn)
          else
            have hq_gt_b : fc.b.val < q.val := by
              have : q.val ≠ fc.b.val :=
                fun h => hq_not_es (List.mem_map.mpr ⟨(fc.b, fc.symB), hfc_ep_in, Fin.ext h.symm⟩)
              omega
            match findJumpFrameL q S.frames hS.1 fc hfc_hd hq_gt_b (hf_ne_entries hq_not_es) with
            | .inl ⟨bot, hbot⟩ =>
                have ⟨hbot_eq, _⟩ := hbot hS.2.choose
                obtain ⟨_, _, hrNv, _, hrNk, _, _, hrNt, hrNr⟩ := hS.2.choose_spec
                have hrNr_k : S.rN.2.kind = .rBlue := hrNk.elim (fun hkN => by
                  exfalso; have := congrArg Fin.val (hrNt hkN).1; rw [hbot_eq] at this; have := q.isLt; omega) id
                obtain ⟨_, _, hbot_b, hbot_s⟩ := hrNr hrNr_k; have hq_lt_N : q.val < S.rN.1.val := by
                  have : q.val ≠ S.rN.1.val := fun h => hq_not_es (List.mem_map.mpr ⟨S.rN, hr_in, Fin.ext h.symm⟩)
                  have := q.isLt; omega
                have hord : m.val < bot.b.val ∧ bot.b.val < q.val ∧ q.val < S.rN.1.val := by
                  have := framesChain_head_bounds S.frames hS.1 fc bot hfc_hd (hbot_eq ▸ List.getLast_mem hS.2.choose)
                  omega
                have hbot_in : (bot.b, bot.symB) ∈ esm :=
                  List.mem_cons_of_mem _ (hmem_all bot (hbot_eq ▸ List.getLast_mem hS.2.choose)).2
                exact memoCloseDyn hn1 W (128 * n) hW4 (by omega) entries esm m q τ hq_not hW_esm hesm_nd hesm_sub hInLt
                  fun σq => if hs : σq = τ₀ then wideAx_a3Cross_close m bot.b q S.rN.1 τ bot.symB σq S.rN.2
                    (symEntriesClause esm ++ symClause q σq)
                    (fun _ hl => List.mem_append_left _ (mem_symClause_sub_symEntries esm List.mem_cons_self _ hl))
                    (fun _ hl => List.mem_append_left _ (mem_symClause_sub_symEntries esm hbot_in _ hl))
                    (fun _ hl => List.mem_append_right _ hl)
                    (fun _ hl => List.mem_append_left _
                      (mem_symClause_sub_symEntries esm (List.mem_cons_of_mem _ hr_in) _ hl))
                    hord rfl (by rw [← hbot_eq, hbot_s]; exact Fin.ext hrNv.symm)
                      (by rw [hs]) (by rw [← hbot_eq, hbot_b])
                  else mkCloseNot σq hs
            | .inr ⟨(pref, f_cut, fp, rest), hs_eq, hcut_b, hq_fp⟩ =>
                dsimp only at hcut_b hq_fp
                obtain ⟨hf_val, hcp_cut, hfp_tail⟩ := framesChain_suffix pref f_cut fp rest (hs_eq ▸ hS.1)
                have hfp_val : frameValid fp := by
                  cases rest with | nil => exact hfp_tail | cons _ _ => exact hfp_tail.1
                have hf_cut_mem : f_cut ∈ S.frames := by rw [hs_eq]; simp
                have hfb_bnd := framesChain_head_bounds S.frames hS.1 fc f_cut hfc_hd hf_cut_mem
                have hcl1_cut : f_cut.a = fp.a ∧ f_cut.symA = fp.symA ∧ f_cut.b.val ≤ (fp.a.val + fp.b.val) / 2 ∧
                    (f_cut.b.val = (fp.a.val + fp.b.val) / 2 ∨
                      (f_cut.symB.kind = .lBlue ∧ (fp.a.val + fp.b.val) / 2 ≤ f_cut.symB.ptr.val)) :=
                  hcp_cut.2.elim id fun h2 => by exfalso; have := congrArg Fin.val h2.1; omega
                let mid_fp := (fp.a.val + fp.b.val) / 2
                if hq_mid : mid_fp ≤ q.val then
                  let newTop : BiFrame n := ⟨q, τ₀, fp.b, fp.symB⟩
                  have hnew_v : frameValid newTop := ⟨hq_fp, Or.inr rfl, hfp_val.2.2⟩
                  have hcp_new : childFrameValid newTop fp := ⟨hcp_cut.1, Or.inr ⟨rfl, rfl, hq_mid,
                    Or.inr ⟨rfl, by have := hfb_bnd.2; dsimp only [newTop, τ₀]; omega⟩⟩⟩
                  have ha_fp : fp.a.val ≤ fc.a.val := by have := congrArg Fin.val hcl1_cut.1.symm; omega
                  have hdig_lt : frameDigit newTop fp < frameDigit f_cut fp := by
                    have hm_cut : f_cut.b < fp.b := Fin.lt_def.mpr (lt_trans hcut_b hq_fp)
                    have hnt_eq : ¬(newTop.b < fp.b) := by simp [newTop]
                    dsimp only [frameDigit]; simp only [hm_cut, ↓reduceIte, hnt_eq]
                    have hc_r : newTop.symA.kind = .rRed ∧ fp.a.val ≤ newTop.symA.ptr.val ∧
                        newTop.symA.ptr.val ≤ (fp.a.val + fp.b.val) / 2 := by
                      dsimp only [newTop, τ₀]; exact ⟨rfl, by omega, by omega⟩
                    rw [ite_pos_eq hc_r]; dsimp only [newTop, τ₀]
                    have : fp.b.val - q.val < n + 1 := by have := fp.b.isLt; omega
                    have h_aeq : f_cut.a.val = fp.a.val := congrArg Fin.val hcl1_cut.1
                    have hmul := Nat.mul_le_mul_right (n + 1) (by have := hfb_bnd.2; omega :
                      (2 * (m.val - fp.a.val) + 1) + 1 ≤ 2 * (f_cut.b.val - f_cut.a.val))
                    rw [Nat.add_mul, Nat.one_mul, h_aeq] at hmul; rw [h_aeq]; omega
                  let S' : BiState n := { S with frames := newTop :: fp :: rest }
                  have hS' := biStateValid_replace hS pref f_cut fp rest hs_eq newTop hnew_v hcp_new hfp_tail
                  have hdec := bisectMeasure_replace_lt hS pref f_cut fp rest hs_eq newTop hnew_v hcp_new hdig_lt
                  exact memoCloseRec hn1 hW4 S S' hdec entries esm m q τ τ₀ hq_not hW_esm hesm_nd hesm_sub
                    (symEntriesClause_subset_cons q τ₀ esm (stateEntries S') fun p hp =>
                      (stateEntries_replace_sub S hS pref f_cut fp rest hs_eq q τ₀ newTop
                        (Or.inr ⟨rfl, rfl, rfl, rfl⟩) p hp).elim Or.inl (fun hs => Or.inr (List.mem_cons_of_mem _ hs)))
                    mkCloseNot (recBuild S' hS' hdec bC mC hIn)
                else
                  have hf_lb : f_cut.symB.kind = .lBlue ∧ mid_fp ≤ f_cut.symB.ptr.val :=
                    hcl1_cut.2.2.2.elim (fun he => by omega) id
                  exact memoCloseCross hn1 hW4 entries esm m q τ τ₀ hq_not hW_esm hesm_nd hesm_sub mkCloseNot hInLt
                    (closeCrossLOrR hn1 W hW4 bC entries m q τ f_cut f_cut.symB.ptr true hesm_nd (by omega)
                      List.mem_cons_self hq_not (hmem_all f_cut hf_cut_mem).2
                      ⟨by have := hfb_bnd.2; omega, hcut_b, by omega⟩ rfl rfl hf_lb.1 hIn.1 hIn.2.1)
    | false =>
        if hq_gt : m.val < q.val then
          exact bisectDispatchPtr W hW4 entries m q τ hm_not hnd_e hW_e hInLt (Ne.symm hqm) rfl h2_128
            (fun σq _ => Or.inl ⟨hq_gt, by cases σq.kind <;> simp [isMatchingPairKind, hkτ]⟩)
            (fun _ => closeBad (Fin.ne_of_lt hq_gt) fun σq =>
              Or.inl ⟨hq_gt, by cases σq.kind <;> simp [isMatchingPairKind, hkτ]⟩)
        else
          have hqm_lt : q.val < m.val := by have : q.val ≠ m.val := fun h => hqm (Fin.ext h); omega
          refine bisectDispatchPtr W hW4 entries m q τ hm_not hnd_e hW_e hInLt (Fin.ne_of_gt hqm_lt) rfl h2_128
            (fun σq hmem_q => by
              have hqa : q.val ≤ fc.a.val :=
                (entries_outside_top hS hfc_eq (q, σq) hmem_q).elim id (fun h2 => by dsimp only at h2; omega)
              have hneq := (stateEntries_side_kinds hS hfc_eq hmem_q).1 hqa
              exact Or.inr ⟨hqm_lt, by cases hk : σq.kind <;> simp_all [isMatchingPairKind]⟩) fun hq_not_es hq_not => ?_
          let τ₀ : BracketSym n := ⟨.lBlue, m⟩
          let mkCloseNot : ∀ σq, σq ≠ τ₀ → CloseAx n (symEntriesClause esm ++ symClause q σq) := fun σq hne =>
            wideAx_a2CloseNot m q (Fin.ne_of_gt hqm_lt) τ σq τ₀ rfl hne rfl (fun hk => Or.inr ⟨hqm_lt, by
              dsimp only [τ₀] at hk
              cases hsk : σq.kind <;> first | exact absurd hsk hk | simp [isMatchingPairKind, hkτ]⟩)
              (symEntriesClause esm ++ symClause q σq)
              (fun _ hl => List.mem_append_left _ (mem_symClause_sub_symEntries esm List.mem_cons_self _ hl))
              (fun _ hl => List.mem_append_right _ hl)
          if hqa : fc.a.val < q.val then
            let newF : BiFrame n := ⟨fc.a, fc.symA, q, τ₀⟩
            have hnew_v : frameValid newF := ⟨hqa, hfc_val.2.1, Or.inr rfl⟩; have hcp : childFrameValid newF fc :=
              ⟨hfc_2, Or.inl ⟨rfl, rfl, by dsimp [newF]; omega, Or.inr ⟨rfl, by dsimp [newF, τ₀]; exact hm_eq.ge⟩⟩⟩
            let S' : BiState n := { S with frames := newF :: S.frames }
            have hS' := biStateValid_push hS newF hnew_v (hfc_eq.symm ▸ hcp)
            have hdec := bisectMeasure_push_lt hS newF hnew_v (hfc_eq.symm ▸ hcp)
            exact memoCloseRec hn1 hW4 S S' hdec entries esm m q τ τ₀ hq_not hW_esm hesm_nd hesm_sub
              (symEntriesClause_subset_cons q τ₀ esm (stateEntries S') fun p hp =>
                (stateEntries_push_sub S hS q τ₀ newF (Or.inl (hfc_eq ▸ ⟨rfl, rfl, rfl, rfl⟩)) p hp).elim
                  Or.inl (fun hs => Or.inr (List.mem_cons_of_mem _ hs))) mkCloseNot (recBuild S' hS' hdec bC mC hIn)
          else
            have hq_lt_a : q.val < fc.a.val := by
              have : q.val ≠ fc.a.val :=
                fun h => hq_not_es (List.mem_map.mpr ⟨(fc.a, fc.symA), hfc_ep_in, Fin.ext h.symm⟩)
              omega
            match findJumpFrameR q S.frames hS.1 fc hfc_hd hq_lt_a (hf_ne_entries hq_not_es) with
            | .inl ⟨bot, hbot⟩ =>
                have ⟨hbot_eq, _⟩ := hbot hS.2.choose; obtain ⟨_, hr0v, _, hr0k, _, hr0t, hr0l, _⟩ := hS.2.choose_spec
                have hr0r_k : S.r0.2.kind = .lRed := hr0k.elim (fun hk0 => by
                  exfalso; have := congrArg Fin.val (hr0t hk0).1; rw [hbot_eq, hr0v] at this; omega) id
                obtain ⟨_, _, hbot_a, hbot_s⟩ := hr0l hr0r_k; have h0_lt_q : S.r0.1.val < q.val := by
                  have : q.val ≠ S.r0.1.val := fun h => hq_not_es (List.mem_map.mpr ⟨S.r0, hr_in, Fin.ext h.symm⟩)
                  omega
                have hord : S.r0.1.val < q.val ∧ q.val < bot.a.val ∧ bot.a.val < m.val := by
                  have := framesChain_head_bounds S.frames hS.1 fc bot hfc_hd (hbot_eq ▸ List.getLast_mem hS.2.choose)
                  omega
                have hbot_in : (bot.a, bot.symA) ∈ esm :=
                  List.mem_cons_of_mem _ (hmem_all bot (hbot_eq ▸ List.getLast_mem hS.2.choose)).1
                exact memoCloseDyn hn1 W (128 * n) hW4 (by omega) entries esm m q τ hq_not hW_esm hesm_nd hesm_sub hInLt
                  fun σq => if hs : σq = τ₀ then wideAx_a3Cross_close S.r0.1 q bot.a m S.r0.2 σq bot.symA τ
                    (symEntriesClause esm ++ symClause q σq)
                    (fun _ hl => List.mem_append_left _
                      (mem_symClause_sub_symEntries esm (List.mem_cons_of_mem _ hr_in) _ hl))
                    (fun _ hl => List.mem_append_right _ hl)
                    (fun _ hl => List.mem_append_left _ (mem_symClause_sub_symEntries esm hbot_in _ hl))
                    (fun _ hl => List.mem_append_left _ (mem_symClause_sub_symEntries esm List.mem_cons_self _ hl))
                    hord (by rw [← hbot_eq, hbot_a]) (by rw [hs])
                      (by rw [← hbot_eq, hbot_s]; exact Fin.ext hr0v.symm) rfl
                  else mkCloseNot σq hs
            | .inr ⟨(pref, f_cut, fp, rest), hs_eq, hfp_a, hq_cut⟩ =>
                dsimp only at hfp_a hq_cut
                obtain ⟨hf_val, hcp_cut, hfp_tail⟩ := framesChain_suffix pref f_cut fp rest (hs_eq ▸ hS.1)
                have hfp_val : frameValid fp := by
                  cases rest with | nil => exact hfp_tail | cons _ _ => exact hfp_tail.1
                have hf_cut_mem : f_cut ∈ S.frames := by rw [hs_eq]; simp
                have hfa_bnd := framesChain_head_bounds S.frames hS.1 fc f_cut hfc_hd hf_cut_mem
                have hcl2_cut : f_cut.b = fp.b ∧ f_cut.symB = fp.symB ∧ (fp.a.val + fp.b.val) / 2 ≤ f_cut.a.val ∧
                    (f_cut.a.val = (fp.a.val + fp.b.val) / 2 ∨
                      (f_cut.symA.kind = .rRed ∧ f_cut.symA.ptr.val ≤ (fp.a.val + fp.b.val) / 2)) :=
                  hcp_cut.2.elim (fun h1 => by exfalso; have := congrArg Fin.val h1.1; omega) id
                let mid_fp := (fp.a.val + fp.b.val) / 2
                if hcr : mid_fp < q.val ∨ (f_cut.symA.kind = .rRed ∧ f_cut.symA.ptr.val < q.val) then
                  have hcr_r : f_cut.symA.kind = .rRed ∧ f_cut.symA.ptr.val < q.val := hcr.elim (fun hmq => by
                    have h2 := hcl2_cut.2.2.2.elim (fun h => absurd h (by omega)) id
                    exact ⟨h2.1, lt_of_le_of_lt h2.2 hmq⟩) id
                  exact memoCloseCross hn1 hW4 entries esm m q τ τ₀ hq_not hW_esm hesm_nd hesm_sub mkCloseNot hInLt
                    (closeCrossLOrR hn1 W hW4 bC entries m q τ f_cut f_cut.symA.ptr false hesm_nd (by omega)
                      List.mem_cons_self hq_not (hmem_all f_cut hf_cut_mem).1
                      ⟨hcr_r.2, hq_cut, by have := hfa_bnd.1; omega⟩ rfl rfl hcr_r.1 hIn.1 hIn.2.1)
                else
                  have hq_le_mid : q.val ≤ mid_fp := (by omega); let newTop : BiFrame n := ⟨fp.a, fp.symA, q, τ₀⟩
                  have hnew_v : frameValid newTop := ⟨hfp_a, hfp_val.2.1, Or.inr rfl⟩
                  have hcp_new : childFrameValid newTop fp := ⟨hcp_cut.1, Or.inl ⟨rfl, rfl, hq_le_mid,
                    Or.inr ⟨rfl, by have := hfa_bnd.1; dsimp only [newTop, τ₀]; omega⟩⟩⟩
                  have hdig_lt : frameDigit newTop fp < frameDigit f_cut fp := by
                    have hnt_lt : newTop.b < fp.b := Fin.lt_def.mpr (by
                      have := hfa_bnd.1; have := hf_val.1; have := congrArg Fin.val hcl2_cut.1; dsimp [newTop]; omega)
                    have hfc_nlt : ¬(f_cut.b < fp.b) := by simp [hcl2_cut.1]
                    dsimp only [frameDigit]; simp only [hnt_lt, ↓reduceIte, hfc_nlt]
                    have h_len : newTop.b.val - newTop.a.val < n + 1 := by dsimp [newTop]; have := q.isLt; omega
                    by_cases hca : f_cut.symA.kind = .rRed ∧ fp.a.val ≤ f_cut.symA.ptr.val ∧
                        f_cut.symA.ptr.val ≤ (fp.a.val + fp.b.val) / 2
                    · split_ifs; dsimp only [newTop] at h_len ⊢
                      have hqr : q.val ≤ f_cut.symA.ptr.val := by by_contra hh; exact hcr (Or.inr ⟨hca.1, by omega⟩)
                      have hmul := Nat.mul_le_mul_right (n + 1)
                        (by omega : 2 * (q.val - fp.a.val) + 1 ≤ 2 * (f_cut.symA.ptr.val - fp.a.val) + 1)
                      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
                    · split_ifs; dsimp only [newTop, mid_fp] at h_len hq_le_mid ⊢
                      have hmul := Nat.mul_le_mul_right (n + 1)
                        (by omega : 2 * (q.val - fp.a.val) + 1 ≤ 2 * ((fp.a.val + fp.b.val) / 2 - fp.a.val) + 1)
                      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
                  let S' : BiState n := { S with frames := newTop :: fp :: rest }
                  have hS' := biStateValid_replace hS pref f_cut fp rest hs_eq newTop hnew_v hcp_new hfp_tail
                  have hdec := bisectMeasure_replace_lt hS pref f_cut fp rest hs_eq newTop hnew_v hcp_new hdig_lt
                  exact memoCloseRec hn1 hW4 S S' hdec entries esm m q τ τ₀ hq_not hW_esm hesm_nd hesm_sub
                    (symEntriesClause_subset_cons q τ₀ esm (stateEntries S') fun p hp =>
                      (stateEntries_replace_sub S hS pref f_cut fp rest hs_eq q τ₀ newTop
                        (Or.inl ⟨rfl, rfl, rfl, rfl⟩) p hp).elim Or.inl (fun hs => Or.inr (List.mem_cons_of_mem _ hs)))
                    mkCloseNot (recBuild S' hS' hdec bC mC hIn)
private def bisectMemoBuildAux (fuel n : Nat) (hn2 : 2 ≤ n) (W : Nat) (hW : Nat.clog 2 n + 7 ≤ W)
    (S : BiState n) (hS : biStateValid S) (hfuel : bisectMeasure n S < fuel)
    (b : DAGResBuilder (wideBrCNF n)) (memo : List (Nat × Nat)) (hIn : MemoIn n W (fun _ => True) b memo) :
    MemoStateRes n W S b memo :=
  match fuel with
  | 0 => False.elim (Nat.not_lt_zero _ hfuel)
  | fuel + 1 => by
      have hn1 : 1 ≤ n := (by omega); have hW4 : 4 ≤ W := by omega
      match hf0 : memo.find? (fun p => p.1 == stateCode n S) with
      | some (k, idx) =>
          exact ⟨(b, memo, idx), by simp, hIn.2.2.2.2.1 (k, idx) (List.mem_of_find?_eq_some hf0) S hS
            (find_fst_eq hf0).symm, le_rfl, (fun _ h => h), (fun _ _ h => h),
            memoIn_mono hIn (fun _ _ h => h) hIn.1 hIn.2.1 fun _ hp _ => Or.inl hp⟩
      | none =>
          let entries := stateEntries S; obtain ⟨hlen_e, hnd_e, hmem_all, hr0_in, hrN_in⟩ := stateEntries_spec hS
          match hfs : S.frames with
          | [] => exact False.elim (hS.2.choose hfs)
          | fc :: fs_tl =>
              have hfc_eq : S.frames.head hS.2.choose = fc := (by simp [hfs]); have hfc_hd : S.frames.head? = some fc :=
                (List.head?_eq_some_head hS.2.choose).trans (congrArg some hfc_eq)
              have hfc_mem : fc ∈ S.frames := hfc_eq ▸ List.head_mem hS.2.choose
              have hch_f : framesChainValid (fc :: fs_tl) := hfs ▸ hS.1
              have hfc_val : frameValid fc := by cases fs_tl with | nil => exact hch_f | cons _ _ => exact hch_f.1
              have hnot_m : stateCode n S ∉ memo.map Prod.fst := fun hm => by
                obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm; have := List.find?_eq_none.mp hf0 p hp; simp [hpe] at this
              by_cases hadj : fc.b.val - fc.a.val = 1
              · have hforb : isForbiddenAdjKind fc.symA.kind fc.symB.kind = true := by
                  rcases hfc_val.2.1 with ha | ha <;> rcases hfc_val.2.2 with hb | hb <;>
                    simp [isForbiddenAdjKind, ha, hb]
                obtain ⟨ax, hax, hparts⟩ := wideAx_a4Adj fc.a fc.b fc.symA fc.symB (by have := hfc_val.1; omega) hforb
                obtain ⟨⟨b', outIdx⟩, hlen', hmono', hget', hw', hnt'⟩ := closeFromWideAxiomEntries W hW4 b hIn.1
                  hIn.2.1 ax hax (symEntriesClause entries)
                  (Nat.le_trans (symEntriesClause_indexWidth_le entries) (by dsimp [entries]; omega))
                  (symEntriesClause_nonTautological entries hnd_e) fun p hp => by
                    obtain ⟨pat, h1, h2⟩ := hparts p hp; rcases h1 with ha | hb
                    · exact ⟨fc.symA, ha.1 ▸ mem_symClause_sub_symEntries entries (hmem_all fc hfc_mem).1,
                        pat, h2, ha.2⟩
                    · exact ⟨fc.symB, hb.1 ▸ mem_symClause_sub_symEntries entries (hmem_all fc hfc_mem).2,
                        pat, h2, hb.2⟩
                dsimp only at hlen' hmono' hget' hw' hnt'; have h2_816 : 2 ≤ 816 * n ^ 2 := by nlinarith
                exact finishBisectMemo hn2 S hS b memo b' memo outIdx (by omega) hget' hnot_m
                  ⟨le_rfl, fun _ h => h, hmono', memoIn_mono hIn hmono' hw' hnt' fun _ hp _ => Or.inl hp⟩
              · have hfc_2 : 2 ≤ fc.b.val - fc.a.val := by have := hfc_val.1; omega
                let m : Fin n := ⟨(fc.a.val + fc.b.val) / 2, by have := fc.b.isLt; omega⟩
                have hm_bnd : fc.a.val < m.val ∧ m.val < fc.b.val := by dsimp [m]; omega
                have hm_not : m ∉ entries.map Prod.fst := fun hm => by
                  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
                  rcases entries_outside_top hS hfc_eq p hp with h1 | h2 <;> [rw [hpe] at h1; rw [hpe] at h2] <;> omega
                have hf_ne_entries : ∀ {q : Fin n}, q ∉ entries.map Prod.fst → ∀ f ∈ S.frames, q ≠ f.a ∧ q ≠ f.b :=
                  fun hq f hf => ⟨fun e => hq (List.mem_map.mpr ⟨(f.a, f.symA), (hmem_all f hf).1, e.symm⟩),
                                  fun e => hq (List.mem_map.mpr ⟨(f.b, f.symB), (hmem_all f hf).2, e.symm⟩)⟩
                let Pm : Nat × Nat → Prop := fun p => p ∈ memo ∨ ∃ S'' : BiState n,
                  biStateValid S'' ∧ stateCode n S'' = p.1 ∧ bisectMeasure n S'' < bisectMeasure n S
                let pushSub : ∀ (mid : Fin n) (σ : BracketSym n) (newF : BiFrame n), frameValid newF →
                    childFrameValid newF fc →
                    ((newF.a = fc.a ∧ newF.symA = fc.symA ∧ newF.b = mid ∧ newF.symB = σ) ∨
                      (newF.b = fc.b ∧ newF.symB = fc.symB ∧ newF.a = mid ∧ newF.symA = σ)) →
                    ∀ (bC : DAGResBuilder (wideBrCNF n)) (mC : List (Nat × Nat)), MemoIn n W Pm bC mC →
                    MemoClauseRes n W (128 * n) Pm bC mC (symEntriesClause entries ++ symClause mid σ) :=
                  fun mid σ newF hnew hcp hinv bC mC hInC => by
                    let S' : BiState n := { S with frames := newF :: S.frames }
                    have hS' := biStateValid_push hS newF hnew (hfc_eq.symm ▸ hcp)
                    have hdec := bisectMeasure_push_lt hS newF hnew (hfc_eq.symm ▸ hcp)
                    obtain ⟨⟨b₁, m₁, idx⟩, hl1, hg1, hs1⟩ := bisectMemoBuildAux fuel n hn2 W hW S' hS'
                      (lt_of_lt_of_le hdec (Nat.lt_succ_iff.mp hfuel)) bC mC
                      (memoIn_mono hInC (fun _ _ h => h) hInC.1 hInC.2.1 fun _ _ _ => trivial)
                    dsimp only at hl1 hg1 hs1
                    exact ⟨(b₁, m₁, idx), by dsimp only; omega, ⟨_, hg1, symEntriesClause_subset_cons mid σ entries
                      (stateEntries S') fun p hp => stateEntries_push_sub S hS mid σ newF (hfc_eq ▸ hinv) p hp⟩,
                      memoStep_static hs1 (fun _ _ h => h) hs1.2.2.2.1 hs1.2.2.2.2.1 fun p _ hpm =>
                        hpm.elim (hInC.2.2.2.2.2 p) fun ⟨S'', hS'', hs, hle⟩ =>
                          Or.inr ⟨S'', hS'', hs, lt_of_le_of_lt hle hdec⟩⟩
                let recArg : ∀ (S' : BiState n), biStateValid S' → bisectMeasure n S' < bisectMeasure n S →
                    ∀ (b0 : DAGResBuilder (wideBrCNF n)) (m0 : List (Nat × Nat)),
                      MemoIn n W (fun _ => True) b0 m0 → MemoStateRes n W S' b0 m0 :=
                  fun S' hS' hdec b0 m0 hIn0 => bisectMemoBuildAux fuel n hn2 W hW S' hS'
                    (lt_of_lt_of_le hdec (Nat.lt_succ_iff.mp hfuel)) b0 m0 hIn0
                obtain ⟨⟨bLoop, mLoop, pairsM⟩, hlenM, hexM, hprM, hsM⟩ :=
                  fold_resolveSyms_memo hW4 (128 * n) Pm b memo entries m hm_not (by dsimp [entries]; omega) hnd_e
                    (allBracketSyms n)
                    (fun τ bC mC hInC => by
                      have hInC' := memoIn_mono hInC (fun _ _ h => h) hInC.1 hInC.2.1 fun _ _ _ => trivial
                      match hkτ : τ.kind with
                      | .tRed | .rRed =>
                          exact pushSub m τ ⟨m, τ, fc.b, fc.symB⟩ ⟨hm_bnd.2, by rw [hkτ]; simp, hfc_val.2.2⟩
                            ⟨hfc_2, Or.inr ⟨rfl, rfl, le_rfl, Or.inl rfl⟩⟩ (Or.inr ⟨rfl, rfl, rfl, rfl⟩) bC mC hInC
                      | .tBlue | .lBlue =>
                          exact pushSub m τ ⟨fc.a, fc.symA, m, τ⟩ ⟨hm_bnd.1, hfc_val.2.1, by rw [hkτ]; simp⟩
                            ⟨hfc_2, Or.inl ⟨rfl, rfl, le_rfl, Or.inl rfl⟩⟩ (Or.inl ⟨rfl, rfl, rfl, rfl⟩) bC mC hInC
                      | .lRed =>
                          obtain ⟨r, hl, hc, hs⟩ := bisectStep true n hn1 W hW4 S hS fc hfc_eq hfc_hd hfc_val
                            (hmem_all fc hfc_mem).2 hfc_2 hnd_e hmem_all hrN_in (by omega) m hm_not hm_bnd rfl
                            hf_ne_entries τ hkτ bC mC hInC' recArg
                          exact ⟨r, hl, hc, memoStep_static hs (fun _ _ h => h) hs.2.2.2.1 hs.2.2.2.2.1 fun p _ hpm =>
                            hpm.elim (hInC.2.2.2.2.2 p) Or.inr⟩
                      | .rBlue =>
                          obtain ⟨r, hl, hc, hs⟩ := bisectStep false n hn1 W hW4 S hS fc hfc_eq hfc_hd hfc_val
                            (hmem_all fc hfc_mem).1 hfc_2 hnd_e hmem_all hr0_in (by omega) m hm_not hm_bnd rfl
                            hf_ne_entries τ hkτ bC mC hInC' recArg
                          exact ⟨r, hl, hc, memoStep_static hs (fun _ _ h => h) hs.2.2.2.1 hs.2.2.2.2.1 fun p _ hpm =>
                            hpm.elim (hInC.2.2.2.2.2 p) Or.inr⟩)
                    (memoIn_mono hIn (fun _ _ h => h) hIn.1 hIn.2.1 fun _ hp _ => Or.inl hp)
                obtain ⟨⟨bFin, outFin⟩, hlenF, hmoF, hgetF, hwF, hntF⟩ := resolveAllAt hn1 W hW4 bLoop entries m hm_not
                  (by dsimp [entries]; omega) hnd_e pairsM (fun σ => hexM σ (mem_allBracketSyms σ)) hprM
                  hsM.2.2.2.1 hsM.2.2.2.2.1
                dsimp only at hlenM hlenF hsM; rw [allBracketSyms_length] at hlenM; rw [max_eq_right hn1] at hlenF
                have hbd : 6 * n * (128 * n) + 48 * n ≤ 816 * n ^ 2 := by nlinarith
                have hnot_mFin : stateCode n S ∉ mLoop.map Prod.fst := fun hm => by
                  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm; rcases hsM.2.2.2.2.2.2.2.2 p hp with hmem | ⟨S', _, hsc, _⟩
                  · have := List.find?_eq_none.mp hf0 p hmem; simp [hpe] at this
                  · have hss : S' = S := stateCode_inj (hsc.trans hpe); subst hss; omega
                exact finishBisectMemo hn2 S hS b memo bFin mLoop outFin (by omega) hgetF hnot_mFin
                  (memoStep_static hsM hmoF hwF hntF fun _ _ h => h)
private def bisectMemoBuild (n : Nat) (hn2 : 2 ≤ n) (W : Nat) (hW : Nat.clog 2 n + 7 ≤ W)
    (S : BiState n) (hS : biStateValid S) (b : DAGResBuilder (wideBrCNF n)) (memo : List (Nat × Nat))
    (hIn : MemoIn n W (fun _ => True) b memo) : MemoStateRes n W S b memo :=
  bisectMemoBuildAux (bisectMeasure n S + 1) n hn2 W hW S hS (Nat.lt_succ_self _) b memo hIn
private def brRunAtN (n : Nat) (hn : 1 ≤ n) (hn2 : 2 ≤ n) (W : Nat) (hW : Nat.clog 2 n + 7 ≤ W)
    (hW4 : 4 ≤ W) (p0 pN : Fin n) (hp0 : p0 = ⟨0, by omega⟩) (hpN : pN = ⟨n - 1, by omega⟩) (hp0N : p0 ≠ pN)
    (r0 : Fin n × BracketSym n) (aBot : Fin n) (symABot : BracketSym n)
    (hr0_val : r0.1 = p0 ∧ (r0.2.kind = .tRed ∨ r0.2.kind = .lRed))
    (haBot : (r0.2.kind = .tRed → aBot = r0.1 ∧ symABot = r0.2) ∧ (r0.2.kind = .lRed →
      0 < r0.2.ptr.val ∧ r0.2.ptr.val + 1 < n ∧ aBot = r0.2.ptr ∧ symABot = ⟨.rRed, ⟨0, by omega⟩⟩))
    (esBase : List (Fin n × BracketSym n)) (hes_nd : (esBase.map Prod.fst).Nodup) (hes_len : esBase.length ≤ 2)
    (hes_mem : ∀ e ∈ esBase, e = r0 ∨ e = (aBot, symABot)) (hpN_not : pN ∉ esBase.map Prod.fst)
    (haBot_lt : aBot.val < pN.val) (hr0_in : r0 ∈ esBase) (haBot_in : (aBot, symABot) ∈ esBase)
    (hstate_es : ∀ (bBot : Fin n) (symBBot : BracketSym n) (rN : Fin n × BracketSym n),
      rN.1 = pN → (rN.2.kind = .tBlue ∨ rN.2.kind = .rBlue) → (rN.2.kind = .tBlue → bBot = rN.1 ∧ symBBot = rN.2) →
      (rN.2.kind = .rBlue → 0 < rN.2.ptr.val ∧ rN.2.ptr.val + 1 < n ∧
        bBot = rN.2.ptr ∧ symBBot = ⟨.lBlue, ⟨n - 1, by omega⟩⟩) →
      aBot.val < bBot.val → symBBot.kind = .tBlue ∨ symBBot.kind = .lBlue →
      ∀ p ∈ stateEntries ⟨r0, rN, [⟨aBot, symABot, bBot, symBBot⟩]⟩, p = rN ∨ p = (bBot, symBBot) ∨ p ∈ esBase)
    (bCur : DAGResBuilder (wideBrCNF n)) (mCur : List (Nat × Nat)) (hIn : MemoIn n W (fun _ => True) bCur mCur) := by
  refine fold_resolveSyms_memo hW4 (128 * n) (fun _ => True) bCur mCur esBase pN hpN_not (by omega) hes_nd
    (allBracketSyms n) ?_ hIn
  intro σN bC mC hInC; let esN := (pN, σN) :: esBase
  have hesN_nd : (esN.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hpN_not, hes_nd⟩
  have hesN_nt := symEntriesClause_nonTautological esN hesN_nd
  have hesN_iw : wideClauseIndexWidth (symEntriesClause esN) ≤ W :=
    Nat.le_trans (symEntriesClause_indexWidth_le esN) (by dsimp only [esN]; rw [List.length_cons]; omega)
  have hesN_sub : ∀ l ∈ symEntriesClause esN, l ∈ symEntriesClause esBase ++ symClause pN σN :=
    fun _ hl => (List.mem_append.mp hl).elim (List.mem_append_right _) (List.mem_append_left _)
  have h2_128 : 2 ≤ 128 * n := by omega
  if hkind : σN.kind ∈ [.tRed, .lRed, .rRed, .lBlue] then
    let ⟨ax, hax, hp⟩ := wideAx_a1End hn σN hkind
    exact memoCloseSingleAx W (128 * n) hW4 h2_128 esBase esN pN pN σN σN hesN_iw hesN_nt hesN_sub
      (mem_symClause_sub_symEntries esN List.mem_cons_self) hInC
      ⟨ax, hax, fun p h => let ⟨pat, h1, h2, h3⟩ := hp p h; ⟨pat, h1.trans hpN.symm, h2, h3⟩⟩
  else if hkN : σN.kind = .tBlue then
    let S : BiState n := ⟨r0, (pN, σN), [⟨aBot, symABot, pN, σN⟩]⟩
    have hbot_v : frameValid ⟨aBot, symABot, pN, σN⟩ := ⟨haBot_lt,
      hr0_val.2.elim (fun h => Or.inl (by rw [(haBot.1 h).2, h])) (fun h => Or.inr (by rw [(haBot.2 h).2.2.2])),
      Or.inl hkN⟩
    have hS : biStateValid S := ⟨hbot_v, List.cons_ne_nil _ _, ⟨hn2, by dsimp only [S]; rw [hr0_val.1, hp0],
      by dsimp only [S]; rw [hpN], hr0_val.2, Or.inl hkN, haBot.1, haBot.2,
      fun _ => ⟨rfl, rfl⟩, fun h => by rw [hkN] at h; cases h⟩⟩
    obtain ⟨⟨b₁, m₁, idx'⟩, hl1, hg1, hs1⟩ := bisectMemoBuild n hn2 W hW S hS bC mC hInC; dsimp only at hl1 hg1 hs1
    have hsub_cl := symEntriesClause_subset_cons pN σN esBase (stateEntries S) fun p hp => by
      rcases hstate_es pN σN (pN, σN) rfl (Or.inl hkN) (fun _ => ⟨rfl, rfl⟩)
          (fun h => by rw [hkN] at h; cases h) haBot_lt (Or.inl hkN) p hp with rfl | rfl | h2 <;>
        [exact Or.inl rfl; exact Or.inl rfl; exact Or.inr h2]
    exact ⟨(b₁, m₁, idx'), by dsimp only; omega, ⟨_, hg1, hsub_cl⟩,
      memoStep_static hs1 (fun _ _ h => h) hs1.2.2.2.1 hs1.2.2.2.2.1 fun _ _ _ => trivial⟩
  else
    have hkN : σN.kind = .rBlue := by
      cases hk : σN.kind <;> first | exact rfl | exact absurd (by rw [hk]; decide) hkind | exact absurd hk hkN
    let q := σN.ptr
    if hqN : q = pN then
      exact memoCloseSingleAx W (128 * n) hW4 h2_128 esBase esN pN pN σN σN hesN_iw hesN_nt hesN_sub
        (mem_symClause_sub_symEntries esN List.mem_cons_self) hInC (wideAx_a2Self pN σN (by simp [hkN]) hqN)
    else if hq0 : q = p0 then
      have hm_f : isMatchingPairKind r0.2.kind σN.kind = false := by
        rcases hr0_val.2 with h | h <;> simp [isMatchingPairKind, h, hkN]
      let ⟨ax, hax, hp⟩ := wideAx_a2Pair_close pN p0 σN r0.2 (symEntriesClause esN)
        (mem_symClause_sub_symEntries esN List.mem_cons_self)
        (mem_symClause_sub_symEntries esN (List.mem_cons_of_mem _ (hr0_val.1 ▸ hr0_in)))
        hp0N.symm hq0 (Or.inr (Or.inr ⟨by rw [hp0, hpN]; dsimp; omega, hm_f⟩))
      exact memoCloseStatic W (128 * n) hW4 h2_128 esBase esN pN σN hesN_iw hesN_nt hesN_sub hInC ax hax hp
    else if hqa : q = aBot then
      have hkA : symABot.kind = .tRed ∨ symABot.kind = .rRed := hr0_val.2.elim
        (fun h => Or.inl (by rw [(haBot.1 h).2, h])) (fun h => Or.inr (by rw [(haBot.2 h).2.2.2]))
      have hm_f : isMatchingPairKind symABot.kind σN.kind = false := by
        rcases hkA with h | h <;> simp [isMatchingPairKind, h, hkN]
      let ⟨ax, hax, hp⟩ := wideAx_a2Pair_close pN aBot σN symABot (symEntriesClause esN)
        (mem_symClause_sub_symEntries esN List.mem_cons_self)
        (mem_symClause_sub_symEntries esN (List.mem_cons_of_mem _ haBot_in))
        (Fin.ne_of_gt haBot_lt) hqa (Or.inr (Or.inr ⟨haBot_lt, hm_f⟩))
      exact memoCloseStatic W (128 * n) hW4 h2_128 esBase esN pN σN hesN_iw hesN_nt hesN_sub hInC ax hax hp
    else
      have hq_not_esN : q ∉ esN.map Prod.fst := fun hm => by
        rcases List.mem_cons.mp (by dsimp only [esN, List.map_cons] at hm; exact hm) with he | hr
        · exact hqN he
        · obtain ⟨e, he, hee⟩ := List.mem_map.mp hr
          rcases hes_mem e he with rfl | rfl <;> [exact hq0 (hee.symm.trans hr0_val.1); exact hqa hee.symm]
      have hq_lt_pN : q.val < pN.val := by
        have := q.isLt; have hnp : q.val ≠ pN.val := fun h => hqN (Fin.ext h)
        rw [hpN] at hnp ⊢; dsimp only at hnp ⊢; omega
      let closeNotTauN := fun (τ₀ τ : BracketSym n) (hτ0 : τ ≠ τ₀) (hτ0_eq : τ₀.kind = .lBlue ∧ τ₀.ptr = pN) =>
        wideAx_a2CloseNot pN q (Fin.ne_of_gt hq_lt_pN) σN τ τ₀ rfl hτ0 hτ0_eq.2
          (fun hk => Or.inr ⟨hq_lt_pN, (by
            have hkn : τ.kind ≠ .lBlue := fun he => hk (he.trans hτ0_eq.1.symm)
            cases htk : τ.kind <;> first | exact False.elim (hkn htk) | simp [isMatchingPairKind, hkN])⟩)
          (symEntriesClause esN ++ symClause q τ)
          (fun _ hl => List.mem_append_left _ (mem_symClause_sub_symEntries esN List.mem_cons_self _ hl))
          (fun _ hl => List.mem_append_right _ hl)
      if hqa_gt : aBot.val < q.val then
        let τ₀ : BracketSym n := ⟨.lBlue, pN⟩; let S : BiState n := ⟨r0, (pN, σN), [⟨aBot, symABot, q, τ₀⟩]⟩
        have hbot_v : frameValid ⟨aBot, symABot, q, τ₀⟩ := ⟨hqa_gt,
          hr0_val.2.elim (fun h => Or.inl (by rw [(haBot.1 h).2, h]))
            (fun h => Or.inr (by rw [(haBot.2 h).2.2.2])), Or.inr rfl⟩
        have hS : biStateValid S := ⟨hbot_v, List.cons_ne_nil _ _, ⟨hn2, by dsimp only [S]; rw [hr0_val.1, hp0],
          by dsimp only [S]; rw [hpN], hr0_val.2, Or.inr hkN, haBot.1, haBot.2, (fun h => by rw [hkN] at h; cases h),
          fun _ => ⟨by dsimp only [S]; have : aBot.val < q.val := hqa_gt; omega,
            by rw [hpN] at hq_lt_pN; dsimp only [S] at hq_lt_pN ⊢; have : q.val < n - 1 := hq_lt_pN; omega,
            rfl, congrArg (BracketSym.mk .lBlue) hpN⟩⟩⟩
        obtain ⟨⟨b₁, m₁, idxRec⟩, hl1, hget1, hs1⟩ := bisectMemoBuild n hn2 W hW S hS bC mC hInC
        have hrec_sub : ∀ l ∈ symEntriesClause (stateEntries S),
            l ∈ symEntriesClause esN ++ symClause q τ₀ := fun l hl => by
          obtain ⟨p, hp, hlp⟩ := List.mem_flatMap.mp hl
          rcases hstate_es q τ₀ (pN, σN) rfl (Or.inr hkN) (fun h => by rw [hkN] at h; cases h)
              (fun _ => ⟨by dsimp; omega, by rw [hpN] at hq_lt_pN; dsimp only at hq_lt_pN ⊢; omega, rfl,
                congrArg (BracketSym.mk .lBlue) hpN⟩) hqa_gt (Or.inr rfl) p hp with rfl | rfl | he <;>
            [exact List.mem_append_left _ (mem_symClause_sub_symEntries esN List.mem_cons_self l hlp);
             exact List.mem_append_right _ hlp;
             exact List.mem_append_left _ (mem_symClause_sub_symEntries esN (List.mem_cons_of_mem _ he) l hlp)]
        obtain ⟨⟨b₂, outIdx⟩, hl2, hmono2, hget2, hw2, hnt2⟩ := closeAtQueryWithRec hn W hW4 b₁ esN q hq_not_esN
          (by dsimp only [esN]; rw [List.length_cons]; omega) hesN_nd idxRec (symEntriesClause (stateEntries S))
          hget1 τ₀ hrec_sub (fun τ hτ0 => closeNotTauN τ₀ τ hτ0 ⟨rfl, rfl⟩) hs1.2.2.2.1 hs1.2.2.2.2.1
        dsimp only at hl1 hl2 hget1 hs1 hmono2 hget2 hw2 hnt2; rw [max_eq_right hn] at hl2
        have h64 : 64 * n ≤ 128 * n := by omega
        exact ⟨(b₂, m₁, outIdx), by dsimp only; omega, ⟨_, hget2, hesN_sub⟩,
          memoStep_static hs1 hmono2 hw2 hnt2 fun _ _ _ => trivial⟩
      else
        have hq_lt_a : q.val < aBot.val := by have : q.val ≠ aBot.val := fun h => hqa (Fin.ext h); omega
        have hr0_red : r0.2.kind = .lRed := hr0_val.2.elim
          (fun h => by exfalso; have := (haBot.1 h).1; rw [this, hr0_val.1, hp0] at hq_lt_a; dsimp at hq_lt_a; omega) id
        obtain ⟨_, _, ha_bot, hs_bot⟩ := haBot.2 hr0_red
        have hord : r0.1.val < q.val ∧ q.val < aBot.val ∧ aBot.val < pN.val := by
          have : q.val ≠ r0.1.val := fun h => hq0 (Fin.ext (by rw [h, hr0_val.1]))
          have : r0.1.val = 0 := (by rw [hr0_val.1, hp0]); omega
        let τ₀ : BracketSym n := ⟨.lBlue, pN⟩
        exact memoCloseDyn hn W (128 * n) hW4 (by omega) esBase esN pN q σN hq_not_esN
          (by dsimp only [esN]; rw [List.length_cons]; omega) hesN_nd hesN_sub hInC fun τ =>
            if hc : τ = τ₀ then wideAx_a3Cross_close r0.1 q aBot pN r0.2 τ symABot σN
              (symEntriesClause esN ++ symClause q τ)
              (fun _ hl => List.mem_append_left _
                (mem_symClause_sub_symEntries esN (List.mem_cons_of_mem _ hr0_in) _ hl))
              (fun _ hl => List.mem_append_right _ hl)
              (fun _ hl => List.mem_append_left _
                (mem_symClause_sub_symEntries esN (List.mem_cons_of_mem _ haBot_in) _ hl))
              (fun _ hl => List.mem_append_left _ (mem_symClause_sub_symEntries esN List.mem_cons_self _ hl))
              hord ha_bot.symm (by rw [hc]) (by rw [hs_bot, hr0_val.1, hp0]) rfl
            else closeNotTauN τ₀ τ hc ⟨rfl, rfl⟩
private theorem wideStepsIndexWidth_le_of_all {n W : Nat} {ss : List (DAGResStep (wideNumVars n))}
    (h : ∀ s ∈ ss, wideClauseIndexWidth s.clause ≤ W) : wideStepsIndexWidth ss ≤ W := by
  suffices ha : ∀ (xs : List (DAGResStep (wideNumVars n))) (init : Nat), init ≤ W →
      (∀ s ∈ xs, wideClauseIndexWidth s.clause ≤ W) →
      xs.foldl (fun m s => max m (wideClauseIndexWidth s.clause)) init ≤ W from ha ss 0 (Nat.zero_le W) h
  intro xs; induction xs with | nil => exact fun _ hi _ => hi | cons s xs ih =>
    exact fun init hi hxs => ih _ (max_le hi (hxs s List.mem_cons_self)) (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
private def finishWideRefutation {n W : Nat} (bFin : DAGResBuilder (wideBrCNF n)) (outFin : Nat)
    (hgetF : bFin.clauses[outFin]? = some (symEntriesClause ([] : List (Fin n × BracketSym n))))
    (hwF : ∀ st ∈ bFin.steps, wideClauseIndexWidth st.clause ≤ W)
    (hntF : ∀ st ∈ bFin.steps, ClauseNonTautological st.clause) :
    { π : DAGResProof (wideBrCNF n) //
      π.NonTautological ∧ wideStepsIndexWidth π.steps ≤ W ∧ π.size = bFin.steps.length + 1 } := by
  obtain ⟨⟨bLast, _⟩, heqL, _, _, _⟩ := bFin.push (.weaken outFin [])
    (by dsimp only [DAGResStep.isValid]; rw [hgetF]; rfl)
  have hlenL : bLast.steps.length = bFin.steps.length + 1 := by rw [heqL, List.length_append, List.length_singleton]
  have hneL : bLast.steps ≠ [] := fun h => by rw [h, List.length_nil] at hlenL; omega
  have hglL : bLast.steps.getLast hneL = .weaken outFin [] := by
    have hcon : ∀ (xs : List (DAGResStep (wideNumVars n))) (hx : xs ≠ []),
        xs = bFin.steps ++ [DAGResStep.weaken outFin []] → xs.getLast hx = .weaken outFin [] := by rintro _ _ rfl; simp
    exact hcon bLast.steps hneL heqL
  obtain ⟨hwL, hntL⟩ := widePushInv heqL hwF hntF
    (by simp [DAGResStep.clause, wideClauseIndexWidth, wideClauseIndices, dedupEq]) (fun _ ⟨h, _⟩ => by cases h)
  exact ⟨{ steps := bLast.steps, valid := bLast.valid, nonempty := hneL, last_nil := by rw [hglL]; rfl },
    hntL, wideStepsIndexWidth_le_of_all hwL, hlenL⟩
private def brWideRefutation (n : Nat) (hn : 1 ≤ n) :
    { π : DAGResProof (wideBrCNF n) // π.NonTautological ∧ wideStepsIndexWidth π.steps ≤ Nat.clog 2 n + 7 ∧
      π.size ≤ (36 * n ^ 4 + 2) ^ (Nat.clog 2 n + 3) * (900 * n ^ 2) + 6000 * n ^ 3 + 64 } := by
  let W := Nat.clog 2 n + 7; have hW4 : 4 ≤ W := by dsimp only [W]; omega
  let b0 := DAGResBuilder.empty (wideBrCNF n)
  have hb0_w : ∀ st ∈ b0.steps, wideClauseIndexWidth st.clause ≤ W := fun _ h => by cases h
  have hb0_nt : ∀ st ∈ b0.steps, ClauseNonTautological st.clause := fun _ h => by cases h
  by_cases hn1 : n = 1
  · subst hn1; obtain ⟨⟨bFin, outFin⟩, hlenF, _, hgetF, hwF, hntF⟩ := resolveAllStatic hn W hW4 b0 [] ⟨0, hn⟩ (by simp)
      (by dsimp [W]; omega) List.nodup_nil (fun σ =>
        if hk : σ.kind ∈ [.tRed, .lRed, .rRed, .lBlue] then
          let ⟨ax, hax, hp⟩ := wideAx_a1End hn σ hk
          ⟨ax, hax, fun p h => let ⟨pat, h1, h2, h3⟩ := hp p h
            ⟨σ, h1 ▸ mem_symClause_sub_symEntries [(⟨0, hn⟩, σ)] List.mem_cons_self, pat, h2, h3⟩⟩
        else
          have hk2 : σ.kind ∈ [.tBlue, .lBlue, .rRed, .rBlue] := by
            cases h : σ.kind <;> first | exact absurd (by rw [h]; decide) hk | simp
          let ⟨ax, hax, hp⟩ := wideAx_a1Start hn σ hk2
          ⟨ax, hax, fun p h => let ⟨pat, h1, h2, h3⟩ := hp p h
            ⟨σ, h1 ▸ mem_symClause_sub_symEntries [(⟨0, hn⟩, σ)] List.mem_cons_self, pat, h2, h3⟩⟩) hb0_w hb0_nt
    obtain ⟨π, hnt, hw, hsz⟩ := finishWideRefutation bFin outFin hgetF hwF hntF
    have hpow1 : 1 ≤ (36 * 1 ^ 4 + 2) ^ (Nat.clog 2 1 + 3) := Nat.pow_pos (by omega)
    have : bFin.steps.length ≤ 64 := by dsimp only [b0, DAGResBuilder.empty] at hlenF; simp at hlenF; omega
    exact ⟨π, hnt, hw, by show π.size ≤ _; omega⟩
  · have hn2 : 2 ≤ n := (by omega); let p0 : Fin n := ⟨0, by omega⟩; let pN : Fin n := ⟨n - 1, by omega⟩
    have hp0N : p0 ≠ pN := Fin.ne_of_lt (by simp [p0, pN]; omega)
    let runAtN := brRunAtN n hn hn2 W (by dsimp [W]; omega) hW4 p0 pN rfl rfl hp0N
    obtain ⟨⟨bLoop0, mLoop0, pairs0⟩, hlen0, hex0, hpr0, hs0⟩ :=
      fold_resolveSyms_memo hW4 (880 * n ^ 2) (fun _ => True) b0 [] [] p0 (by simp) (by dsimp [W]; omega)
        List.nodup_nil (allBracketSyms n) (fun σ₀ bCur mCur hInCur => by
          let es0 : List (Fin n × BracketSym n) := [(p0, σ₀)]
          have hes0_nd : (es0.map Prod.fst).Nodup := List.nodup_singleton _
          have hes0_nt := symEntriesClause_nonTautological es0 hes0_nd
          have hes0_iw : wideClauseIndexWidth (symEntriesClause es0) ≤ W :=
            Nat.le_trans (symEntriesClause_indexWidth_le es0) (by dsimp [es0, W]; omega)
          have hes0_sub : ∀ l ∈ symEntriesClause es0, l ∈ symEntriesClause [] ++ symClause p0 σ₀ :=
            fun _ hl => (List.mem_append.mp hl).elim (List.mem_append_right _) (List.mem_append_left _)
          have h880 : 2 ≤ 880 * n ^ 2 := by nlinarith
          if hkind : σ₀.kind ∈ [.tBlue, .lBlue, .rRed, .rBlue] then
            exact memoCloseSingleAx W (880 * n ^ 2) hW4 h880 [] es0 p0 p0 σ₀ σ₀ hes0_iw hes0_nt hes0_sub
              (mem_symClause_sub_symEntries es0 List.mem_cons_self) hInCur (wideAx_a1Start hn σ₀ hkind)
          else if hk0 : σ₀.kind = .tRed then
            obtain ⟨⟨b₁, m₁, pairsN⟩, hlN, hexN, hprN, hsN⟩ := runAtN (p0, σ₀) p0 σ₀ ⟨rfl, Or.inl hk0⟩
              ⟨fun _ => ⟨rfl, rfl⟩, fun h => by rw [hk0] at h; cases h⟩ es0 hes0_nd (by simp [es0])
              (fun e he => by simp [es0] at he; exact Or.inl he) (by simp [es0, hp0N.symm])
              (by dsimp [p0, pN]; omega) List.mem_cons_self List.mem_cons_self
              (fun bBot symBBot rN _ _ _ _ _ _ p hp => by
                dsimp only [stateEntries] at hp
                simp only [show σ₀.kind ≠ .lRed by rw [hk0]; decide, ↓reduceIte, List.nil_append] at hp
                rcases List.mem_append.mp hp with hN | hf
                · split_ifs at hN <;> simp at hN; exact Or.inl hN
                · exact (List.mem_cons.mp hf).elim (fun e => e ▸ Or.inr (Or.inr List.mem_cons_self))
                    (fun hf2 => (List.mem_singleton.mp hf2) ▸ Or.inr (Or.inl rfl))) bCur mCur hInCur
            obtain ⟨⟨b₂, outIdx⟩, hl2, hmono2, hg2, hw2, hnt2⟩ := resolveAllAt hn W hW4 b₁ es0 pN
              (by simp [es0, hp0N.symm]) (by dsimp [es0, W]; omega) hes0_nd pairsN
              (fun σ => hexN σ (mem_allBracketSyms σ)) hprN hsN.2.2.2.1 hsN.2.2.2.2.1
            dsimp only at hlN hl2; rw [allBracketSyms_length] at hlN; rw [max_eq_right hn] at hl2
            have hbd : 6 * n * (128 * n) + 48 * n ≤ 880 * n ^ 2 := by nlinarith
            exact ⟨(b₂, m₁, outIdx), by dsimp only; omega, ⟨_, hg2, hes0_sub⟩,
              memoStep_static hsN hmono2 hw2 hnt2 fun _ _ _ => trivial⟩
          else
            have hk0 : σ₀.kind = .lRed := by
              cases h : σ₀.kind <;> first | exact rfl | exact absurd (by rw [h]; decide) hkind | exact absurd h hk0
            let q := σ₀.ptr
            if hq0 : q = p0 then
              exact memoCloseSingleAx W (880 * n ^ 2) hW4 h880 [] es0 p0 p0 σ₀ σ₀ hes0_iw hes0_nt hes0_sub
                (mem_symClause_sub_symEntries es0 List.mem_cons_self) hInCur (wideAx_a2Self p0 σ₀ (by simp [hk0]) hq0)
            else if hqN : q = pN then
              have h64_880 : 64 * n ≤ 880 * n ^ 2 := by nlinarith
              exact memoCloseDyn hn W (880 * n ^ 2) hW4 h64_880 [] es0 p0 pN σ₀
                (by simp [es0, hp0N.symm]) (by dsimp [es0, W]; omega) hes0_nd hes0_sub hInCur fun τ => by
                  by_cases hτ : τ.kind ∈ [.tRed, .lRed, .rRed, .lBlue]
                  · obtain ⟨ax, hax, hp⟩ := wideAx_a1End hn τ hτ
                    exact ⟨ax, hax, fun p h => let ⟨pat, h1, h2, h3⟩ := hp p h
                      ⟨τ, fun _ hl => List.mem_append_right _ (by dsimp only [pN]; exact h1 ▸ hl), pat, h2, h3⟩⟩
                  · have htb : τ.kind = .tBlue ∨ τ.kind = .rBlue := by
                      cases hk : τ.kind <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd (by simp [hk]) hτ
                    have hmf : isMatchingPairKind σ₀.kind τ.kind = false := by
                      rcases htb with h | h <;> simp [isMatchingPairKind, hk0, h]
                    exact wideAx_a2Pair_close p0 pN σ₀ τ (symEntriesClause es0 ++ symClause pN τ)
                      (fun _ hl => List.mem_append_left _ (mem_symClause_sub_symEntries es0 List.mem_cons_self _ hl))
                      (fun _ hl => List.mem_append_right _ hl) hp0N hqN
                      (Or.inr (Or.inl ⟨by dsimp [p0, pN]; omega, hmf⟩))
            else
              have hq_0lt : 0 < q.val ∧ q.val + 1 < n := by
                have := q.isLt; have hne0 : q.val ≠ 0 := fun h => hq0 (Fin.ext h)
                have hneN : q.val ≠ n - 1 := fun h => hqN (Fin.ext h); omega
              have hq_not_es0 : q ∉ es0.map Prod.fst := by simp [es0, hq0]
              let τ₀ : BracketSym n := ⟨.rRed, p0⟩; let es1 := (q, τ₀) :: es0
              have hes1_nd : (es1.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hq_not_es0, hes0_nd⟩
              have hpN_not_es1 : pN ∉ es1.map Prod.fst := by simp [es1, es0, Ne.symm hqN, hp0N.symm]
              obtain ⟨⟨b₁, m₁, pairsN⟩, hlN, hexN, hprN, hsN⟩ := runAtN (p0, σ₀) q τ₀ ⟨rfl, Or.inr hk0⟩
                ⟨(fun h => by rw [hk0] at h; cases h), fun _ => ⟨hq_0lt.1, hq_0lt.2, rfl, rfl⟩⟩
                es1 hes1_nd (by simp [es1, es0]) (fun e he => by simp [es1, es0] at he; exact he.elim Or.inr Or.inl)
                hpN_not_es1 (by dsimp [pN]; omega) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
                (fun bBot symBBot rN _ _ _ _ _ _ p hp => by
                  dsimp only [stateEntries] at hp; simp only [hk0, ↓reduceIte] at hp
                  rcases List.mem_append.mp hp with h0N | hf
                  · rcases List.mem_append.mp h0N with h0 | hN
                    · simp only [List.mem_singleton] at h0
                      exact Or.inr (Or.inr (h0 ▸ List.mem_cons_of_mem _ List.mem_cons_self))
                    · split_ifs at hN <;> simp at hN; exact Or.inl hN
                  · exact (List.mem_cons.mp hf).elim (fun e => e ▸ Or.inr (Or.inr List.mem_cons_self))
                      (fun hf2 => (List.mem_singleton.mp hf2) ▸ Or.inr (Or.inl rfl))) bCur mCur hInCur
              obtain ⟨⟨b₂, idxRec⟩, hl2, hmono2, hg2, hw2, hnt2⟩ := resolveAllAt hn W hW4 b₁ es1 pN hpN_not_es1
                (by dsimp [es1, es0, W]; omega) hes1_nd pairsN (fun σ => hexN σ (mem_allBracketSyms σ))
                hprN hsN.2.2.2.1 hsN.2.2.2.2.1
              obtain ⟨⟨b₃, outIdx⟩, hl3, hmono3, hg3, hw3, hnt3⟩ := closeAtQueryWithRec hn W hW4 b₂ es0 q hq_not_es0
                (by dsimp [es0, W]; omega) hes0_nd idxRec (symEntriesClause es1) hg2 τ₀
                (fun _ hl => (List.mem_append.mp hl).elim (List.mem_append_right _) (List.mem_append_left _))
                (fun τ hτ => wideAx_a2CloseNot p0 q (fun h => hq0 h.symm) σ₀ τ τ₀ rfl hτ rfl
                  (fun hk => Or.inl ⟨by dsimp [p0]; omega, (by
                    cases htk : τ.kind <;> first | exact False.elim (hk htk) | simp [isMatchingPairKind, hk0])⟩)
                  (symEntriesClause es0 ++ symClause q τ)
                  (fun _ hl => List.mem_append_left _ (mem_symClause_sub_symEntries es0 List.mem_cons_self _ hl))
                  (fun _ hl => List.mem_append_right _ hl)) hw2 hnt2
              dsimp only at hlN hl2 hl3; rw [allBracketSyms_length] at hlN; rw [max_eq_right hn] at hl2 hl3
              have : 6 * n * (128 * n) + 48 * n + 64 * n ≤ 880 * n ^ 2 := by nlinarith
              exact ⟨(b₃, m₁, outIdx), by dsimp only; omega, ⟨_, hg3, hes0_sub⟩,
                memoStep_static hsN (fun j cl hj => hmono3 j cl (hmono2 j cl hj)) hw3 hnt3 fun _ _ _ => trivial⟩)
        ⟨hb0_w, hb0_nt, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    obtain ⟨⟨bFin, outFin⟩, hlenF, _, hgetF, hwF, hntF⟩ := resolveAllAt hn W hW4 bLoop0 [] p0
      (by simp) (by dsimp [W]; omega) List.nodup_nil pairs0 (fun σ => hex0 σ (mem_allBracketSyms σ)) hpr0
      hs0.2.2.2.1 hs0.2.2.2.2.1
    obtain ⟨π, hnt, hw, hsz⟩ := finishWideRefutation bFin outFin hgetF hwF hntF
    obtain ⟨_, _, _, _, _, hnod, hlt, _, _⟩ := hs0
    have hm_len : mLoop0.length ≤ (36 * n ^ 4 + 2) ^ (Nat.clog 2 n + 3) := by
      have hsub : ∀ x ∈ mLoop0.map Prod.fst, x ∈ List.range ((36 * n ^ 4 + 2) ^ (Nat.clog 2 n + 3)) :=
        fun _ hx => let ⟨p, hp, hpe⟩ := List.mem_map.mp hx; List.mem_range.mpr (hpe ▸ hlt p hp)
      simpa [List.length_map, List.length_range] using nodup_length_le_of_subset _ _ hnod hsub
    dsimp only at hlen0 hlenF; rw [allBracketSyms_length, List.length_nil, Nat.sub_zero] at hlen0
    rw [max_eq_right hn] at hlenF; have hm_mul := Nat.mul_le_mul_right (900 * n ^ 2) hm_len
    have : 6 * n * (880 * n ^ 2) + 48 * n + 1 ≤ 6000 * n ^ 3 + 64 := by nlinarith
    have : 6 * n * (880 * n ^ 2) = 5280 * n ^ 3 := by ring
    dsimp only [b0, DAGResBuilder.empty] at hlen0; simp only [List.length_nil, Nat.zero_add] at hlen0
    exact ⟨π, hnt, hw, by show π.size ≤ _; omega⟩

/-- **Theorem 3 (`GMRS25`, `brCNF_width_upper_bound`):** For every `n ≥ 1`,
`brCNF n` admits a valid general `DAGResProof` of Boolean width at most `2 * Nat.clog 2 n + 19` and
quasipolynomial size `≤ (4 * (Nat.clog 2 n + 7) + 25) * ((36 * n ^ 4 + 2) ^ (Nat.clog 2 n + 3) * ...)`.-/
theorem brCNF_width_upper_bound (n : Nat) (hn : 1 ≤ n) :
    ∃ π : DAGResProof (brCNF n), π.width ≤ 2 * Nat.clog 2 n + 19 ∧
      π.size ≤ (4 * (Nat.clog 2 n + 7) + 25) *
        ((36 * n ^ 4 + 2) ^ (Nat.clog 2 n + 3) * (900 * n ^ 2) + 6000 * n ^ 3 + 64) := by
  obtain ⟨πw, hnt, hw, hsz⟩ := brWideRefutation n hn; obtain ⟨π, hpw, hps, _⟩ := wideToNarrow_dagRes πw hnt
  exact ⟨π, Nat.le_trans hpw (by omega), Nat.le_trans hps (Nat.mul_le_mul (by omega) hsz)⟩

/-! ## Section 2: `MonotoneCircuit.depth`, `RectDAG.depth`, & Depth Preservation (`[GMRS25-E4]`) -/

/-- Depth of a `MonoWire n` relative to accumulated gate depths (`0` for constants/inputs). -/
def monoWireDepth {n : Nat} (depths : List Nat) : MonoWire n → Nat
  | .const _ => 0 | .var _ => 0 | .gate idx => depths.getD idx 0

/-- Depth of a `MonoGate n` (`max left right + 1`). -/
def monoGateDepth {n : Nat} (depths : List Nat) : MonoGate n → Nat
  | .and l r => max (monoWireDepth depths l) (monoWireDepth depths r) + 1
  | .or l r => max (monoWireDepth depths l) (monoWireDepth depths r) + 1

/-- Accumulated list of gate depths along `gs`, starting from `init`. -/
def monoGatesDepthsFrom {n : Nat} (init : List Nat) (gs : List (MonoGate n)) : List Nat :=
  gs.foldl (fun acc g => acc ++ [monoGateDepth acc g]) init

/-- Topological gate depth list of a `MonotoneCircuit`. -/
def monoGatesDepths {n : Nat} (gs : List (MonoGate n)) : List Nat := monoGatesDepthsFrom [] gs

/-- Exact depth of a `MonotoneCircuit` (length of longest output-to-input gate path). -/
def _root_.PNP.BoundedDepthFregeAndInterpolation.MonotoneCircuit.depth {n : Nat} (C : MonotoneCircuit n) : Nat :=
  monoWireDepth (monoGatesDepths C.gates) C.output
private theorem monoGatesDepths_append_aux {n : Nat} (gs : List (MonoGate n)) (init : List Nat) :
    (monoGatesDepthsFrom init gs).length = init.length + gs.length ∧
    ∀ j < init.length, (monoGatesDepthsFrom init gs).getD j 0 = init.getD j 0 := by
  induction gs generalizing init with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
      simp only [monoGatesDepthsFrom, List.foldl_cons, List.length_cons]
      have hsub := ih (init ++ [monoGateDepth init g]); dsimp only [monoGatesDepthsFrom] at hsub
      refine ⟨by rw [hsub.1, List.length_append, List.length_singleton]; omega, fun j hj => ?_⟩
      rw [hsub.2 j (by rw [List.length_append, List.length_singleton]; omega),
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
private theorem monoGatesDepths_gate_eq {n : Nat} (C : MonotoneCircuit n) (hWF : C.WellFormed)
    (j : Nat) (hj : j < C.gates.length) :
    (monoGatesDepths C.gates).getD j 0 = monoGateDepth (monoGatesDepths C.gates) (C.gates[j]'hj) := by
  have hpre_len : (monoGatesDepths (C.gates.take j)).length = j := by
    simpa [monoGatesDepths, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] using
      (monoGatesDepths_append_aux (C.gates.take j) []).1
  let dPre := monoGatesDepths (C.gates.take j); have hfull : monoGatesDepths C.gates =
      monoGatesDepthsFrom (dPre ++ [monoGateDepth dPre (C.gates[j]'hj)]) (C.gates.drop (j + 1)) := by
    dsimp only [monoGatesDepths, monoGatesDepthsFrom]
    conv_lhs => rw [← List.take_append_drop j C.gates, List.foldl_append, List.drop_eq_getElem_cons hj, List.foldl_cons]
    rfl
  have haux := monoGatesDepths_append_aux (C.gates.drop (j + 1)) (dPre ++ [monoGateDepth dPre (C.gates[j]'hj)])
  have hget_j : (monoGatesDepths C.gates).getD j 0 = monoGateDepth dPre (C.gates[j]'hj) := by
    rw [hfull, haux.2 j (by rw [List.length_append, List.length_singleton, hpre_len]; omega),
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpre_len]), hpre_len, Nat.sub_self]; rfl
  have hwire_eq : ∀ w : MonoWire n, w.valid j = true →
      monoWireDepth (monoGatesDepths C.gates) w = monoWireDepth dPre w := fun w hw => by
    cases w with | const _ => rfl | var _ => rfl | gate k =>
      have hk : k < j := of_decide_eq_true hw
      have hk_eq := haux.2 k (by rw [List.length_append, List.length_singleton, hpre_len]; omega); rw [← hfull] at hk_eq
      rw [monoWireDepth, monoWireDepth, hk_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hpre_len]; exact hk)]
  have hgv := hWF.2 j hj; rw [hget_j]; cases hg : C.gates[j]'hj with
  | and l r => rw [hg] at hgv; simp only [MonoGate.valid, Bool.and_eq_true] at hgv
               simp only [monoGateDepth, hwire_eq l hgv.1, hwire_eq r hgv.2]
  | or l r => rw [hg] at hgv; simp only [MonoGate.valid, Bool.and_eq_true] at hgv
              simp only [monoGateDepth, hwire_eq l hgv.1, hwire_eq r hgv.2]

/-- Computable longest root-to-leaf path depth of `nodes` starting from node `i`. -/
def rectDAGNodeDepth {X Y Out : Type*} (nodes : List (RectDAGNode X Y Out)) (i : Nat) : Nat :=
  if hi : i < nodes.length then
    match nodes[i]'hi with
    | .leaf _ _ => 0
    | .internal _ l r =>
        max (if _ : i < l then rectDAGNodeDepth nodes l else 0) (if _ : i < r then rectDAGNodeDepth nodes r else 0) + 1
  else 0
termination_by nodes.length - i
private theorem rectDAGNodeDepth_eq {X Y Out : Type*} (nodes : List (RectDAGNode X Y Out)) (i : Nat) :
    rectDAGNodeDepth nodes i = if hi : i < nodes.length then (match nodes[i]'hi with
      | .leaf _ _ => 0 | .internal _ l r =>
          max (if i < l then rectDAGNodeDepth nodes l else 0) (if i < r then rectDAGNodeDepth nodes r else 0) + 1)
    else 0 := by rw [rectDAGNodeDepth]; split_ifs with hi <;> rfl

/-- Depth of a `RectDAG` (root node `0` depth). -/
def _root_.PNP.RectangleDAGCore.RectDAG.depth {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RectDAG X Y Out S) : Nat := rectDAGNodeDepth D.nodes 0

/-- `RectDAG.mapRelation` preserves `RectDAG.depth` identically (`[GMRS25-E4]`). -/
theorem RectDAG.mapRelation_depth {X Y Out X' Y' Out' : Type*}
    {S : X → Y → Out → Prop} {S' : X' → Y' → Out' → Prop} (fX : X' → X) (fY : Y' → Y) (fOut : Out → Out')
    (hred : ∀ x' y' o, S (fX x') (fY y') o → S' x' y' (fOut o)) (D : RectDAG X Y Out S) :
    (D.mapRelation fX fY fOut hred).depth = D.depth := by
  suffices h : ∀ i, rectDAGNodeDepth (D.mapRelation fX fY fOut hred).nodes i = rectDAGNodeDepth D.nodes i from h 0
  intro i; induction hrem : D.nodes.length - i using Nat.strong_induction_on generalizing i with | h _ ih =>
    rw [rectDAGNodeDepth_eq, rectDAGNodeDepth_eq]
    have hlen : (D.mapRelation fX fY fOut hred).nodes.length = D.nodes.length := by simp [RectDAG.mapRelation]
    by_cases hi : i < D.nodes.length
    · have hi' : i < (D.mapRelation fX fY fOut hred).nodes.length := by omega
      simp only [hi, hi', ↓reduceDIte, show (D.mapRelation fX fY fOut hred).nodes[i]'hi' =
        (D.nodes[i]'hi).map fX fY fOut by simp [RectDAG.mapRelation]]
      cases hnd : D.nodes[i]'hi with
      | leaf _ _ => rfl
      | internal _ l r =>
          simp only [RectDAGNode.map]
          have hstep : ∀ k, (if i < k then rectDAGNodeDepth (D.mapRelation fX fY fOut hred).nodes k else 0) =
              (if i < k then rectDAGNodeDepth D.nodes k else 0) := fun k => by
            by_cases hlt : i < k
            · simp only [hlt, ↓reduceIte]; exact ih (D.nodes.length - k) (by omega) k rfl
            · simp only [hlt, ↓reduceIte]
          rw [hstep l, hstep r]
    · have hi' : ¬(i < (D.mapRelation fX fY fOut hred).nodes.length) := (by omega); simp [hi, hi']
private theorem monoGateNodes_depth_eq {n : Nat} (U V : (Fin n → Bool) → Bool)
    (C : MonotoneCircuit n) (hWF : C.WellFormed) (outIdx : Nat) (hout_lt : outIdx < C.gates.length)
    (nodes : List (RectDAGNode { x // U x = true } { y // V y = true } (Fin n)))
    (hnodes_len : nodes.length = 3 * (outIdx + 1))
    (hnode_lt : ∀ (k : Nat) (hk : k < outIdx + 1), match nodes[k]'(by rw [hnodes_len]; omega) with
      | .leaf _ _ => False
      | .internal _ l r => let g := C.gates[outIdx - k]'(by omega)
          let wl := match g with | .and a _ => a | .or a _ => a
          let wr := match g with | .and _ b => b | .or _ b => b
          l = (match wl with | .gate j => outIdx - j | _ => outIdx + 1 + 2 * k + 0) ∧
          r = (match wr with | .gate j => outIdx - j | _ => outIdx + 1 + 2 * k + 1))
    (hleaf_ge : ∀ (idx : Nat), outIdx + 1 ≤ idx → idx < nodes.length → rectDAGNodeDepth nodes idx = 0) :
    rectDAGNodeDepth nodes 0 = (monoGatesDepths C.gates).getD outIdx 0 := by
  let m := outIdx + 1; let childIdx (k : Nat) (isRight : Bool) (w : MonoWire n) : Nat :=
    match w with | .gate j => outIdx - j | _ => m + 2 * k + (if isRight then 1 else 0)
  have hmain : ∀ j (hj : j ≤ outIdx), rectDAGNodeDepth nodes (outIdx - j) = (monoGatesDepths C.gates).getD j 0 := by
    intro j; induction j using Nat.strong_induction_on with | h j ih =>
      intro hj; have hk : outIdx - j < m := by dsimp [m]; omega
      have hlt_k : outIdx - j < nodes.length := by rw [hnodes_len]; dsimp [m] at hk; omega
      have hj_eq : outIdx - (outIdx - j) = j := by omega
      have hnd_spec := hnode_lt (outIdx - j) hk; rw [rectDAGNodeDepth_eq]; simp only [hlt_k, ↓reduceDIte]
      cases hdk : nodes[outIdx - j]'hlt_k with
      | leaf _ _ => rw [hdk] at hnd_spec; exact False.elim hnd_spec
      | internal _ l r =>
          rw [hdk] at hnd_spec; dsimp only; have hleaf_w : ∀ isRight : Bool,
              (if outIdx - j < m + 2 * (outIdx - j) + (if isRight then 1 else 0) then
                rectDAGNodeDepth nodes (m + 2 * (outIdx - j) + (if isRight then 1 else 0)) else 0) = 0 :=
            fun isRight => by
            have h_ltD : m + 2 * (outIdx - j) + (if isRight then 1 else 0) < nodes.length := by
              rw [hnodes_len]; cases isRight <;> simp [m] <;> omega
            simp only [show outIdx - j < m + 2 * (outIdx - j) + (if isRight then 1 else 0) by dsimp [m]; omega,
              ↓reduceIte]
            exact hleaf_ge _ (by omega) h_ltD
          have hchild : ∀ (isRight : Bool) (w : MonoWire n) (cIdx : Nat), cIdx = childIdx (outIdx - j) isRight w →
              w.valid j = true → (if outIdx - j < cIdx then rectDAGNodeDepth nodes cIdx else 0) =
                monoWireDepth (monoGatesDepths C.gates) w := fun isRight w cIdx hc hwv => by
            subst hc; cases w with
            | const _ | var _ => exact hleaf_w isRight
            | gate j' =>
                have hj' : j' < j := of_decide_eq_true hwv
                dsimp only [childIdx]; simp only [show outIdx - j < outIdx - j' by omega, ↓reduceIte]
                exact ih j' hj' (by omega)
          rw [monoGatesDepths_gate_eq C hWF j (by omega)]; cases hg_eq : C.gates[outIdx - (outIdx - j)]'(by omega) with
          | and wl wr =>
              rw [hg_eq] at hnd_spec
              have hg_eq' : C.gates[j]'(by omega) = .and wl wr := Eq.trans (by congr 1; exact hj_eq.symm) hg_eq
              have hgv' := hWF.2 j (by omega); rw [hg_eq'] at hgv'; obtain ⟨hlv, hrv⟩ := (Bool.and_eq_true _ _).mp hgv'
              rw [hg_eq', monoGateDepth, hchild false wl l hnd_spec.1 hlv, hchild true wr r hnd_spec.2 hrv]
          | or wl wr =>
              rw [hg_eq] at hnd_spec
              have hg_eq' : C.gates[j]'(by omega) = .or wl wr := Eq.trans (by congr 1; exact hj_eq.symm) hg_eq
              have hgv' := hWF.2 j (by omega); rw [hg_eq'] at hgv'; obtain ⟨hlv, hrv⟩ := (Bool.and_eq_true _ _).mp hgv'
              rw [hg_eq', monoGateDepth, hchild false wl l hnd_spec.1 hlv, hchild true wr r hnd_spec.2 hrv]
  simpa [Nat.sub_self] using hmain outIdx (le_refl outIdx)

/-- Forward depth preservation for `monotoneCircuit_to_rectDAG_sep`: `D.depth ≤ C.depth + 1` (`[GMRS25-E4]`). -/
theorem monotoneCircuit_to_rectDAG_sep_depth {n : Nat} (hn : 0 < n) (U V : (Fin n → Bool) → Bool)
    (C : MonotoneCircuit n) (hWF : C.WellFormed)
    (hU : ∀ x, U x = true → C.eval x = true) (hV : ∀ y, V y = true → C.eval y = false) :
    (monotoneCircuit_to_rectDAG_sep hn U V C hWF hU hV).depth ≤ C.depth + 1 := by
  dsimp only [RectDAG.depth, monotoneCircuit_to_rectDAG_sep]; split
  · rw [rectDAGNodeDepth_eq]; simp
  · rw [rectDAGNodeDepth_eq]; simp
  · rename_i outIdx hout; dsimp only
    have hout_lt : outIdx < C.gates.length := by have hv := hWF.1; rw [hout] at hv; exact of_decide_eq_true hv
    have hc_eq : C.depth = (monoGatesDepths C.gates).getD outIdx 0 := by dsimp [MonotoneCircuit.depth]; rw [hout]; rfl
    rw [hc_eq]
    refine Nat.le_trans (Nat.le_of_eq (monoGateNodes_depth_eq U V C hWF outIdx hout_lt _ ?_ ?_ ?_)) (Nat.le_succ _)
    · simp
    · intro k hk; simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, hk, ↓reduceIte]
      have hg_eq : C.gates.getD (outIdx - k) (.and (.const false) (.const false)) = C.gates[outIdx - k]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hg_eq]; cases C.gates[outIdx - k]'(by omega) <;> exact ⟨rfl, rfl⟩
    · intro idx hidx hlt; rw [rectDAGNodeDepth_eq, dite_eq_left_of_eq_true (eq_true hlt)]
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, show ¬(idx < outIdx + 1) by omega, ↓reduceIte]
      by_cases h2 : (idx - (outIdx + 1)) / 2 < outIdx + 1
      · simp only [h2, ↓reduceIte]; by_cases hmod : (idx - (outIdx + 1)) % 2 = 1
        · simp only [hmod, decide_true, ↓reduceIte]
          cases C.gates.getD (outIdx - (idx - (outIdx + 1)) / 2) (.and (.const false) (.const false)) with
          | and _ r => cases r <;> rfl | or _ r => cases r <;> rfl
        · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases C.gates.getD (outIdx - (idx - (outIdx + 1)) / 2) (.and (.const false) (.const false)) with
          | and l _ => cases l <;> rfl | or l _ => cases l <;> rfl
      · simp only [h2, ↓reduceIte]

/-! ## Section 3: Depth-Preserving GGKS Lifting (`ggks_rectDAG_width_and_depth_simulation`, `[GMRS25-E4]`) -/

open PNP.TreeCPVsDAGCP
open PNP.FiniteSearch (Assignment)

-- `Der F W c D`: every width-`≤ W` builder extends (keeping all clauses and step depths) to derive `c` at depth `≤ D`.
private def Der {N : Nat} (F : CNF N) (W : Nat) (c : Clause N) (D : Nat) : Prop :=
  ∀ b : DAGResBuilder F, (∀ st ∈ b.steps, clauseWidth st.clause ≤ W) →
    ∃ (b' : DAGResBuilder F) (idx : Nat), (∀ st ∈ b'.steps, clauseWidth st.clause ≤ W) ∧
      (∀ i cl, b.clauses[i]? = some cl → b'.clauses[i]? = some cl ∧
        (dagStepsDepths b'.steps).getD i 0 = (dagStepsDepths b.steps).getD i 0) ∧
      b'.clauses[idx]? = some c ∧ (dagStepsDepths b'.steps).getD idx 0 ≤ D
private theorem der_push {N W : Nat} {F : CNF N} (b : DAGResBuilder F)
    (hb : ∀ st ∈ b.steps, clauseWidth st.clause ≤ W) (s : DAGResStep N)
    (hval : s.isValid F b.clauses = true) (hs : clauseWidth s.clause ≤ W) :
    ∃ b' : DAGResBuilder F, (∀ st ∈ b'.steps, clauseWidth st.clause ≤ W) ∧
      (∀ i cl, b.clauses[i]? = some cl → b'.clauses[i]? = some cl ∧
        (dagStepsDepths b'.steps).getD i 0 = (dagStepsDepths b.steps).getD i 0) ∧
      b'.clauses[b.steps.length]? = some s.clause ∧
      (dagStepsDepths b'.steps).getD b.steps.length 0 = dagStepDepth (dagStepsDepths b.steps) s := by
  obtain ⟨⟨b', idx⟩, heq, hidx, hmono, hget⟩ := b.push s hval; dsimp only at heq hidx hmono hget; subst hidx
  refine ⟨b', fun st hst => ?_, fun i cl hi => ⟨hmono i cl hi, ?_⟩, hget,
    by rw [heq]; exact dagStepsDepths_snoc_last _ _⟩
  · rw [heq] at hst; exact (List.mem_append.mp hst).elim (hb st) fun h => by rw [List.mem_singleton.mp h]; exact hs
  · have hlt : i < b.steps.length := by simpa [DAGResBuilder.clauses] using (List.getElem?_eq_some_iff.mp hi).1
    rw [heq]; exact dagStepsDepths_snoc_getD _ _ _ hlt
private theorem der_mono {N W D D' : Nat} {F : CNF N} {c : Clause N} (h : Der F W c D) (hle : D ≤ D') :
    Der F W c D' := fun b hb => by
  obtain ⟨b1, idx, hw1, hext1, hg, hd⟩ := h b hb; exact ⟨b1, idx, hw1, hext1, hg, Nat.le_trans hd hle⟩
private theorem der_ax {N W : Nat} {F : CNF N} {c : Clause N} (hc : c ∈ F) (hw : clauseWidth c ≤ W) :
    Der F W c 0 := fun b hb => by
  obtain ⟨b', hw', hext, hget, hdep⟩ := der_push b hb (.axiomClause c) (decide_eq_true hc) hw
  exact ⟨b', _, hw', hext, hget, Nat.le_of_eq hdep⟩
private theorem der_weaken {N W D : Nat} {F : CNF N} {c₀ c : Clause N} (h : Der F W c₀ D)
    (hsub : ∀ l ∈ c₀, l ∈ c) (hw : clauseWidth c ≤ W) : Der F W c (D + 1) := fun b hb => by
  obtain ⟨b1, idx, hw1, hext1, hget1, hdep1⟩ := h b hb
  obtain ⟨b2, hw2, hext2, hget2, hdep2⟩ := der_push b1 hw1 (.weaken idx c) (by
    dsimp only [DAGResStep.isValid]; rw [hget1]; exact List.all_eq_true.mpr fun l hl => decide_eq_true (hsub l hl)) hw
  refine ⟨b2, _, hw2, fun i cl hi => ?_, hget2, by rw [hdep2]; exact Nat.succ_le_succ hdep1⟩
  have h1 := hext1 i cl hi; have h2 := hext2 i cl h1.1; exact ⟨h2.1, h2.2.trans h1.2⟩
private theorem der_resolve {N W D₁ D₂ : Nat} {F : CNF N} (v : Fin N) {c : Clause N}
    (hL : Der F W (⟨v, true⟩ :: c) D₁) (hR : Der F W (⟨v, false⟩ :: c) D₂) (hw : clauseWidth c ≤ W) :
    Der F W c (max D₁ D₂ + 1) := fun b hb => by
  obtain ⟨b1, iL, hw1, hext1, hgL, hdL⟩ := hL b hb; obtain ⟨b2, iR, hw2, hext2, hgR, hdR⟩ := hR b1 hw1
  obtain ⟨hgL2, hdL2⟩ := hext2 iL _ hgL
  obtain ⟨b3, hw3, hext3, hget3, hdep3⟩ := der_push b2 hw2 (.resolve v iL iR c) (by
    dsimp only [DAGResStep.isValid]; rw [hgL2, hgR]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, fun l hl => (List.mem_cons.mp hl).elim Or.inl Or.inr⟩,
      fun l hl => (List.mem_cons.mp hl).elim Or.inl Or.inr⟩) hw
  refine ⟨b3, _, hw3, fun i cl hi => ?_, hget3, by rw [hdep3]; dsimp only [dagStepDepth]; rw [hdL2]; omega⟩
  have h1 := hext1 i cl hi; have h2 := hext2 i cl h1.1; have h3 := hext3 i cl h2.1
  exact ⟨h3.1, h3.2.trans (h2.2.trans h1.2)⟩
private theorem assignClause_congr' {N : Nat} (I : List (Fin N)) {ρ₁ ρ₂ : Fin N → Bool}
    (h : ∀ v ∈ I, ρ₁ v = ρ₂ v) : assignClause I ρ₁ = assignClause I ρ₂ :=
  List.map_congr_left fun v hv => by rw [h v hv]
-- Depth-tracked `widthTreeBuild`: resolving the coordinates `rem` costs one weakening plus `rem.length` levels.
private theorem der_tree {N : Nat} {F : CNF N} (W D : Nat) :
    ∀ (rem acc : List (Fin N)) (σ : Fin N → Bool), rem.Nodup → (∀ v ∈ rem, v ∉ acc) →
      acc.length + rem.length ≤ W →
      (∀ τ : Fin N → Bool, (∀ v ∈ acc, τ v = σ v) →
        ∃ c, Der F W c D ∧ ∀ l ∈ c, l ∈ assignClause (acc ++ rem) τ) →
      Der F W (assignClause acc σ) (D + 1 + rem.length)
  | [], acc, σ, _, _, hlen, hbase => by
      obtain ⟨c, hc, hsub⟩ := hbase σ fun _ _ => rfl
      rw [List.append_nil] at hsub
      exact der_weaken hc hsub (Nat.le_trans (clauseWidth_assignClause_le acc σ) (by simpa using hlen))
  | v :: vs, acc, σ, hnd, hdisj, hlen, hbase => by
      obtain ⟨hv_vs, hvs_nd⟩ := List.nodup_cons.mp hnd
      have hne : ∀ w ∈ acc, w ≠ v := fun w hw h => hdisj v List.mem_cons_self (h ▸ hw)
      have hlen' : (v :: acc).length + vs.length ≤ W := by simp only [List.length_cons] at hlen ⊢; omega
      have hbr : ∀ bv : Bool, Der F W (⟨v, !bv⟩ :: assignClause acc σ) (D + 1 + vs.length) := fun bv => by
        have hσ' : assignClause (v :: acc) (fun w => if w = v then bv else σ w) = ⟨v, !bv⟩ :: assignClause acc σ := by
          show (⟨v, !(if v = v then bv else σ v)⟩ :: assignClause acc _) = _
          rw [ite_eq_left rfl, assignClause_congr' acc fun w hw => ite_eq_right (hne w hw)]
        rw [← hσ']
        refine der_tree W D vs (v :: acc) _ hvs_nd (fun w hw hm => (List.mem_cons.mp hm).elim
          (fun h => hv_vs (h ▸ hw)) (hdisj w (List.mem_cons_of_mem v hw))) hlen' fun τ hτ => ?_
        obtain ⟨c, hc, hsub⟩ := hbase τ fun w hw => (hτ w (List.mem_cons_of_mem v hw)).trans (ite_eq_right (hne w hw))
        refine ⟨c, hc, fun l hl => ?_⟩; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hsub l hl)
        refine List.mem_map.mpr ⟨w, ?_, rfl⟩; simp only [List.mem_append, List.mem_cons] at hw ⊢
        exact hw.elim (fun h => Or.inl (Or.inr h)) fun h => h.elim (fun h' => Or.inl (Or.inl h')) Or.inr
      exact der_mono (der_resolve v (hbr false) (hbr true)
        (Nat.le_trans (clauseWidth_assignClause_le acc σ) (by simp only [List.length_cons] at hlen; omega)))
        (by simp only [List.length_cons, Nat.max_self]; omega)
-- Universe `(X, Y)` surviving the reverse-topological `cleanupAt` sweep over the last `k` nodes of `nodes`.
private def ggksUniv {N M : Nat} (d : Nat) (hm : 0 < M ^ 5)
    (nodes : List (RectDAGNode (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N))) :
    Nat → List (XDom N (M ^ 5)) × List (YDom N (M ^ 5))
  | 0 => (allXDom N (M ^ 5), allYDom N (M ^ 5))
  | k + 1 => match nodes[nodes.length - (k + 1)]? with
      | some nd => ((cleanupAt d M (4 * d * (Nat.log 2 M + 1)) hm nd (ggksUniv d hm nodes k).1
            (ggksUniv d hm nodes k).2).xOut,
          (cleanupAt d M (4 * d * (Nat.log 2 M + 1)) hm nd (ggksUniv d hm nodes k).1 (ggksUniv d hm nodes k).2).yOut)
      | none => ggksUniv d hm nodes k
private theorem ggksUniv_step {N d M : Nat} (hd1 : 1 ≤ d) (hM2 : 2 ≤ M) (hm : 0 < M ^ 5)
    (nodes : List (RectDAGNode (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N))) (k : Nat)
    (hx : (ggksUniv d hm nodes k).1.Nodup) (hy : (ggksUniv d hm nodes k).2.Nodup) :
    (ggksUniv d hm nodes (k + 1)).1.Nodup ∧ (ggksUniv d hm nodes (k + 1)).2.Nodup ∧
    (ggksUniv d hm nodes k).1.length * M ^ d ≤ (ggksUniv d hm nodes (k + 1)).1.length * M ^ d + (M ^ 5) ^ N ∧
    (ggksUniv d hm nodes k).2.length * 2 ^ (2 * (4 * d * (Nat.log 2 M + 1))) ≤
      (ggksUniv d hm nodes (k + 1)).2.length * 2 ^ (2 * (4 * d * (Nat.log 2 M + 1))) +
        (2 * (N + 1) * M ^ 5) ^ d * (allYDom N (M ^ 5)).length ∧
    (∀ x ∈ (ggksUniv d hm nodes (k + 1)).1, x ∈ (ggksUniv d hm nodes k).1) ∧
    (∀ y ∈ (ggksUniv d hm nodes (k + 1)).2, y ∈ (ggksUniv d hm nodes k).2) := by
  rw [ggksUniv]; cases nodes[nodes.length - (k + 1)]? with
  | none => exact ⟨hx, hy, Nat.le_add_right _ _, Nat.le_add_right _ _, fun _ h => h, fun _ h => h⟩
  | some nd =>
      obtain ⟨hE_nd, hE_sub, hE_sz, _, _⟩ := aliceCarve_spec (N := N) hd1 hM2
        ((ggksUniv d hm nodes k).1.filter nd.rect.A) (hx.filter _)
      obtain ⟨_, hO_nd, hO_sub, hsplit, hYe_sz, _⟩ :=
        bobCleanup_spec d (4 * d * (Nat.log 2 M + 1)) hm nd.rect.B (ggksUniv d hm nodes k).2 hy
      refine ⟨hx.filter _, hO_nd, ?_, ?_, fun x hx' => (List.mem_filter.mp hx').1, hO_sub⟩
      · have h1 := List.length_eq_length_filter_add (l := (ggksUniv d hm nodes k).1)
          (fun x => decide (x ∉ (aliceCarve d M hm ((ggksUniv d hm nodes k).1.filter nd.rect.A)).1))
        have h2 := list_nodup_len_le_of_sub _ _ (hx.filter (fun x => !decide
          (x ∉ (aliceCarve d M hm ((ggksUniv d hm nodes k).1.filter nd.rect.A)).1))) (fun x hx' => by
            simpa using (List.mem_filter.mp hx').2 : ∀ x ∈ (ggksUniv d hm nodes k).1.filter (fun x => !decide
              (x ∉ (aliceCarve d M hm ((ggksUniv d hm nodes k).1.filter nd.rect.A)).1)),
              x ∈ (aliceCarve d M hm ((ggksUniv d hm nodes k).1.filter nd.rect.A)).1)
        show _ ≤ ((ggksUniv d hm nodes k).1.filter _).length * M ^ d + _
        rw [h1, Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right _ h2) hE_sz) _
      · show _ ≤ (bobCleanup d _ hm nd.rect.B (ggksUniv d hm nodes k).2).2.length * _ + _
        rw [← hsplit, Nat.add_mul]; exact Nat.add_le_add_left hYe_sz _
private theorem ggksUniv_inv {N d M : Nat} (hd1 : 1 ≤ d) (hM2 : 2 ≤ M) (hm : 0 < M ^ 5)
    (nodes : List (RectDAGNode (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N))) (k : Nat) :
    (ggksUniv d hm nodes k).1.Nodup ∧ (ggksUniv d hm nodes k).2.Nodup ∧
    (M ^ 5) ^ N * M ^ d ≤ (ggksUniv d hm nodes k).1.length * M ^ d + k * (M ^ 5) ^ N ∧
    (allYDom N (M ^ 5)).length * 2 ^ (2 * (4 * d * (Nat.log 2 M + 1))) ≤
      (ggksUniv d hm nodes k).2.length * 2 ^ (2 * (4 * d * (Nat.log 2 M + 1))) +
        k * ((2 * (N + 1) * M ^ 5) ^ d * (allYDom N (M ^ 5)).length) := by
  induction k with
  | zero => exact ⟨allXDom_nodup N _, allYDom_nodup N _, by simp [ggksUniv, allXDom_length], by simp [ggksUniv]⟩
  | succ k ih =>
      obtain ⟨h1, h2, h3, h4, _, _⟩ := ggksUniv_step hd1 hM2 hm nodes k ih.1 ih.2.1; refine ⟨h1, h2, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]; have := ih.2.2.1; omega
      · rw [Nat.add_mul, Nat.one_mul]; have := ih.2.2.2; omega
private theorem ggksUniv_anti {N d M : Nat} (hd1 : 1 ≤ d) (hM2 : 2 ≤ M) (hm : 0 < M ^ 5)
    (nodes : List (RectDAGNode (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N))) (j k : Nat) (hjk : j ≤ k) :
    (∀ x ∈ (ggksUniv d hm nodes k).1, x ∈ (ggksUniv d hm nodes j).1) ∧
    (∀ y ∈ (ggksUniv d hm nodes k).2, y ∈ (ggksUniv d hm nodes j).2) := by
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            exact ⟨fun _ h => h, fun _ h => h⟩
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · exact ⟨fun _ h => h, fun _ h => h⟩
      · have hi := ggksUniv_inv hd1 hM2 hm nodes k
        have hs := ggksUniv_step hd1 hM2 hm nodes k hi.1 hi.2.1; have := ih (by omega)
        exact ⟨fun x hx => this.1 x (hs.2.2.2.2.1 x hx), fun y hy => this.2 y (hs.2.2.2.2.2 y hy)⟩
-- Cleanup record (`xIn`, `yIn`, carved pieces, `xOut`, `yOut`) attached to node `u` by the sweep `ggksUniv`.
private def ggksCl {N M : Nat} (d : Nat) (hm : 0 < M ^ 5)
    (nodes : List (RectDAGNode (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N))) (u : Nat) (hu : u < nodes.length) :
    NodeCleanup N (M ^ 5) :=
  cleanupAt d M (4 * d * (Nat.log 2 M + 1)) hm (nodes[u]'hu) (ggksUniv d hm nodes (nodes.length - 1 - u)).1
    (ggksUniv d hm nodes (nodes.length - 1 - u)).2
private theorem ggksCl_facts {N d M : Nat} (hd1 : 1 ≤ d) (hM2 : 2 ≤ M) (hm : 0 < M ^ 5)
    (nodes : List (RectDAGNode (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N))) (u : Nat) (hu : u < nodes.length) :
    (ggksCl d hm nodes u hu).yIn.Nodup ∧
    (∀ p ∈ (ggksCl d hm nodes u hu).pieces, p.I.Nodup ∧ p.I.length < d ∧ p.elems.Nodup ∧ p.elems ≠ [] ∧
      (∀ x ∈ p.elems, x ∈ (ggksCl d hm nodes u hu).xIn ∧ (nodes[u]'hu).rect.A x = true) ∧
      (∀ x ∈ p.elems, ∀ v ∈ p.I, x v = p.α v) ∧
      MDense p.elems ((List.finRange N).filter fun v => decide (v ∉ p.I)) M) ∧
    (∀ x ∈ (ggksCl d hm nodes u hu).xOut, (nodes[u]'hu).rect.A x = true →
      ∃ p ∈ (ggksCl d hm nodes u hu).pieces, x ∈ p.elems) ∧
    (∀ p ∈ (ggksCl d hm nodes u hu).pieces, ∀ (z : Fin N → Bool), ∀ y ∈ (ggksCl d hm nodes u hu).yOut,
      (nodes[u]'hu).rect.B y = true → (p.I.all fun v => y v (p.α v) == z v) = true →
      isActivePair (4 * d * (Nat.log 2 M + 1)) (nodes[u]'hu).rect.B (ggksCl d hm nodes u hu).yIn p z = true) ∧
    (∀ (w : Nat) (hw : w < nodes.length), u < w →
      (∀ x ∈ (ggksCl d hm nodes u hu).xIn, x ∈ (ggksCl d hm nodes w hw).xOut) ∧
      (∀ y ∈ (ggksCl d hm nodes u hu).yIn, y ∈ (ggksCl d hm nodes w hw).yOut)) := by
  have hU := ggksUniv_inv hd1 hM2 hm nodes (nodes.length - 1 - u)
  obtain ⟨_, _, _, hcov, hpc⟩ := aliceCarve_spec (N := N) hd1 hM2
    ((ggksUniv d hm nodes (nodes.length - 1 - u)).1.filter (nodes[u]'hu).rect.A) (hU.1.filter _)
  obtain ⟨_, _, _, _, _, hthick⟩ := bobCleanup_spec d (4 * d * (Nat.log 2 M + 1)) hm (nodes[u]'hu).rect.B
    (ggksUniv d hm nodes (nodes.length - 1 - u)).2 hU.2.1
  refine ⟨hU.2.1, fun p hp => ?_, fun x hx hA => ?_, fun p hp z y hy hB hag => ?_, fun w hw huw => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpc p hp
    exact ⟨h1, h2, h3, h4, fun x hx => List.mem_filter.mp (h5 x hx), h6, h7⟩
  · obtain ⟨hxU, hxE⟩ := List.mem_filter.mp hx
    exact (hcov x (List.mem_filter.mpr ⟨hxU, hA⟩)).elim (fun hE => absurd hE (of_decide_eq_true hxE)) id
  · exact decide_eq_true (hthick p.I (hpc p hp).1 (Nat.le_of_lt (hpc p hp).2.1) p.α z y hy hB hag)
  · have hanti := ggksUniv_anti hd1 hM2 hm nodes (nodes.length - w) (nodes.length - 1 - u) (by omega)
    have h1 : nodes.length - w = (nodes.length - 1 - w) + 1 := by omega
    have h2 : nodes.length - (nodes.length - 1 - w + 1) = w := by omega
    rw [h1, ggksUniv, h2, List.getElem?_eq_getElem hw] at hanti; exact hanti
private theorem ggks_b1_pos {N m t : Nat} (I : List (Fin N)) (hI : I.Nodup) (α : XDom N m) (ρ : Fin N → Bool)
    (B1 : List (YDom N m)) (hbig : (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t)) : 0 < B1.length := by
  have hf := yFiber_length_pos I hI α ρ; rcases Nat.eq_zero_or_pos B1.length with h0 | h
  · rw [h0, Nat.zero_mul] at hbig; omega
  · exact h
-- `realProtocol_projection_lemma` repackaged: some `x ∈ P.elems` has a `y ∈ B1` realizing its tag `z x` on `K x`.
private theorem ggks_proj {N d M : Nat} (hN : 1 ≤ N) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (P : DensePiece N (M ^ 5)) (ρ : Fin N → Bool) (B1 : List (YDom N (M ^ 5)))
    (hInd : P.I.Nodup) (hend : P.elems.Nodup) (hne : P.elems ≠ [])
    (hmd : MDense P.elems ((List.finRange N).filter fun v => decide (v ∉ P.I)) M)
    (hB1nd : B1.Nodup) (hB1sub : ∀ y ∈ B1, y ∈ yFiber P.I P.α ρ)
    (hbig : (yFiber P.I P.α ρ).length ≤ B1.length * 2 ^ (2 * (4 * d * (Nat.log 2 M + 1))))
    (K : XDom N (M ^ 5) → List (Fin N)) (z : XDom N (M ^ 5) → Fin N → Bool)
    (hK : ∀ x ∈ P.elems, K x ≠ [] ∧ (K x).Nodup ∧ ∀ v ∈ K x, v ∉ P.I) :
    ∃ x ∈ P.elems, ∃ y ∈ B1, ∀ v ∈ K x, y v (x v) = z x v := by
  have hB1pos := ggks_b1_pos P.I hInd P.α ρ B1 hbig
  obtain ⟨u, hu, hgood⟩ := realProtocol_projection_lemma P.I ((List.finRange N).filter fun v => decide (v ∉ P.I))
    M (4 * d * (Nat.log 2 M + 1)) P.α ρ P.elems B1 (P.elems.map fun x => ⟨x, K x, z x⟩)
    hInd (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2) (by omega) hmd hne hB1nd hB1sub
    (Nat.le_trans hbig (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
    (by rw [List.map_map]; exact (List.map_id P.elems).symm ▸ hend)
    (fun u hu => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu; exact hx) (by rw [List.length_map]; omega)
    (fun u hu => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      exact ⟨(hK x hx).1, (hK x hx).2.1, fun v hv =>
        List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true ((hK x hx).2.2 v hv)⟩⟩)
    (ggks_hMbound hN hdN hM)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu; dsimp only at hgood
  rcases Nat.eq_zero_or_pos (B1.filter fun y => (K x).all fun v => y v (x v) == z x v).length with h0 | hpos
  · rw [h0, Nat.mul_zero] at hgood; omega
  · obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hpos
    exact ⟨x, hx, y, (List.mem_filter.mp hy).1,
      fun v hv => eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hy).2 v hv)⟩
private theorem ggks_leaf {N d M : Nat} {F : CNF N} (hN : 1 ≤ N) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (R : Rect (XDom N (M ^ 5)) (YDom N (M ^ 5))) (c_u : Clause N)
    (hleaf : ∀ x y, R.mem x y = true → liftedSearchCNF F (M ^ 5) x y c_u)
    (yIn : List (YDom N (M ^ 5))) (hyIn : yIn.Nodup) (P : DensePiece N (M ^ 5)) (ρ : Fin N → Bool)
    (hInd : P.I.Nodup) (hend : P.elems.Nodup) (hne : P.elems ≠ []) (hPA : ∀ x ∈ P.elems, R.A x = true)
    (hfix : ∀ x ∈ P.elems, ∀ v ∈ P.I, x v = P.α v)
    (hmd : MDense P.elems ((List.finRange N).filter fun v => decide (v ∉ P.I)) M)
    (hact : isActivePair (4 * d * (Nat.log 2 M + 1)) R.B yIn P ρ = true) :
    c_u ∈ F ∧ ∀ l ∈ c_u, l ∈ assignClause P.I ρ := by
  have hbig : (yFiber P.I P.α ρ).length ≤ (activeBobSet R.B yIn P ρ).length *
      2 ^ (2 * (4 * d * (Nat.log 2 M + 1))) := of_decide_eq_true hact
  have hB1 : ∀ y ∈ activeBobSet R.B yIn P ρ, R.B y = true ∧ (P.I.all fun v => y v (P.α v) == ρ v) = true :=
    fun y hy => Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2
  have hlit : ∀ x ∈ P.elems, ∀ y ∈ activeBobSet R.B yIn P ρ,
      c_u ∈ F ∧ ∀ l ∈ c_u, (y l.var (x l.var) == l.sign) = false := fun x hx y hy => by
    obtain ⟨hcF, hev⟩ := hleaf x y ((Rect.mem_eq_true_iff R x y).mpr ⟨hPA x hx, (hB1 y hy).1⟩)
    refine ⟨hcF, fun l hl => ?_⟩; cases hle : (y l.var (x l.var) == l.sign) with
    | false => rfl
    | true => rw [(Clause.eval_eq_true_iff c_u (indAssign x y)).mpr ⟨l, hl, hle⟩] at hev; cases hev
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_length_pos (List.length_pos_of_ne_nil hne)
  obtain ⟨y0, hy0⟩ := List.exists_mem_of_length_pos (ggks_b1_pos P.I hInd P.α ρ _ hbig)
  refine ⟨(hlit x0 hx0 y0 hy0).1, fun l hl => ?_⟩; have hvar : l.var ∈ P.I := by
    by_contra hv; obtain ⟨x, hx, y, hy, hag⟩ := ggks_proj hN hdN hM P ρ _ hInd hend hne hmd (hyIn.filter _)
      (fun y hy => List.mem_filter.mpr ⟨mem_allYDom y, (hB1 y hy).2⟩) hbig (fun _ => [l.var]) (fun _ _ => l.sign)
      fun x _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _,
        fun v hv' => by rw [List.mem_singleton.mp hv']; exact hv⟩
    have h1 := (hlit x hx y hy).2 l hl; rw [hag l.var List.mem_cons_self, beq_self_eq_true] at h1; cases h1
  have h0 := (hlit x0 hx0 y0 hy0).2 l hl
  rw [hfix x0 hx0 l.var hvar, eq_of_beq (List.all_eq_true.mp (hB1 y0 hy0).2 l.var hvar)] at h0
  refine List.mem_map.mpr ⟨l.var, hvar, ?_⟩; cases l with | mk v s => cases s <;> cases hρ : ρ v <;> simp_all
-- Choice-free search for an Alice input `x₀ ∈ P.elems` whose Bob fiber realizes every assignment on `K x₀`.
private theorem ggks_goodX {N d M : Nat} (hN : 1 ≤ N) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (P : DensePiece N (M ^ 5)) (ρ : Fin N → Bool) (B1 : List (YDom N (M ^ 5)))
    (hInd : P.I.Nodup) (hend : P.elems.Nodup) (hne : P.elems ≠ [])
    (hmd : MDense P.elems ((List.finRange N).filter fun v => decide (v ∉ P.I)) M)
    (hB1nd : B1.Nodup) (hB1sub : ∀ y ∈ B1, y ∈ yFiber P.I P.α ρ)
    (hbig : (yFiber P.I P.α ρ).length ≤ B1.length * 2 ^ (2 * (4 * d * (Nat.log 2 M + 1))))
    (K : XDom N (M ^ 5) → List (Fin N)) (hK : ∀ x ∈ P.elems, (K x).Nodup ∧ ∀ v ∈ K x, v ∉ P.I) :
    ∃ x₀ ∈ P.elems, ∀ z : Fin N → Bool, ∃ y ∈ B1, ∀ v ∈ K x₀, y v (x₀ v) = z v := by
  let hit : XDom N (M ^ 5) → (Fin N → Bool) → Bool := fun x z => B1.any fun y => (K x).all fun v => y v (x v) == z v
  cases hfg : P.elems.find? (fun x => (allBoolOn (K x)).all (hit x)) with
  | some x₀ =>
      have hx₀ := List.mem_of_find?_eq_some hfg; refine ⟨x₀, hx₀, fun z => ?_⟩
      obtain ⟨z', hz'mem, hz'ag⟩ := exists_mem_allBoolOn_agree (K x₀) (hK x₀ hx₀).1 z
      have hg : (allBoolOn (K x₀)).all (hit x₀) = true :=
        List.find?_some (p := fun x => (allBoolOn (K x)).all (hit x)) hfg
      obtain ⟨y, hy, hyall⟩ := List.any_eq_true.mp (List.all_eq_true.mp hg z' hz'mem)
      exact ⟨y, hy, fun v hv => (eq_of_beq (List.all_eq_true.mp hyall v hv)).trans (hz'ag v hv)⟩
  | none =>
      exfalso; let bad : XDom N (M ^ 5) → (Fin N → Bool) := fun x =>
        ((allBoolOn (K x)).find? fun z => !hit x z).getD fun _ => false
      have hbad : ∀ x ∈ P.elems, hit x (bad x) = false := fun x hx => by
        cases hf : (allBoolOn (K x)).find? (fun z => !hit x z) with
        | some z => have h := List.find?_some hf; dsimp only [bad]; rw [hf]; simpa using h
        | none =>
            have hall : (allBoolOn (K x)).all (hit x) = true := List.all_eq_true.mpr fun z hz => by
              simpa using List.find?_eq_none.mp hf z hz
            have h := List.find?_eq_none.mp hfg x hx; rw [hall] at h; exact absurd rfl h
      obtain ⟨y1, hy1⟩ := List.exists_mem_of_length_pos (ggks_b1_pos P.I hInd P.α ρ B1 hbig)
      obtain ⟨x, hx, y, hy, hag⟩ := ggks_proj hN hdN hM P ρ B1 hInd hend hne hmd hB1nd hB1sub hbig K bad
        fun x hx => ⟨fun hnil => absurd (hbad x hx) (by
          rw [show hit x (bad x) = true from List.any_eq_true.mpr ⟨y1, hy1, by rw [hnil]; rfl⟩]
          exact Bool.noConfusion),
          (hK x hx).1, (hK x hx).2⟩
      have h := hbad x hx
      rw [show hit x (bad x) = true from List.any_eq_true.mpr ⟨y, hy, List.all_eq_true.mpr fun v hv => by
        rw [hag v hv]; exact beq_self_eq_true _⟩] at h
      cases h
private theorem ggks_extraCoords_spec {N m d : Nat} (clL clR : NodeCleanup N m) (baseI : List (Fin N))
    (x : XDom N m) (hL : ∀ q ∈ clL.pieces, q.I.length < d) (hR : ∀ q ∈ clR.pieces, q.I.length < d) :
    (extraChildCoords clL clR baseI x).Nodup ∧ (∀ v ∈ extraChildCoords clL clR baseI x, v ∉ baseI) ∧
    (extraChildCoords clL clR baseI x).length ≤ 2 * d ∧
    (∀ q, childPieceOf clL x = some q → ∀ v ∈ q.I, v ∈ baseI ++ extraChildCoords clL clR baseI x) ∧
    (∀ q, childPieceOf clR x = some q → ∀ v ∈ q.I, v ∈ baseI ++ extraChildCoords clL clR baseI x) := by
  have hlen : ∀ (cl : NodeCleanup N m), (∀ q ∈ cl.pieces, q.I.length < d) →
      (match childPieceOf cl x with | some q => q.I | none => []).length ≤ d := fun cl h => by
    cases hf : childPieceOf cl x with
    | none => exact Nat.zero_le d
    | some q => exact Nat.le_of_lt (h q (List.mem_of_find?_eq_some hf))
  have hcov : ∀ v, v ∈ (match childPieceOf clL x with | some q => q.I | none => []) ++
      (match childPieceOf clR x with | some q => q.I | none => []) →
      v ∈ baseI ++ extraChildCoords clL clR baseI x := fun v hv => by
    by_cases hvb : v ∈ baseI
    · exact List.mem_append_left _ hvb
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨(mem_dedupList _ v).mpr hv, decide_eq_true hvb⟩)
  refine ⟨(dedupList_nodup _).filter _, fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2, ?_,
    fun q hq v hv => hcov v (List.mem_append_left _ (by rw [hq]; exact hv)),
    fun q hq v hv => hcov v (List.mem_append_right _ (by rw [hq]; exact hv))⟩
  have h1 := List.length_filter_le (fun v => decide (v ∉ baseI))
    (dedupList ((match childPieceOf clL x with | some q => q.I | none => []) ++
      (match childPieceOf clR x with | some q => q.I | none => [])))
  have h2 := dedupList_length_le ((match childPieceOf clL x with | some q => q.I | none => []) ++
    (match childPieceOf clR x with | some q => q.I | none => []))
  rw [List.length_append] at h2; have := hlen clL hL; have := hlen clR hR; exact Nat.le_trans h1 (by omega)
-- Every active pair `(P, ρ)` at node `u` is derivable in width `≤ 3 * d` at depth `≤ (2 * d + 2) * depth(u) + 1`.
private theorem ggks_node_der {N d M : Nat} {F : CNF N}
    (hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hM : 512 * N ≤ M) (hm : 0 < M ^ 5)
    (D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF F (M ^ 5))) :
    ∀ (r u : Nat) (hu : u < D.nodes.length), D.nodes.length - u ≤ r →
      ∀ (P : DensePiece N (M ^ 5)) (ρ : Fin N → Bool), P ∈ (ggksCl d hm D.nodes u hu).pieces →
        isActivePair (4 * d * (Nat.log 2 M + 1)) (D.nodes[u]'hu).rect.B (ggksCl d hm D.nodes u hu).yIn P ρ = true →
        Der F (3 * d) (assignClause P.I ρ) ((2 * d + 2) * rectDAGNodeDepth D.nodes u + 1) := by
  have hM2 : 2 ≤ M := (by omega); intro r; induction r with
  | zero => intro u hu hr; omega
  | succ r ih =>
    intro u hu hr P ρ hP hact; obtain ⟨hyIn_nd, hpc, _, _, hmono⟩ := ggksCl_facts hd1 hM2 hm D.nodes u hu
    obtain ⟨hInd, hIlt, hend, hne, hPin, hfix, hmd⟩ := hpc P hP; have hwP : clauseWidth (assignClause P.I ρ) ≤ 3 * d :=
      Nat.le_trans (clauseWidth_assignClause_le P.I ρ) (by omega)
    have hdag := D.dag_valid u hu; have hdep := rectDAGNodeDepth_eq D.nodes u; simp only [hu, ↓reduceDIte] at hdep
    cases hnd : D.nodes[u]'hu with
    | leaf R c_u =>
        rw [hnd] at hdag hdep hact; dsimp only at hdag hdep
        obtain ⟨hcF, hcSub⟩ := ggks_leaf hN hdN hM R c_u hdag _ hyIn_nd P ρ hInd hend hne
          (fun x hx => by have := (hPin x hx).2; rwa [hnd] at this) hfix hmd hact
        exact der_mono (der_weaken (der_ax hcF (Nat.le_trans (clauseWidth_subset_le hcSub) hwP)) hcSub hwP)
          (by omega)
    | internal R l rr =>
        rw [hnd] at hdag hdep hact; dsimp only at hdag hdep; obtain ⟨hl, hr', hcov⟩ := hdag
        simp only [hl.1, hr'.1, ↓reduceIte] at hdep
        have hbig : (yFiber P.I P.α ρ).length ≤ (activeBobSet R.B (ggksCl d hm D.nodes u hu).yIn P ρ).length *
            2 ^ (2 * (4 * d * (Nat.log 2 M + 1))) := of_decide_eq_true hact
        have hB1 : ∀ y ∈ activeBobSet R.B (ggksCl d hm D.nodes u hu).yIn P ρ,
            y ∈ (ggksCl d hm D.nodes u hu).yIn ∧ R.B y = true ∧ (P.I.all fun v => y v (P.α v) == ρ v) = true :=
          fun y hy => ⟨(List.mem_filter.mp hy).1, Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2⟩
        have hlt : ∀ (w : Nat) (hw : w < D.nodes.length), ∀ q ∈ (ggksCl d hm D.nodes w hw).pieces, q.I.length < d :=
          fun w hw q hq => ((ggksCl_facts hd1 hM2 hm D.nodes w hw).2.1 q hq).2.1
        obtain ⟨Kf, hKf⟩ : ∃ Kf : XDom N (M ^ 5) → List (Fin N), Kf =
            extraChildCoords (ggksCl d hm D.nodes l hl.2) (ggksCl d hm D.nodes rr hr'.2) P.I := ⟨_, rfl⟩
        have hKs := fun x => ggks_extraCoords_spec (ggksCl d hm D.nodes l hl.2) (ggksCl d hm D.nodes rr hr'.2) P.I x
          (hlt l hl.2) (hlt rr hr'.2)
        rw [← hKf] at hKs; obtain ⟨x₀, hx₀P, hgood⟩ := ggks_goodX hN hdN hM P ρ _ hInd hend hne hmd (hyIn_nd.filter _)
          (fun y hy => List.mem_filter.mpr ⟨mem_allYDom y, (hB1 y hy).2.2⟩) hbig Kf fun x _ => ⟨(hKs x).1, (hKs x).2.1⟩
        obtain ⟨hK_nd, hK_disj, hK_len, hK_covL, hK_covR⟩ := hKs x₀
        refine der_mono (der_tree (3 * d) ((2 * d + 2) * max (rectDAGNodeDepth D.nodes l)
          (rectDAGNodeDepth D.nodes rr) + 1) _ P.I ρ hK_nd hK_disj (by omega) fun τ hτ => ?_)
          (by rw [hdep, Nat.mul_add, Nat.mul_one]; omega)
        obtain ⟨y, hyB1, hyK⟩ := hgood τ; obtain ⟨hy_in, hyB, hy_ag⟩ := hB1 y hyB1
        have hz : ∀ v ∈ P.I ++ Kf x₀, indAssign x₀ y v = τ v := fun v hv => by
          rcases List.mem_append.mp hv with hvI | hvK
          · show y v (x₀ v) = τ v; rw [hfix x₀ hx₀P v hvI, eq_of_beq (List.all_eq_true.mp hy_ag v hvI), hτ v hvI]
          · exact hyK v hvK
        have hchild : ∀ (w : Nat) (hw : w < D.nodes.length), u < w →
            rectDAGNodeDepth D.nodes w ≤ max (rectDAGNodeDepth D.nodes l) (rectDAGNodeDepth D.nodes rr) →
            (D.nodes[w]'hw).rect.mem x₀ y = true →
            (∀ q, childPieceOf (ggksCl d hm D.nodes w hw) x₀ = some q → ∀ v ∈ q.I, v ∈ P.I ++ Kf x₀) →
            ∃ c, Der F (3 * d) c ((2 * d + 2) * max (rectDAGNodeDepth D.nodes l)
              (rectDAGNodeDepth D.nodes rr) + 1) ∧ ∀ lt ∈ c, lt ∈ assignClause (P.I ++ Kf x₀) τ := by
          intro w hw huw hdw hmem hsub; obtain ⟨_, hpcw, hcovw, hactw, _⟩ := ggksCl_facts hd1 hM2 hm D.nodes w hw
          obtain ⟨hA, hB⟩ := (Rect.mem_eq_true_iff _ x₀ y).mp hmem
          obtain ⟨q₀, hq₀, hx₀q₀⟩ := hcovw x₀ ((hmono w hw huw).1 x₀ (hPin x₀ hx₀P).1) hA
          cases hcp : childPieceOf (ggksCl d hm D.nodes w hw) x₀ with
          | none => exact absurd (List.find?_eq_none.mp hcp q₀ hq₀) (by simp [hx₀q₀])
          | some q =>
              have hq : q ∈ (ggksCl d hm D.nodes w hw).pieces := List.mem_of_find?_eq_some hcp
              have hx₀q : x₀ ∈ q.elems := of_decide_eq_true
                (List.find?_some (p := fun (q : DensePiece N (M ^ 5)) => decide (x₀ ∈ q.elems)) hcp)
              have hqact := hactw q hq (indAssign x₀ y) y ((hmono w hw huw).2 y hy_in) hB
                (List.all_eq_true.mpr fun v hv => by
                  show (y v (q.α v) == y v (x₀ v)) = true
                  rw [(hpcw q hq).2.2.2.2.2.1 x₀ hx₀q v hv]; exact beq_self_eq_true _)
              refine ⟨_, der_mono (ih w hw (by omega) q _ hq hqact)
                (Nat.add_le_add_right (Nat.mul_le_mul_left _ hdw) 1), fun lt hlt => ?_⟩
              obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hlt
              exact List.mem_map.mpr ⟨v, hsub q hcp v hv, by rw [hz v (hsub q hcp v hv)]⟩
        rcases hcov x₀ y ((Rect.mem_eq_true_iff R x₀ y).mpr ⟨by have := (hPin x₀ hx₀P).2; rwa [hnd] at this, hyB⟩)
          with hLm | hRm
        · exact hchild l hl.2 hl.1 (Nat.le_max_left _ _) hLm hK_covL
        · exact hchild rr hr'.2 hr'.1 (Nat.le_max_right _ _) hRm hK_covR

/-- **Depth-preserving GGKS DAG-like lifting (`[GMRS25-E4]`).** Let `1 ≤ d ≤ N` and `512 * N ≤ M`. Every `RectDAG` `D`
solving `liftedSearchCNF F (M ^ 5)` with `4 * D.size ≤ M ^ d` yields a `DAGResProof F` of width `≤ 3 * d` and depth
`≤ (2 * d + 2) * (D.depth + 2)`: each node costs one weakening plus `≤ 2 * d` resolutions over `extraChildCoords`.
Re-derives the width simulation of the untouched `GGKSResolutionLifting` from its public `aliceCarve_spec`,
`bobCleanup_spec`, `cleanupAt`, `extraChildCoords` API, unfolding the DAG top-down (size is not controlled). -/
theorem ggks_rectDAG_width_and_depth_simulation {N d M : Nat} {F : CNF N}
    (hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF F (M ^ 5)))
    (hsz : 4 * D.size ≤ M ^ d) :
    ∃ π : DAGResProof F, π.width ≤ 3 * d ∧ π.depth ≤ (2 * d + 2) * (D.depth + 2) := by
  have hM2 : 2 ≤ M := (by omega); have hm : 0 < M ^ 5 := Nat.pow_pos (by omega)
  have hSpos : 0 < D.nodes.length := List.length_pos_of_ne_nil D.nonempty
  obtain ⟨hxNd, hyNd, hxacc, hyacc⟩ := ggksUniv_inv (N := N) hd1 hM2 hm D.nodes (D.nodes.length - 1 - 0)
  have hbud : 2 * D.size * (2 * (N + 1) * M ^ 5) ^ d ≤ 2 ^ (2 * (4 * d * (Nat.log 2 M + 1))) :=
    ggks_bob_budget hN hM hsz
  have h2t : 2 ≤ 2 ^ (2 * (4 * d * (Nat.log 2 M + 1))) :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by
      have h : 0 < 4 * d * (Nat.log 2 M + 1) := Nat.mul_pos (Nat.mul_pos (by decide) hd1) (Nat.succ_pos _)
      omega))
  have hP0_mem : (⟨[], fun _ => ⟨0, hm⟩, (ggksCl d hm D.nodes 0 hSpos).xIn⟩ : DensePiece N (M ^ 5)) ∈
      (ggksCl d hm D.nodes 0 hSpos).pieces := by
    have hfilt : (ggksCl d hm D.nodes 0 hSpos).xIn.filter (D.nodes[0]'hSpos).rect.A =
        (ggksCl d hm D.nodes 0 hSpos).xIn := List.filter_eq_self.mpr fun x _ =>
      ((Rect.mem_eq_true_iff _ x (fun _ _ => false)).mp (D.root_univ x (fun _ _ => false))).1
    have hbig : 3 * (M ^ 5) ^ N ≤ 4 * (ggksCl d hm D.nodes 0 hSpos).xIn.length := by
      have h1 : (D.nodes.length - 1 - 0) * (M ^ 5) ^ N ≤ D.size * (M ^ 5) ^ N :=
        Nat.mul_le_mul_right _ (by dsimp only [RectDAG.size]; omega)
      have h3 : (4 * D.size) * (M ^ 5) ^ N ≤ M ^ d * (M ^ 5) ^ N := Nat.mul_le_mul_right _ hsz
      refine Nat.le_of_mul_le_mul_right (c := M ^ d) ?_ (Nat.pow_pos (by omega))
      show 3 * (M ^ 5) ^ N * M ^ d ≤ 4 * (ggksUniv d hm D.nodes (D.nodes.length - 1 - 0)).1.length * M ^ d
      generalize (ggksUniv d hm D.nodes (D.nodes.length - 1 - 0)).1.length = X at hxacc ⊢
      generalize (M ^ 5) ^ N = A at hxacc h1 h3 ⊢; generalize M ^ d = B at hxacc h3 ⊢
      generalize D.nodes.length - 1 - 0 = L at hxacc h1; have e1 : 3 * A * B = 3 * (A * B) := Nat.mul_assoc _ _ _
      have e2 : 4 * X * B = 4 * (X * B) := Nat.mul_assoc _ _ _
      have e3 : 4 * D.size * A = 4 * (D.size * A) := Nat.mul_assoc _ _ _; have e4 : B * A = A * B := Nat.mul_comm _ _
      omega
    show _ ∈ (aliceCarve d M hm ((ggksCl d hm D.nodes 0 hSpos).xIn.filter (D.nodes[0]'hSpos).rect.A)).2
    rw [hfilt, root_aliceCarve_single hd1 hM2 (ggksCl d hm D.nodes 0 hSpos).xIn hxNd hbig]; exact List.mem_cons_self
  have hP0_act : isActivePair (4 * d * (Nat.log 2 M + 1)) (D.nodes[0]'hSpos).rect.B
      (ggksCl d hm D.nodes 0 hSpos).yIn ⟨[], fun _ => ⟨0, hm⟩, (ggksCl d hm D.nodes 0 hSpos).xIn⟩
      (fun _ => false) = true := by
    apply decide_eq_true; have hYeq : yFiber ([] : List (Fin N)) (fun _ => (⟨0, hm⟩ : Fin (M ^ 5))) (fun _ => false) =
        allYDom N (M ^ 5) := by simp [yFiber]
    have hBeq : activeBobSet (D.nodes[0]'hSpos).rect.B (ggksCl d hm D.nodes 0 hSpos).yIn
        ⟨[], fun _ => ⟨0, hm⟩, (ggksCl d hm D.nodes 0 hSpos).xIn⟩ (fun _ => false) =
        (ggksCl d hm D.nodes 0 hSpos).yIn := List.filter_eq_self.mpr fun y _ => by
      simp [((Rect.mem_eq_true_iff _ _ y).mp (D.root_univ (fun _ => (⟨0, hm⟩ : Fin (M ^ 5))) y)).2]
    rw [hYeq, hBeq]; have h1 : (D.nodes.length - 1 - 0) * ((2 * (N + 1) * M ^ 5) ^ d * (allYDom N (M ^ 5)).length) ≤
        D.size * ((2 * (N + 1) * M ^ 5) ^ d * (allYDom N (M ^ 5)).length) :=
      Nat.mul_le_mul_right _ (by dsimp only [RectDAG.size]; omega)
    have h3 := Nat.mul_le_mul_right (allYDom N (M ^ 5)).length hbud
    show _ ≤ (ggksUniv d hm D.nodes (D.nodes.length - 1 - 0)).2.length * _
    generalize (ggksUniv d hm D.nodes (D.nodes.length - 1 - 0)).2.length = Y at hyacc ⊢
    generalize (allYDom N (M ^ 5)).length = A at hyacc h1 h3 ⊢
    generalize (2 * (N + 1) * M ^ 5) ^ d = C at hyacc h1 h3
    generalize 2 ^ (2 * (4 * d * (Nat.log 2 M + 1))) = T at hyacc h3 h2t ⊢
    generalize D.nodes.length - 1 - 0 = L at hyacc h1
    have e1 : 2 * D.size * C * A = 2 * (D.size * (C * A)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    have e2 : T * A = A * T := Nat.mul_comm _ _; have h5 : A * T ≤ 2 * Y * T := by rw [Nat.mul_assoc]; omega
    exact Nat.le_trans (Nat.le_of_mul_le_mul_right h5 (by omega)) (by
      rw [Nat.mul_comm 2 Y]; exact Nat.mul_le_mul_left _ h2t)
  obtain ⟨b, idx, hbw, _, hget, hdep⟩ := ggks_node_der hN hd1 hdN hM hm D D.nodes.length 0 hSpos (by omega) _ _
    hP0_mem hP0_act (DAGResBuilder.empty F) (fun _ h => by cases h)
  obtain ⟨⟨bF, _⟩, heq, _, _, _⟩ := b.push (.weaken idx [])
    (by dsimp only [DAGResStep.isValid]; rw [hget]; rfl)
  dsimp only at heq; have hne : bF.steps ≠ [] := by rw [heq]; simp
  refine ⟨{ steps := bF.steps, valid := bF.valid, nonempty := hne, last_nil := by simp [heq, DAGResStep.clause] },
    dagStepsWidth_le_of_all fun st hst => ?_, ?_⟩
  · have hst' : st ∈ bF.steps := hst; rw [heq] at hst'; rcases List.mem_append.mp hst' with h | h
    · exact hbw st h
    · rw [List.mem_singleton.mp h]; simp [DAGResStep.clause]
  · show (dagStepsDepths bF.steps).getLastD 0 ≤ _; rw [heq, dagStepsDepths_snoc, List.getLastD_concat]
    show (dagStepsDepths b.steps).getD idx 0 + 1 ≤ (2 * d + 2) * (rectDAGNodeDepth D.nodes 0 + 2)
    rw [Nat.mul_add]; omega

/-! ## Section 4: Direct `C₀` Monotone Compiler & `Claim 20` Composed Resolution Compiler (`[GMRS25-0BB]`) -/

-- Generic bottom-up table builder: fill entries `(k, β)` for `k < S` and `β ∈ enum k` at cost `≤ c` per entry.
private theorem table_build {St ι : Type} (Inv : St → Prop) (Ext : St → St → Prop) (size : St → Nat)
    (Has : St → Nat → ι → Prop) (enum : Nat → List ι) (S Q c : Nat)
    (hrefl : ∀ s, Ext s s) (htrans : ∀ {s₁ s₂ s₃}, Ext s₁ s₂ → Ext s₂ s₃ → Ext s₁ s₃)
    (hmono : ∀ {s s'} k β, Ext s s' → Has s k β → Has s' k β)
    (henum : ∀ k < S, (enum k).length ≤ Q)
    (hcomp : ∀ s k β, k < S → (∀ β' ∈ enum k, Has s k β') → Has s k β)
    (hstep : ∀ s k β, k < S → Inv s → (∀ k' < k, ∀ β', Has s k' β') →
      ∃ s', Inv s' ∧ Ext s s' ∧ size s' ≤ size s + c ∧ Has s' k β)
    (s₀ : St) (h₀ : Inv s₀) :
    ∃ s, Inv s ∧ Ext s₀ s ∧ size s ≤ size s₀ + S * (Q * c) ∧ ∀ k < S, ∀ β, Has s k β := by
  have inner : ∀ (K : Nat), K < S → ∀ (l : List ι) (s : St), Inv s → (∀ k' < K, ∀ β', Has s k' β') →
      ∃ s', Inv s' ∧ Ext s s' ∧ size s' ≤ size s + l.length * c ∧ ∀ β ∈ l, Has s' K β := by
    intro K hK l; induction l with
    | nil => exact fun s hs _ => ⟨s, hs, hrefl s, by simp, fun _ h => by cases h⟩
    | cons β l ih =>
        intro s hs hprev; obtain ⟨s1, hs1, he1, hsz1, hh1⟩ := ih s hs hprev
        obtain ⟨s2, hs2, he2, hsz2, hh2⟩ := hstep s1 K β hK hs1 fun k' hk' β' => hmono k' β' he1 (hprev k' hk' β')
        refine ⟨s2, hs2, htrans he1 he2, by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, fun β' hβ' => ?_⟩
        rcases List.mem_cons.mp hβ' with rfl | h
        · exact hh2
        · exact hmono K β' he2 (hh1 β' h)
  have outer : ∀ K, K ≤ S → ∃ s, Inv s ∧ Ext s₀ s ∧ size s ≤ size s₀ + K * (Q * c) ∧ ∀ k < K, ∀ β, Has s k β := by
    intro K; induction K with
    | zero => exact fun _ => ⟨s₀, h₀, hrefl s₀, by simp, fun k hk => by omega⟩
    | succ K ih =>
        intro hK; obtain ⟨s1, hs1, he1, hsz1, hh1⟩ := ih (by omega)
        obtain ⟨s2, hs2, he2, hsz2, hh2⟩ := inner K (by omega) (enum K) s1 hs1 hh1
        have hq := Nat.mul_le_mul_right c (henum K (by omega))
        refine ⟨s2, hs2, htrans he1 he2, by rw [Nat.add_mul, Nat.one_mul]; omega, fun k hk β => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
        · exact hmono k β he2 (hh1 k h β)
        · exact hcomp s2 k β (by omega) hh2
  exact outer S (Nat.le_refl S)

/-- Clause derived at step `k` of a `DAGResStep` list (`[]` when `k` is out of range). -/
def stepClause {N : Nat} (steps : List (DAGResStep N)) (k : Nat) : Clause N := (steps.map DAGResStep.clause).getD k []

/-- Step-indexed validity of a `DAGResProof`, phrased through `stepClause`: step `k` is an axiom of `F`, a weakening
of an earlier step, or a resolvent of two earlier steps. -/
theorem dagResProof_step_spec {N : Nat} {F : CNF N} (π : DAGResProof F) (k : Nat) (hk : k < π.steps.length) :
    match π.steps[k]'hk with
    | .axiomClause c => c ∈ F
    | .weaken idx c => idx < k ∧ ∀ l ∈ stepClause π.steps idx, l ∈ c
    | .resolve v iL iR c => iL < k ∧ iR < k ∧ ⟨v, true⟩ ∈ stepClause π.steps iL ∧
        ⟨v, false⟩ ∈ stepClause π.steps iR ∧ (∀ l ∈ stepClause π.steps iL, l = ⟨v, true⟩ ∨ l ∈ c) ∧
        (∀ l ∈ stepClause π.steps iR, l = ⟨v, false⟩ ∨ l ∈ c) := by
  have hval : ∀ (ss : List (DAGResStep N)) (prev : List (Clause N)) (k : Nat) (hk : k < ss.length),
      dagStepsValid F prev ss = true →
      (ss[k]'hk).isValid F (prev ++ (ss.take k).map DAGResStep.clause) = true := by
    intro ss; induction ss with
    | nil => intro _ k hk; simp at hk
    | cons s ss ih =>
      intro prev k hk hv; simp only [dagStepsValid, Bool.and_eq_true] at hv; cases k with
      | zero => simpa using hv.1
      | succ k' =>
        simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using
          ih (prev ++ [s.clause]) k' (by simp at hk; omega) hv.2
  have hv := hval π.steps [] k hk π.valid; rw [List.nil_append] at hv
  have hprev : ∀ (i : Nat) (c₀ : Clause N), getElem? ((π.steps.take k).map DAGResStep.clause) i = some c₀ →
      i < k ∧ stepClause π.steps i = c₀ := fun i c₀ h => by
    rw [List.getElem?_map, List.getElem?_take] at h; by_cases hik : i < k
    · rw [ite_eq_left hik] at h; refine ⟨hik, ?_⟩; have hi : i < π.steps.length := by omega
      rw [List.getElem?_eq_getElem hi] at h; simp only [Option.map_some, Option.some.injEq] at h
      simp [stepClause, hi, h]
    · rw [ite_eq_right hik] at h; cases h
  cases hs : π.steps[k]'hk with
  | axiomClause c => rw [hs] at hv; exact of_decide_eq_true hv
  | weaken idx c =>
      rw [hs] at hv; dsimp only [DAGResStep.isValid] at hv
      cases hg : getElem? ((π.steps.take k).map DAGResStep.clause) idx with
      | none => rw [hg] at hv; cases hv
      | some c₀ =>
          rw [hg] at hv; obtain ⟨hlt, hc₀⟩ := hprev idx c₀ hg
          exact ⟨hlt, fun l hl => of_decide_eq_true (List.all_eq_true.mp hv l (hc₀ ▸ hl))⟩
  | resolve v iL iR c =>
      rw [hs] at hv; dsimp only [DAGResStep.isValid] at hv
      cases hgL : getElem? ((π.steps.take k).map DAGResStep.clause) iL with
      | none => rw [hgL] at hv; cases hv
      | some cL =>
          cases hgR : getElem? ((π.steps.take k).map DAGResStep.clause) iR with
          | none => rw [hgL, hgR] at hv; cases hv
          | some cR =>
              rw [hgL, hgR] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
              obtain ⟨hltL, hcL⟩ := hprev iL cL hgL; obtain ⟨hltR, hcR⟩ := hprev iR cR hgR
              exact ⟨hltL, hltR, hcL ▸ hv.1.1.1, hcR ▸ hv.1.1.2, fun l hl => hv.1.2 l (hcL ▸ hl),
                fun l hl => hv.2 l (hcR ▸ hl)⟩
-- `dagResProof_step_spec` as a three-way case split on `stepClause`.
private theorem step_cases {N : Nat} {F : CNF N} (π : DAGResProof F) (k : Nat) (hk : k < π.steps.length) :
    stepClause π.steps k ∈ F ∨
    (∃ idx < k, ∀ l ∈ stepClause π.steps idx, l ∈ stepClause π.steps k) ∨
    (∃ (v : Fin N) (iL iR : Nat), iL < k ∧ iR < k ∧ ⟨v, true⟩ ∈ stepClause π.steps iL ∧
      ⟨v, false⟩ ∈ stepClause π.steps iR ∧
      (∀ l ∈ stepClause π.steps iL, l = ⟨v, true⟩ ∨ l ∈ stepClause π.steps k) ∧
      (∀ l ∈ stepClause π.steps iR, l = ⟨v, false⟩ ∨ l ∈ stepClause π.steps k)) := by
  have h := dagResProof_step_spec π k hk
  rw [show stepClause π.steps k = (π.steps[k]'hk).clause by simp [stepClause, hk]]; cases hs : π.steps[k]'hk with
  | axiomClause c => rw [hs] at h; exact Or.inl h
  | weaken idx c => rw [hs] at h; exact Or.inr (Or.inl ⟨idx, h.1, h.2⟩)
  | resolve v iL iR c => rw [hs] at h; exact Or.inr (Or.inr ⟨v, iL, iR, h⟩)
private theorem stepClause_enum_le {N m : Nat} {F : CNF N} (hm : 0 < m) (π₀ : DAGResProof F) (k : Nat)
    (hk : k < π₀.steps.length) : (allXOn hm (clauseVarList (stepClause π₀.steps k))).length ≤ m ^ π₀.width :=
  Nat.le_trans (allXOn_length_le hm _) (Nat.pow_le_pow_right hm (Nat.le_trans
    (clauseVarList_length_le_clauseWidth _) (by
      rw [show stepClause π₀.steps k = (π₀.steps[k]'hk).clause by simp [stepClause, hk]]
      exact clauseWidth_le_dagStepsWidth (List.getElem_mem hk))))
private theorem stepClause_last {N : Nat} {F : CNF N} (π₀ : DAGResProof F) :
    stepClause π₀.steps (π₀.steps.length - 1) = [] := by
  have h : π₀.steps.length - 1 < π₀.steps.length := Nat.sub_lt (List.length_pos_of_ne_nil π₀.nonempty) Nat.one_pos
  rw [show stepClause π₀.steps _ = (π₀.steps[π₀.steps.length - 1]'h).clause by simp [stepClause, h], ← π₀.last_nil,
    List.getLast_eq_getElem]
private theorem clause_eval_congr {N : Nat} (c : Clause N) {a a' : Assignment N}
    (h : ∀ l ∈ c, a l.var = a' l.var) : c.eval a = c.eval a' := by
  induction c with
  | nil => rfl
  | cons l c ih =>
      simp only [Clause.eval_cons, Lit.eval, h l List.mem_cons_self,
        ih fun l' hl' => h l' (List.mem_cons_of_mem l hl')]
private theorem mem_clauseVarList_iff' {N : Nat} {c : Clause N} {v : Fin N} :
    v ∈ clauseVarList c ↔ ∃ l ∈ c, l.var = v := (mem_dedupList _ _).trans List.mem_map
-- Input coordinate `(c, β|vars(c))` of the lifted function: `1` on agreeing Alice inputs, `c(Ind(β, y))` on Bob's.
private theorem exists_liftedCoord {N m : Nat} (F : CNF N) {c : Clause N} (hc : c ∈ F) (β : XDom N m) :
    ∃ q : Fin (liftedInputLen F m),
      (∀ x : XDom N m, (∀ v ∈ clauseVarList c, x v = β v) → aliceEnc F m x q = true) ∧
      (∀ y : YDom N m, bobEnc F m y q = c.eval (indAssign β y)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc; let vs := clauseVarList (F[i]'hi)
  let β' : Fin vs.length → Fin m := fun j => β (vs[j.val]'j.isLt)
  have hmem : (⟨⟨i, hi⟩, β'⟩ : LiftedCoord F m) ∈ liftedCoordList F m :=
    List.mem_flatMap.mpr ⟨⟨i, hi⟩, List.mem_finRange _, List.mem_map.mpr ⟨β', mem_allXDom β', rfl⟩⟩
  obtain ⟨qIdx, hqLt, hqEq⟩ := List.mem_iff_getElem.mp hmem
  have hget_q : getLiftedCoord F m ⟨qIdx, hqLt⟩ = ⟨⟨i, hi⟩, β'⟩ := by dsimp only [getLiftedCoord]; simpa using hqEq
  have hA : ∀ x : XDom N m, (∀ v ∈ clauseVarList (F[i]'hi), x v = β v) →
      aliceEnc F m x ⟨qIdx, hqLt⟩ = true := fun x hx => by
    let check : LiftedCoord F m → Bool := fun p =>
      let vs := clauseVarList (F[p.1.val]'p.1.isLt)
      (List.finRange vs.length).all fun j => x (vs[j.val]'j.isLt) == p.2 j
    change check (getLiftedCoord F m ⟨qIdx, hqLt⟩) = true; rw [hget_q]; exact List.all_eq_true.mpr fun j _ => by
      show (x _ == β _) = true; rw [hx _ (List.getElem_mem j.isLt)]; exact beq_self_eq_true _
  refine ⟨⟨qIdx, hqLt⟩, hA, fun y => ?_⟩
  have hev := bobEnc_eq_eval_of_aliceEnc F β y ⟨qIdx, hqLt⟩ (hA β fun _ _ => rfl); dsimp only at hev
  have hF : F[(getLiftedCoord F m ⟨qIdx, hqLt⟩).1.val]'(getLiftedCoord F m ⟨qIdx, hqLt⟩).1.isLt = F[i]'hi := by
    have h1 : (getLiftedCoord F m ⟨qIdx, hqLt⟩).1 = ⟨i, hi⟩ := (by rw [hget_q]); simp [h1]
  rw [hev, hF]
-- Topological well-formedness of a gate list (every gate reads only earlier gates).
private def MonoInv {n : Nat} (gs : List (MonoGate n)) : Prop := ∀ i (hi : i < gs.length), (gs[i]'hi).valid i = true
private theorem monoInv_snoc {n : Nat} {gs : List (MonoGate n)} {g : MonoGate n}
    (h : MonoInv gs) (hg : g.valid gs.length = true) : MonoInv (gs ++ [g]) := fun i hi => by
  rcases Nat.lt_or_ge i gs.length with h1 | h1
  · rw [List.getElem_append_left h1]; exact h i h1
  · have h2 : i = gs.length := by rw [List.length_append, List.length_singleton] at hi; omega
    subst h2; simpa using hg
-- OR-of-ANDs gadget: `≤ 2` gates per index `j` computing `⋁ j, (wL j ∧ wR j)`, with one-sided semantics.
private theorem mono_orAnd_build {n : Nat} {X Y ι : Type} (zA : X → Assignment n) (zB : Y → Assignment n)
    (PA : ι → X → Prop) (QB : Y → Prop) :
    ∀ (js : List ι) (gs : List (MonoGate n)), MonoInv gs →
      (∀ j ∈ js, ∃ wL wR : MonoWire n, wL.valid gs.length = true ∧ wR.valid gs.length = true ∧
        (∀ x, PA j x → wL.eval (zA x) (evalMonoGates (zA x) gs []) = true ∧
          wR.eval (zA x) (evalMonoGates (zA x) gs []) = true) ∧
        (∀ y, wL.eval (zB y) (evalMonoGates (zB y) gs []) = true →
          wR.eval (zB y) (evalMonoGates (zB y) gs []) = true → QB y)) →
      ∃ (e : List (MonoGate n)) (w : MonoWire n), MonoInv (gs ++ e) ∧
        e.length ≤ 2 * js.length ∧ w.valid (gs ++ e).length = true ∧
        (∀ x, (∃ j ∈ js, PA j x) → w.eval (zA x) (evalMonoGates (zA x) (gs ++ e) []) = true) ∧
        (∀ y, w.eval (zB y) (evalMonoGates (zB y) (gs ++ e) []) = true → QB y)
  | [], gs, hgs, _ => ⟨[], .const false, by rw [List.append_nil]; exact hgs, Nat.le_refl _, rfl,
      fun _ h => (by obtain ⟨_, hj, _⟩ := h; cases hj), fun _ h => (by cases h)⟩
  | j :: js, gs, hgs, hw => by
      obtain ⟨e, w', hinv, hlen, hw'v, hA', hB'⟩ :=
        mono_orAnd_build zA zB PA QB js gs hgs fun j' hj' => hw j' (List.mem_cons_of_mem j hj')
      obtain ⟨wL, wR, hLv, hRv, hA, hB⟩ := hw j List.mem_cons_self
      have hle : gs.length ≤ (gs ++ e).length := by rw [List.length_append]; omega
      have hinv1 := monoInv_snoc (g := .and wL wR) hinv (by
        simp only [MonoGate.valid, Bool.and_eq_true]
        exact ⟨MonoWire.valid_mono hle hLv, MonoWire.valid_mono hle hRv⟩)
      have hinv2 := monoInv_snoc (g := .or (.gate (gs ++ e).length) w') hinv1 (by
        simp only [MonoGate.valid, MonoWire.valid, Bool.and_eq_true, decide_eq_true_eq, List.length_append,
          List.length_singleton]
        exact ⟨by omega, MonoWire.valid_mono (by rw [List.length_append]; omega) hw'v⟩)
      have hev : ∀ z : Assignment n, (MonoWire.gate ((gs ++ e) ++ [MonoGate.and wL wR]).length).eval z
          (evalMonoGates z (((gs ++ e) ++ [MonoGate.and wL wR]) ++ [MonoGate.or (.gate (gs ++ e).length) w']) []) =
          ((wL.eval z (evalMonoGates z gs []) && wR.eval z (evalMonoGates z gs [])) ||
            w'.eval z (evalMonoGates z (gs ++ e) [])) := fun z => by
        show (evalMonoGates z _ []).getD _ false = _; rw [evalMonoGates_snoc_getD]
        show ((evalMonoGates z ((gs ++ e) ++ [MonoGate.and wL wR]) []).getD (gs ++ e).length false ||
          w'.eval z (evalMonoGates z ((gs ++ e) ++ [MonoGate.and wL wR]) [])) = _
        rw [evalMonoGates_snoc_getD, MonoWire.eval_append z (gs ++ e) [MonoGate.and wL wR] hw'v]
        show ((wL.eval z (evalMonoGates z (gs ++ e) []) && wR.eval z (evalMonoGates z (gs ++ e) [])) || _) = _
        rw [MonoWire.eval_append z gs e hLv, MonoWire.eval_append z gs e hRv]
      refine ⟨e ++ [.and wL wR, .or (.gate (gs ++ e).length) w'],
        .gate ((gs ++ e) ++ [MonoGate.and wL wR]).length, ?_, ?_, ?_, fun x hx => ?_, fun y hy => ?_⟩
      · have heq : gs ++ (e ++ [MonoGate.and wL wR, MonoGate.or (.gate (gs ++ e).length) w']) =
            ((gs ++ e) ++ [MonoGate.and wL wR]) ++ [MonoGate.or (.gate (gs ++ e).length) w'] := by simp
        rw [heq]; exact hinv2
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [MonoWire.valid, List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]; omega
      · have heq : gs ++ (e ++ [MonoGate.and wL wR, MonoGate.or (.gate (gs ++ e).length) w']) =
            ((gs ++ e) ++ [MonoGate.and wL wR]) ++ [MonoGate.or (.gate (gs ++ e).length) w'] := by simp
        rw [heq, hev]; obtain ⟨j', hj', hP⟩ := hx; rcases List.mem_cons.mp hj' with rfl | hj''
        · rw [(hA x hP).1, (hA x hP).2]; rfl
        · rw [hA' x ⟨j', hj'', hP⟩]; exact Bool.or_true _
      · have heq : gs ++ (e ++ [MonoGate.and wL wR, MonoGate.or (.gate (gs ++ e).length) w']) =
            ((gs ++ e) ++ [MonoGate.and wL wR]) ++ [MonoGate.or (.gate (gs ++ e).length) w'] := by simp
        rw [heq, hev] at hy; rcases Bool.or_eq_true_iff.mp hy with h | h
        · exact hB y (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2
        · exact hB' y h

/-- **Direct monotone compiler `C₀` (`[GMRS25-0BB]`, replacing the black-box `Theorem 21` upper bound).** Any
`π₀ : DAGResProof F` compiles bottom-up, over step indices `k` and pointer assignments `β` on the variables of the
`k`-th clause, into a well-formed `MonotoneCircuit` on the `liftedInputLen F m` lifted inputs of size
`≤ 2 * π₀.size * m ^ (π₀.width + 1)` (`≤ 2 * m` gates per entry `(k, β)`: an OR over the `m` pointer values of the
resolved variable of two-input ANDs) that accepts every `aliceEnc F m x` and rejects every `bobEnc F m y`. -/
theorem exists_resProof_monotoneCircuit {N m : Nat} {F : CNF N} (hm : 1 ≤ m) (π₀ : DAGResProof F) :
    ∃ C₀ : MonotoneCircuit (liftedInputLen F m), C₀.WellFormed ∧
      C₀.size ≤ 2 * π₀.size * m ^ (π₀.width + 1) ∧
      (∀ x : XDom N m, C₀.eval (aliceEnc F m x) = true) ∧ (∀ y : YDom N m, C₀.eval (bobEnc F m y) = false) := by
  let cl := stepClause π₀.steps; let Has : List (MonoGate (liftedInputLen F m)) → Nat → XDom N m → Prop := fun gs k β =>
    ∃ w : MonoWire (liftedInputLen F m), w.valid gs.length = true ∧
      (∀ x : XDom N m, (∀ v ∈ clauseVarList (cl k), x v = β v) →
        w.eval (aliceEnc F m x) (evalMonoGates (aliceEnc F m x) gs []) = true) ∧
      (∀ y : YDom N m, w.eval (bobEnc F m y) (evalMonoGates (bobEnc F m y) gs []) = true →
        (cl k).eval (indAssign β y) = true)
  have hmono : ∀ {gs gs' : List (MonoGate (liftedInputLen F m))} (k : Nat) (β : XDom N m),
      (∃ e, gs' = gs ++ e) → Has gs k β → Has gs' k β := by
    rintro gs _ k β ⟨e, rfl⟩ ⟨w, hv, hA, hB⟩
    refine ⟨w, MonoWire.valid_mono (by rw [List.length_append]; omega) hv, fun x hx => ?_, fun y hy => ?_⟩
    · rw [MonoWire.eval_append _ gs e hv]; exact hA x hx
    · rw [MonoWire.eval_append _ gs e hv] at hy; exact hB y hy
  have hvars : ∀ {c c' : Clause N} {v' : Fin N}, (∀ l ∈ c, l.var = v' ∨ l ∈ c') →
      ∀ u ∈ clauseVarList c, u ≠ v' → u ∈ clauseVarList c' := fun h u hu hne => by
    obtain ⟨l, hl, rfl⟩ := mem_clauseVarList_iff'.mp hu
    exact (h l hl).elim (fun h' => absurd h' hne) mem_clauseVarList_of_mem
  obtain ⟨gs, hinv, _, hsz, hall⟩ := table_build MonoInv (fun gs gs' => ∃ e, gs' = gs ++ e) List.length Has
    (fun k => allXOn hm (clauseVarList (cl k))) π₀.steps.length (m ^ π₀.width) (2 * m)
    (fun gs => ⟨[], (List.append_nil gs).symm⟩)
    (fun ⟨e1, h1⟩ ⟨e2, h2⟩ => ⟨e1 ++ e2, by rw [h2, h1, List.append_assoc]⟩) hmono (stepClause_enum_le hm π₀)
    (fun gs k β _ hE => by
      obtain ⟨β', hβ', hag⟩ := exists_mem_allXOn_agree hm _ (clauseVarList_nodup (cl k)) β
      obtain ⟨w, hv, hA, hB⟩ := hE β' hβ'
      exact ⟨w, hv, fun x hx => hA x fun v hv' => (hx v hv').trans (hag v hv').symm, fun y hy =>
        (clause_eval_congr (cl k) fun l hl => by
          show y l.var (β l.var) = y l.var (β' l.var)
          rw [hag l.var (mem_clauseVarList_of_mem hl)]).trans (hB y hy)⟩)
    (fun gs k β hk hgs hprev => by
      rcases step_cases π₀ k hk with hax | ⟨idx, hidx, hsub⟩ | ⟨v, iL, iR, hiL, hiR, _, _, hsL, hsR⟩
      · obtain ⟨q, hqA, hqB⟩ := exists_liftedCoord F hax β
        exact ⟨gs, hgs, ⟨[], (List.append_nil gs).symm⟩, Nat.le_add_right _ _, .var q, rfl, hqA,
          fun y hy => (hqB y).symm.trans hy⟩
      · obtain ⟨w, hv, hA, hB⟩ := hprev idx hidx β
        refine ⟨gs, hgs, ⟨[], (List.append_nil gs).symm⟩, Nat.le_add_right _ _, w, hv, fun x hx => hA x fun u hu => ?_,
          fun y hy => ?_⟩
        · obtain ⟨l, hl, rfl⟩ := mem_clauseVarList_iff'.mp hu; exact hx _ (mem_clauseVarList_of_mem (hsub l hl))
        · obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ _).mp (hB y hy)
          exact (Clause.eval_eq_true_iff _ _).mpr ⟨l, hsub l hl, hle⟩
      · let js : List (Fin m) := if v ∈ clauseVarList (cl k) then [β v] else List.finRange m
        have hjs : ∀ j ∈ js, ∀ u ∈ clauseVarList (cl k), (if u = v then j else β u) = β u := fun j hj u hu => by
          by_cases huv : u = v
          · have hv : v ∈ clauseVarList (cl k) := huv ▸ hu; simp only [js, hv, ↓reduceIte, List.mem_singleton] at hj
            rw [ite_eq_left huv, hj, huv]
          · exact ite_eq_right huv
        have hjlen : js.length ≤ m := by
          by_cases hv : v ∈ clauseVarList (cl k)
          · simp only [js, hv, ↓reduceIte, List.length_singleton]; exact hm
          · simp only [js, hv, ↓reduceIte, List.length_finRange]; exact Nat.le_refl m
        have hside : ∀ {i : Nat} {sg : Bool}, (∀ l ∈ cl i, l = ⟨v, sg⟩ ∨ l ∈ cl k) → ∀ (j : Fin m) (x : XDom N m),
            (∀ u ∈ clauseVarList (cl k), x u = β u) → x v = j →
            ∀ u ∈ clauseVarList (cl i), x u = if u = v then j else β u := fun hs j x hx hxv u hu => by
          by_cases huv : u = v
          · rw [ite_eq_left huv, huv]; exact hxv
          · rw [ite_eq_right huv]
            exact hx u (hvars (v' := v) (fun l hl => (hs l hl).elim (fun h => Or.inl (by rw [h])) Or.inr) u hu huv)
        obtain ⟨e, w, hinv', hlen, hwv, hA, hB⟩ := mono_orAnd_build (aliceEnc F m) (bobEnc F m)
          (fun (j : Fin m) (x : XDom N m) => (∀ u ∈ clauseVarList (cl k), x u = β u) ∧ x v = j)
          (fun y => (cl k).eval (indAssign β y) = true) js gs hgs (fun j hj => by
            obtain ⟨wL, hLv, hLA, hLB⟩ := hprev iL hiL (fun u => if u = v then j else β u)
            obtain ⟨wR, hRv, hRA, hRB⟩ := hprev iR hiR (fun u => if u = v then j else β u)
            refine ⟨wL, wR, hLv, hRv, fun x hx => ⟨hLA x (hside hsL j x hx.1 hx.2), hRA x (hside hsR j x hx.1 hx.2)⟩,
              fun y hyL hyR => ?_⟩
            refine (clause_eval_congr (cl k) (a' := indAssign (fun u => if u = v then j else β u) y) fun l hl => by
              show y l.var (β l.var) = y l.var (if l.var = v then j else β l.var)
              rw [hjs j hj l.var (mem_clauseVarList_of_mem hl)]).trans ?_
            obtain ⟨lL, hlL, heL⟩ := (Clause.eval_eq_true_iff _ _).mp (hLB y hyL)
            obtain ⟨lR, hlR, heR⟩ := (Clause.eval_eq_true_iff _ _).mp (hRB y hyR); rcases hsL lL hlL with rfl | h
            · rcases hsR lR hlR with rfl | h'
              · simp only [Lit.eval] at heL heR; rw [eq_of_beq heL] at heR; cases heR
              · exact (Clause.eval_eq_true_iff _ _).mpr ⟨lR, h', heR⟩
            · exact (Clause.eval_eq_true_iff _ _).mpr ⟨lL, h, heL⟩)
        refine ⟨gs ++ e, hinv', ⟨e, rfl⟩, (by rw [List.length_append]; omega), w, hwv,
          fun x hx => hA x ⟨x v, ?_, hx, rfl⟩, hB⟩
        by_cases hv : v ∈ clauseVarList (cl k)
        · simp only [js, hv, ↓reduceIte, List.mem_singleton]; exact hx v hv
        · simp only [js, hv, ↓reduceIte]; exact List.mem_finRange _)
    [] (fun i hi => absurd hi (Nat.not_lt_zero i))
  have hSpos : 0 < π₀.steps.length := List.length_pos_of_ne_nil π₀.nonempty
  obtain ⟨w, hwv, hA, hB⟩ := hall (π₀.steps.length - 1) (by omega) (fun _ => ⟨0, hm⟩)
  rw [show cl (π₀.steps.length - 1) = [] from stepClause_last π₀] at hA hB
  refine ⟨⟨gs, w⟩, ⟨hwv, hinv⟩, ?_, fun x => hA x (fun v hv => by cases hv), fun y => ?_⟩
  · refine Nat.le_trans hsz (Nat.le_of_eq ?_)
    show 0 + π₀.steps.length * (m ^ π₀.width * (2 * m)) = 2 * π₀.steps.length * m ^ (π₀.width + 1)
    rw [Nat.pow_succ]; ring
  · cases h : MonotoneCircuit.eval ⟨gs, w⟩ (bobEnc F m y) with
    | false => rfl
    | true => exact absurd (hB y h) (by simp)

/-- The monotone circuit `C₀` of `exists_resProof_monotoneCircuit`, fixed once and for all by `Classical.choose`
(a noncomputable selection from that explicit bottom-up existence proof); `GMRS25` Theorem 1 takes `f := C₀.eval`. -/
noncomputable def resProofToMonotoneCircuit {N m : Nat} {F : CNF N} (hm : 1 ≤ m) (π₀ : DAGResProof F) :
    MonotoneCircuit (liftedInputLen F m) := Classical.choose (exists_resProof_monotoneCircuit hm π₀)

/-- Specification of `resProofToMonotoneCircuit`: well-formed, of size `≤ 2 * π₀.size * m ^ (π₀.width + 1)`, accepting
every `aliceEnc F m x` and rejecting every `bobEnc F m y`. -/
theorem resProofToMonotoneCircuit_spec {N m : Nat} {F : CNF N} (hm : 1 ≤ m) (π₀ : DAGResProof F) :
    (resProofToMonotoneCircuit hm π₀).WellFormed ∧
    (resProofToMonotoneCircuit hm π₀).size ≤ 2 * π₀.size * m ^ (π₀.width + 1) ∧
    (∀ x : XDom N m, (resProofToMonotoneCircuit hm π₀).eval (aliceEnc F m x) = true) ∧
    (∀ y : YDom N m, (resProofToMonotoneCircuit hm π₀).eval (bobEnc F m y) = false) :=
  Classical.choose_spec (exists_resProof_monotoneCircuit hm π₀)
private theorem indPair_lt {N t : Nat} (v : Fin N) (j : Fin t) : v.val * t + j.val < N * t :=
  calc v.val * t + j.val < v.val * t + t := Nat.add_lt_add_left j.isLt _
    _ = (v.val + 1) * t := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ N * t := Nat.mul_le_mul_right _ v.isLt

/-- Pointer variable `x_{v,j}` ("Alice's pointer for `v` is `j`") of the composed formula `F ∘ Ind_t^N`. -/
def indXVar {N t : Nat} (v : Fin N) (j : Fin t) : Fin (2 * (N * t)) :=
  ⟨v.val * t + j.val, by have := indPair_lt v j; omega⟩

/-- Truth-table variable `y_{v,j}` ("Bob's `j`-th bit for `v`") of the composed formula `F ∘ Ind_t^N`. -/
def indYVar {N t : Nat} (v : Fin N) (j : Fin t) : Fin (2 * (N * t)) :=
  ⟨N * t + (v.val * t + j.val), by have := indPair_lt v j; omega⟩

/-- Lifted clause `L(c, β) = ⋁_{v ∈ vars(c)} ¬x_{v,β v} ∨ ⋁_{l ∈ c} y_{l.var,β l.var}^{l.sign}`: the substitution
instance of `c` under `z_v ↦ Ind_t(x_v, y_v)` for the pointer values `β`. -/
def indLiftClause {N t : Nat} (c : Clause N) (β : XDom N t) : Clause (2 * (N * t)) :=
  (clauseVarList c).map (fun v => ⟨indXVar v (β v), false⟩) ++ c.map (fun l => ⟨indYVar l.var (β l.var), l.sign⟩)

/-- The composed formula `F ∘ Ind_t^N` (`GMRS25` §5): one pointer-totality clause `⋁_j x_{v,j}` per variable `v` of
`F`, and the lifted clauses `indLiftClause c β` for every `c ∈ F` and pointer assignment `β` on `vars(c)`. -/
def composedIndCNF {N : Nat} (F : CNF N) (t : Nat) (ht : 0 < t) : CNF (2 * (N * t)) :=
  ((List.finRange N).map fun v => (List.finRange t).map fun j => ⟨indXVar v j, true⟩) ++
    F.flatMap fun c => (allXOn ht (clauseVarList c)).map (indLiftClause c)
private theorem indLiftClause_congr {N t : Nat} (c : Clause N) {β β' : XDom N t}
    (h : ∀ v ∈ clauseVarList c, β v = β' v) : indLiftClause c β = indLiftClause c β' := by
  dsimp only [indLiftClause]; congr 1
  · exact List.map_congr_left fun v hv => by rw [h v hv]
  · exact List.map_congr_left fun l hl => by rw [h l.var (mem_clauseVarList_of_mem hl)]
private theorem sder_push {K : Nat} {G : CNF K} (b : DAGResBuilder G) (s : DAGResStep K)
    (hval : s.isValid G b.clauses = true) :
    ∃ b' : DAGResBuilder G, (∀ c ∈ b.clauses, c ∈ b'.clauses) ∧ b'.steps.length ≤ b.steps.length + 1 ∧
      s.clause ∈ b'.clauses := by
  obtain ⟨⟨b', idx⟩, heq, _, hmono, hget⟩ := b.push s hval
  refine ⟨b', fun c hc => ?_, by rw [heq, List.length_append, List.length_singleton], List.mem_of_getElem? hget⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc; exact List.mem_of_getElem? (hmono i c hi)
private theorem sder_resolve {K : Nat} {G : CNF K} (b : DAGResBuilder G) (v : Fin K) {cL cR c : Clause K}
    (hL : cL ∈ b.clauses) (hR : cR ∈ b.clauses) (hpos : ⟨v, true⟩ ∈ cL) (hneg : ⟨v, false⟩ ∈ cR)
    (hsL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c) (hsR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c) :
    ∃ b' : DAGResBuilder G, (∀ c' ∈ b.clauses, c' ∈ b'.clauses) ∧ b'.steps.length ≤ b.steps.length + 1 ∧
      c ∈ b'.clauses := by
  obtain ⟨iL, hiL⟩ := List.getElem?_of_mem hL; obtain ⟨iR, hiR⟩ := List.getElem?_of_mem hR
  exact sder_push b (.resolve v iL iR c) (by
    dsimp only [DAGResStep.isValid]; rw [hiL, hiR]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨hpos, hneg⟩, hsL⟩, hsR⟩)

/-- **`Claim 20` (`GMRS25` §5, `[GMRS25-0BB]`): composed Resolution compiler.** Any `π₀ : DAGResProof F` of size `s`
and width `w` compiles into a `DAGResProof` of `F ∘ Ind_t^N` of size `≤ s * (t ^ w * (2 * t + 2)) + 1 = s * t^{O(w)}`:
every lifted clause `indLiftClause c_k β` is derived once, a resolution on `v ∉ vars(c_k)` being simulated by `t`
resolutions on `y_{v,j}` followed by `t` resolutions of the pointer-totality clause of `v` on `x_{v,j}`. -/
theorem resProof_to_composedIndCNF {N t : Nat} {F : CNF N} (ht : 0 < t) (π₀ : DAGResProof F) :
    ∃ π : DAGResProof (composedIndCNF F t ht), π.size ≤ π₀.size * (t ^ π₀.width * (2 * t + 2)) + 1 := by
  let cl := stepClause π₀.steps; let G := composedIndCNF F t ht
  have hvmem : ∀ {c c' : Clause N} {v' : Fin N}, (∀ l ∈ c, l.var = v' ∨ l ∈ c') →
      ∀ u ∈ clauseVarList c, u = v' ∨ u ∈ clauseVarList c' := fun h u hu => by
    obtain ⟨l, hl, rfl⟩ := mem_clauseVarList_iff'.mp hu
    exact (h l hl).elim Or.inl fun h' => Or.inr (mem_clauseVarList_of_mem h')
  obtain ⟨b, _, _, hsz, hall⟩ := table_build (fun _ : DAGResBuilder G => True)
    (fun b b' => ∀ c ∈ b.clauses, c ∈ b'.clauses) (fun b => b.steps.length)
    (fun b k (β : XDom N t) => indLiftClause (cl k) β ∈ b.clauses)
    (fun k => allXOn ht (clauseVarList (cl k))) π₀.steps.length (t ^ π₀.width) (2 * t + 2)
    (fun _ _ h => h) (fun h1 h2 c hc => h2 c (h1 c hc)) (fun _ _ h hc => h _ hc) (stepClause_enum_le ht π₀)
    (fun b k β _ hE => by
      obtain ⟨β', hβ', hag⟩ := exists_mem_allXOn_agree ht _ (clauseVarList_nodup (cl k)) β
      rw [← indLiftClause_congr (cl k) hag]; exact hE β' hβ')
    (fun b k β hk _ hprev => by
      rcases step_cases π₀ k hk with hax | ⟨idx, hidx, hsub⟩ | ⟨v, iL, iR, hiL, hiR, hvL, hvR, hsL, hsR⟩
      · obtain ⟨β', hβ', hag⟩ := exists_mem_allXOn_agree ht _ (clauseVarList_nodup (cl k)) β
        obtain ⟨b', h1, h2, h3⟩ := sder_push b (.axiomClause (indLiftClause (cl k) β)) (decide_eq_true (by
          rw [← indLiftClause_congr (cl k) hag]
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨cl k, hax, List.mem_map.mpr ⟨β', hβ', rfl⟩⟩)))
        exact ⟨b', trivial, h1, by omega, h3⟩
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem (hprev idx hidx β)
        obtain ⟨b', h1, h2, h3⟩ := sder_push b (.weaken i (indLiftClause (cl k) β)) (by
          dsimp only [DAGResStep.isValid]; rw [hi]; refine List.all_eq_true.mpr fun l hl => decide_eq_true ?_
          rcases List.mem_append.mp hl with h | h
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
            exact List.mem_append_left _ (List.mem_map.mpr ⟨u, (hvmem (v' := u) (fun l' hl' => Or.inr (hsub l' hl'))
              u hu).elim (fun _ => by
                obtain ⟨l', hl', rfl⟩ := mem_clauseVarList_iff'.mp hu
                exact mem_clauseVarList_of_mem (hsub l' hl')) id, rfl⟩)
          · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp h
            exact List.mem_append_right _ (List.mem_map.mpr ⟨l', hsub l' hl', rfl⟩))
        exact ⟨b', trivial, h1, by omega, h3⟩
      · -- Shared containment: a premise `L(c_i, β_j)` lies inside `{y_{v,j}^{sg}} ∪ {¬x_{v,j}} ∪ L(c_k, β)`.
        have hprem : ∀ {i : Nat} {sg : Bool} (j : Fin t), (∀ l ∈ cl i, l = ⟨v, sg⟩ ∨ l ∈ cl k) →
            (∀ u ∈ clauseVarList (cl k), (if u = v then j else β u) = β u) →
            ∀ l ∈ indLiftClause (cl i) (fun u => if u = v then j else β u), l = ⟨indYVar v j, sg⟩ ∨
              l = ⟨indXVar v j, false⟩ ∨ l ∈ indLiftClause (cl k) β := fun {i sg} j hs hβ l hl => by
          rcases List.mem_append.mp hl with h | h
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
            rcases hvmem (v' := v) (fun l' hl' => (hs l' hl').elim (fun h' => Or.inl (by rw [h'])) Or.inr) u hu
              with rfl | hu'
            · exact Or.inr (Or.inl (by simp))
            · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu', by simp only [hβ u hu']⟩)))
          · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp h; rcases hs l' hl' with rfl | h'
            · exact Or.inl (by simp)
            · exact Or.inr (Or.inr (List.mem_append_right _ (List.mem_map.mpr
                ⟨l', h', by simp only [hβ l'.var (mem_clauseVarList_of_mem h')]⟩)))
        have hpm : ∀ {i : Nat} {sg : Bool} (j : Fin t), (⟨v, sg⟩ : Lit N) ∈ cl i →
            (⟨indYVar v j, sg⟩ : Lit (2 * (N * t))) ∈ indLiftClause (cl i) (fun u => if u = v then j else β u) :=
          fun {i sg} j h => List.mem_append_right _ (List.mem_map.mpr ⟨⟨v, sg⟩, h, by simp⟩)
        by_cases hv : v ∈ clauseVarList (cl k)
        · have hβ : ∀ u ∈ clauseVarList (cl k), (if u = v then β v else β u) = β u := fun u _ => by
            by_cases huv : u = v
            · rw [ite_eq_left huv, huv]
            · exact ite_eq_right huv
          have hxk : (⟨indXVar v (β v), false⟩ : Lit (2 * (N * t))) ∈ indLiftClause (cl k) β :=
            List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
          obtain ⟨b', h1, h2, h3⟩ := sder_resolve b (indYVar v (β v)) (hprev iL hiL _) (hprev iR hiR _)
            (hpm (β v) hvL) (hpm (β v) hvR)
            (fun l hl => (hprem (β v) hsL hβ l hl).elim Or.inl fun h => Or.inr (h.elim (fun h' => h' ▸ hxk) id))
            (fun l hl => (hprem (β v) hsR hβ l hl).elim Or.inl fun h => Or.inr (h.elim (fun h' => h' ▸ hxk) id))
          exact ⟨b', trivial, h1, by omega, h3⟩
        · have hβ : ∀ (j : Fin t), ∀ u ∈ clauseVarList (cl k), (if u = v then j else β u) = β u :=
            fun j u hu => ite_eq_right fun (huv : u = v) => hv (huv ▸ hu)
          -- `E j := ¬x_{v,j} ∨ L(c_k, β)` for every pointer value `j`.
          have hE : ∀ (js : List (Fin t)) (b0 : DAGResBuilder G), (∀ c ∈ b.clauses, c ∈ b0.clauses) →
              ∃ b1 : DAGResBuilder G, (∀ c ∈ b0.clauses, c ∈ b1.clauses) ∧
                b1.steps.length ≤ b0.steps.length + js.length ∧
                ∀ j ∈ js, (⟨indXVar v j, false⟩ :: indLiftClause (cl k) β) ∈ b1.clauses := by
            intro js; induction js with
            | nil => exact fun b0 _ => ⟨b0, fun _ h => h, Nat.le_refl _, fun _ h => by cases h⟩
            | cons j js ih =>
                intro b0 hb0; obtain ⟨b1, h1, h2, h3⟩ := ih b0 hb0
                obtain ⟨b2, g1, g2, g3⟩ := sder_resolve b1 (indYVar v j)
                  (c := ⟨indXVar v j, false⟩ :: indLiftClause (cl k) β)
                  (h1 _ (hb0 _ (hprev iL hiL _))) (h1 _ (hb0 _ (hprev iR hiR _))) (hpm j hvL) (hpm j hvR)
                  (fun l hl => (hprem j hsL (hβ j) l hl).elim Or.inl fun h => Or.inr (h.elim
                    (fun h' => h' ▸ List.mem_cons_self) (List.mem_cons_of_mem _)))
                  (fun l hl => (hprem j hsR (hβ j) l hl).elim Or.inl fun h => Or.inr (h.elim
                    (fun h' => h' ▸ List.mem_cons_self) (List.mem_cons_of_mem _)))
                refine ⟨b2, fun c hc => g1 c (h1 c hc), by rw [List.length_cons]; omega, fun j' hj' => ?_⟩
                rcases List.mem_cons.mp hj' with rfl | h
                · exact g3
                · exact g1 _ (h3 j' h)
          -- Eliminate the pointer literals `x_{v,j}` of `L(c_k, β) ∨ ⋁_{j ∈ js} x_{v,j}` one by one.
          have hElim : ∀ (js : List (Fin t)) (b0 : DAGResBuilder G),
              (∀ j ∈ js, (⟨indXVar v j, false⟩ :: indLiftClause (cl k) β) ∈ b0.clauses) →
              (indLiftClause (cl k) β ++ js.map fun j => ⟨indXVar v j, true⟩) ∈ b0.clauses →
              ∃ b1 : DAGResBuilder G, (∀ c ∈ b0.clauses, c ∈ b1.clauses) ∧
                b1.steps.length ≤ b0.steps.length + js.length ∧ indLiftClause (cl k) β ∈ b1.clauses := by
            intro js; induction js with
            | nil => exact fun b0 _ h => ⟨b0, fun _ h' => h', Nat.le_refl _, by simpa using h⟩
            | cons j js ih =>
                intro b0 hEj hcur; obtain ⟨b1, h1, h2, h3⟩ := sder_resolve b0 (indXVar v j)
                  (c := indLiftClause (cl k) β ++ js.map fun j => ⟨indXVar v j, true⟩)
                  hcur (hEj j List.mem_cons_self) (List.mem_append_right _ (by simp)) List.mem_cons_self
                  (fun l hl => by
                    rcases List.mem_append.mp hl with h | h
                    · exact Or.inr (List.mem_append_left _ h)
                    · rw [List.map_cons] at h
                      exact (List.mem_cons.mp h).elim Or.inl fun h' => Or.inr (List.mem_append_right _ h'))
                  (fun l hl => (List.mem_cons.mp hl).elim Or.inl fun h => Or.inr (List.mem_append_left _ h))
                obtain ⟨b2, g1, g2, g3⟩ := ih b1 (fun j' hj' => h1 _ (hEj j' (List.mem_cons_of_mem j hj'))) h3
                exact ⟨b2, fun c hc => g1 c (h1 c hc), by rw [List.length_cons]; omega, g3⟩
          obtain ⟨b1, h1, h2, h3⟩ := hE (List.finRange t) b fun _ h => h
          obtain ⟨b2, g1, g2, g3⟩ := sder_push b1 (.axiomClause ((List.finRange t).map fun j => ⟨indXVar v j, true⟩))
            (decide_eq_true (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)))
          obtain ⟨i, hi⟩ := List.getElem?_of_mem g3
          obtain ⟨b3, f1, f2, f3⟩ := sder_push b2 (.weaken i
            (indLiftClause (cl k) β ++ (List.finRange t).map fun j => ⟨indXVar v j, true⟩)) (by
              dsimp only [DAGResStep.isValid]; rw [hi]
              exact List.all_eq_true.mpr fun l hl => decide_eq_true (List.mem_append_right _ hl))
          obtain ⟨b4, e1, e2, e3⟩ := hElim (List.finRange t) b3 (fun j hj => f1 _ (g1 _ (h3 j hj))) f3
          rw [List.length_finRange] at h2 e2
          exact ⟨b4, trivial, fun c hc => e1 c (f1 c (g1 c (h1 c hc))), by omega, e3⟩)
    (DAGResBuilder.empty G) trivial
  have hSpos : 0 < π₀.steps.length := List.length_pos_of_ne_nil π₀.nonempty
  have hnil : ([] : Clause (2 * (N * t))) ∈ b.clauses := by
    have h := hall (π₀.steps.length - 1) (by omega) (fun _ => ⟨0, ht⟩)
    rw [show cl (π₀.steps.length - 1) = [] from stepClause_last π₀] at h; exact h
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hnil
  obtain ⟨⟨bF, _⟩, heq, _, _, _⟩ := b.push (.weaken i []) (by dsimp only [DAGResStep.isValid]; rw [hi]; rfl)
  dsimp only at heq; have hne : bF.steps ≠ [] := by rw [heq]; simp
  refine ⟨{ steps := bF.steps, valid := bF.valid, nonempty := hne, last_nil := by simp [heq, DAGResStep.clause] }, ?_⟩
  show bF.steps.length ≤ _; rw [heq, List.length_append, List.length_singleton]
  exact Nat.succ_le_succ (Nat.le_trans hsz (by simp [DAGResBuilder.empty, DAGResProof.size]))

end PNP.GGKSDepthLiftingCore
