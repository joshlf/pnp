import PNP.BinarySATCodecCore

/-!
# Binary-to-Unary CNF Compression Reduction (`BinarySATCodecForward`)

Builds on `PNP.BinarySATCodecCore` to formalize the constructive (`[propext, Quot.sound]`,
zero `Classical.choice` in core definitions) forward polynomial-time many-one reduction
`polyTimeReduces_satWordBin_satWord` from binary-indexed CNF satisfiability (`satWordBin`)
to unary-indexed propositional satisfiability (`PNP.SATCertificate.satWord`):

1. **Reusable Packed-State Combinators:**
   - Non-destructive emptiness branching (`nonemptyBranchBlock`), self-delimiting field
     packing/unpacking (`packFields_*`, `unpackNext`, `lookupUnpack4`, `pack4FromEndBlock`),
     and field appending/copying/preserving primitives (`appendEncFieldEnd`, `copyFieldEnd`,
     `appendEncSuffixEnd`, `doneNopBlock`).
2. **On-the-Fly Variable Compression (`binToUnaryBlock`, `binToUnaryMap`):**
   - Validates well-formedness via the 8-state DFA block `isWellFormedBinBlock`.
   - Compresses occurring variable indices on the fly via a `BinaryMachine` hash-free
     first-appearance table (`tbl = packFields (vs.map natToBits)`), translating any valid
     binary CNF of bit-length `N` (even with `2^N`-sized variable indices) into
     `encodeFormula (compressedFormula F)` of length `O(N^2)` in `O(N^11)` steps.
   - Maps malformed inputs cleanly to a fixed unsatisfiable unary formula `badUnary`.

The converse unary-to-binary Tseitin reduction, `InP`/`InPPoly` equivalences, crossing
lower bound, and eight-way separation transport live in `PNP.BinarySATCodecBridge`,
which imports this module.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BinarySATCodecBridge

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.SATUniversalSearch
open PNP.FramedCallLayout (blanks)
open PNP.OptimalProofSystems
open PNP.ConstructiveKarpLipton
open PNP.BinaryCrossingLowerBound

/-! ## Section 3B: Binary-to-Unary Polynomial-Time Reduction (`satWordBin` → `satWord`) -/

/-- Canonical malformed/unsatisfiable unary target `encodeFormula (.conj (.var 0) (.neg (.var 0)))`. -/
def badUnary : Word :=
  encodeFormula (n := 1) (.conj (.var 0) (.neg (.var 0)))

/-- `badUnary` is rejected by `SATCertificate.satWord`. -/
@[simp] theorem satWord_badUnary : SATCertificate.satWord badUnary = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [badUnary, satWord_encodeFormula_iff] at h
  rcases h with ⟨a, ha⟩
  simp [Formula.eval] at ha

private theorem mul_pow_le {t C B S d : Nat} (ht : t ≤ C * B ^ d) (hB : B ≤ S) :
    t ≤ C * S ^ d :=
  Nat.le_trans ht (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hB d))

private theorem scale_add_sq_le {t fc1 fc2 B1 B2 C1 C2 : Nat}
    (ht : t ≤ C1 * fc1 + C2 * B1 ^ 2) (hf : fc1 ≤ fc2) (hB : B1 ≤ B2) :
    t ≤ C1 * fc2 + C2 * B2 ^ 2 := by
  have := Nat.mul_le_mul_left C1 hf
  have := Nat.mul_le_mul_left C2 (Nat.pow_le_pow_left hB 2)
  omega

private theorem idxOf_append_left :
    ∀ (a b : List Nat) (x : Nat), x ∈ a → (a ++ b).idxOf x = a.idxOf x
  | [], _, _, hx => by cases hx
  | y :: a, b, x, hx => by
      simp only [List.cons_append, List.idxOf_cons]
      by_cases hxy : (y == x) = true
      · simp [hxy]
      · have hxf : (y == x) = false := Bool.eq_false_iff.mpr hxy
        have hx' : x ∈ a := by
          rcases List.mem_cons.mp hx with rfl | hmem
          · simp at hxy
          · exact hmem
        simp [hxf, idxOf_append_left a b x hx']

private theorem addUniqueVar_spec_local (acc : List Nat) (v : Nat) :
    (v ∈ addUniqueVar acc v) ∧
    (∃ suf, addUniqueVar acc v = acc ++ suf) ∧
    (acc.Nodup → (addUniqueVar acc v).Nodup) ∧
    (∀ x, x ∈ addUniqueVar acc v ↔ x ∈ acc ∨ x = v) := by
  unfold addUniqueVar
  by_cases hmem : v ∈ acc
  · have hc : acc.contains v = true := List.contains_iff_mem.mpr hmem
    simp only [hc, ↓reduceIte]
    exact ⟨hmem, ⟨[], by simp⟩, id, fun x => ⟨Or.inl, fun hx => hx.elim id (fun heq => heq ▸ hmem)⟩⟩
  · have hc : acc.contains v = false := Bool.eq_false_iff.mpr (fun hm => hmem (List.contains_iff_mem.mp hm))
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine ⟨List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), ⟨[v], rfl⟩,
      fun hnd => List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun a ha b hb heq => by
        subst heq; simp only [List.mem_singleton] at hb; exact hmem (hb ▸ ha)⟩,
      fun x => by simp [List.mem_append, List.mem_singleton]⟩

private theorem foldl_addUniqueVar_local :
    ∀ (c : BinClause) (acc : List Nat),
      acc.Nodup →
      let r := c.foldl (fun a l => addUniqueVar a l.var) acc
      r.Nodup ∧ (∃ suf, r = acc ++ suf) ∧ (∀ l ∈ c, l.var ∈ r)
  | [], acc, hnd => ⟨hnd, ⟨[], by simp⟩, fun _ hm => by cases hm⟩
  | l :: ls, acc, hnd => by
      have h1 := addUniqueVar_spec_local acc l.var
      have hnd1 := h1.2.2.1 hnd
      obtain ⟨suf1, hsuf1⟩ := h1.2.1
      obtain ⟨hnd2, ⟨suf2, hsuf2⟩, hmem2⟩ := foldl_addUniqueVar_local ls (addUniqueVar acc l.var) hnd1
      simp only [List.foldl_cons]
      refine ⟨hnd2, ⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc]⟩, fun l' hl' => ?_⟩
      rcases List.mem_cons.mp hl' with rfl | hls
      · rw [hsuf2]; exact List.mem_append.mpr (Or.inl h1.1)
      · exact hmem2 l' hls

private theorem foldl_distinctVars_local :
    ∀ (F : BinCNF) (acc : List Nat),
      acc.Nodup →
      let r := F.foldl (fun a c => c.foldl (fun a' l => addUniqueVar a' l.var) a) acc
      r.Nodup ∧ (∃ suf, r = acc ++ suf)
  | [], acc, hnd => ⟨hnd, ⟨[], by simp⟩⟩
  | c :: cs, acc, hnd => by
      obtain ⟨hnd1, ⟨suf1, hsuf1⟩, _⟩ := foldl_addUniqueVar_local c acc hnd
      obtain ⟨hnd2, ⟨suf2, hsuf2⟩⟩ :=
        foldl_distinctVars_local cs (c.foldl (fun a l => addUniqueVar a l.var) acc) hnd1
      simp only [List.foldl_cons]
      exact ⟨hnd2, ⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc]⟩⟩

private def emitClauseStep (st : List Nat × Word) (l : BinLiteral) : List Nat × Word :=
  let vs' := addUniqueVar st.1 l.var
  let idx := vs'.idxOf l.var
  let pfx :=
    if l.pos then [true, false, false, true, true, true, true]
    else [true, false, true, true, true]
  (vs', st.2 ++ pfx ++ List.replicate idx true ++ [false])

private def emitClauseAcc (vs : List Nat) (acc : Word) (c : BinClause) : List Nat × Word :=
  let r := c.foldl emitClauseStep (vs, acc ++ [true, false, false, true])
  (r.1, r.2 ++ [false, true, false, false])

private def emitCNFAcc (vs : List Nat) (acc : Word) : BinCNF → List Nat × Word
  | [] => (vs, acc ++ [false, true, false, false])
  | c :: cs =>
      let r := emitClauseAcc vs acc c
      emitCNFAcc r.1 r.2 cs

private theorem emitClauseStep_foldl_eq (vs_full : List Nat) :
    ∀ (c : BinClause) (vs : List Nat) (acc : Word),
      vs.Nodup →
      (∃ suf, vs_full = c.foldl (fun a l => addUniqueVar a l.var) vs ++ suf) →
      let r := c.foldl emitClauseStep (vs, acc)
      r.1 = c.foldl (fun a l => addUniqueVar a l.var) vs ∧
      r.2 ++ [false, true, false, false] =
        acc ++ encodeBody (c.foldr (fun l a => .conj (compressLiteral vs_full l) a) (.neg .falsum)) := by
  intro c
  induction c with
  | nil =>
      intro vs acc _ _
      simp [encodeBody]
  | cons l ls ih =>
      intro vs acc hnd ⟨suf, hsuf⟩
      set vs' := addUniqueVar vs l.var
      have h1 := addUniqueVar_spec_local vs l.var
      have hnd' := h1.2.2.1 hnd
      obtain ⟨_, ⟨suf_ls, hsuf_ls⟩, _⟩ := foldl_addUniqueVar_local ls vs' hnd'
      have hsuf_full : ∃ suf', vs_full = vs' ++ suf' :=
        ⟨suf_ls ++ suf, by rw [hsuf, List.foldl_cons, hsuf_ls, List.append_assoc]⟩
      obtain ⟨suf', hsuf'⟩ := hsuf_full
      have hidx : vs_full.idxOf l.var = vs'.idxOf l.var := by
        rw [hsuf']; exact idxOf_append_left vs' suf' l.var h1.1
      have hvs_lt : vs'.idxOf l.var < vs_full.length := by
        rw [← hidx]; exact List.idxOf_lt_length_of_mem (hsuf' ▸ List.mem_append.mpr (Or.inl h1.1))
      have hlit_enc :
          encodeBody (compressLiteral vs_full l) =
            (if l.pos then [false, true, true, true, true] else [true, true, true]) ++
              List.replicate (vs'.idxOf l.var) true ++ [false] := by
        simp only [compressLiteral, hidx, hvs_lt, ↓reduceDIte]
        cases l.pos <;> simp [encodeBody, unary, List.append_assoc]
      have ih' := ih vs'
        (acc ++ (if l.pos then [true, false, false, true, true, true, true]
            else [true, false, true, true, true]) ++
          List.replicate (vs'.idxOf l.var) true ++ [false])
        hnd' ⟨suf, by simpa [List.foldl_cons, vs'] using hsuf⟩
      simp only [List.foldl_cons, emitClauseStep, List.foldr_cons, encodeBody, hlit_enc] at ih' ⊢
      refine ⟨ih'.1, ?_⟩
      rw [ih'.2]
      cases l.pos <;> simp [List.append_assoc]

private theorem emitClauseAcc_eq (vs_full : List Nat) (c : BinClause) (vs : List Nat) (acc : Word)
    (hnd : vs.Nodup)
    (hsuf : ∃ suf, vs_full = c.foldl (fun a l => addUniqueVar a l.var) vs ++ suf) :
    let r := emitClauseAcc vs acc c
    r.1 = c.foldl (fun a l => addUniqueVar a l.var) vs ∧
    r.2 = acc ++ [true, false] ++ encodeBody (compressClause vs_full c) := by
  have hfold := emitClauseStep_foldl_eq vs_full c vs (acc ++ [true, false, false, true]) hnd hsuf
  simp only [emitClauseAcc, compressClause, encodeBody] at hfold ⊢
  refine ⟨hfold.1, ?_⟩
  rw [hfold.2]
  simp [List.append_assoc]

private theorem emitCNFAcc_eq_encodeBody (vs_full : List Nat) :
    ∀ (cs : BinCNF) (vs : List Nat) (acc : Word),
      vs.Nodup →
      (∃ suf, vs_full = cs.foldl (fun a c => c.foldl (fun a' l => addUniqueVar a' l.var) a) vs ++ suf) →
      let r := emitCNFAcc vs acc cs
      r.1 = cs.foldl (fun a c => c.foldl (fun a' l => addUniqueVar a' l.var) a) vs ∧
      r.2 = acc ++ encodeBody (compressedBody vs_full cs) := by
  intro cs
  induction cs with
  | nil =>
      intro vs acc _ _
      simp [emitCNFAcc, compressedBody, encodeBody]
  | cons c cs ih =>
      intro vs acc hnd ⟨suf, hsuf⟩
      obtain ⟨hnd1, ⟨suf1, hsuf1⟩, _⟩ := foldl_addUniqueVar_local c vs hnd
      set vs1 := c.foldl (fun a l => addUniqueVar a l.var) vs
      obtain ⟨hnd2, ⟨suf2, hsuf2⟩⟩ := foldl_distinctVars_local cs vs1 hnd1
      have hc := emitClauseAcc_eq vs_full c vs acc hnd
        ⟨suf2 ++ suf, by rw [hsuf, List.foldl_cons, hsuf2, List.append_assoc]⟩
      have hcs := ih vs1 (acc ++ [true, false] ++ encodeBody (compressClause vs_full c)) hnd1
        ⟨suf, by simpa [List.foldl_cons, vs1] using hsuf⟩
      simp only [emitCNFAcc, compressedBody, encodeBody] at hcs ⊢
      rw [hc.1, hc.2]
      refine ⟨hcs.1, ?_⟩
      rw [hcs.2]
      simp [List.append_assoc]

private theorem emitCNFAcc_distinctVars (F : BinCNF) :
    emitCNFAcc [] [] F = (distinctVars F, encodeBody (compressedFormula F)) := by
  have h := emitCNFAcc_eq_encodeBody (distinctVars F) F [] [] List.nodup_nil ⟨[], by simp [distinctVars]⟩
  simp only [List.nil_append] at h
  exact Prod.ext h.1 h.2

/-- Non-destructive 2-way test whether `ws[k_pre]` is non-empty (`exit 0` empty, `exit 1` non-empty). -/
private def nonemptyStep (_ : Fin 2) (_ : Bool) : Fin 2 × Word := (1, [])

/-- Branch on whether field `k_pre` (`pre.length`) is empty (exit `0`) or nonempty (exit `1`),
leaving all fields unchanged. -/
def nonemptyBranchBlock (k_pre k_mid : Nat) : Block 2 :=
  (pushFieldIrred (k_pre + 1 + k_mid)).seq
    ((acrossFields2_irred k_pre (streamTransduceWord nonemptyStep k_mid)).seq2
      ((wipeFieldsIrred (k_pre + 1 + k_mid) 1).retarget (fun _ => 0))
      ((wipeFieldsIrred (k_pre + 1 + k_mid) 1).retarget (fun _ => 1)))

/-- `nonemptyBranchBlock` has strictly positive state count. -/
theorem nonemptyBranchBlock_len_pos (k_pre k_mid : Nat) :
    0 < (nonemptyBranchBlock k_pre k_mid).len := by
  simp [nonemptyBranchBlock, pushFieldIrred_len_pos]

/-- Execute `nonemptyBranchBlock` on `pre ++ src :: mid` in `O(S^2)` steps, branching to exit
`0` when `src` is empty and exit `1` otherwise. -/
theorem nonemptyBranchBlock_exec {p : Program} (pre : List Word) (src : Word)
    (mid : List Word) {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (nonemptyBranchBlock pre.length mid.length) p base exits)
    (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + src.length + fieldsCost mid + 10
    ∃ t M', t ≤ 6 * fieldsCost pre + 25 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields (pre ++ src :: mid) ++ blanks M)
        t (exits (if src.isEmpty then 0 else 1), L, none, encodeFields (pre ++ src :: mid) ++ blanks M') := by
  dsimp only
  set S := fieldsCost pre + src.length + fieldsCost mid + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold nonemptyBranchBlock at h
  have i1 := sl h; obtain ⟨iAc, iW0, iW1⟩ := s2p h.seq_right
  have hlen : (pre ++ src :: mid).length = pre.length + 1 + mid.length := by simp; omega
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec (pre ++ src :: mid) hlen i1 L M
  rw [exits1_app, entry_of_pos (by
    have := acrossFields2_irred_len_pos pre.length (streamTransduceWord nonemptyStep mid.length)
    simp only [Block.seq2]; omega)] at e1
  have e1' : Executes (step p) (base, L, none, encodeFields (pre ++ src :: mid) ++ blanks M)
      t1 (base + (pushFieldIrred (pre.length + 1 + mid.length)).len, L, none,
        encodeFields (pre ++ (src :: mid ++ [[]])) ++ blanks M1) := by
    simpa [List.append_assoc] using e1
  have ei_eq : (src.foldl (streamFoldStep nonemptyStep) (⟨0, by decide⟩, [])).1 =
      (if src.isEmpty then 0 else 1) := by
    cases src with
    | nil => rfl
    | cons _ tl =>
        have hdone : ∀ (xs a : Word), xs.foldl (streamFoldStep nonemptyStep) (1, a) = (1, a) := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons _ _ ih =>
              intro a; simp only [List.foldl_cons, streamFoldStep, nonemptyStep, List.append_nil]
              exact ih a
        change (tl.foldl (streamFoldStep nonemptyStep) (1, [])).1 = _; rw [hdone tl []]; rfl
  have hw_eq : (src.foldl (streamFoldStep nonemptyStep) (⟨0, by decide⟩, [])).2 = [] := by
    have hgen : ∀ (xs : Word) (s : Fin 2), (xs.foldl (streamFoldStep nonemptyStep) (s, [])).2 = [] := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons _ _ ih =>
          intro s; simp only [List.foldl_cons, streamFoldStep, nonemptyStep, List.append_nil]
          exact ih 1
    exact hgen src 0
  obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields2_irred_exec pre iAc
    (L := L) (R := encodeFields (src :: mid ++ [[]]) ++ blanks M1)
    (P := fun R' => ∃ M', R' = encodeFields (src :: mid ++ [[]]) ++ blanks M')
    (Bnd := 16 * S ^ 2) (ei := if src.isEmpty then 0 else 1)
    (fun {bB eB} hiB => by
      have hmB : ∀ (s : Fin 2) (b : Bool), (nonemptyStep s b).2.length ≤ 0 := fun _ _ => le_rfl
      obtain ⟨ts, Ms, hts, hexs⟩ :=
        streamTransduceWord_exec (by decide : 0 < 2) nonemptyStep mid hmB hiB src [] _ M1
      rw [ei_eq, hw_eq] at hexs
      have hts_b : ts ≤ 16 * S ^ 2 := by
        change ts ≤ (src.length + 1) * (2 * src.length + 2 * fieldsCost mid +
            2 * (0 + src.length * (0 + 1)) + 3 * (0 + 1) + 16) at hts
        have hmul := Nat.mul_le_mul (by dsimp only [S]; omega : src.length + 1 ≤ S)
          (by dsimp only [S]; omega : 2 * src.length + 2 * fieldsCost mid +
            2 * (0 + src.length * (0 + 1)) + 3 * (0 + 1) + 16 ≤ 10 * S)
        rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul; omega
      exact ⟨ts, _, hts_b, ⟨Ms, rfl⟩, by simpa [List.append_assoc, List.cons_append] using hexs⟩)
  have e2' : Executes (step p)
      (base + (pushFieldIrred (pre.length + 1 + mid.length)).len, L, none,
        encodeFields (pre ++ (src :: mid ++ [[]])) ++ blanks M1)
      t2 (exits2
        (entry ((wipeFieldsIrred (pre.length + 1 + mid.length) 1).retarget
          (fun (_ : Fin 1) => (0 : Fin 2)))
          (base + (pushFieldIrred (pre.length + 1 + mid.length)).len +
            (acrossFields2_irred pre.length (streamTransduceWord nonemptyStep mid.length)).len) exits)
        (entry ((wipeFieldsIrred (pre.length + 1 + mid.length) 1).retarget
          (fun (_ : Fin 1) => (1 : Fin 2)))
          (base + (pushFieldIrred (pre.length + 1 + mid.length)).len +
            (acrossFields2_irred pre.length (streamTransduceWord nonemptyStep mid.length)).len +
            ((wipeFieldsIrred (pre.length + 1 + mid.length) 1).retarget
              (fun (_ : Fin 1) => (0 : Fin 2))).len) exits)
        (if src.isEmpty then 0 else 1), L, none, encodeFields ((pre ++ src :: mid) ++ [[]]) ++ blanks M2) := by
    simpa only [encodeFields_append, List.append_assoc] using e2
  have ht1_b : t1 ≤ 2 * fieldsCost pre + 2 * S := by
    rw [fc_app] at ht1; simp [fieldsCost] at ht1; dsimp only [S]; omega
  have ht2_b : t2 ≤ 2 * fieldsCost pre + 16 * S ^ 2 + 1 := ht2
  cases he : src.isEmpty with
  | true =>
      simp only [he, ↓reduceIte] at e2' ⊢
      rw [exits2_zero, entry_of_pos (by simp [Block.retarget, wipeFieldsIrred_len_pos])] at e2'
      obtain ⟨t3, M3, ht3, e3⟩ := wipeFieldsIrred_exec (pre ++ src :: mid) [[]] hlen rfl iW0.retarget L M2
      have ht3_b : t3 ≤ 2 * fieldsCost pre + 6 * S := by
        rw [fc_app] at ht3; simp [fieldsCost] at ht3; dsimp only [S]; omega
      exact ⟨t1 + (t2 + t3), M3, by omega, execComp e1' (execComp e2' e3)⟩
  | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at e2' ⊢
      rw [exits2_one, entry_of_pos (by simp [Block.retarget, wipeFieldsIrred_len_pos])] at e2'
      obtain ⟨t3, M3, ht3, e3⟩ := wipeFieldsIrred_exec (pre ++ src :: mid) [[]] hlen rfl iW1.retarget L M2
      have ht3_b : t3 ≤ 2 * fieldsCost pre + 6 * S := by
        rw [fc_app] at ht3; simp [fieldsCost] at ht3; dsimp only [S]; omega
      exact ⟨t1 + (t2 + t3), M3, by omega, execComp e1' (execComp e2' e3)⟩

attribute [irreducible] nonemptyBranchBlock

/-- Append `encField x` from field `k_src` onto the trailing accumulator field. -/
def appendEncFieldEnd (k_src k_mid : Nat) : Block 1 :=
  (mapScanIrred k_src k_mid (fun b => [true, b])).seq (appendConstIrred (k_src + 1 + k_mid) [false])

/-- `appendEncFieldEnd` has strictly positive state count. -/
theorem appendEncFieldEnd_len_pos (k_src k_mid : Nat) :
    0 < (appendEncFieldEnd k_src k_mid).len := by
  simp [appendEncFieldEnd, mapScanIrred_len_pos]

/-- Execute `appendEncFieldEnd` in `O(S^2)` steps, extending trailing `acc` with `encField x`. -/
theorem appendEncFieldEnd_exec {p : Program} (pre : List Word) (x : Word)
    (mid : List Word) (acc : Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (appendEncFieldEnd pre.length mid.length) p base exits)
    (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + x.length + fieldsCost mid + acc.length + 10
    ∃ t M', t ≤ 4 * fieldsCost pre + 20 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields (pre ++ x :: mid ++ [acc]) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ x :: mid ++ [acc ++ encField x]) ++ blanks M') := by
  dsimp only
  set S := fieldsCost pre + x.length + fieldsCost mid + acc.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold appendEncFieldEnd at h
  have i1 := sl h; have i2 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ :=
    mapScanIrred_exec pre mid (fun b => [true, b]) x acc rfl rfl i1 L M
  rw [exits1_app, entry_of_pos (appendConstIrred_len_pos _ _)] at e1
  have e1' : Executes (step p) (base, L, none, encodeFields (pre ++ x :: mid ++ [acc]) ++ blanks M)
      t1 (base + (mapScanIrred pre.length mid.length (fun b => [true, b])).len, L, none,
        encodeFields ((pre ++ x :: mid) ++ [acc ++ x.flatMap (fun b => [true, b])]) ++ blanks M1) := by
    simpa only [List.append_assoc, List.cons_append] using e1
  have hlen : (pre ++ x :: mid).length = pre.length + 1 + mid.length := by simp; omega
  obtain ⟨t2, M2, ht2, e2⟩ :=
    appendConstIrred_exec (pre ++ x :: mid) (acc ++ x.flatMap (fun b => [true, b])) [false] hlen i2 L M1
  have ht1_b : t1 ≤ 2 * fieldsCost pre + 14 * S ^ 2 := by
    rw [show max ((fun b : Bool => [true, b]) false).length
      ((fun b : Bool => [true, b]) true).length + 1 = 3 from rfl] at ht1
    have hmul := Nat.mul_le_mul (by dsimp only [S]; omega : x.length + 1 ≤ S)
      (by dsimp only [S]; omega : 2 * x.length + 2 * fieldsCost mid +
        2 * (acc.length + x.length * 3) + 3 * 3 + 16 ≤ 12 * S)
    rw [Nat.mul_left_comm S 12 S, ← Nat.pow_two S] at hmul; omega
  have ht2_b : t2 ≤ 2 * fieldsCost pre + 6 * S := by
    rw [fc_app] at ht2; simp [fieldsCost, flatMap_pair_length] at ht2; dsimp only [S]; omega
  refine ⟨t1 + t2, M2, by omega, ?_⟩
  simpa only [encField, List.append_assoc, List.cons_append] using execComp e1' e2

attribute [irreducible] appendEncFieldEnd

/-- Pop one `encField f` from field `pos`, pushing `[f, rest]` to the end (`[rem, ..., f, rest]`). -/
def unpackNext (pos : Nat) : Block 1 :=
  (pushTrans1 firstEncStep pos 0).seq (pushTrans1 restNatBinStep pos 1)

/-- `unpackNext` has strictly positive state count. -/
theorem unpackNext_len_pos (pos : Nat) : 0 < (unpackNext pos).len := by
  simp [unpackNext, pushTrans1_len_pos]

/-- Execute `unpackNext` in `O(S^2)` steps, appending decoded `f` and unconsumed `rest`. -/
theorem unpackNext_exec {p : Program} (ws : List Word) (f rest : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (unpackNext ws.length) p base exits)
    (L : List Symbol) (M : Nat) :
    let S := fieldsCost ws + (encField f ++ rest).length + 10
    ∃ t M', t ≤ 80 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields (ws ++ [encField f ++ rest]) ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ [encField f ++ rest, f, rest]) ++ blanks M') := by
  dsimp only
  set src := encField f ++ rest
  set S := fieldsCost ws + src.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  unfold unpackNext at h
  have i1 := sl h; have i2 := h.seq_right
  have hm1 : ∀ (s : Fin 3) (b : Bool), (firstEncStep s b).2.length ≤ 1 := by
    intro s b; unfold firstEncStep; split_ifs <;> simp
  have hm2 : ∀ (s : Fin 3) (b : Bool), (restNatBinStep s b).2.length ≤ 1 := by
    intro s b; unfold restNatBinStep; split_ifs <;> simp
  obtain ⟨t1, M1, ht1, e1⟩ := pushTrans1_exec (by decide : 0 < 3) firstEncStep hm1 ws [] src i1 L M
  rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, foldl_firstEncStep, List.nil_append] at e1
  dsimp only at e1
  rw [exits1_app, entry_of_pos (pushTrans1_len_pos _ _ _)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushTrans1_exec (by decide : 0 < 3) restNatBinStep hm2 ws [f] src i2 L M1
  rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, foldl_restNatBinStep_word, List.nil_append] at e2
  dsimp only at e2
  have hf_le : f.length ≤ src.length := by simp only [src, List.length_append, encField_length]; omega
  have hbnd : ∀ {t u : Nat}, t ≤ 10 * (src.length + 1) * (1 + 1) * u → u ≤ 2 * S → t ≤ 40 * S ^ 2 := by
    intro t u ht hu
    have ha : 10 * (src.length + 1) * (1 + 1) ≤ 20 * S := by dsimp only [S]; omega
    have hm := Nat.mul_le_mul ha hu
    rw [show (20 * S) * (2 * S) = 40 * S ^ 2 by rw [Nat.pow_two]; ring] at hm
    exact Nat.le_trans ht hm
  have h1_b : t1 ≤ 40 * S ^ 2 := hbnd ht1 (by rw [fc_app]; simp [fieldsCost]; dsimp only [S]; omega)
  have h2_b : t2 ≤ 40 * S ^ 2 := hbnd ht2 (by rw [fc_app]; simp [fieldsCost]; dsimp only [S]; omega)
  have e1' : Executes (step p) (base, L, none, encodeFields (ws ++ [src]) ++ blanks M)
      t1 (base + (pushTrans1 firstEncStep ws.length 0).len,
        L, none, encodeFields (ws ++ [src, f]) ++ blanks M1) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using e1
  exact ⟨t1 + t2, M2, by omega,
    by simpa only [List.append_assoc, List.cons_append, List.nil_append] using execComp e1' e2⟩

attribute [irreducible] unpackNext

/-- Copy field `k_src` (`pre.length`) to a fresh field appended at the end. -/
def copyFieldEnd (k_src k_mid : Nat) : Block 1 :=
  (pushFieldIrred (k_src + 1 + k_mid)).seq (mapScanIrred k_src k_mid (fun b => [b]))

/-- `copyFieldEnd` has strictly positive state count. -/
theorem copyFieldEnd_len_pos (k_src k_mid : Nat) : 0 < (copyFieldEnd k_src k_mid).len := by
  simp [copyFieldEnd, pushFieldIrred_len_pos]

/-- Execute `copyFieldEnd` on `pre ++ x :: mid` in `O(S^2)` steps, appending `x`. -/
theorem copyFieldEnd_exec {p : Program} (pre : List Word) (x : Word) (mid : List Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (copyFieldEnd pre.length mid.length) p base exits)
    (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + x.length + fieldsCost mid + 10
    ∃ t M', t ≤ 4 * fieldsCost pre + 20 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields (pre ++ x :: mid) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ x :: mid ++ [x]) ++ blanks M') := by
  dsimp only
  set S := fieldsCost pre + x.length + fieldsCost mid + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold copyFieldEnd at h
  have i1 := sl h; have i2 := h.seq_right
  have hlen : (pre ++ x :: mid).length = pre.length + 1 + mid.length := by simp; omega
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec (pre ++ x :: mid) hlen i1 L M
  rw [exits1_app, entry_of_pos (mapScanIrred_len_pos pre.length mid.length _)] at e1
  have e1' : Executes (step p) (base, L, none, encodeFields (pre ++ x :: mid) ++ blanks M)
      t1 (base + (pushFieldIrred (pre.length + 1 + mid.length)).len, L, none,
        encodeFields (pre ++ x :: mid ++ [[]]) ++ blanks M1) := by
    simpa only [List.append_assoc, List.cons_append] using e1
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec pre mid (fun b => [b]) x [] rfl rfl i2 L M1
  rw [List.nil_append, hflat_id] at e2
  have ht1_b : t1 ≤ 2 * fieldsCost pre + 2 * S := by
    rw [fc_app] at ht1; simp [fieldsCost] at ht1; dsimp only [S]; omega
  have ht2_b : t2 ≤ 2 * fieldsCost pre + 14 * S ^ 2 := by
    rw [show max ([false] : Word).length ([true] : Word).length + 1 = 2 from rfl] at ht2
    simp only [List.length_nil] at ht2
    have hmul := Nat.mul_le_mul (by dsimp only [S]; omega : x.length + 1 ≤ S)
      (by dsimp only [S]; omega : 2 * x.length + 2 * fieldsCost mid +
        2 * (0 + x.length * 2) + 3 * 2 + 16 ≤ 12 * S)
    rw [Nat.mul_left_comm S 12 S, ← Nat.pow_two S] at hmul; omega
  exact ⟨t1 + t2, M2, by omega,
    execComp e1' (by simpa only [List.append_assoc, List.cons_append] using e2)⟩

attribute [irreducible] copyFieldEnd

private theorem encField_append_suf (x suf : Word) :
    x.flatMap (fun b => [true, b]) ++ encField suf = encField (x ++ suf) := by
  simp [encField, List.flatMap_append, List.append_assoc]

/-- Append `encField (x ++ suf)` from field `k_src` onto the trailing accumulator field. -/
def appendEncSuffixEnd (k_src k_mid : Nat) (suf : Word) : Block 1 :=
  (mapScanIrred k_src k_mid (fun b => [true, b])).seq
    (appendConstIrred (k_src + 1 + k_mid) (encField suf))

/-- `appendEncSuffixEnd` has strictly positive state count. -/
theorem appendEncSuffixEnd_len_pos (k_src k_mid : Nat) (suf : Word) :
    0 < (appendEncSuffixEnd k_src k_mid suf).len := by
  simp [appendEncSuffixEnd, mapScanIrred_len_pos]

/-- Execute `appendEncSuffixEnd` in `O(S^2)` steps, extending `acc` with `encField (x ++ suf)`. -/
theorem appendEncSuffixEnd_exec {p : Program} (pre : List Word) (x : Word)
    (mid : List Word) (acc suf : Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (appendEncSuffixEnd pre.length mid.length suf) p base exits)
    (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + x.length + fieldsCost mid + acc.length + suf.length + 10
    ∃ t M', t ≤ 4 * fieldsCost pre + 25 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields (pre ++ x :: mid ++ [acc]) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ x :: mid ++ [acc ++ encField (x ++ suf)]) ++ blanks M') := by
  dsimp only
  set S := fieldsCost pre + x.length + fieldsCost mid + acc.length + suf.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold appendEncSuffixEnd at h
  have i1 := sl h; have i2 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := mapScanIrred_exec pre mid (fun b => [true, b]) x acc rfl rfl i1 L M
  rw [exits1_app, entry_of_pos (appendConstIrred_len_pos _ _)] at e1
  have e1' : Executes (step p) (base, L, none, encodeFields (pre ++ x :: mid ++ [acc]) ++ blanks M)
      t1 (base + (mapScanIrred pre.length mid.length (fun b => [true, b])).len, L, none,
        encodeFields ((pre ++ x :: mid) ++ [acc ++ x.flatMap (fun b => [true, b])]) ++ blanks M1) := by
    simpa only [List.append_assoc, List.cons_append] using e1
  have hlen : (pre ++ x :: mid).length = pre.length + 1 + mid.length := by simp; omega
  obtain ⟨t2, M2, ht2, e2⟩ :=
    appendConstIrred_exec (pre ++ x :: mid) (acc ++ x.flatMap (fun b => [true, b]))
      (encField suf) hlen i2 L M1
  have ht1_b : t1 ≤ 2 * fieldsCost pre + 14 * S ^ 2 := by
    rw [show max ((fun b : Bool => [true, b]) false).length
      ((fun b : Bool => [true, b]) true).length + 1 = 3 from rfl] at ht1
    have hmul := Nat.mul_le_mul (by dsimp only [S]; omega : x.length + 1 ≤ S)
      (by dsimp only [S]; omega : 2 * x.length + 2 * fieldsCost mid +
        2 * (acc.length + x.length * 3) + 3 * 3 + 16 ≤ 12 * S)
    rw [Nat.mul_left_comm S 12 S, ← Nat.pow_two S] at hmul; omega
  have ht2_b : t2 ≤ 2 * fieldsCost pre + 10 * S := by
    rw [fc_app] at ht2; simp [fieldsCost, flatMap_pair_length, encField_length] at ht2
    dsimp only [S]; omega
  refine ⟨t1 + t2, M2, by omega, ?_⟩
  simpa only [encField_append_suf, List.append_assoc, List.cons_append] using execComp e1' e2

attribute [irreducible] appendEncSuffixEnd

/-- Cons step for `packFields`: `packFields (w :: ws) = encField w ++ packFields ws`. -/
theorem packFields_cons (w : Word) (ws : List Word) :
    packFields (w :: ws) = encField w ++ packFields ws := rfl

/-- Empty-list simplification for `packFields`. -/
theorem packFields_nil : packFields [] = [] := rfl

/-- Bit-length of `packFields ws` is at most `2 * fieldsCost ws`. -/
theorem packFields_cost_le (ws : List Word) :
    (packFields ws).length ≤ 2 * fieldsCost ws := by
  induction ws with
  | nil => simp [packFields, fieldsCost]
  | cons w ws ih =>
      simp only [packFields_cons, List.length_append, encField_length, fieldsCost]
      omega

/-- Unpack `[packFields [a, b, c, d]]` into 8 fields `[p0, a, p1, b, p2, c, p3, d]`. -/
def lookupUnpack4 : Block 1 :=
  (unpackNext 0).seq ((unpackNext 2).seq ((unpackNext 4).seq (pushTrans1 firstEncStep 6 0)))

/-- `lookupUnpack4` has strictly positive state count. -/
theorem lookupUnpack4_len_pos : 0 < lookupUnpack4.len := by
  simp [lookupUnpack4, unpackNext_len_pos]

private theorem lookupUnpack4_bound (S c1 c2 c3 c4 t1 t2 t3 t4 : Nat)
    (h1 : c1 ≤ 2 * S) (h2 : c2 ≤ 6 * S) (h3 : c3 ≤ 10 * S) (h4 : c4 ≤ 14 * S)
    (ht1 : t1 ≤ 80 * c1 ^ 2) (ht2 : t2 ≤ 80 * c2 ^ 2)
    (ht3 : t3 ≤ 80 * c3 ^ 2) (ht4 : t4 ≤ 40 * S * c4) :
    t1 + (t2 + (t3 + t4)) ≤ 30000 * S ^ 2 := by
  have p1 := Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left h1 2)
  have p2 := Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left h2 2)
  have p3 := Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left h3 2)
  have p4 : 40 * S * c4 ≤ 560 * S ^ 2 := by
    have := Nat.mul_le_mul_left (40 * S) h4
    rw [show 40 * S * (14 * S) = 560 * S ^ 2 by rw [Nat.pow_two]; ring] at this
    exact this
  rw [Nat.mul_pow, ← Nat.mul_assoc] at p1 p2 p3
  omega

/-- Execute `lookupUnpack4` in `O(S^2)` steps, unpacking 4 packed fields into 8 tape fields. -/
theorem lookupUnpack4_exec {p : Program} (a b c d : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed lookupUnpack4 p base exits) (L : List Symbol) (M : Nat) :
    let p0 := packFields [a, b, c, d]
    let p1 := packFields [b, c, d]
    let p2 := packFields [c, d]
    let p3 := encField d
    let S := fieldsCost [a, b, c, d] + 10
    ∃ t M', t ≤ 30000 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [p0] ++ blanks M)
        t (exits 0, L, none, encodeFields [p0, a, p1, b, p2, c, p3, d] ++ blanks M') := by
  dsimp only
  set p0 := packFields [a, b, c, d]; set p1 := packFields [b, c, d]
  set p2 := packFields [c, d]; set p3 := encField d
  set S := fieldsCost [a, b, c, d] + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  unfold lookupUnpack4 at h
  have i1 := sl h; have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right; have i4 := h.seq_right.seq_right.seq_right
  have hp0 : p0 = encField a ++ p1 := by simp [p0, p1, packFields_cons]
  have hp1 : p1 = encField b ++ p2 := by simp [p1, p2, packFields_cons]
  have hp2 : p2 = encField c ++ p3 := by simp [p2, p3, packFields_cons, packFields_nil]
  obtain ⟨t1, M1, ht1, e1⟩ := unpackNext_exec [] a p1 i1 L M
  rw [← hp0, List.nil_append, exits1_app, entry_seq, entry_of_pos (unpackNext_len_pos 2)] at e1
  rw [← hp0] at ht1
  obtain ⟨t2, M2, ht2, e2⟩ := unpackNext_exec [p0, a] b p2 i2 L M1
  rw [← hp1, exits1_app, entry_seq, entry_of_pos (unpackNext_len_pos 4)] at e2
  rw [← hp1] at ht2
  obtain ⟨t3, M3, ht3, e3⟩ := unpackNext_exec [p0, a, p1, b] c p3 i3 L M2
  rw [← hp2, exits1_app, entry_of_pos (pushTrans1_len_pos _ _ _)] at e3
  rw [← hp2] at ht3
  have hm1 : ∀ (s : Fin 3) (x : Bool), (firstEncStep s x).2.length ≤ 1 := by
    intro s x; unfold firstEncStep; split_ifs <;> simp
  obtain ⟨t4, M4, ht4, e4⟩ :=
    pushTrans1_exec (by decide : 0 < 3) firstEncStep hm1 [p0, a, p1, b, p2, c] [] p3 i4 L M3
  rw [show (p3.foldl (streamFoldStep firstEncStep) (⟨0, by decide⟩, [])).2 = d by
    rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
    simpa [p3] using congrArg Prod.snd (foldl_firstEncStep d [] [])] at e4
  have hlp0 : p0.length ≤ 2 * fieldsCost [a, b, c, d] := packFields_cost_le _
  have hlp1 : p1.length ≤ 2 * fieldsCost [b, c, d] := packFields_cost_le _
  have hlp2 : p2.length ≤ 2 * fieldsCost [c, d] := packFields_cost_le _
  have hlp3 : p3.length ≤ 2 * fieldsCost [d] := by simp [p3, fieldsCost, encField_length]
  have hS_lens : a.length ≤ S ∧ b.length ≤ S ∧ c.length ≤ S ∧ d.length ≤ S ∧
      fieldsCost [b, c, d] ≤ fieldsCost [a, b, c, d] ∧ fieldsCost [c, d] ≤ fieldsCost [a, b, c, d] ∧
      fieldsCost [d] ≤ fieldsCost [a, b, c, d] := by
    dsimp only [S]; simp [fieldsCost]; omega
  have hc1 : fieldsCost [] + p0.length + 10 ≤ 2 * S := by simp [fieldsCost]; dsimp only [S]; omega
  have hc2 : fieldsCost [p0, a] + p1.length + 10 ≤ 6 * S := by simp [fieldsCost]; dsimp only [S]; omega
  have hc3 : fieldsCost [p0, a, p1, b] + p2.length + 10 ≤ 10 * S := by simp [fieldsCost]; dsimp only [S]; omega
  have hc4 : fieldsCost ([p0, a, p1, b, p2, c] ++ [p3]) + (1 + 1) + 10 ≤ 14 * S := by
    rw [fc_app]; simp [fieldsCost]; dsimp only [S]; omega
  have ht4' : t4 ≤ 40 * S * (fieldsCost ([p0, a, p1, b, p2, c] ++ [p3]) + (1 + 1) + 10) :=
    Nat.le_trans ht4 (Nat.mul_le_mul_right _ (by dsimp only [S]; omega : 10 * (p3.length + 1) * (1 + 1) ≤ 40 * S))
  have htot := lookupUnpack4_bound S _ _ _ _ t1 t2 t3 t4 hc1 hc2 hc3 hc4
    (by simpa [hp0] using ht1) (by simpa [hp1] using ht2) (by simpa [hp2] using ht3) ht4'
  exact ⟨t1 + (t2 + (t3 + t4)), M4, htot,
    execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e1)
      (execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e2)
        (execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e3)
          (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e4)))⟩

attribute [irreducible] lookupUnpack4

private theorem pack4_step_bound (S fc_rest t1 t2 t3 t4 t5 t6 : Nat)
    (hS1 : 1 ≤ S) (hfc : fc_rest ≤ 20 * S)
    (ht1 : t1 ≤ 2 * fc_rest + 2)
    (ht2 : t2 ≤ 4 * fc_rest + 20 * (25 * S) ^ 2)
    (ht3 : t3 ≤ 4 * fc_rest + 20 * (25 * S) ^ 2)
    (ht4 : t4 ≤ 4 * fc_rest + 20 * (25 * S) ^ 2)
    (ht5 : t5 ≤ 4 * fc_rest + 25 * (26 * S) ^ 2)
    (ht6 : t6 ≤ 40 * (30 * S) ^ 3) :
    t1 + (t2 + (t3 + (t4 + (t5 + t6)))) ≤ 2000000 * S ^ 3 := by
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have h1 : t1 ≤ 42 * S := by omega
  have h25 : 20 * (25 * S) ^ 2 = 12500 * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have h26 : 25 * (26 * S) ^ 2 = 16900 * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have h30 : 40 * (30 * S) ^ 3 = 1080000 * S ^ 3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  rw [h25] at ht2 ht3 ht4
  rw [h26] at ht5
  rw [h30] at ht6
  omega

/-- Repack 8 unpacked lookup fields `[p0, a, p1, b, p2, c, p3, d]` back into `[packFields [a, b, c, d]]`. -/
private def lookupRepackSame : Block 1 :=
  (pushFieldIrred 8).seq
    ((appendEncFieldEnd 1 6).seq
      ((appendEncFieldEnd 3 4).seq
        ((appendEncFieldEnd 5 2).seq
          ((appendEncFieldEnd 7 0).seq (dropPrefixFields 8)))))

private theorem lookupRepackSame_len_pos : 0 < lookupRepackSame.len := by
  simp [lookupRepackSame, pushFieldIrred_len_pos]

private theorem lookupRepackSame_exec {p : Program} (p0 a p1 b p2 c p3 d : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed lookupRepackSame p base exits) (L : List Symbol) (M : Nat)
    (hp_len : fieldsCost [p0, a, p1, b, p2, c, p3, d] + 10 ≤ 15 * (fieldsCost [a, b, c, d] + 10)) :
    let S := fieldsCost [a, b, c, d] + 10
    ∃ t M', t ≤ 2000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [p0, a, p1, b, p2, c, p3, d] ++ blanks M)
        t (exits 0, L, none, encodeFields [packFields [a, b, c, d]] ++ blanks M') := by
  dsimp only
  set S := fieldsCost [a, b, c, d] + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  unfold lookupRepackSame at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  set ws8 := [p0, a, p1, b, p2, c, p3, d]
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws8 rfl i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos 1 6)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendEncFieldEnd_exec [p0] a [p1, b, p2, c, p3, d] [] i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos 3 4)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendEncFieldEnd_exec [p0, a, p1] b [p2, c, p3, d] (encField a) i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos 5 2)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ :=
    appendEncFieldEnd_exec [p0, a, p1, b, p2] c [p3, d] (encField a ++ encField b) i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos 7 0)] at e4
  obtain ⟨t5, M5, ht5, e5⟩ :=
    appendEncFieldEnd_exec [p0, a, p1, b, p2, c, p3] d [] (encField a ++ encField b ++ encField c) i5 L M4
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 8)] at e5
  set pk := encField a ++ encField b ++ encField c ++ encField d
  have hpk_eq : pk = packFields [a, b, c, d] := by
    simp [pk, packFields_cons, packFields_nil, List.append_assoc]
  obtain ⟨t6, M6, ht6, e6⟩ := dropPrefixFields_anyL_exec 8 ws8 rfl pk i6 L M5
  rw [hpk_eq] at e6
  have hfc_ws8 : fieldsCost ws8 ≤ 15 * S := by omega
  have haS : a.length ≤ S := by dsimp only [S]; simp [fieldsCost]; omega
  have hbS : b.length ≤ S := by dsimp only [S]; simp [fieldsCost]; omega
  have hcS : c.length ≤ S := by dsimp only [S]; simp [fieldsCost]; omega
  have hdS : d.length ≤ S := by dsimp only [S]; simp [fieldsCost]; omega
  have hpkS : pk.length ≤ 2 * S := by
    rw [hpk_eq]; have := packFields_cost_le [a, b, c, d]; dsimp only [S]; omega
  obtain ⟨hs1, hs2, hs3, hs4⟩ :
      fieldsCost [p0] + a.length + fieldsCost [p1, b, p2, c, p3, d] ≤ fieldsCost ws8 ∧
      fieldsCost [p0, a, p1] + b.length + fieldsCost [p2, c, p3, d] ≤ fieldsCost ws8 ∧
      fieldsCost [p0, a, p1, b, p2] + c.length + fieldsCost [p3, d] ≤ fieldsCost ws8 ∧
      fieldsCost [p0, a, p1, b, p2, c, p3] + d.length ≤ fieldsCost ws8 := by
    simp [ws8, fieldsCost]; omega
  have ht2_b : t2 ≤ 4 * fieldsCost ws8 + 20 * (25 * S) ^ 2 := scale_add_sq_le ht2
    (by simp [ws8, fieldsCost]) (by simp only [List.length_nil]; omega)
  have ht3_b : t3 ≤ 4 * fieldsCost ws8 + 20 * (25 * S) ^ 2 := scale_add_sq_le ht3
    (by simp [ws8, fieldsCost]) (by rw [encField_length]; omega)
  have ht4_b : t4 ≤ 4 * fieldsCost ws8 + 20 * (25 * S) ^ 2 := scale_add_sq_le ht4
    (by simp [ws8, fieldsCost]) (by simp only [List.length_append, encField_length]; omega)
  have ht5_0 : t5 ≤ 4 * fieldsCost ws8 + 20 * (25 * S) ^ 2 := scale_add_sq_le ht5
    (by simp [ws8, fieldsCost])
    (by rw [show fieldsCost [] = 0 from rfl]; simp only [List.length_append, encField_length]; omega)
  have ht5_b : t5 ≤ 4 * fieldsCost ws8 + 25 * (26 * S) ^ 2 := by
    have h25 : 20 * (25 * S) ^ 2 = 12500 * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    have h26 : 25 * (26 * S) ^ 2 = 16900 * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    omega
  have ht6_b : t6 ≤ 40 * (30 * S) ^ 3 := mul_pow_le ht6 (by omega)
  have htot := pack4_step_bound S (fieldsCost ws8) t1 t2 t3 t4 t5 t6 hS1 (by omega) ht1
    ht2_b ht3_b ht4_b ht5_b ht6_b
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6, htot, ?_⟩
  exact execComp (by simpa only [ws8, List.nil_append, List.append_assoc, List.cons_append] using e1)
    (execComp (by simpa only [ws8, List.nil_append, List.append_assoc, List.cons_append] using e2)
      (execComp (by simpa only [ws8, List.nil_append, List.append_assoc, List.cons_append] using e3)
        (execComp (by simpa only [ws8, List.nil_append, List.append_assoc, List.cons_append] using e4)
          (execComp (by simpa only [pk, hpk_eq, ws8, List.nil_append, List.append_assoc,
              List.cons_append] using e5)
            (by simpa only [ws8, List.nil_append, List.append_assoc, List.cons_append] using e6)))))

attribute [irreducible] lookupRepackSame

private theorem lookupWs8_cost_le (a b c d : Word) :
    let p0 := packFields [a, b, c, d]
    let p1 := packFields [b, c, d]
    let p2 := packFields [c, d]
    let p3 := encField d
    fieldsCost [p0, a, p1, b, p2, c, p3, d] + 10 ≤ 15 * (fieldsCost [a, b, c, d] + 10) := by
  have hp0 : (packFields [a, b, c, d]).length ≤ 2 * fieldsCost [a, b, c, d] := packFields_cost_le _
  have hp1 : (packFields [b, c, d]).length ≤ 2 * fieldsCost [a, b, c, d] := by
    have := packFields_cost_le [b, c, d]; simp only [fieldsCost] at this ⊢; omega
  have hp2 : (packFields [c, d]).length ≤ 2 * fieldsCost [a, b, c, d] := by
    have := packFields_cost_le [c, d]; simp only [fieldsCost] at this ⊢; omega
  have hp3 : (encField d).length ≤ 2 * fieldsCost [a, b, c, d] := by
    simp only [encField_length, fieldsCost]; omega
  simp only [fieldsCost] at hp0 hp1 hp2 hp3 ⊢
  omega

/-- Parameterized hit/miss arm of `lookupCmpAndRepack`:
`[..., rest, eqf] ↦ [packFields [rest, b, if hit then [true] else [], d ++ (if hit then [] else [true])]]`. -/
private def lookupOutArm (hit : Bool) : Block 1 :=
  (pushFieldIrred 12).seq
    ((appendEncFieldEnd 10 1).seq
      ((appendEncFieldEnd 3 8).seq
        ((appendConstIrred 12 (encField (if hit then [true] else []))).seq
          ((appendEncSuffixEnd 7 4 (if hit then [] else [true])).seq (dropPrefixFields 12)))))

private theorem lookupOutArm_len_pos (hit : Bool) : 0 < (lookupOutArm hit).len := by
  simp [lookupOutArm, pushFieldIrred_len_pos]

private theorem lookupOutArm_exec (hit : Bool) {p : Program}
    (p0 a p1 b p2 c p3 d cpy entry rest eqf : Word)
    (S : Nat) (hS : rest.length + b.length + d.length + 10 ≤ S)
    (hws : fieldsCost [p0, a, p1, b, p2, c, p3, d, cpy, entry, rest, eqf] ≤ 20 * S)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (lookupOutArm hit) p base exits) (L : List Symbol) (M : Nat) :
    let outF : Word := if hit then [true] else []
    let outD : Word := d ++ (if hit then [] else [true])
    ∃ t M', t ≤ 2000000 * S ^ 3 ∧
      Executes (step p)
        (base, L, none, encodeFields [p0, a, p1, b, p2, c, p3, d, cpy, entry, rest, eqf] ++ blanks M)
        t (exits 0, L, none, encodeFields [packFields [rest, b, outF, outD]] ++ blanks M') := by
  dsimp only
  set outF : Word := if hit then [true] else []
  set sufD : Word := if hit then [] else [true]
  set outD := d ++ sufD
  have hS1 : 1 ≤ S := by omega
  have hS10 : 10 ≤ S := by omega
  have hoF_le : outF.length ≤ 1 := by cases hit <;> simp [outF]
  have hsD_le : sufD.length ≤ 1 := by cases hit <;> simp [sufD]
  unfold lookupOutArm at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  set ws12 := [p0, a, p1, b, p2, c, p3, d, cpy, entry, rest, eqf]
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws12 rfl i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos 10 1)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ :=
    appendEncFieldEnd_exec [p0, a, p1, b, p2, c, p3, d, cpy, entry] rest [eqf] [] i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos 3 8)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ :=
    appendEncFieldEnd_exec [p0, a, p1] b [p2, c, p3, d, cpy, entry, rest, eqf] (encField rest) i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 12 _)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ :=
    appendConstIrred_exec ws12 (encField rest ++ encField b) (encField outF) rfl i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (appendEncSuffixEnd_len_pos 7 4 sufD)] at e4
  obtain ⟨t5, M5, ht5, e5⟩ :=
    appendEncSuffixEnd_exec [p0, a, p1, b, p2, c, p3] d [cpy, entry, rest, eqf]
      (encField rest ++ encField b ++ encField outF) sufD i5 L M4
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 12)] at e5
  set pk := encField rest ++ encField b ++ encField outF ++ encField outD
  have hpk_eq : pk = packFields [rest, b, outF, outD] := by
    simp [pk, packFields_cons, packFields_nil, List.append_assoc]
  obtain ⟨t6, M6, ht6, e6⟩ := dropPrefixFields_anyL_exec 12 ws12 rfl pk i6 L M5
  rw [hpk_eq] at e6
  have hpkS : pk.length ≤ 4 * S := by simp only [pk, outD, List.length_append, encField_length]; omega
  obtain ⟨hs1, hs2, hs3⟩ :
      fieldsCost [p0, a, p1, b, p2, c, p3, d, cpy, entry] + rest.length + fieldsCost [eqf] ≤
        fieldsCost ws12 ∧
      fieldsCost [p0, a, p1] + b.length + fieldsCost [p2, c, p3, d, cpy, entry, rest, eqf] ≤
        fieldsCost ws12 ∧
      fieldsCost [p0, a, p1, b, p2, c, p3] + d.length + fieldsCost [cpy, entry, rest, eqf] ≤
        fieldsCost ws12 := by
    simp [ws12, fieldsCost]; omega
  have ht2_b : t2 ≤ 4 * fieldsCost ws12 + 20 * (25 * S) ^ 2 := scale_add_sq_le ht2
    (by simp [ws12, fieldsCost]) (by simp only [List.length_nil]; omega)
  have ht3_b : t3 ≤ 4 * fieldsCost ws12 + 20 * (25 * S) ^ 2 := scale_add_sq_le ht3
    (by simp [ws12, fieldsCost]) (by rw [encField_length]; omega)
  have ht4_b : t4 ≤ 4 * fieldsCost ws12 + 20 * (25 * S) ^ 2 := by
    have h12 : (encField rest ++ encField b).length ≤ 3 * S := by
      rw [List.length_append, encField_length, encField_length]; omega
    have htr : (encField outF).length ≤ 3 := by simp [encField_length]; omega
    have hsq : 50 * S ≤ 20 * (25 * S) ^ 2 := by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) (25 * S); omega
    omega
  have ht5_b : t5 ≤ 4 * fieldsCost ws12 + 25 * (26 * S) ^ 2 := scale_add_sq_le ht5
    (by simp [ws12, fieldsCost]) (by simp only [List.length_append, encField_length]; omega)
  have ht6_b : t6 ≤ 40 * (30 * S) ^ 3 := mul_pow_le ht6 (by omega)
  have htot := pack4_step_bound S (fieldsCost ws12) t1 t2 t3 t4 t5 t6 hS1 hws ht1
    ht2_b ht3_b ht4_b ht5_b ht6_b
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6, htot,
    execComp (by simpa only [ws12, List.nil_append, List.append_assoc, List.cons_append] using e1)
      (execComp (by simpa only [ws12, List.nil_append, List.append_assoc, List.cons_append] using e2)
        (execComp (by simpa only [ws12, List.nil_append, List.append_assoc, List.cons_append] using e3)
          (execComp (by simpa only [ws12, List.nil_append, List.append_assoc, List.cons_append] using e4)
            (execComp (by simpa only [pk, hpk_eq, outD, ws12, List.nil_append,
              List.append_assoc, List.cons_append] using e5)
              (by simpa only [ws12, List.nil_append, List.append_assoc, List.cons_append] using e6)))))⟩

attribute [irreducible] lookupOutArm

private theorem lookupCmp_bound (S t1 t2 t3 t4 t5 t6 t7 : Nat) (hS1 : 1 ≤ S)
    (ht1 : t1 ≤ 60 * S + 20 * (16 * S) ^ 2)
    (ht2 : t2 ≤ 80 * (17 * S) ^ 2)
    (ht3 : t3 ≤ 80 * S + 20 * (20 * S) ^ 2)
    (ht4 : t4 ≤ 80 * S + 20 * (20 * S) ^ 2)
    (ht5 : t5 ≤ 40 * S + 600000000 * S ^ 4 + 1)
    (ht6 : t6 ≤ 120 * S + 25 * (22 * S) ^ 2)
    (ht7 : t7 ≤ 2000000 * S ^ 3) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) ≤ 700000000 * S ^ 4 := by
  have hS12 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS24 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  have hS34 : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  rw [show 20 * (16 * S) ^ 2 = 5120 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht1
  rw [show 80 * (17 * S) ^ 2 = 23120 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht2
  rw [show 20 * (20 * S) ^ 2 = 8000 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht3 ht4
  rw [show 25 * (22 * S) ^ 2 = 12100 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht6
  omega

/-- Compare head `entry` of `a = encField entry ++ rest` with `b` and emit next packed lookup state. -/
private def lookupCmpAndRepack : Block 1 :=
  (copyFieldEnd 1 6).seq
    ((unpackNext 8).seq
      ((copyFieldEnd 9 1).seq
        ((copyFieldEnd 3 8).seq
          ((acrossFields1_irred 11 eqWordsBlock).seq
            ((nonemptyBranchBlock 11 0).seq2 (lookupOutArm false) (lookupOutArm true))))))

private theorem lookupCmpAndRepack_len_pos : 0 < lookupCmpAndRepack.len := by
  simp [lookupCmpAndRepack, copyFieldEnd_len_pos]

private theorem lookupCmpAndRepack_exec {p : Program} (p0 entry rest p1 b p2 c p3 d : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed lookupCmpAndRepack p base exits) (L : List Symbol) (M : Nat)
    (hp_len : fieldsCost [p0, encField entry ++ rest, p1, b, p2, c, p3, d] + 10 ≤
      15 * (fieldsCost [encField entry ++ rest, b, c, d] + 10)) :
    let a := encField entry ++ rest
    let S := fieldsCost [a, b, c, d] + 10
    let out :=
      if entry == b then packFields [rest, b, [true], d]
      else packFields [rest, b, [], d ++ [true]]
    ∃ t M', t ≤ 700000000 * S ^ 4 ∧
      Executes (step p) (base, L, none, encodeFields [p0, a, p1, b, p2, c, p3, d] ++ blanks M)
        t (exits 0, L, none, encodeFields [out] ++ blanks M') := by
  dsimp only
  set a := encField entry ++ rest
  set S := fieldsCost [a, b, c, d] + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  set ws8 := [p0, a, p1, b, p2, c, p3, d]
  have haS : a.length ≤ S := by dsimp only [S]; simp [fieldsCost]; omega
  have heS : entry.length ≤ a.length := by simp [a, List.length_append, encField_length]; omega
  have hrS : rest.length ≤ a.length := by simp [a, List.length_append]
  have hbS : b.length ≤ S := by dsimp only [S]; simp [fieldsCost]; omega
  have hdS : d.length ≤ S := by dsimp only [S]; simp [fieldsCost]; omega
  have hr_bd_S : rest.length + b.length + d.length + 10 ≤ S := by
    dsimp only [S]; simp only [fieldsCost] at hrS ⊢; omega
  have hfc8 : fieldsCost ws8 ≤ 15 * S := by omega
  unfold lookupCmpAndRepack at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨iBr, iMiss, iHit⟩ := s2p h.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldEnd_exec [p0] a [p1, b, p2, c, p3, d] i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (unpackNext_len_pos 8)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := unpackNext_exec ws8 entry rest i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 9 1)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := copyFieldEnd_exec (ws8 ++ [a]) entry [rest] i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 3 8)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ :=
    copyFieldEnd_exec [p0, a, p1] b [p2, c, p3, d, a, entry, rest, entry] i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 11 eqWordsBlock)] at e4
  set ws11 := ws8 ++ [a, entry, rest]
  obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields1_irred_exec ws11 i5
    (L := L) (R := encodeFields [entry, b] ++ blanks M4)
    (P := fun R' => ∃ M', R' = encodeFields [if entry == b then [true] else []] ++ blanks M')
    (Bnd := 600000000 * S ^ 4)
    (fun {bE eE} hiE => by
      obtain ⟨te, Me, hte, hexe⟩ := eqWordsBlock_exec entry b hiE (leftStack ws11 L) M4
      rw [entry_of_pos eqWordsBlock_len_pos]
      have hebS : entry.length + b.length + 10 ≤ S := by dsimp only [S]; simp [fieldsCost]; omega
      have hte_b : te ≤ 600000000 * S ^ 4 :=
        Nat.le_trans hte (Nat.mul_le_mul_left 600000000 (Nat.pow_le_pow_left hebS 4))
      exact ⟨te, _, hte_b, ⟨Me, rfl⟩, hexe⟩)
  rw [exits1_app, entry_of_pos (by
    have := nonemptyBranchBlock_len_pos 11 0; simp only [Block.seq2]; omega)] at e5
  set eqf : Word := if entry == b then [true] else []
  obtain ⟨t6, M6, ht6, e6⟩ := nonemptyBranchBlock_exec ws11 eqf [] iBr L M5
  have hws11 : fieldsCost ws11 ≤ 19 * S := by rw [fc_app]; simp [ws11, fieldsCost]; omega
  have heqf_le : eqf.length ≤ 1 := by simp only [eqf]; split_ifs <;> simp
  obtain ⟨hs1, hs2⟩ : fieldsCost [p0] + a.length + fieldsCost [p1, b, p2, c, p3, d] ≤ fieldsCost ws8 ∧
      fieldsCost [p0, a, p1] + b.length + fieldsCost [p2, c, p3, d] ≤ fieldsCost ws8 := by
    simp [ws8, fieldsCost]; omega
  have ht1_0 : t1 ≤ 4 * fieldsCost ws8 + 20 * (16 * S) ^ 2 := scale_add_sq_le ht1
    (by simp [ws8, fieldsCost]) (by omega)
  have ht1_b : t1 ≤ 60 * S + 20 * (16 * S) ^ 2 := by omega
  have ht2_b : t2 ≤ 80 * (17 * S) ^ 2 :=
    mul_pow_le ht2 (by change fieldsCost ws8 + a.length + 10 ≤ 17 * S; omega)
  have ht3_0 : t3 ≤ 4 * (20 * S) + 20 * (20 * S) ^ 2 := scale_add_sq_le ht3
    (by rw [fc_app]; simp [fieldsCost]; omega) (by rw [fc_app]; simp [fieldsCost]; omega)
  have ht3_b : t3 ≤ 80 * S + 20 * (20 * S) ^ 2 := by omega
  have ht4_0 : t4 ≤ 4 * (20 * S) + 20 * (20 * S) ^ 2 := scale_add_sq_le ht4
    (by have : fieldsCost [p0, a, p1] ≤ fieldsCost ws8 := by simp [ws8, fieldsCost]
        omega)
    (by
      have hsub_ex : fieldsCost [p2, c, p3, d, a, entry, rest, entry] =
          fieldsCost [p2, c, p3, d] + fieldsCost [a, entry, rest, entry] := by
        simp [fieldsCost, Nat.add_assoc]
      have hfc_ex : fieldsCost [a, entry, rest, entry] ≤ 5 * S := by simp [fieldsCost]; omega
      rw [hsub_ex]; omega)
  have ht4_b : t4 ≤ 80 * S + 20 * (20 * S) ^ 2 := by omega
  have ht5_b : t5 ≤ 40 * S + 600000000 * S ^ 4 + 1 := by omega
  have ht6_0 : t6 ≤ 6 * (20 * S) + 25 * (22 * S) ^ 2 := scale_add_sq_le ht6
    (by omega) (by simp only [fieldsCost]; omega)
  have ht6_b : t6 ≤ 120 * S + 25 * (22 * S) ^ 2 := by omega
  have hws12 : fieldsCost [p0, a, p1, b, p2, c, p3, d, a, entry, rest, eqf] ≤ 20 * S := by
    simp only [fieldsCost] at *; omega
  rw [← List.append_assoc (encodeFields ws11), ← encodeFields_append] at e5
  rw [← List.append_assoc (encodeFields ws11), ← encodeFields_append] at e5
  set pc6 := base + (copyFieldEnd 1 6).len + (unpackNext 8).len + (copyFieldEnd 9 1).len +
    (copyFieldEnd 3 8).len + (acrossFields1_irred 11 eqWordsBlock).len
  obtain ⟨t7, M7, ht7, e67⟩ : ∃ t7 M7, t7 ≤ 2000000 * S ^ 3 ∧
      Executes (step p) (pc6, L, none, encodeFields (ws11 ++ [eqf]) ++ blanks M5) (t6 + t7)
        (exits 0, L, none,
          encodeFields [if entry == b then packFields [rest, b, [true], d]
            else packFields [rest, b, [], d ++ [true]]] ++ blanks M7) := by
    cases heq : (entry == b) with
    | true =>
        have h12t : fieldsCost [p0, a, p1, b, p2, c, p3, d, a, entry, rest, [true]] ≤ 20 * S := by
          simpa only [eqf, heq, ↓reduceIte] using hws12
        obtain ⟨t7, M7, ht7, e7⟩ := lookupOutArm_exec true p0 a p1 b p2 c p3 d a entry rest [true] S
          hr_bd_S h12t iHit L M6
        simp only [↓reduceIte, List.append_nil] at e7
        have he6t : Executes (step p)
            (pc6, L, none, encodeFields (ws11 ++ [eqf]) ++ blanks M5) t6
            (pc6 + (nonemptyBranchBlock 11 0).len + (lookupOutArm false).len, L, none,
              encodeFields [p0, a, p1, b, p2, c, p3, d, a, entry, rest, [true]] ++ blanks M6) := by
          simp only [heq, ↓reduceIte, eqf, List.isEmpty_cons, Bool.false_eq_true, exits2_one] at e6
          rw [entry_of_pos (lookupOutArm_len_pos true)] at e6
          simpa only [pc6, ws11, ws8, eqf, heq, ↓reduceIte, List.nil_append, List.append_assoc,
            List.cons_append] using e6
        refine ⟨t7, M7, ht7, ?_⟩
        simpa only [heq, ↓reduceIte] using execComp he6t e7
    | false =>
        have h12f : fieldsCost [p0, a, p1, b, p2, c, p3, d, a, entry, rest, []] ≤ 20 * S := by
          simpa only [eqf, heq, Bool.false_eq_true, ↓reduceIte] using hws12
        obtain ⟨t7, M7, ht7, e7⟩ := lookupOutArm_exec false p0 a p1 b p2 c p3 d a entry rest [] S
          hr_bd_S h12f iMiss L M6
        simp only [Bool.false_eq_true, ↓reduceIte] at e7
        have he6f : Executes (step p)
            (pc6, L, none, encodeFields (ws11 ++ [eqf]) ++ blanks M5) t6
            (pc6 + (nonemptyBranchBlock 11 0).len, L, none,
              encodeFields [p0, a, p1, b, p2, c, p3, d, a, entry, rest, []] ++ blanks M6) := by
          simp only [heq, Bool.false_eq_true, ↓reduceIte, eqf, List.isEmpty_nil, exits2_zero] at e6
          rw [entry_of_pos (lookupOutArm_len_pos false)] at e6
          simpa only [pc6, ws11, ws8, eqf, heq, Bool.false_eq_true, ↓reduceIte, List.nil_append,
            List.append_assoc, List.cons_append] using e6
        refine ⟨t7, M7, ht7, ?_⟩
        simpa only [heq, Bool.false_eq_true, ↓reduceIte] using execComp he6f e7
  have htot := lookupCmp_bound S t1 t2 t3 t4 t5 t6 t7 hS1 ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b ht7
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))), M7, htot, ?_⟩
  exact execComp (by simpa only [ws8, a, List.nil_append, List.append_assoc, List.cons_append] using e1)
    (execComp (by simpa only [ws11, ws8, a, List.nil_append, List.append_assoc, List.cons_append] using e2)
      (execComp (by simpa only [ws8, a, List.nil_append, List.append_assoc, List.cons_append] using e3)
        (execComp (by simpa only [ws11, ws8, a, List.nil_append,
            List.append_assoc, List.cons_append] using e4)
          (execComp (by simpa only [ws11, ws8, a, List.nil_append,
              List.append_assoc, List.cons_append] using e5)
            (by simpa only [pc6, ws11, ws8, a, List.nil_append, List.append_assoc,
              List.cons_append] using e67)))))

attribute [irreducible] lookupCmpAndRepack

/-- One iteration of the variable-table scan inside `lookupVarBlock`. -/
private def lookupVarStepBlock : Block 1 :=
  lookupUnpack4.seq
    ((nonemptyBranchBlock 5 2).seq2
      ((nonemptyBranchBlock 1 6).seq2 lookupRepackSame lookupCmpAndRepack)
      lookupRepackSame)

private theorem lookupVarStepBlock_len_pos : 0 < lookupVarStepBlock.len := by
  simp [lookupVarStepBlock, lookupUnpack4_len_pos]

private theorem natToBits_beq (u v : Nat) : (natToBits u == natToBits v) = (u == v) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨fun h => by simpa using congrArg bitsToNat h, congrArg natToBits⟩

private def lookupSpecStep (v : Nat) : List Nat × Bool × Nat → List Nat × Bool × Nat
  | (rem, true, idx) => (rem, true, idx)
  | ([], false, idx) => ([], false, idx)
  | (u :: rem, false, idx) => if u == v then (rem, true, idx) else (rem, false, idx + 1)

private theorem lookupStep_bound3 (S t1 t2 t3 : Nat) (hS1 : 1 ≤ S)
    (ht1 : t1 ≤ 30000 * S ^ 2)
    (ht2 : t2 ≤ 120 * S + 5625 * S ^ 2)
    (ht3 : t3 ≤ 2000000 * S ^ 3) :
    t1 + (t2 + t3) ≤ 800000000 * S ^ 4 := by
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS4 : S ^ 3 ≤ S ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  omega

private theorem lookupStep_bound4 (S t1 t2 t3 t4 : Nat) (hS1 : 1 ≤ S)
    (ht1 : t1 ≤ 30000 * S ^ 2)
    (ht2 : t2 ≤ 120 * S + 5625 * S ^ 2)
    (ht3 : t3 ≤ 120 * S + 5625 * S ^ 2)
    (ht4 : t4 ≤ 700000000 * S ^ 4) :
    t1 + (t2 + (t3 + t4)) ≤ 800000000 * S ^ 4 := by
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS4 : S ^ 3 ≤ S ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  omega

private theorem nonempty15_bound {S t fc pre_fc mid_fc src_len : Nat}
    (hfc : fc + 10 ≤ 15 * S) (hsub : pre_fc + src_len + mid_fc ≤ fc)
    (ht : t ≤ 6 * pre_fc + 25 * (pre_fc + src_len + mid_fc + 10) ^ 2) :
    t ≤ 120 * S + 5625 * S ^ 2 := by
  have hs : pre_fc + src_len + mid_fc + 10 ≤ 15 * S := by omega
  have hpow := Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left hs 2)
  have hc15 : 25 * (15 * S) ^ 2 = 5625 * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  omega

private theorem lookupVarStepBlock_exec {p : Program} (rem_vs : List Nat) (v : Nat)
    (found : Bool) (idx : Nat) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed lookupVarStepBlock p base exits) (L : List Symbol) (M : Nat) :
    let cur := packFields (rem_vs.map natToBits)
    let vb := natToBits v
    let fl : Word := if found then [true] else []
    let ix := List.replicate idx true
    let S := fieldsCost [cur, vb, fl, ix] + 10
    let res := lookupSpecStep v (rem_vs, found, idx)
    let st' := packFields [packFields (res.1.map natToBits), vb,
      (if res.2.1 then [true] else []), List.replicate res.2.2 true]
    ∃ t M', t ≤ 800000000 * S ^ 4 ∧
      Executes (step p) (base, L, none, encodeFields [packFields [cur, vb, fl, ix]] ++ blanks M)
        t (exits 0, L, none, encodeFields [st'] ++ blanks M') := by
  dsimp only
  set cur := packFields (rem_vs.map natToBits)
  set vb := natToBits v
  set fl : Word := if found then [true] else []
  set ix := List.replicate idx true
  set S := fieldsCost [cur, vb, fl, ix] + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  unfold lookupVarStepBlock at h
  have i1 := sl h
  obtain ⟨iBrF, iCheckTbl, iRepDone⟩ := s2p h.seq_right
  obtain ⟨iBrT, iRepEmpty, iCmp⟩ := s2p iCheckTbl
  obtain ⟨t1, M1, ht1, e1⟩ := lookupUnpack4_exec cur vb fl ix i1 L M
  rw [exits1_app, entry_of_pos (by
    have := nonemptyBranchBlock_len_pos 5 2; simp only [Block.seq2]; omega)] at e1
  set p0 := packFields [cur, vb, fl, ix]
  set p1 := packFields [vb, fl, ix]
  set p2 := packFields [fl, ix]
  set p3 := encField ix
  have hp_len := lookupWs8_cost_le cur vb fl ix
  cases found with
  | true =>
      obtain ⟨t2, M2, ht2, e2⟩ :=
        nonemptyBranchBlock_exec [p0, cur, p1, vb, p2] [true] [p3, ix] iBrF L M1
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at e2
      rw [exits2_one, entry_of_pos lookupRepackSame_len_pos] at e2
      obtain ⟨t3, M3, ht3, e3⟩ := lookupRepackSame_exec p0 cur p1 vb p2 [true] p3 ix iRepDone L M2 hp_len
      rw [show fieldsCost [cur, vb, [true], ix] + 10 = S from by simp [S, fl]] at ht3
      have hfc8_t : fieldsCost [p0, cur, p1, vb, p2, [true], p3, ix] + 10 ≤ 15 * S := by
        change fieldsCost [p0, cur, p1, vb, p2, fl, p3, ix] + 10 ≤ 15 * S; exact hp_len
      have ht2_b := nonempty15_bound hfc8_t (by simp [fieldsCost]; omega) ht2
      exact ⟨t1 + (t2 + t3), M3, lookupStep_bound3 S t1 t2 t3 hS1 ht1 ht2_b ht3,
        execComp (by simpa only [fl, ↓reduceIte, List.nil_append, List.append_assoc,
            List.cons_append] using e1)
          (execComp (by simpa only [fl, ↓reduceIte, List.nil_append, List.append_assoc,
              List.cons_append] using e2) (by simpa only [fl, lookupSpecStep, ↓reduceIte] using e3))⟩
  | false =>
      obtain ⟨t2, M2, ht2, e2⟩ := nonemptyBranchBlock_exec [p0, cur, p1, vb, p2] [] [p3, ix] iBrF L M1
      simp only [List.isEmpty_nil, ↓reduceIte] at e2
      rw [exits2_zero, entry_of_pos (by
        have := nonemptyBranchBlock_len_pos 1 6; simp only [Block.seq2]; omega)] at e2
      have hfc8_f : fieldsCost [p0, cur, p1, vb, p2, [], p3, ix] + 10 ≤ 15 * S := by
        change fieldsCost [p0, cur, p1, vb, p2, fl, p3, ix] + 10 ≤ 15 * S; exact hp_len
      have ht2_b := nonempty15_bound hfc8_f (by simp [fieldsCost]; omega) ht2
      cases rem_vs with
      | nil =>
          have hcur_nil : cur = [] := by simp [cur, packFields_nil]
          obtain ⟨t3, M3, ht3, e3⟩ := nonemptyBranchBlock_exec [p0] [] [p1, vb, p2, [], p3, ix] iBrT L M2
          simp only [List.isEmpty_nil, ↓reduceIte] at e3
          rw [exits2_zero, entry_of_pos lookupRepackSame_len_pos] at e3
          obtain ⟨t4, M4, ht4, e4⟩ := lookupRepackSame_exec p0 [] p1 vb p2 [] p3 ix iRepEmpty L M3 hp_len
          rw [show fieldsCost [[], vb, [], ix] + 10 = S from by simp [S, cur, fl, packFields_nil]] at ht4
          have ht3_b :=
            nonempty15_bound (by simpa only [← hcur_nil] using hfc8_f) (by simp [fieldsCost]; omega) ht3
          have ht4_4 : t4 ≤ 700000000 * S ^ 4 := by
            have := Nat.pow_le_pow_right hS1 (by decide : 3 ≤ 4); omega
          exact ⟨t1 + (t2 + (t3 + t4)), M4, lookupStep_bound4 S t1 t2 t3 t4 hS1 ht1 ht2_b ht3_b ht4_4,
            execComp (by simpa only [fl, Bool.false_eq_true, ↓reduceIte, List.nil_append,
                List.append_assoc, List.cons_append] using e1)
              (execComp (by simpa only [fl, Bool.false_eq_true, ↓reduceIte, List.nil_append,
                  List.append_assoc, List.cons_append] using e2)
                (execComp (by simpa only [cur, packFields_nil, List.map_nil, List.nil_append,
                    List.append_assoc, List.cons_append] using e3)
                  (by simpa only [cur, fl, lookupSpecStep, packFields_nil, List.map_nil,
                    Bool.false_eq_true, ↓reduceIte] using e4)))⟩
      | cons u rest_vs =>
          set rest_cur := packFields (rest_vs.map natToBits)
          have hcur_eq : cur = encField (natToBits u) ++ rest_cur := by simp [cur, rest_cur, packFields_cons]
          have hcur_ne : cur.isEmpty = false := by rw [hcur_eq]; simp [encField]
          obtain ⟨t3, M3, ht3, e3⟩ := nonemptyBranchBlock_exec [p0] cur [p1, vb, p2, [], p3, ix] iBrT L M2
          simp only [hcur_ne, Bool.false_eq_true, ↓reduceIte] at e3
          rw [exits2_one, entry_of_pos lookupCmpAndRepack_len_pos] at e3
          obtain ⟨t4, M4, ht4, e4⟩ := lookupCmpAndRepack_exec p0 (natToBits u) rest_cur p1 vb p2 [] p3 ix iCmp L M3
            (by rw [← hcur_eq]; exact hfc8_f)
          rw [← hcur_eq, natToBits_beq u v] at e4; rw [← hcur_eq] at ht4
          have ht3_b := nonempty15_bound hfc8_f (by simp [fieldsCost]; omega) ht3
          rw [show fieldsCost [cur, vb, [], ix] + 10 = S from by simp [S, fl]] at ht4
          have hix_succ : ix ++ [true] = List.replicate (idx + 1) true := by simp [ix, List.replicate_add]
          exact ⟨t1 + (t2 + (t3 + t4)), M4, lookupStep_bound4 S t1 t2 t3 t4 hS1 ht1 ht2_b ht3_b ht4,
            execComp (by simpa only [fl, Bool.false_eq_true, ↓reduceIte, List.nil_append,
              List.append_assoc, List.cons_append] using e1) (execComp (by simpa only [fl, Bool.false_eq_true,
                ↓reduceIte, List.nil_append, List.append_assoc, List.cons_append] using e2)
              (execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e3)
                (by cases huv : (u == v) <;> simpa only [lookupSpecStep, huv, Bool.false_eq_true,
                  ↓reduceIte, rest_cur, hix_succ] using e4)))⟩

attribute [irreducible] lookupVarStepBlock

/-- Initialize `[tbl, vb] ↦ [tbl, vb, replicate (tbl.length + 1) true, packFields [tbl, vb, [], []]]`. -/
private def lookupInitBlock : Block 1 :=
  (pushFieldIrred 2).seq
    ((appendConstIrred 2 [true]).seq
      ((mapScanIrred 0 1 (fun _ => [true])).seq
        ((pushFieldIrred 3).seq
          ((appendEncFieldEnd 0 2).seq
            ((appendEncFieldEnd 1 1).seq
              (appendConstIrred 3 (encField [] ++ encField [])))))))

private theorem lookupInitBlock_len_pos : 0 < lookupInitBlock.len := by
  simp [lookupInitBlock, pushFieldIrred_len_pos]

private theorem lookupInitBlock_exec {p : Program} (tbl vb : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed lookupInitBlock p base exits) (L : List Symbol) (M : Nat) :
    let wU := List.replicate (tbl.length + 1) true; let st0 := packFields [tbl, vb, [], []]
    let S := tbl.length + vb.length + 10
    ∃ t M', t ≤ 2000 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [tbl, vb] ++ blanks M)
        t (exits 0, L, none, encodeFields [tbl, vb, wU, st0] ++ blanks M') := by
  dsimp only
  set wU := List.replicate (tbl.length + 1) true; set st0 := packFields [tbl, vb, [], []]
  set S := tbl.length + vb.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold lookupInitBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right; have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [tbl, vb] rfl i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 2 [true])] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec [tbl, vb] [] [true] rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 1 _)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec [] [vb] (fun _ => [true]) tbl [true] rfl rfl i3 L M2
  rw [show [true] ++ tbl.flatMap (fun _ => [true]) = wU by
    rw [hmap_true tbl, show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
    congr 1; omega] at e3
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 3)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec [tbl, vb, wU] rfl i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos 0 2)] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := appendEncFieldEnd_exec [] tbl [vb, wU] [] i5 L M4
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos 1 1)] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := appendEncFieldEnd_exec [tbl] vb [wU] (encField tbl) i6 L M5
  rw [exits1_app, entry_of_pos (appendConstIrred_len_pos 3 _)] at e6
  obtain ⟨t7, M7, ht7, e7⟩ :=
    appendConstIrred_exec [tbl, vb, wU] (encField tbl ++ encField vb) (encField [] ++ encField []) rfl i7 L M6
  rw [show (encField tbl ++ encField vb) ++ (encField [] ++ encField []) = st0 by
    simp [st0, packFields_cons, packFields_nil, List.append_assoc]] at e7
  have hwuL : wU.length ≤ S := by simp [wU, S]; omega
  have ht1_b : t1 ≤ 10 * S := by simp [fieldsCost] at ht1; dsimp only [S]; omega
  have ht2_b : t2 ≤ 10 * S := by simp [fieldsCost] at ht2; dsimp only [S]; omega
  have ht4_b : t4 ≤ 10 * S := by simp [fieldsCost] at ht4; dsimp only [S]; omega
  have ht3_b : t3 ≤ 20 * S ^ 2 := by
    simp only [fieldsCost, List.length_nil, List.length_singleton, Nat.zero_add, Nat.max_self] at ht3
    have hmul := Nat.mul_le_mul (show tbl.length + 1 ≤ S by dsimp only [S]; omega)
      (show 2 * tbl.length + 2 * (vb.length + 2 + 0) + 2 * (1 + tbl.length * (1 + 1)) +
        3 * (1 + 1) + 16 ≤ 10 * S by dsimp only [S]; omega)
    rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul; omega
  have ht5_b : t5 ≤ 180 * S ^ 2 := by
    have hsub : fieldsCost [] + tbl.length + fieldsCost [vb, wU] + ([] : Word).length + 10 ≤ 3 * S := by
      simp [fieldsCost]; dsimp only [S]; omega
    simp only [fieldsCost, List.length_nil] at hsub ht5
    have hm := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hsub 2)
    rw [show 20 * (3 * S) ^ 2 = 180 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at hm; omega
  have ht6_b : t6 ≤ 10 * S + 720 * S ^ 2 := by
    have hsub : fieldsCost [tbl] + vb.length + fieldsCost [wU] + (encField tbl).length + 10 ≤ 6 * S := by
      simp [fieldsCost, encField_length]; dsimp only [S]; omega
    simp only [fieldsCost, encField_length] at hsub ht6
    have hm := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hsub 2)
    rw [show 20 * (6 * S) ^ 2 = 720 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at hm; omega
  have ht7_b : t7 ≤ 20 * S := by simp [fieldsCost, encField_length] at ht7; dsimp only [S]; omega
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))), M7, by omega, ?_⟩
  exact execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e1)
    (execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e2)
      (execComp (by simpa only [wU, List.nil_append, List.append_assoc, List.cons_append] using e3)
        (execComp (by simpa only [wU, List.nil_append, List.append_assoc, List.cons_append] using e4)
          (execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e5)
            (execComp (by simpa only [st0, List.nil_append, List.append_assoc,
              List.cons_append] using e6) e7)))))

attribute [irreducible] lookupInitBlock

/-- Finalize `[tbl, vb, wU, packFields [cur_f, vb, found_f, idx_f]] ↦ [encField found_f ++ encField idx_f]`. -/
private def lookupFinBlock : Block 1 :=
  (unpackNext 3).seq ((unpackNext 5).seq (dropPrefixFields 7))

private theorem lookupFinBlock_len_pos : 0 < lookupFinBlock.len := by
  simp [lookupFinBlock, unpackNext_len_pos]

private theorem lookupFinBlock_exec {p : Program} (tbl vb wU cur_f found_f idx_f : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed lookupFinBlock p base exits) (L : List Symbol) (M : Nat)
    (hwU : wU.length ≤ tbl.length + vb.length + 10)
    (hcf : cur_f.length ≤ tbl.length + 10)
    (hff : found_f.length ≤ 1)
    (hix : idx_f.length ≤ tbl.length + 10) :
    let st_f := packFields [cur_f, vb, found_f, idx_f]
    let S := tbl.length + vb.length + 10
    ∃ t M', t ≤ 10000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [tbl, vb, wU, st_f] ++ blanks M)
        t (exits 0, L, none, encodeFields [encField found_f ++ encField idx_f] ++ blanks M') := by
  dsimp only
  set st_f := packFields [cur_f, vb, found_f, idx_f]
  set r1 := encField vb ++ encField found_f ++ encField idx_f
  set r2 := encField found_f ++ encField idx_f
  set S := tbl.length + vb.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS_cu : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  unfold lookupFinBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := h.seq_right.seq_right
  have hst : st_f = encField cur_f ++ r1 := by simp [st_f, r1, packFields_cons, packFields_nil, List.append_assoc]
  have hr1 : r1 = encField vb ++ r2 := by simp [r1, r2, List.append_assoc]
  obtain ⟨t1, M1, ht1, e1⟩ := unpackNext_exec [tbl, vb, wU] cur_f r1 i1 L M
  rw [← hst] at e1 ht1; rw [exits1_app, entry_seq, entry_of_pos (unpackNext_len_pos 5)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := unpackNext_exec [tbl, vb, wU, st_f, cur_f] vb r2 i2 L M1
  rw [← hr1] at e2 ht2; rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 7)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := dropPrefixFields_anyL_exec 7 [tbl, vb, wU, st_f, cur_f, r1, vb] rfl r2 i3 L M2
  have hr2L : r2.length ≤ 3 * S := by simp only [r2, List.length_append, encField_length]; dsimp only [S]; omega
  have hr1L : r1.length ≤ 6 * S := by simp only [r1, List.length_append, encField_length]; dsimp only [S]; omega
  have hstL : st_f.length ≤ 9 * S := by
    simp only [st_f, packFields_cons, packFields_nil, List.length_append, encField_length, List.length_nil]
    dsimp only [S]; omega
  have ht1_b : t1 ≤ 13520 * S ^ 2 := by
    have := mul_pow_le ht1 (by simp [fieldsCost]; dsimp only [S]; omega :
      fieldsCost [tbl, vb, wU] + st_f.length + 10 ≤ 13 * S)
    rwa [show 80 * (13 * S) ^ 2 = 13520 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at this
  have ht2_b : t2 ≤ 32000 * S ^ 2 := by
    have := mul_pow_le ht2 (by simp [fieldsCost]; dsimp only [S]; omega :
      fieldsCost [tbl, vb, wU, st_f, cur_f] + r1.length + 10 ≤ 20 * S)
    rwa [show 80 * (20 * S) ^ 2 = 32000 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at this
  have ht3_b : t3 ≤ 703040 * S ^ 3 := by
    have := mul_pow_le ht3 (by simp [fieldsCost]; dsimp only [S]; omega :
      fieldsCost [tbl, vb, wU, st_f, cur_f, r1, vb] + r2.length + 10 ≤ 26 * S)
    rwa [show 40 * (26 * S) ^ 3 = 703040 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at this
  exact ⟨t1 + (t2 + t3), M3, by omega, by
    simpa only [st_f, r2] using
      execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e1)
        (execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e2)
          (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e3))⟩

attribute [irreducible] lookupFinBlock

/-- Look up variable `v` (`vb = natToBits v`) in `tbl = packFields (vs.map natToBits)`, returning
`[encField (if v ∈ vs then [true] else []) ++ encField (List.replicate ((addUniqueVar vs v).idxOf v) true)]`. -/
private def lookupVarBlock : Block 1 :=
  lookupInitBlock.seq ((acrossFields1_irred 2 (runWheel lookupVarStepBlock)).seq lookupFinBlock)

private theorem lookupVarBlock_len_pos : 0 < lookupVarBlock.len := by
  simp [lookupVarBlock, lookupInitBlock_len_pos]

private theorem lookupSpecStep_iter (v : Nat) :
    ∀ (k : Nat) (vs_rem : List Nat) (found : Bool) (idx : Nat),
      vs_rem.Nodup →
      let r := Nat.iterate (lookupSpecStep v) k (vs_rem, found, idx)
      (∃ pfx, vs_rem = pfx ++ r.1) ∧
      r.2.2 ≤ idx + vs_rem.length ∧
      (found = true → r = (vs_rem, true, idx)) ∧
      (found = false → vs_rem.length ≤ k →
        r.2.1 = decide (v ∈ vs_rem) ∧
        r.2.2 = idx + vs_rem.idxOf v)
  | 0, vs_rem, found, idx, _ => by
      refine ⟨⟨[], by simp⟩, Nat.le_add_right _ _, fun hf => by subst hf; rfl, fun hf hlen => by
        subst hf; obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen); simp [List.idxOf_nil]⟩
  | k + 1, vs_rem, found, idx, hnd => by
      rw [Function.iterate_succ_apply]
      cases found with
      | true =>
          have ih := lookupSpecStep_iter v k vs_rem true idx hnd
          simp only [lookupSpecStep] at ih ⊢
          exact ⟨ih.1, ih.2.1, fun _ => ih.2.2.1 trivial, fun h => Bool.noConfusion h⟩
      | false =>
          cases vs_rem with
          | nil =>
              simp only [lookupSpecStep]
              have ih := lookupSpecStep_iter v k [] false idx List.nodup_nil
              exact ⟨ih.1, ih.2.1, fun h => Bool.noConfusion h, fun _ _ => by
                simpa [List.idxOf_nil] using ih.2.2.2 rfl (Nat.zero_le k)⟩
          | cons u tl =>
              have hnd_tl := (List.nodup_cons.mp hnd).2
              by_cases huv : u = v
              · have heq : (u == v) = true := beq_iff_eq.mpr huv
                have ih := lookupSpecStep_iter v k tl true idx hnd_tl
                simp only [lookupSpecStep, heq, ↓reduceIte] at ih ⊢
                obtain ⟨pfx, hpfx⟩ := ih.1
                refine ⟨⟨u :: pfx, by (conv_lhs => rw [hpfx]); simp only [List.cons_append]⟩,
                  Nat.le_trans ih.2.1 (Nat.le_succ _),
                  fun h => by contradiction, fun _ _ => ?_⟩
                rw [ih.2.2.1 trivial, huv]
                simp [List.mem_cons, List.idxOf_cons_self]
              · have hne : (u == v) = false := beq_false_of_ne huv
                have ih := lookupSpecStep_iter v k tl false (idx + 1) hnd_tl
                simp only [lookupSpecStep, hne, Bool.false_eq_true, ↓reduceIte] at ih
                dsimp only [lookupSpecStep]
                simp only [hne, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨pfx, hpfx⟩ := ih.1
                refine ⟨⟨u :: pfx, by (conv_lhs => rw [hpfx]); simp only [List.cons_append]⟩,
                  ?_, fun h => by contradiction, fun _ hlen => ?_⟩
                · have := ih.2.1; simp only [List.length_cons]; omega
                · obtain ⟨hf_tl, hi_tl⟩ := ih.2.2.2 trivial (by simp only [List.length_cons] at hlen; omega)
                  have hmem : decide (v ∈ u :: tl) = decide (v ∈ tl) := by simp [List.mem_cons, Ne.symm huv]
                  have hidx : (u :: tl).idxOf v = tl.idxOf v + 1 := by simp [List.idxOf_cons, hne]
                  exact ⟨by rw [hf_tl, hmem], by rw [hi_tl, hidx]; omega⟩

/-- Every word list has length at most its packed representation `(packFields ws).length`. -/
theorem packFields_map_length_ge :
    ∀ ws : List Word, ws.length ≤ (packFields ws).length
  | [] => le_rfl
  | w :: ws => by
      have ih := packFields_map_length_ge ws
      simp only [packFields_cons, List.length_cons, List.length_append, encField_length]
      omega

/-- `packFields` distributes over list append (`flatMap`). -/
theorem packFields_append (a b : List Word) :
    packFields (a ++ b) = packFields a ++ packFields b :=
  List.flatMap_append

private theorem idxOf_not_mem :
    ∀ (xs : List Nat) (v : Nat), v ∉ xs → xs.idxOf v = xs.length
  | [], _, _ => rfl
  | u :: xs, v, h => by
      have huv : u ≠ v := fun he => h (he ▸ List.mem_cons_self)
      have hne : (u == v) = false := beq_false_of_ne huv
      have ih := idxOf_not_mem xs v (fun hm => h (List.mem_cons_of_mem u hm))
      simp [List.idxOf_cons, hne, ih]

private theorem idxOf_append_single (xs : List Nat) (v : Nat) (h : v ∉ xs) :
    (xs ++ [v]).idxOf v = xs.idxOf v := by
  induction xs with
  | nil => simp [List.idxOf_cons_self]
  | cons u tl ih =>
      have huv : u ≠ v := fun he => h (he ▸ List.mem_cons_self)
      have hne : (u == v) = false := beq_false_of_ne huv
      simp [List.idxOf_cons, hne, ih (fun hm => h (List.mem_cons_of_mem u hm))]

private theorem idxOf_addUniqueVar (vs : List Nat) (v : Nat) :
    (addUniqueVar vs v).idxOf v = vs.idxOf v := by
  have h1 := addUniqueVar_spec_local vs v
  unfold addUniqueVar
  by_cases hm : v ∈ vs
  · simp only [List.contains_iff_mem.mpr hm, ↓reduceIte]
  · have hc : vs.contains v = false := Bool.eq_false_iff.mpr (fun h => hm (List.contains_iff_mem.mp h))
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact idxOf_append_single vs v hm

private theorem lookupVar_bound (S U Bnd t1 t2 t3 fc : Nat) (hS1 : 1 ≤ S)
    (hU : U ≤ S) (hfc : fc ≤ 2 * S) (hBnd : Bnd = 800000000 * (3 * S) ^ 4)
    (ht1 : t1 ≤ 2000 * S ^ 2) (ht2 : t2 ≤ 2 * fc + (U + 1) * (Bnd + 4 * U + 12) + 1)
    (ht3 : t3 ≤ 10000000 * S ^ 3) :
    t1 + (t2 + t3) ≤ 200000000000 * S ^ 5 := by
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS4 : S ^ 3 ≤ S ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS5 : S ^ 4 ≤ S ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have h14 : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS1
  have hmul : (U + 1) * (Bnd + 4 * U + 12) ≤ (2 * S) * (64800000020 * S ^ 4) := by
    refine Nat.mul_le_mul (by omega) ?_
    rw [hBnd, show 800000000 * (3 * S) ^ 4 = 64800000000 * S ^ 4 by rw [Nat.mul_pow, ← Nat.mul_assoc]]; omega
  rw [show (2 * S) * (64800000020 * S ^ 4) = 129600000040 * S ^ 5 by
    rw [show S ^ 5 = S * S ^ 4 from by rw [Nat.pow_succ, Nat.mul_comm]]
    rw [Nat.mul_assoc 2 S, Nat.mul_left_comm S 64800000020, ← Nat.mul_assoc 2 64800000020]] at hmul
  omega

private theorem lookupVarBlock_exec {p : Program} (vs : List Nat) (hnd : vs.Nodup) (v : Nat)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed lookupVarBlock p base exits) (L : List Symbol) (M : Nat) :
    let tbl := packFields (vs.map natToBits)
    let vb := natToBits v
    let found : Word := if v ∈ vs then [true] else []
    let idx_u := List.replicate ((addUniqueVar vs v).idxOf v) true
    let S := tbl.length + vb.length + 10
    ∃ t M', t ≤ 200000000000 * S ^ 5 ∧
      Executes (step p) (base, L, none, encodeFields [tbl, vb] ++ blanks M)
        t (exits 0, L, none, encodeFields [encField found ++ encField idx_u] ++ blanks M') := by
  dsimp only
  set tbl := packFields (vs.map natToBits)
  set vb := natToBits v
  set found : Word := if v ∈ vs then [true] else []
  set idx_u := List.replicate ((addUniqueVar vs v).idxOf v) true
  set S := tbl.length + vb.length + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS25 : S ^ 2 ≤ S ^ 5 := Nat.pow_le_pow_right hS1 (by decide)
  have hS3_5 : S ^ 3 ≤ S ^ 5 := Nat.pow_le_pow_right hS1 (by decide)
  unfold lookupVarBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := h.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := lookupInitBlock_exec tbl vb i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 2 _)] at e1
  set U := tbl.length + 1; set wU := List.replicate U true; set st0 := packFields [tbl, vb, [], []]
  have hvs_len_le : vs.length ≤ tbl.length := by simpa [tbl] using packFields_map_length_ge (vs.map natToBits)
  let Rel : Nat → List Symbol → Prop := fun k R =>
    let r := Nat.iterate (lookupSpecStep v) k (vs, false, 0)
    ∃ M_k, R = encodeFields [packFields [packFields (r.1.map natToBits), vb,
      if r.2.1 then [true] else [], List.replicate r.2.2 true]] ++ blanks M_k
  set Bnd := 800000000 * (3 * S) ^ 4
  obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields1_irred_exec [tbl, vb] i2
    (L := L) (R := encodeFields [wU] ++ (encodeFields [st0] ++ blanks M1))
    (P := fun R' => ∃ M', R' = encodeFields [wU] ++
      (let r := Nat.iterate (lookupSpecStep v) U (vs, false, 0)
       encodeFields [packFields [packFields (r.1.map natToBits), vb,
         if r.2.1 then [true] else [], List.replicate r.2.2 true]] ++ blanks M'))
    (Bnd := (U + 1) * (Bnd + 4 * U + 12))
    (fun {bW eW} hiW => by
      obtain ⟨tw, Rw, htw, ⟨Mw, hRw⟩, hexw⟩ := runWheel_exec U Rel Bnd
        (fun idx {bI eI} hidx hiI L' R_in hRel => by
          obtain ⟨M_k, rfl⟩ := hRel
          set r := Nat.iterate (lookupSpecStep v) idx (vs, false, 0)
          obtain ⟨pfx, hpfx⟩ := (lookupSpecStep_iter v idx vs false 0 hnd).1
          have hix_le : r.2.2 ≤ 0 + vs.length := (lookupSpecStep_iter v idx vs false 0 hnd).2.1
          have hcur_le : (packFields (r.1.map natToBits)).length ≤ tbl.length := by
            dsimp only [tbl]; rw [hpfx, List.map_append, packFields_append, List.length_append]
            exact Nat.le_add_left _ _
          have hfl_le : (if r.2.1 then ([true] : Word) else []).length ≤ 1 := by cases r.2.1 <;> simp
          have hS_step : fieldsCost [packFields (r.1.map natToBits), vb,
              if r.2.1 then [true] else [], List.replicate r.2.2 true] + 10 ≤ 3 * S := by
            simp only [fieldsCost, List.length_replicate]; dsimp only [S]; omega
          obtain ⟨ti, Mi, hti, exi⟩ := lookupVarStepBlock_exec r.1 v r.2.1 r.2.2 hiI L' M_k
          rw [entry_of_pos lookupVarStepBlock_len_pos]
          refine ⟨ti, _, mul_pow_le hti hS_step, ⟨Mi, ?_⟩, exi⟩
          simp only [Function.iterate_succ_apply', r, vb])
        hiW (leftStack [tbl, vb] L) (encodeFields [st0] ++ blanks M1) ⟨M1, rfl⟩
      rw [hRw] at hexw; exact ⟨tw, _, htw, ⟨Mw, rfl⟩, hexw⟩)
  rw [exits1_app, entry_of_pos lookupFinBlock_len_pos] at e2
  set rU := Nat.iterate (lookupSpecStep v) U (vs, false, 0)
  have hfin_spec := (lookupSpecStep_iter v U vs false 0 hnd).2.2.2 rfl (by dsimp only [U]; omega)
  obtain ⟨pfxU, hpfxU⟩ := (lookupSpecStep_iter v U vs false 0 hnd).1
  have hixU_le : rU.2.2 ≤ 0 + vs.length := (lookupSpecStep_iter v U vs false 0 hnd).2.1
  have hcurU_le : (packFields (rU.1.map natToBits)).length ≤ tbl.length + 10 := by
    have hmp : vs.map natToBits = pfxU.map natToBits ++ rU.1.map natToBits := by
      rw [← List.map_append, ← hpfxU]
    dsimp only [tbl]; rw [hmp, packFields_append, List.length_append]; omega
  obtain ⟨t3, M3, ht3, e3⟩ := lookupFinBlock_exec tbl vb wU (packFields (rU.1.map natToBits))
    (if rU.2.1 then [true] else []) (List.replicate rU.2.2 true) i3 L M2
    (by dsimp only [wU, U]; simp [List.length_replicate]; omega) hcurU_le
    (by cases rU.2.1 <;> simp) (by simp [List.length_replicate]; omega)
  have hfound_eq : (if rU.2.1 then ([true] : Word) else []) = found := by
    dsimp only [found]; rw [hfin_spec.1]; by_cases hm : v ∈ vs <;> simp [hm]
  have hidx_eq : List.replicate rU.2.2 true = idx_u := by
    dsimp only [idx_u]; rw [hfin_spec.2, Nat.zero_add, idxOf_addUniqueVar]
  rw [hfound_eq, hidx_eq] at e3
  have htot := lookupVar_bound S U Bnd t1 t2 t3 (fieldsCost [tbl, vb]) hS1 (by dsimp only [U, S]; omega)
    (by simp [fieldsCost]; dsimp only [S]; omega) rfl ht1 ht2 ht3
  rw [← List.append_assoc (encodeFields [wU]), ← encodeFields_append,
    ← List.append_assoc (encodeFields [tbl, vb]), ← encodeFields_append] at e2
  rw [← List.append_assoc (encodeFields [wU]), ← encodeFields_append,
    ← List.append_assoc (encodeFields [tbl, vb]), ← encodeFields_append, hfound_eq, hidx_eq] at e2
  exact ⟨t1 + (t2 + t3), M3, htot, execComp (by simpa only [st0, wU] using e1)
    (execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e2) e3)⟩

attribute [irreducible] lookupVarBlock

/-- Pack the trailing four fields `[a, b, c, d]` behind `k_pre` prefix fields into
`[packFields [a, b, c, d]]`. -/
def pack4FromEndBlock (k_pre : Nat) : Block 1 :=
  (pushFieldIrred (k_pre + 4)).seq
    ((appendEncFieldEnd k_pre 3).seq
      ((appendEncFieldEnd (k_pre + 1) 2).seq
        ((appendEncFieldEnd (k_pre + 2) 1).seq
          ((appendEncFieldEnd (k_pre + 3) 0).seq
            (dropPrefixFields (k_pre + 4))))))

/-- `pack4FromEndBlock` has strictly positive state count. -/
theorem pack4FromEndBlock_len_pos (k_pre : Nat) : 0 < (pack4FromEndBlock k_pre).len := by
  simp [pack4FromEndBlock, pushFieldIrred_len_pos]

private theorem pack4FromEnd_bound (S fc_pre t1 t2 t3 t4 t5 t6 : Nat)
    (hS1 : 1 ≤ S) (hfc : fc_pre ≤ S)
    (ht1 : t1 ≤ 2 * fc_pre + 2)
    (ht2 : t2 ≤ 4 * S + 20 * (4 * S) ^ 2)
    (ht3 : t3 ≤ 4 * S + 20 * (4 * S) ^ 2)
    (ht4 : t4 ≤ 4 * S + 20 * (4 * S) ^ 2)
    (ht5 : t5 ≤ 4 * S + 20 * (4 * S) ^ 2)
    (ht6 : t6 ≤ 40 * (4 * S) ^ 3) :
    t1 + (t2 + (t3 + (t4 + (t5 + t6)))) ≤ 5000 * S ^ 3 := by
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have c42 : 20 * (4 * S) ^ 2 = 320 * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have c43 : 40 * (4 * S) ^ 3 = 2560 * S ^ 3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  rw [c42] at ht2 ht3 ht4 ht5
  rw [c43] at ht6
  omega

/-- Execute `pack4FromEndBlock` in `O(S^3)` steps, packing `[a, b, c, d]` behind `pre`. -/
theorem pack4FromEndBlock_exec {p : Program} (pre : List Word) (a b c d : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pack4FromEndBlock pre.length) p base exits) (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + fieldsCost [a, b, c, d] + 10
    ∃ t M', t ≤ 5000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields (pre ++ [a, b, c, d]) ++ blanks M)
        t (exits 0, L, none, encodeFields [packFields [a, b, c, d]] ++ blanks M') := by
  dsimp only
  set S := fieldsCost pre + fieldsCost [a, b, c, d] + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  unfold pack4FromEndBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  set ws := pre ++ [a, b, c, d]
  have hlen : ws.length = pre.length + 4 := by simp [ws]
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws hlen i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos pre.length 3)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendEncFieldEnd_exec pre a [b, c, d] [] i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos (pre.length + 1) 2)] at e2
  have hpre_a : (pre ++ [a]).length = pre.length + 1 := by simp
  rw [← hpre_a] at i3
  obtain ⟨t3, M3, ht3, e3⟩ := appendEncFieldEnd_exec (pre ++ [a]) b [c, d] (encField a) i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos (pre.length + 2) 1)] at e3
  have hpre_ab : (pre ++ [a, b]).length = pre.length + 2 := by simp
  rw [← hpre_ab] at i4
  obtain ⟨t4, M4, ht4, e4⟩ :=
    appendEncFieldEnd_exec (pre ++ [a, b]) c [d] (encField a ++ encField b) i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos (pre.length + 3) 0)] at e4
  have hpre_abc : (pre ++ [a, b, c]).length = pre.length + 3 := by simp
  rw [← hpre_abc] at i5
  obtain ⟨t5, M5, ht5, e5⟩ :=
    appendEncFieldEnd_exec (pre ++ [a, b, c]) d [] (encField a ++ encField b ++ encField c) i5 L M4
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos (pre.length + 4))] at e5
  set pk := encField a ++ encField b ++ encField c ++ encField d
  have hpk_eq : pk = packFields [a, b, c, d] := by
    simp [pk, packFields_cons, packFields_nil, List.append_assoc]
  obtain ⟨t6, M6, ht6, e6⟩ := dropPrefixFields_anyL_exec (pre.length + 4) ws hlen pk i6 L M5
  have hS_def : S = fieldsCost pre + a.length + b.length + c.length + d.length + 18 := by
    dsimp only [S]; simp [fieldsCost]; omega
  have hfc_ws : fieldsCost ws ≤ S := by rw [fc_app]; simp [fieldsCost]; omega
  have hpk_le : pk.length ≤ 2 * S := by
    rw [hpk_eq]; have hc := packFields_cost_le [a, b, c, d]; simp only [fieldsCost] at hc; omega
  have ht2_b : t2 ≤ 4 * S + 20 * (4 * S) ^ 2 := scale_add_sq_le ht2
    (by omega) (by simp [fieldsCost]; omega)
  have ht3_b : t3 ≤ 4 * S + 20 * (4 * S) ^ 2 := scale_add_sq_le ht3
    (by rw [fc_app]; simp [fieldsCost]; omega)
    (by rw [fc_app]; simp [fieldsCost, encField_length]; omega)
  have ht4_b : t4 ≤ 4 * S + 20 * (4 * S) ^ 2 := scale_add_sq_le ht4
    (by rw [fc_app]; simp [fieldsCost]; omega)
    (by rw [fc_app]; simp [fieldsCost, encField_length]; omega)
  have ht5_b : t5 ≤ 4 * S + 20 * (4 * S) ^ 2 := scale_add_sq_le ht5
    (by rw [fc_app]; simp [fieldsCost]; omega)
    (by rw [fc_app]; simp [fieldsCost, encField_length]; omega)
  have ht6_b : t6 ≤ 40 * (4 * S) ^ 3 :=
    mul_pow_le ht6 (by omega : fieldsCost ws + pk.length + 10 ≤ 4 * S)
  have htot := pack4FromEnd_bound S (fieldsCost ws) t1 t2 t3 t4 t5 t6 hS1 hfc_ws ht1 ht2_b ht3_b ht4_b ht5_b ht6_b
  have e16 := execComp
    (by simpa only [ws, hpre_a, hpre_ab, hpre_abc, List.nil_append,
      List.append_assoc, List.cons_append] using e1)
    (execComp (by simpa only [ws, hpre_a, hpre_ab, hpre_abc, List.nil_append,
        List.append_assoc, List.cons_append] using e2)
      (execComp (by simpa only [ws, hpre_a, hpre_ab, hpre_abc, List.nil_append,
          List.append_assoc, List.cons_append] using e3)
        (execComp (by simpa only [ws, hpre_a, hpre_ab, hpre_abc, List.nil_append,
            List.append_assoc, List.cons_append] using e4)
          (execComp (by simpa only [pk, ws, hpre_a, hpre_ab, hpre_abc, List.nil_append,
              List.append_assoc, List.cons_append] using e5)
            (by simpa only [pk, ws, hpre_a, hpre_ab, hpre_abc, List.nil_append,
              List.append_assoc, List.cons_append] using e6)))))
  rw [show encField a ++ (encField b ++ (encField c ++ encField d)) = packFields [a, b, c, d] from by
    simp [packFields_cons, packFields_nil, List.append_assoc]] at e16
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6, htot, e16⟩

attribute [irreducible] pack4FromEndBlock

/-- Preserve field `0` (`p0`) while dropping `k_mid` trailing fields. -/
def doneNopBlock (k_mid : Nat) : Block 1 :=
  (copyFieldEnd 0 k_mid).seq (dropPrefixFields (k_mid + 1))

/-- `doneNopBlock` has strictly positive state count. -/
theorem doneNopBlock_len_pos (k_mid : Nat) : 0 < (doneNopBlock k_mid).len := by
  simp [doneNopBlock, copyFieldEnd_len_pos]

/-- Execute `doneNopBlock` in `O(S^3)` steps, collapsing `p0 :: mid` to `[p0]`. -/
theorem doneNopBlock_exec {p : Program} (p0 : Word) (mid : List Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (doneNopBlock mid.length) p base exits) (L : List Symbol) (M : Nat) :
    let S := fieldsCost (p0 :: mid) + 10
    ∃ t M', t ≤ 400 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields (p0 :: mid) ++ blanks M)
        t (exits 0, L, none, encodeFields [p0] ++ blanks M') := by
  dsimp only
  set S := fieldsCost (p0 :: mid) + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  unfold doneNopBlock at h
  have i1 := sl h; have i2 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldEnd_exec [] p0 mid i1 L M
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos (mid.length + 1))] at e1
  obtain ⟨t2, M2, ht2, e2⟩ :=
    dropPrefixFields_anyL_exec (mid.length + 1) (p0 :: mid) (by simp) p0 i2 L M1
  have ht1_b : t1 ≤ 20 * S ^ 2 := by
    have h1 : p0.length + fieldsCost mid + 10 ≤ S := by dsimp only [S]; simp [fieldsCost]
    have hm := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h1 2)
    simp [fieldsCost] at ht1; omega
  have ht2_b : t2 ≤ 320 * S ^ 3 := by
    have h2 : fieldsCost (p0 :: mid) + p0.length + 10 ≤ 2 * S := by dsimp only [S]; simp [fieldsCost]; omega
    have hm := Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left h2 3)
    rw [show 40 * (2 * S) ^ 3 = 320 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at hm
    omega
  exact ⟨t1 + t2, M2, by omega,
    execComp (by simpa only [List.nil_append, List.cons_append] using e1) e2⟩

attribute [irreducible] doneNopBlock

/-- 2-state DFA counting the number of `encField` entries packed inside `packFields ws`. -/
private def countEncFieldsStep (s : Fin 2) (b : Bool) : Fin 2 × Word :=
  if s.val = 0 then (if b then (1, []) else (0, [true])) else (0, [])

private theorem foldl_countEncFieldsStep (ws : List Word) (acc : Word) :
    (packFields ws).foldl (streamFoldStep countEncFieldsStep) (0, acc) =
      (0, acc ++ List.replicate ws.length true) := by
  have hbits : ∀ (bs acc' : Word),
      (bs.flatMap (fun b => [true, b])).foldl (streamFoldStep countEncFieldsStep) (0, acc') = (0, acc') := by
    intro bs acc'; induction bs with
    | nil => simp
    | cons b bs ih =>
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, streamFoldStep,
          show countEncFieldsStep 0 true = (1, []) from rfl, show countEncFieldsStep 1 b = (0, []) from rfl,
          List.append_nil]
        exact ih
  induction ws generalizing acc with
  | nil => simp [packFields]
  | cons w ws ih =>
      simp only [packFields_cons, encField, List.append_assoc, List.singleton_append, List.foldl_append,
        List.foldl_cons, hbits, streamFoldStep, show countEncFieldsStep 0 false = (0, [true]) from rfl]
      rw [ih (acc ++ [true]), List.length_cons, List.replicate_succ, List.append_assoc]; rfl

/-- Shared simple transition emitter for `ws10 = [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl]`,
producing `[packFields [rem_tl, mode', tbl, body ++ bodySuf]]`. -/
private def b2uSimpleEmitBlock (mode' bodySuf : Word) : Block 1 :=
  (copyFieldEnd 9 0).seq
    ((pushFieldIrred 11).seq
      ((appendConstIrred 11 mode').seq
        ((copyFieldEnd 5 6).seq
          ((copyFieldEnd 7 5).seq
            ((appendConstIrred 13 bodySuf).seq
              (pack4FromEndBlock 10))))))

private theorem b2uSimpleEmitBlock_len_pos (mode' bodySuf : Word) :
    0 < (b2uSimpleEmitBlock mode' bodySuf).len := by
  simp [b2uSimpleEmitBlock, copyFieldEnd_len_pos]

private theorem b2uSimpleEmit_bound (S fc10 t1 t2 t3 t4 t5 t6 t7 : Nat)
    (hS1 : 1 ≤ S) (hfc : fc10 ≤ S)
    (ht1 : t1 ≤ 4 * fc10 + 20 * S ^ 2)
    (ht2 : t2 ≤ 4 * S + 2)
    (ht3 : t3 ≤ 2 * S + 4 * S)
    (ht4 : t4 ≤ 4 * fc10 + 20 * (2 * S) ^ 2)
    (ht5 : t5 ≤ 4 * fc10 + 20 * (2 * S) ^ 2)
    (ht6 : t6 ≤ 2 * S + 4 * S)
    (ht7 : t7 ≤ 5000 * (3 * S) ^ 3) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) ≤ 200000 * S ^ 3 := by
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have c2 : 20 * (2 * S) ^ 2 = 80 * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have c3 : 5000 * (3 * S) ^ 3 = 135000 * S ^ 3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  rw [c2] at ht4 ht5
  rw [c3] at ht7
  omega

private theorem b2uSimpleEmitBlock_exec {p : Program}
    (p0 rem p1 mode p2 tbl p3 body mode_tl rem_tl mode' bodySuf : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (b2uSimpleEmitBlock mode' bodySuf) p base exits) (L : List Symbol) (M : Nat) :
    let ws10 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl]
    let S := fieldsCost ws10 + mode'.length + bodySuf.length + 10
    ∃ t M', t ≤ 200000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields ws10 ++ blanks M)
        t (exits 0, L, none, encodeFields [packFields [rem_tl, mode', tbl, body ++ bodySuf]] ++ blanks M') := by
  dsimp only
  set ws10 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl]
  set S := fieldsCost ws10 + mode'.length + bodySuf.length + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  unfold b2uSimpleEmitBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldEnd_exec [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl] rem_tl [] i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 11)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec (ws10 ++ [rem_tl]) rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 11 mode')] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec (ws10 ++ [rem_tl]) [] mode' rfl i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 5 6)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ :=
    copyFieldEnd_exec [p0, rem, p1, mode, p2] tbl [p3, body, mode_tl, rem_tl, rem_tl, mode'] i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 7 5)] at e4
  obtain ⟨t5, M5, ht5, e5⟩ :=
    copyFieldEnd_exec [p0, rem, p1, mode, p2, tbl, p3] body [mode_tl, rem_tl, rem_tl, mode', tbl] i5 L M4
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 13 bodySuf)] at e5
  obtain ⟨t6, M6, ht6, e6⟩ :=
    appendConstIrred_exec (ws10 ++ [rem_tl, mode', tbl]) body bodySuf rfl i6 L M5
  rw [exits1_app, entry_of_pos (pack4FromEndBlock_len_pos 10)] at e6
  obtain ⟨t7, M7, ht7, e7⟩ := pack4FromEndBlock_exec ws10 rem_tl mode' tbl (body ++ bodySuf) i7 L M6
  have hS_ws : fieldsCost ws10 + mode'.length + bodySuf.length + 10 = S := rfl
  have hS_exp := hS_ws; simp only [ws10, fieldsCost] at hS_exp
  have ht1_b : t1 ≤ 4 * fieldsCost ws10 + 20 * S ^ 2 := scale_add_sq_le ht1
    (by simp [ws10, fieldsCost]) (by simp [fieldsCost]; omega)
  have ht2_b : t2 ≤ 4 * S + 2 := by rw [fc_app] at ht2; simp [fieldsCost] at ht2; omega
  have ht3_b : t3 ≤ 2 * S + 4 * S := by rw [fc_app] at ht3; simp [fieldsCost] at ht3; omega
  have ht4_b : t4 ≤ 4 * fieldsCost ws10 + 20 * (2 * S) ^ 2 := scale_add_sq_le ht4
    (by simp [ws10, fieldsCost]) (by simp [fieldsCost]; omega)
  have ht5_b : t5 ≤ 4 * fieldsCost ws10 + 20 * (2 * S) ^ 2 := scale_add_sq_le ht5
    (by simp [ws10, fieldsCost]) (by simp [fieldsCost]; omega)
  have ht6_b : t6 ≤ 2 * S + 4 * S := by rw [fc_app] at ht6; simp [fieldsCost] at ht6; omega
  have ht7_b : t7 ≤ 5000 * (3 * S) ^ 3 := mul_pow_le ht7 (by simp [fieldsCost]; omega)
  have htot := b2uSimpleEmit_bound S (fieldsCost ws10) t1 t2 t3 t4 t5 t6 t7 hS1 (by omega)
    ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b ht7_b
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))), M7, htot,
    execComp (by simpa only [ws10, List.nil_append, List.append_assoc, List.cons_append] using e1)
      (execComp (by simpa only [ws10, List.nil_append, List.append_assoc, List.cons_append] using e2)
        (execComp (by simpa only [ws10, List.nil_append, List.append_assoc, List.cons_append] using e3)
          (execComp (by simpa only [ws10, List.nil_append, List.append_assoc, List.cons_append] using e4)
            (execComp (by simpa only [ws10, List.nil_append, List.append_assoc, List.cons_append] using e5)
              (execComp (by simpa only [ws10, List.nil_append,
                List.append_assoc, List.cons_append] using e6) e7)))))⟩

attribute [irreducible] b2uSimpleEmitBlock

/-- Clause-level transition arm for `b2uStepBlock` (`mode = []`). -/
private def b2uClauseArm : Block 1 :=
  (pushFieldIrred 9).seq
    (seq3 (popHeadBranchBlock 1 7)
      (doneNopBlock 9)
      (b2uSimpleEmitBlock [true] [false, true, false, false])
      (b2uSimpleEmitBlock [false] [true, false, false, true]))

private theorem b2uClauseArm_len_pos : 0 < b2uClauseArm.len := by
  simp [b2uClauseArm, pushFieldIrred_len_pos]

private theorem b2uClauseArm_exec {p : Program} (p0 rem p1 p2 tbl p3 body : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed b2uClauseArm p base exits) (L : List Symbol) (M : Nat) :
    let ws9 := [p0, rem, p1, [], p2, tbl, p3, body, []]
    let S := fieldsCost ws9 + 10
    let out :=
      match rem with
      | [] => p0
      | false :: r => packFields [r, [true], tbl, body ++ [false, true, false, false]]
      | true :: r => packFields [r, [false], tbl, body ++ [true, false, false, true]]
    ∃ t M', t ≤ 8000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields ws9 ++ blanks M)
        t (exits 0, L, none, encodeFields [out] ++ blanks M') := by
  dsimp only
  set ws9 := [p0, rem, p1, [], p2, tbl, p3, body, []]
  set S := fieldsCost ws9 + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS23 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  unfold b2uClauseArm at h
  have i0 := sl h
  obtain ⟨iPop, iE0, iE1, iE2⟩ :=
    seq3_parts h.seq_right (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t0, M0, ht0, e0⟩ := pushFieldIrred_exec ws9 rfl i0 L M
  rw [exits1_app, entry_of_pos (by simp [seq3, Block.seq2_len, popHeadBranchBlock_len_pos])] at e0
  obtain ⟨t1, M1, ht1, e1⟩ :=
    popHeadBranchBlock_exec [p0] [p1, [], p2, tbl, p3, body, []] rem [] iPop L M0
  have hrem_tl : rem.tail.length ≤ rem.length := by cases rem <;> simp
  have hws9_exp : fieldsCost ws9 + 10 ≤ S := by dsimp only [S]; omega
  simp only [ws9, fieldsCost] at hws9_exp
  have ht0_b : t0 ≤ 2 * S := by omega
  have ht1_b : t1 ≤ 2 * fieldsCost [p0] + 20 * S ^ 2 := by
    have hs1 : fieldsCost [p0] + fieldsCost [p1, [], p2, tbl, p3, body, []] + rem.length +
        ([] : Word).length + 10 ≤ S := by simp [fieldsCost]; omega
    have := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hs1 2); omega
  have hp0_le : fieldsCost [p0] ≤ S := by simp [fieldsCost]; omega
  have he0' : Executes (step p) (base, L, none, encodeFields ws9 ++ blanks M) t0
      (base + (pushFieldIrred 9).len, L, none,
        encodeFields ([p0] ++ rem :: ([p1, [], p2, tbl, p3, body, []] ++ [[]])) ++ blanks M0) := by
    simpa only [ws9, List.nil_append, List.append_assoc, List.cons_append] using e0
  cases rem with
  | nil =>
      simp only [List.tail_nil, List.nil_append, exits3_zero] at e1 ⊢
      rw [entry_of_pos (doneNopBlock_len_pos 9)] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := doneNopBlock_exec p0 [[], p1, [], p2, tbl, p3, body, [], []] iE0 L M1
      have ht2_b : t2 ≤ 3200 * S ^ 3 := by
        have h := mul_pow_le ht2 (by simp [fieldsCost]; omega :
          fieldsCost (p0 :: [[], p1, [], p2, tbl, p3, body, [], []]) + 10 ≤ 2 * S)
        rwa [show 400 * (2 * S) ^ 3 = 3200 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at h
      exact ⟨t0 + (t1 + t2), M2, by clear * - hS1 hS2 hS23 ht0_b ht1_b ht2_b hp0_le; omega,
        execComp he0' (execComp (by
          simpa only [List.nil_append, List.append_assoc, List.cons_append] using e1) e2)⟩
  | cons b r =>
      have hs2 : fieldsCost [p0, b :: r, p1, [], p2, tbl, p3, body, [], r] + 15 ≤ 3 * S := by
        simp [fieldsCost]; simp only [List.length_cons] at hws9_exp; omega
      have c3 : 200000 * (3 * S) ^ 3 = 5400000 * S ^ 3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
      have go (mw ow : Word) (hmw : mw.length + ow.length ≤ 5) {bx}
          (iE : Installed (b2uSimpleEmitBlock mw ow) p bx exits)
          (he1' : Executes (step p) (base, L, none, encodeFields ws9 ++ blanks M) (t0 + t1)
            (bx, L, none, encodeFields [p0, b :: r, p1, [], p2, tbl, p3, body, [], r] ++ blanks M1)) :
          ∃ t M', t ≤ 8000000 * S ^ 3 ∧ Executes (step p) (base, L, none, encodeFields ws9 ++ blanks M) t
            (exits 0, L, none, encodeFields [packFields [r, mw, tbl, body ++ ow]] ++ blanks M') := by
        obtain ⟨t2, M2, ht2, e2⟩ := b2uSimpleEmitBlock_exec p0 (b :: r) p1 [] p2 tbl p3 body [] r mw ow iE L M1
        have ht2_b : t2 ≤ 5400000 * S ^ 3 :=
          c3 ▸ mul_pow_le ht2 (by clear * - hs2 hmw; omega)
        exact ⟨(t0 + t1) + t2, M2, by clear * - hS1 hS2 hS23 ht0_b ht1_b ht2_b hp0_le; omega, execComp he1' e2⟩
      cases b
      · exact go [true] [false, true, false, false] (by decide) iE1 (execComp he0' (by
          simpa only [List.tail_cons, List.nil_append, List.append_assoc, List.cons_append,
            exits3_one, entry_of_pos (b2uSimpleEmitBlock_len_pos _ _)] using e1))
      · exact go [false] [true, false, false, true] (by decide) iE2 (execComp he0' (by
          simpa only [List.tail_cons, List.nil_append, List.append_assoc, List.cons_append,
            exits3_two, entry_of_pos (b2uSimpleEmitBlock_len_pos _ _)] using e1))

attribute [irreducible] b2uClauseArm

/-- Variable-table lookup prefix for `b2uLitBodyArm` on `ws11 = [..., tbl, ..., r2]` where
`r2 = natBinPrefix v ++ rest`: unpacks `[vb, rest]`, queries `lookupVarBlock`, and unpacks
`[found_w, encField idx_u, idx_u]`. -/
private def b2uLitLookupSubBlock : Block 1 :=
  (unpackNext 10).seq
    ((copyFieldEnd 5 7).seq
      ((copyFieldEnd 11 2).seq
        ((acrossFields1_irred 13 lookupVarBlock).seq
          ((unpackNext 13).seq
            (pushTrans1 firstEncStep 15 0)))))

private theorem b2uLitLookupSubBlock_len_pos : 0 < b2uLitLookupSubBlock.len := by
  simp [b2uLitLookupSubBlock, unpackNext_len_pos]

private theorem b2uLitLookup_bound (S fc11 t1 t2 t3 t4 t5 t6 : Nat)
    (hS1 : 1 ≤ S) (hfc : fc11 ≤ S)
    (ht1 : t1 ≤ 80 * S ^ 2)
    (ht2 : t2 ≤ 4 * fc11 + 20 * (3 * S) ^ 2)
    (ht3 : t3 ≤ 4 * (2 * S) + 20 * (4 * S) ^ 2)
    (ht4 : t4 ≤ 2 * (5 * S) + 200000000000 * S ^ 5 + 1)
    (ht5 : t5 ≤ 80 * (8 * S) ^ 2)
    (ht6 : t6 ≤ 10 * (3 * S) * 2 * (12 * S)) :
    t1 + (t2 + (t3 + (t4 + (t5 + t6)))) ≤ 250000000000 * S ^ 5 := by
  have hS15 : S ≤ S ^ 5 := Nat.le_self_pow (by decide : 5 ≠ 0) S
  have hS25 : S ^ 2 ≤ S ^ 5 := Nat.pow_le_pow_right hS1 (by decide)
  rw [show 20 * (3 * S) ^ 2 = 180 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht2
  rw [show 20 * (4 * S) ^ 2 = 320 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht3
  rw [show 80 * (8 * S) ^ 2 = 5120 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht5
  rw [show 10 * (3 * S) * 2 * (12 * S) = 720 * S ^ 2 by rw [Nat.pow_two]; ring] at ht6
  omega

private theorem b2uLitLookupSubBlock_exec {p : Program}
    (p0 rem p1 mode p2 tbl p3 body mode_tl rem_tl : Word)
    (vs : List Nat) (hnd : vs.Nodup) (htbl : tbl = packFields (vs.map natToBits))
    (v : Nat) (rest : Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed b2uLitLookupSubBlock p base exits) (L : List Symbol) (M : Nat) :
    let vb := natToBits v
    let r2 := natBinPrefix v ++ rest
    let ws11 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2]
    let found_w : Word := if v ∈ vs then [true] else []
    let idx_u := List.replicate ((addUniqueVar vs v).idxOf v) true
    let res := encField found_w ++ encField idx_u
    let S := fieldsCost ws11 + 10
    ∃ t M', t ≤ 250000000000 * S ^ 5 ∧
      Executes (step p) (base, L, none, encodeFields ws11 ++ blanks M)
        t (exits 0, L, none,
          encodeFields (ws11 ++ [vb, rest, res, found_w, encField idx_u, idx_u]) ++ blanks M') := by
  dsimp only
  set vb := natToBits v
  set r2 := natBinPrefix v ++ rest
  set ws11 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2]
  set found_w : Word := if v ∈ vs then [true] else []
  set idx_u := List.replicate ((addUniqueVar vs v).idxOf v) true
  set res := encField found_w ++ encField idx_u
  set S := fieldsCost ws11 + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  unfold b2uLitLookupSubBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right; have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  have hfc11_exp : fieldsCost ws11 + 10 ≤ S := le_rfl
  simp only [ws11, fieldsCost] at hfc11_exp
  have hr2_le : r2.length + 10 ≤ S := by omega
  have htbl_le : tbl.length + 10 ≤ S := by omega
  have hvb_r2 : vb.length ≤ r2.length := by simp [r2, vb, natBinPrefix_length]; omega
  have hvb_le : vb.length + 10 ≤ S := by omega
  have hrest_r2 : rest.length ≤ r2.length := by simp [r2]
  have hrest_le : rest.length + 10 ≤ S := by omega
  have hix_le : idx_u.length + 10 ≤ S := by
    have hvs_le : vs.length ≤ tbl.length := by simpa [htbl] using packFields_map_length_ge (vs.map natToBits)
    have hidx_lt : (addUniqueVar vs v).idxOf v ≤ vs.length := by
      rw [idxOf_addUniqueVar]
      by_cases hm : v ∈ vs
      · exact Nat.le_of_lt (List.idxOf_lt_length_of_mem hm)
      · rw [idxOf_not_mem vs v hm]
    simp only [idx_u, List.length_replicate]; omega
  have hfw_le : found_w.length ≤ 1 := by dsimp only [found_w]; split_ifs <;> simp
  have hres_le : res.length ≤ 2 * S := by simp only [res, List.length_append, encField_length]; omega
  have heix_le : (encField idx_u).length ≤ 2 * S := by simp only [encField_length]; omega
  have htv_pre : tbl.length + vb.length + 10 ≤ S := by omega
  have hr2_enc : r2 = encField vb ++ rest := rfl
  obtain ⟨t1, M1, ht1, e1⟩ :=
    unpackNext_exec [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl] vb rest i1 L M
  rw [← hr2_enc] at e1 ht1
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 5 7)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ :=
    copyFieldEnd_exec [p0, rem, p1, mode, p2] tbl [p3, body, mode_tl, rem_tl, r2, vb, rest] i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 11 2)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ :=
    copyFieldEnd_exec [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2] vb [rest, tbl] i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 13 lookupVarBlock)] at e3
  set ws13 := ws11 ++ [vb, rest]
  obtain ⟨t4, R4, ht4, ⟨M4, rfl⟩, e4⟩ := acrossFields1_irred_exec ws13 i4
    (L := L) (R := encodeFields [tbl, vb] ++ blanks M3)
    (P := fun R' => ∃ M', R' = encodeFields [res] ++ blanks M')
    (Bnd := 200000000000 * S ^ 5)
    (fun {bV eV} hiV => by
      subst htbl
      obtain ⟨tv, Mv, htv, hexv⟩ := lookupVarBlock_exec vs hnd v hiV (leftStack ws13 L) M3
      rw [entry_of_pos lookupVarBlock_len_pos]
      have htv_b : tv ≤ 200000000000 * S ^ 5 :=
        Nat.le_trans htv (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htv_pre 5))
      exact ⟨tv, _, htv_b, ⟨Mv, rfl⟩, hexv⟩)
  rw [exits1_app, entry_seq, entry_of_pos (unpackNext_len_pos 13)] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := unpackNext_exec ws13 found_w (encField idx_u) i5 L M4
  rw [exits1_app, entry_of_pos (pushTrans1_len_pos firstEncStep 15 0)] at e5
  have hm1 : ∀ (s : Fin 3) (b : Bool), (firstEncStep s b).2.length ≤ 1 := fun s b => by
    unfold firstEncStep; split_ifs <;> simp
  obtain ⟨t6, M6, ht6, e6⟩ :=
    pushTrans1_exec (by decide : 0 < 3) firstEncStep hm1 (ws13 ++ [res, found_w]) [] (encField idx_u) i6 L M5
  rw [show ((encField idx_u).foldl (streamFoldStep firstEncStep) (⟨0, by decide⟩, [])).2 = idx_u by
    rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
    simpa using congrArg Prod.snd (foldl_firstEncStep idx_u [] [])] at e6
  have ht1_b : t1 ≤ 80 * S ^ 2 := mul_pow_le ht1 (by simp [fieldsCost]; omega)
  have ht2_b : t2 ≤ 4 * fieldsCost ws11 + 20 * (3 * S) ^ 2 :=
    scale_add_sq_le ht2 (by simp [ws11, fieldsCost]) (by simp [fieldsCost]; omega)
  have ht3_b : t3 ≤ 4 * (2 * S) + 20 * (4 * S) ^ 2 :=
    scale_add_sq_le ht3 (by simp [fieldsCost]; omega) (by simp [fieldsCost]; omega)
  have hws13_fc : fieldsCost ws13 ≤ 5 * S := by
    rw [show ws13 = ws11 ++ [vb, rest] from rfl, fc_app]; simp [fieldsCost]; omega
  have ht4_b : t4 ≤ 2 * (5 * S) + 200000000000 * S ^ 5 + 1 := by omega
  have ht5_b : t5 ≤ 80 * (8 * S) ^ 2 := mul_pow_le ht5 (by simp [fieldsCost]; omega)
  have ht6_b : t6 ≤ 10 * (3 * S) * 2 * (12 * S) := by
    refine Nat.le_trans ht6 (Nat.mul_le_mul (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 10 ?_)) ?_)
    · simp [encField_length]; omega
    · rw [fc_app, fc_app]; simp [fieldsCost]; omega
  have htot := b2uLitLookup_bound S (fieldsCost ws11) t1 t2 t3 t4 t5 t6 hS1 (by omega)
    ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b
  rw [← List.append_assoc (encodeFields ws13), ← encodeFields_append] at e4
  rw [← List.append_assoc (encodeFields ws13), ← encodeFields_append] at e4
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6, htot,
    execComp (by simpa only [ws11, List.nil_append, List.append_assoc, List.cons_append] using e1)
      (execComp (by simpa only [ws11, List.nil_append, List.append_assoc, List.cons_append] using e2)
        (execComp (by simpa only [ws13, ws11, List.nil_append, List.append_assoc, List.cons_append] using e3)
          (execComp (by simpa only [res, ws13, ws11, List.nil_append,
              List.append_assoc, List.cons_append] using e4)
            (execComp (by simpa only [res, ws13, ws11, List.nil_append,
              List.append_assoc, List.cons_append] using e5)
              (by simpa only [res, ws13, ws11, List.nil_append,
                List.append_assoc, List.cons_append] using e6)))))⟩

attribute [irreducible] b2uLitLookupSubBlock

private def unaryLitPfx (pos : Bool) : Word :=
  if pos then [true, false, false, true, true, true, true]
  else [true, false, true, true, true]

/-- Conditional variable-table update sub-block for `b2uLitAssembleSubBlock`. -/
private def b2uLitStep5Block : Block 1 :=
  (nonemptyBranchBlock 14 5).seq2 (appendEncFieldEnd 11 7) (passJump 0)

private theorem b2uLitStep5Block_len_pos : 0 < b2uLitStep5Block.len := by
  simp only [b2uLitStep5Block, Block.seq2, Nat.add_assoc]
  exact Nat.add_pos_left (nonemptyBranchBlock_len_pos 14 5) _

private theorem b2uLitStep5Block_exec {p : Program} (S : Nat)
    (p0 rem p1 mode p2 tbl p3 body mode_tl rem_tl r2 vb rest res found_w e_ix idx_u : Word)
    (hfw : found_w = [] ∨ found_w = [true])
    (hfc : fieldsCost [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res,
      found_w, e_ix, idx_u] + 10 ≤ S)
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed b2uLitStep5Block p base exits)
    (L : List Symbol) (M4 : Nat) :
    let ws17 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u]
    let tbl' := if found_w.isEmpty then tbl ++ encField vb else tbl
    ∃ t5 M5, t5 ≤ 6 * (2 * S) + 25 * (3 * S) ^ 2 + 12 * S + 20 * (4 * S) ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields (ws17 ++ [rest, [false], tbl]) ++ blanks M4)
        t5 (exits 0, L, none, encodeFields (ws17 ++ [rest, [false], tbl']) ++ blanks M5) := by
  dsimp only
  set ws17 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u]
  set tbl' := if found_w.isEmpty then tbl ++ encField vb else tbl
  have hfc17_exp := hfc; simp only [ws17, fieldsCost] at hfc17_exp
  unfold b2uLitStep5Block at h
  obtain ⟨iBr, iApp, iPass⟩ := h.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
  obtain ⟨t5a, M5a, ht5a, e5a⟩ := nonemptyBranchBlock_exec
    [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res]
    found_w [e_ix, idx_u, rest, [false], tbl] iBr L M4
  have ht5a_0 : t5a ≤ 6 * S + 25 * (3 * S) ^ 2 :=
    scale_add_sq_le ht5a (by simp [fieldsCost]; omega) (by simp [fieldsCost]; omega)
  rcases hfw with rfl | rfl
  · simp only [List.isEmpty_nil, ↓reduceIte, exits2_zero] at e5a
    rw [entry_of_pos (appendEncFieldEnd_len_pos 11 7)] at e5a
    obtain ⟨t5b, M5, ht5b, e5b⟩ := appendEncFieldEnd_exec
      [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2] vb
      [rest, res, [], e_ix, idx_u, rest, [false]] tbl iApp L M5a
    have ht5b_0 : t5b ≤ 4 * (3 * S) + 20 * (4 * S) ^ 2 :=
      scale_add_sq_le ht5b (by simp [fieldsCost]; omega) (by simp [fieldsCost]; omega)
    exact ⟨t5a + t5b, M5, by omega, by
      simpa only [tbl', List.isEmpty_nil, ↓reduceIte] using
        execComp (by simpa only [ws17, List.nil_append, List.append_assoc, List.cons_append] using e5a)
          (by simpa only [ws17, List.nil_append, List.append_assoc, List.cons_append] using e5b)⟩
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, exits2_one] at e5a
    rw [entry_of_pos (passJump_len_pos 0)] at e5a
    have e5b := passJump_exec iPass (L, none, encodeFields (ws17 ++ [rest, [false], tbl]) ++ blanks M5a)
    have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
    exact ⟨t5a + 1, M5a, by omega, by
      simpa only [tbl', List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] using
        execComp (by simpa only [ws17, List.nil_append, List.append_assoc, List.cons_append] using e5a) e5b⟩

attribute [irreducible] b2uLitStep5Block

/-- Trailing body-extension and 4-field repacking tail for `b2uLitAssembleSubBlock`. -/
private def b2uLitAssembleTail (pos : Bool) : Block 1 :=
  (copyFieldEnd 7 12).seq
    ((appendConstIrred 20 (unaryLitPfx pos)).seq
      ((mapScanIrred 16 3 (fun b => [b])).seq
        ((appendConstIrred 20 [false]).seq (pack4FromEndBlock 17))))

private theorem b2uLitAssembleTail_len_pos (pos : Bool) : 0 < (b2uLitAssembleTail pos).len := by
  simp [b2uLitAssembleTail, copyFieldEnd_len_pos]

private theorem b2uLitAssembleTail_exec {p : Program} (S : Nat) (hS1 : 1 ≤ S)
    (pos : Bool) (p0 rem p1 mode p2 tbl p3 body mode_tl rem_tl r2 vb rest res found_w e_ix idx_u tbl' : Word)
    (hfc17_S : fieldsCost [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res,
      found_w, e_ix, idx_u] + 10 ≤ S)
    (htbl'_le : tbl'.length ≤ 2 * S)
    {base : Nat} {exits : Fin 1 → Nat} (h : Installed (b2uLitAssembleTail pos) p base exits)
    (L : List Symbol) (M5 : Nat) :
    let ws17 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u]
    let body' := body ++ unaryLitPfx pos ++ idx_u ++ [false]
    ∃ t M', t ≤ 1200000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields (ws17 ++ [rest, [false], tbl']) ++ blanks M5)
        t (exits 0, L, none, encodeFields [packFields [rest, [false], tbl', body']] ++ blanks M') := by
  dsimp only
  set ws17 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u]
  set ws20 := ws17 ++ [rest, [false], tbl']; set body' := body ++ unaryLitPfx pos ++ idx_u ++ [false]
  have hfc17_exp := hfc17_S; simp only [ws17, fieldsCost] at hfc17_exp
  have h17 : fieldsCost ws17 ≤ S := by clear * - hfc17_S; omega
  have hrest_S : rest.length + 12 ≤ S := by clear * - hfc17_exp; omega
  have hbd_S : body.length ≤ S := by clear * - hfc17_exp; omega
  have hix_S : idx_u.length ≤ S := by clear * - hfc17_exp; omega
  have hup_le : (unaryLitPfx pos).length ≤ 7 := by cases pos <;> decide
  have hbody'_le : body'.length ≤ S := by simp [body']; omega
  have h3 : fieldsCost [rest, [false], tbl'] ≤ 3 * S := by
    clear * - hrest_S htbl'_le; simp [fieldsCost]; omega
  have hfc20 : fieldsCost ws20 ≤ 4 * S := by
    rw [show ws20 = ws17 ++ [rest, [false], tbl'] from rfl, fc_app]; clear * - h17 h3; omega
  unfold b2uLitAssembleTail at h
  have i6 := sl h; have i7 := sl h.seq_right; have i8 := sl h.seq_right.seq_right
  have i9 := sl h.seq_right.seq_right.seq_right; have i10 := h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t6, M6, ht6, e6⟩ := copyFieldEnd_exec [p0, rem, p1, mode, p2, tbl, p3] body
    [mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u, rest, [false], tbl'] i6 L M5
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 20 (unaryLitPfx pos))] at e6
  obtain ⟨t7, M7, ht7, e7⟩ := appendConstIrred_exec ws20 body (unaryLitPfx pos) rfl i7 L M6
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 16 3 _)] at e7
  obtain ⟨t8, M8, ht8, e8⟩ := mapScanIrred_exec
    [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix]
    [rest, [false], tbl'] (fun b => [b]) idx_u (body ++ unaryLitPfx pos) rfl rfl i8 L M7
  rw [hflat_id] at e8; rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 20 [false])] at e8
  obtain ⟨t9, M9, ht9, e9⟩ := appendConstIrred_exec ws20 (body ++ unaryLitPfx pos ++ idx_u) [false] rfl i9 L M8
  rw [exits1_app, entry_of_pos (pack4FromEndBlock_len_pos 17)] at e9
  obtain ⟨t10, M10, ht10, e10⟩ := pack4FromEndBlock_exec ws17 rest [false] tbl' body' i10 L M9
  have ht6_b : t6 ≤ 12 * S + 320 * S ^ 2 := by
    have hpre : fieldsCost [p0, rem, p1, mode, p2, tbl, p3] ≤ S := by
      rw [show ws17 = [p0, rem, p1, mode, p2, tbl, p3] ++
        [body, mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u] from rfl, fc_app] at h17; omega
    have hmid : fieldsCost [p0, rem, p1, mode, p2, tbl, p3] + body.length +
        fieldsCost [mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u, rest, [false], tbl'] + 10 ≤
        4 * S := by
      have heq : fieldsCost ws20 = fieldsCost [p0, rem, p1, mode, p2, tbl, p3] +
          fieldsCost (body :: [mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u, rest,
            [false], tbl']) := by
        rw [show ws20 = [p0, rem, p1, mode, p2, tbl, p3] ++ body ::
          [mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u, rest, [false], tbl'] from rfl, fc_app]
      have hf_cons (x : Word) (xs : List Word) : fieldsCost (x :: xs) = x.length + 2 + fieldsCost xs := rfl
      have h20_10 : fieldsCost ws20 + 10 ≤ 4 * S := by
        rw [show ws20 = ws17 ++ [rest, [false], tbl'] from rfl, fc_app]; clear * - hfc17_S h3; omega
      rw [hf_cons body] at heq; clear * - heq h20_10; omega
    have ht6_0 : t6 ≤ 4 * (3 * S) + 20 * (4 * S) ^ 2 :=
      scale_add_sq_le ht6 (by clear * - hpre hS1; omega) hmid
    rw [show 4 * (3 * S) = 12 * S by omega,
      show 20 * (4 * S) ^ 2 = 320 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht6_0
    exact ht6_0
  have ht7_b : t7 ≤ 10 * S + 26 := by
    clear * - ht7 hfc20 hbd_S hup_le; omega
  have ht8_b : t8 ≤ 16 * S + 500 * S ^ 2 := by
    have hpre : fieldsCost [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest,
        res, found_w, e_ix] ≤ 4 * S := by
      rw [show ws17 = [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest,
        res, found_w, e_ix] ++ [idx_u] from rfl, fc_app] at h17; clear * - h17; omega
    have hp := Nat.mul_le_mul (show idx_u.length + 1 ≤ 5 * S by clear * - hix_S hS1; omega)
      (show 2 * idx_u.length + 2 * fieldsCost [rest, [false], tbl'] +
          2 * ((body ++ unaryLitPfx pos).length + idx_u.length * 2) + 3 * 2 + 16 ≤ 20 * (5 * S) by
        clear * - hix_S hbd_S hup_le h3 hS1; simp only [List.length_append]; omega)
    rw [Nat.mul_left_comm (5 * S) 20 (5 * S), ← Nat.pow_two,
      show 20 * (5 * S) ^ 2 = 500 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at hp
    have hmax : max ([false] : Word).length ([true] : Word).length + 1 = 2 := rfl
    rw [hmax] at ht8; clear * - ht8 hpre hp; omega
  have ht9_b : t9 ≤ 12 * S + 22 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at ht9
    clear * - ht9 hfc20 hbd_S hix_S hup_le; omega
  have ht10_b : t10 ≤ 1080000 * S ^ 3 := by
    have h21_10 : fieldsCost ws17 + fieldsCost [rest, [false], tbl', body'] + 10 ≤ 6 * S := by
      clear * - h17 hrest_S htbl'_le hbody'_le; simp [fieldsCost]; omega
    exact (show 5000 * (6 * S) ^ 3 = 1080000 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]) ▸
      mul_pow_le ht10 h21_10
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have he6 : [p0, rem, p1, mode, p2, tbl, p3] ++ [body, mode_tl, rem_tl, r2, vb, rest, res, found_w,
      e_ix, idx_u, rest, [false], tbl'] ++ [body] = ws20 ++ [body] := rfl
  have he8s : [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res, found_w,
      e_ix] ++ idx_u :: ([rest, [false], tbl'] ++ [body ++ unaryLitPfx pos]) =
      ws20 ++ [body ++ unaryLitPfx pos] := rfl
  have he8e : [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res, found_w,
      e_ix] ++ idx_u :: ([rest, [false], tbl'] ++ [body ++ unaryLitPfx pos ++ idx_u]) =
      ws20 ++ [body ++ unaryLitPfx pos ++ idx_u] := rfl
  have he9e : ws20 ++ [body ++ unaryLitPfx pos ++ idx_u ++ [false]] =
      ws17 ++ [rest, [false], tbl', body'] := rfl
  rw [he6] at e6; rw [he8s, he8e] at e8; rw [he9e] at e9
  exact ⟨t6 + (t7 + (t8 + (t9 + t10))), M10,
    by clear * - hS1 hS2 hS3 ht6_b ht7_b ht8_b ht9_b ht10_b; omega,
    execComp e6 (execComp e7 (execComp e8 (execComp e9 e10)))⟩

attribute [irreducible] b2uLitAssembleTail

/-- Final assembly sub-block for `b2uLitBodyArm`: updates `tbl`, extends `body`,
and packs `[rest, [false], tbl', body']`. -/
private def b2uLitAssembleSubBlock (pos : Bool) : Block 1 :=
  (copyFieldEnd 12 4).seq
    ((pushFieldIrred 18).seq
      ((appendConstIrred 18 [false]).seq
        ((copyFieldEnd 5 13).seq
          (b2uLitStep5Block.seq (b2uLitAssembleTail pos)))))

private theorem b2uLitAssembleSubBlock_len_pos (pos : Bool) : 0 < (b2uLitAssembleSubBlock pos).len := by
  simp [b2uLitAssembleSubBlock, copyFieldEnd_len_pos]

private theorem b2uLitAssembleSubBlock_exec {p : Program}
    (pos : Bool) (p0 rem p1 mode p2 tbl p3 body mode_tl rem_tl r2 vb rest res found_w e_ix idx_u : Word)
    (hfw : found_w = [] ∨ found_w = [true])
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (b2uLitAssembleSubBlock pos) p base exits) (L : List Symbol) (M : Nat) :
    let ws17 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u]
    let tbl' := if found_w.isEmpty then tbl ++ encField vb else tbl
    let body' := body ++ unaryLitPfx pos ++ idx_u ++ [false]
    let S := fieldsCost ws17 + 10
    ∃ t M', t ≤ 1500000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields ws17 ++ blanks M)
        t (exits 0, L, none, encodeFields [packFields [rest, [false], tbl', body']] ++ blanks M') := by
  dsimp only
  set ws17 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u]
  set tbl' := if found_w.isEmpty then tbl ++ encField vb else tbl
  set body' := body ++ unaryLitPfx pos ++ idx_u ++ [false]
  suffices hmain : ∀ S : Nat, fieldsCost ws17 + 10 = S →
      ∃ t M', t ≤ 1500000 * S ^ 3 ∧
        Executes (step p) (base, L, none, encodeFields ws17 ++ blanks M)
          t (exits 0, L, none, encodeFields [packFields [rest, [false], tbl', body']] ++ blanks M') from
    hmain (fieldsCost ws17 + 10) rfl
  intro S hS_def
  have hS1 : 1 ≤ S := by rw [← hS_def]; omega
  unfold b2uLitAssembleSubBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right; have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  have hfc17_S : fieldsCost ws17 + 10 ≤ S := by rw [← hS_def]
  have hfc17_exp := hfc17_S; simp only [ws17, fieldsCost] at hfc17_exp
  have htbl'_le : tbl'.length ≤ 2 * S := by
    dsimp only [tbl']; split_ifs
    · simp only [List.length_append, encField_length]; clear * - hfc17_exp; omega
    · clear * - hfc17_exp; omega
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldEnd_exec
    [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb] rest [res, found_w, e_ix, idx_u] i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 18)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec (ws17 ++ [rest]) rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 18 [false])] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec (ws17 ++ [rest]) [] [false] rfl i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (copyFieldEnd_len_pos 5 13)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := copyFieldEnd_exec [p0, rem, p1, mode, p2] tbl
    [p3, body, mode_tl, rem_tl, r2, vb, rest, res, found_w, e_ix, idx_u, rest, [false]] i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos b2uLitStep5Block_len_pos] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := b2uLitStep5Block_exec S
    p0 rem p1 mode p2 tbl p3 body mode_tl rem_tl r2 vb rest res found_w e_ix idx_u hfw hfc17_S i5 L M4
  rw [exits1_app, entry_of_pos (b2uLitAssembleTail_len_pos pos)] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := b2uLitAssembleTail_exec S hS1 pos
    p0 rem p1 mode p2 tbl p3 body mode_tl rem_tl r2 vb rest res found_w e_ix idx_u tbl' hfc17_S htbl'_le i6 L M5
  have h17 : fieldsCost ws17 ≤ S := by clear * - hfc17_S; omega
  have hrest_S : rest.length + 12 ≤ S := by clear * - hfc17_exp; omega
  have h80 : 20 * (2 * S) ^ 2 = 80 * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have ht1_b : t1 ≤ 4 * S + 80 * S ^ 2 := h80 ▸ scale_add_sq_le ht1
    (by clear * - hfc17_exp; simp [fieldsCost]; omega) (by clear * - hfc17_exp hS1; simp [fieldsCost]; omega)
  have ht2_b : t2 ≤ 4 * S + 2 := by
    rw [fc_app] at ht2
    have hf1 : fieldsCost [rest] = rest.length + 2 := rfl
    rw [hf1] at ht2; clear * - ht2 h17 hrest_S; omega
  have ht3_b : t3 ≤ 4 * S + 10 := by
    rw [fc_app] at ht3
    have hf1 : fieldsCost [rest] = rest.length + 2 := rfl
    rw [hf1] at ht3; simp only [List.length_nil, List.length_cons] at ht3
    clear * - ht3 h17 hrest_S; omega
  have ht4_b : t4 ≤ 4 * S + 80 * S ^ 2 := h80 ▸ scale_add_sq_le ht4
    (by clear * - hfc17_exp; simp [fieldsCost]; omega) (by clear * - hfc17_exp hS1; simp [fieldsCost]; omega)
  rw [show 25 * (3 * S) ^ 2 = 225 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc],
    show 20 * (4 * S) ^ 2 = 320 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht5
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have h17s : [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb] ++
      [rest, res, found_w, e_ix, idx_u] = ws17 := rfl
  have he3e : (ws17 ++ [rest]) ++ [[] ++ [false]] = (ws17 ++ [rest]) ++ [[false]] := rfl
  have he4s : [p0, rem, p1, mode, p2] ++ [tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res,
      found_w, e_ix, idx_u, rest, [false]] = (ws17 ++ [rest]) ++ [[false]] := rfl
  have he4e : ws17 ++ [rest] ++ [[false]] ++ [tbl] = ws17 ++ [rest, [false], tbl] := rfl
  have h17_id : [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res,
      found_w, e_ix, idx_u] = ws17 := rfl
  have he5e : ws17 ++ [rest, [false], if List.isEmpty found_w = true then tbl ++ encField vb else tbl] =
      ws17 ++ [rest, [false], tbl'] := rfl
  rw [h17s] at e1; rw [he3e] at e3; rw [he4s, he4e] at e4; rw [h17_id, he5e] at e5; rw [h17_id] at e6
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6,
    by clear * - hS1 hS2 hS3 ht1_b ht2_b ht3_b ht4_b ht5 ht6; omega,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))⟩

attribute [irreducible] b2uLitAssembleSubBlock

/-- Literal body emitter for `b2uLitStepArm`. -/
private def b2uLitBodyArm (pos : Bool) : Block 1 :=
  b2uLitLookupSubBlock.seq (b2uLitAssembleSubBlock pos)

private theorem b2uLitBodyArm_len_pos (pos : Bool) : 0 < (b2uLitBodyArm pos).len := by
  simp [b2uLitBodyArm, b2uLitLookupSubBlock_len_pos]

private theorem b2uLitBodyArm_exec {p : Program}
    (pos : Bool) (p0 rem p1 mode p2 tbl p3 body mode_tl rem_tl : Word)
    (vs : List Nat) (hnd : vs.Nodup) (htbl : tbl = packFields (vs.map natToBits))
    (v : Nat) (rest : Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (b2uLitBodyArm pos) p base exits) (L : List Symbol) (M : Nat) :
    let r2 := natBinPrefix v ++ rest
    let ws11 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2]
    let vs' := addUniqueVar vs v
    let tbl' := packFields (vs'.map natToBits)
    let body' := body ++ unaryLitPfx pos ++ List.replicate (vs'.idxOf v) true ++ [false]
    let S := fieldsCost ws11 + 10
    ∃ t M', t ≤ 300000000000 * S ^ 5 ∧
      Executes (step p) (base, L, none, encodeFields ws11 ++ blanks M)
        t (exits 0, L, none, encodeFields [packFields [rest, [false], tbl', body']] ++ blanks M') := by
  dsimp only
  set r2 := natBinPrefix v ++ rest; set ws11 := [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2]
  set vs' := addUniqueVar vs v; set tbl' := packFields (vs'.map natToBits)
  set body' := body ++ unaryLitPfx pos ++ List.replicate (vs'.idxOf v) true ++ [false]
  set S := fieldsCost ws11 + 10; have hS1 : 1 ≤ S := by dsimp only [S]; omega
  unfold b2uLitBodyArm at h; have i1 := sl h; have i2 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ :=
    b2uLitLookupSubBlock_exec p0 rem p1 mode p2 tbl p3 body mode_tl rem_tl vs hnd htbl v rest i1 L M
  change t1 ≤ 250000000000 * S ^ 5 at ht1
  rw [exits1_app, entry_of_pos (b2uLitAssembleSubBlock_len_pos pos)] at e1
  set vb := natToBits v; set found_w : Word := if v ∈ vs then [true] else []
  set idx_u := List.replicate (vs'.idxOf v) true; set res := encField found_w ++ encField idx_u
  have hfw : found_w = [] ∨ found_w = [true] := by dsimp only [found_w]; split_ifs <;> simp
  obtain ⟨t2, M2, ht2, e2⟩ := b2uLitAssembleSubBlock_exec pos p0 rem p1 mode p2 tbl p3 body mode_tl rem_tl r2 vb
    rest res found_w (encField idx_u) idx_u hfw i2 L M1
  rw [show (if found_w.isEmpty then tbl ++ encField vb else tbl) = tbl' by
    dsimp only [found_w, tbl', vs', addUniqueVar]
    by_cases hm : v ∈ vs
    · simp [hm, List.contains_iff_mem.mpr hm, htbl]
    · simp [hm, Bool.eq_false_iff.mpr (fun h => hm (List.contains_iff_mem.mp h)),
        htbl, vb, List.map_append, packFields_append, packFields_cons, packFields_nil]] at e2
  have hfc11_exp : fieldsCost ws11 + 10 ≤ S := le_rfl; simp only [ws11, fieldsCost] at hfc11_exp
  have hvb_r2 : vb.length ≤ r2.length := by simp [r2, vb, natBinPrefix_length]; omega
  have hrest_r2 : rest.length ≤ r2.length := by simp [r2]
  have hix_le : idx_u.length + 10 ≤ S := by
    have hvs_le : vs.length ≤ tbl.length := by simpa [htbl] using packFields_map_length_ge (vs.map natToBits)
    have hidx_lt : vs'.idxOf v ≤ vs.length := by
      dsimp only [vs']; rw [idxOf_addUniqueVar]
      by_cases hm : v ∈ vs <;> [exact Nat.le_of_lt (List.idxOf_lt_length_of_mem hm); rw [idxOf_not_mem vs v hm]]
    simp only [idx_u, List.length_replicate]; omega
  have hfw_le : found_w.length ≤ 1 := by rcases hfw with h0 | h0 <;> simp [h0]
  have ht2_b : t2 ≤ 2592000000 * S ^ 5 := by
    have h2 := mul_pow_le ht2 (by simp [fieldsCost, res, encField_length]; omega :
      fieldsCost [p0, rem, p1, mode, p2, tbl, p3, body, mode_tl, rem_tl, r2, vb, rest, res, found_w,
        encField idx_u, idx_u] + 10 ≤ 12 * S)
    rw [show 1500000 * (12 * S) ^ 3 = 2592000000 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at h2
    exact Nat.le_trans h2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (by decide)))
  exact ⟨t1 + t2, M2, by clear * - ht1 ht2_b; omega,
    execComp (by simpa only [ws11, found_w, idx_u, res, vb, List.nil_append,
      List.append_assoc, List.cons_append] using e1) e2⟩

attribute [irreducible] b2uLitBodyArm

/-- Literal-level transition arm for `b2uStepBlock` (`mode = [false]`). -/
private def b2uLitStepArm : Block 1 :=
  (pushFieldIrred 9).seq
    (seq3 (popHeadBranchBlock 1 7)
      (doneNopBlock 9)
      (b2uSimpleEmitBlock [] [false, true, false, false])
      ((pushFieldIrred 10).seq
        (seq3 (popHeadBranchBlock 9 0)
          (doneNopBlock 10)
          (b2uLitBodyArm false)
          (b2uLitBodyArm true))))

private theorem b2uLitStepArm_len_pos : 0 < b2uLitStepArm.len := by
  simp [b2uLitStepArm, pushFieldIrred_len_pos]

private structure B2UState where
  rem : Word
  mode : Fin 3
  vs : List Nat
  body : Word

private def modeWord : Fin 3 → Word
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [false]
  | ⟨2, _⟩ => [true]

private def b2uSpecStep (st : B2UState) : B2UState :=
  match st.mode with
  | ⟨2, _⟩ => st
  | ⟨0, _⟩ =>
      match st.rem with
      | [] => st
      | false :: r => ⟨r, 2, st.vs, st.body ++ [false, true, false, false]⟩
      | true :: r => ⟨r, 1, st.vs, st.body ++ [true, false, false, true]⟩
  | ⟨1, _⟩ =>
      match st.rem with
      | [] => st
      | false :: r => ⟨r, 0, st.vs, st.body ++ [false, true, false, false]⟩
      | true :: r =>
          match parseLiteralBin r with
          | none => st
          | some (l, r') =>
              let vs' := addUniqueVar st.vs l.var
              let idx := vs'.idxOf l.var
              ⟨r', 1, vs', st.body ++ unaryLitPfx l.pos ++ List.replicate idx true ++ [false]⟩

private def ValidLitRem (st : B2UState) : Prop :=
  st.mode = 1 →
    st.rem = [] ∨ (∃ r, st.rem = false :: r) ∨
      (∃ pos v rest, st.rem = true :: pos :: natBinPrefix v ++ rest)

private theorem b2uLitStepArm_bound (S t0 t1 t2 t3 t4 : Nat) (hS1 : 1 ≤ S)
    (ht0 : t0 ≤ 2 * S)
    (ht1 : t1 ≤ 2 * S + 20 * S ^ 2)
    (ht2 : t2 ≤ 4 * S + 2)
    (ht3 : t3 ≤ 2 * (2 * S) + 20 * (2 * S) ^ 2)
    (ht4 : t4 ≤ 300000000000 * (3 * S) ^ 5) :
    t0 + (t1 + (t2 + (t3 + t4))) ≤ 80000000000000 * S ^ 5 := by
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS4 : S ^ 3 ≤ S ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS5 : S ^ 4 ≤ S ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have c2 : 20 * (2 * S) ^ 2 = 80 * S ^ 2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have c5 : 300000000000 * (3 * S) ^ 5 = 72900000000000 * S ^ 5 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  rw [c2] at ht3; rw [c5] at ht4
  omega

private theorem b2uLitStepArm_exec {p : Program} (p0 rem p1 p2 tbl p3 body : Word)
    (vs : List Nat) (hnd : vs.Nodup) (htbl : tbl = packFields (vs.map natToBits))
    (hp0 : p0 = packFields [rem, [false], tbl, body])
    (hrem : rem = [] ∨ (∃ r, rem = false :: r) ∨
      (∃ pos v rest, rem = true :: pos :: natBinPrefix v ++ rest))
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed b2uLitStepArm p base exits) (L : List Symbol) (M : Nat) :
    let ws9 := [p0, rem, p1, [false], p2, tbl, p3, body, []]
    let st := B2UState.mk rem 1 vs body
    let st' := b2uSpecStep st
    let S := fieldsCost ws9 + 10
    ∃ t M', t ≤ 80000000000000 * S ^ 5 ∧
      Executes (step p) (base, L, none, encodeFields ws9 ++ blanks M)
        t (exits 0, L, none,
          encodeFields [packFields [st'.rem, modeWord st'.mode,
            packFields (st'.vs.map natToBits), st'.body]] ++ blanks M') := by
  dsimp only
  set ws9 := [p0, rem, p1, [false], p2, tbl, p3, body, []]
  set S := fieldsCost ws9 + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS4 : S ^ 3 ≤ S ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS5 : S ^ 4 ≤ S ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  unfold b2uLitStepArm at h
  have i0 := sl h
  obtain ⟨iPop, iE0, iE1, iTrueArm⟩ :=
    seq3_parts h.seq_right (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t0, M0, ht0, e0⟩ := pushFieldIrred_exec ws9 rfl i0 L M
  rw [exits1_app, entry_of_pos (by
    simp [seq3, Block.seq2_len, popHeadBranchBlock_len_pos])] at e0
  obtain ⟨t1, M1, ht1, e1⟩ :=
    popHeadBranchBlock_exec [p0] [p1, [false], p2, tbl, p3, body, []] rem [] iPop L M0
  have hws9_exp : fieldsCost ws9 + 10 ≤ S := le_rfl; simp only [ws9, fieldsCost] at hws9_exp
  have ht0_b : t0 ≤ 2 * S := by omega
  have ht1_b : t1 ≤ 2 * S + 20 * S ^ 2 := scale_add_sq_le ht1
    (by simp [fieldsCost]; omega) (by simp [fieldsCost]; omega)
  have he0' : Executes (step p) (base, L, none, encodeFields ws9 ++ blanks M) t0
      (base + (pushFieldIrred 9).len, L, none,
        encodeFields ([p0] ++ rem :: ([p1, [false], p2, tbl, p3, body, []] ++ [[]])) ++ blanks M0) := by
    simpa only [ws9, List.nil_append, List.append_assoc, List.cons_append] using e0
  rcases hrem with rfl | ⟨r, rfl⟩ | ⟨pos, v, rest, rfl⟩
  · simp only [List.tail_nil, List.nil_append, exits3_zero] at e1
    rw [entry_of_pos (doneNopBlock_len_pos 9)] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := doneNopBlock_exec p0 [[], p1, [false], p2, tbl, p3, body, [], []] iE0 L M1
    have ht2_b : t2 ≤ 400 * (2 * S) ^ 3 := mul_pow_le ht2 (by simp [fieldsCost]; omega)
    rw [show 400 * (2 * S) ^ 3 = 3200 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht2_b
    have h35 : 3200 * S ^ 3 ≤ 3200 * S ^ 5 := Nat.mul_le_mul_left 3200 (Nat.le_trans hS4 hS5)
    have h25 : 20 * S ^ 2 ≤ 20 * S ^ 5 := Nat.mul_le_mul_left 20 (Nat.le_trans hS3 (Nat.le_trans hS4 hS5))
    have hsp : b2uSpecStep ⟨[], 1, vs, body⟩ = ⟨[], 1, vs, body⟩ := rfl
    rw [hsp]
    exact ⟨t0 + (t1 + t2), M2, by omega, execComp he0' (execComp
      (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e1)
      (by simpa only [hp0, htbl, modeWord] using e2))⟩
  · simp only [List.tail_cons, List.nil_append, exits3_one] at e1
    rw [entry_of_pos (b2uSimpleEmitBlock_len_pos _ _)] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := b2uSimpleEmitBlock_exec p0 (false :: r) p1 [false] p2 tbl p3 body [] r []
      [false, true, false, false] iE1 L M1
    have hr_le : r.length ≤ (false :: r).length := by simp
    have ht2_b : t2 ≤ 200000 * (3 * S) ^ 3 :=
      mul_pow_le ht2 (by simp [fieldsCost]; simp only [List.length_cons] at hws9_exp; omega)
    rw [show 200000 * (3 * S) ^ 3 = 5400000 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht2_b
    have h35 : 5400000 * S ^ 3 ≤ 5400000 * S ^ 5 :=
      Nat.mul_le_mul_left 5400000 (Nat.le_trans hS4 hS5)
    have h25 : 20 * S ^ 2 ≤ 20 * S ^ 5 := Nat.mul_le_mul_left 20 (Nat.le_trans hS3 (Nat.le_trans hS4 hS5))
    have hsp : b2uSpecStep ⟨false :: r, 1, vs, body⟩ =
        ⟨r, 0, vs, body ++ [false, true, false, false]⟩ := rfl
    rw [hsp]
    exact ⟨t0 + (t1 + t2), M2, by omega, execComp he0' (execComp
      (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e1)
      (by simpa only [htbl, modeWord] using e2))⟩
  · set remFull := true :: pos :: natBinPrefix v ++ rest
    set r1 := pos :: natBinPrefix v ++ rest; set r2 := natBinPrefix v ++ rest
    have hparse : parseLiteralBin r1 = some (⟨v, pos⟩, rest) := by simp [r1, parseLiteralBin, parseNatBin_append]
    dsimp only [remFull] at e1
    change Executes (step p) _ t1
      (exits3 _ _ _ (2 : Fin 3), L, none,
        encodeFields ([p0] ++ [remFull, p1, [false], p2, tbl, p3, body, []] ++ [[] ++ r1]) ++
          blanks M1) at e1
    rw [exits3_two] at e1
    simp only [List.tail_cons, List.nil_append] at e1
    rw [entry_seq, entry_of_pos (pushFieldIrred_len_pos 10)] at e1
    have i2 := sl iTrueArm
    obtain ⟨iPop2, iR0, iRF, iRT⟩ :=
      seq3_parts iTrueArm.seq_right (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    set ws10 := [p0, remFull, p1, [false], p2, tbl, p3, body, [], r1]
    obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec ws10 rfl i2 L M1
    rw [exits1_app, entry_of_pos (by simp [seq3, Block.seq2_len, popHeadBranchBlock_len_pos])] at e2
    set pre9 := [p0, remFull, p1, [false], p2, tbl, p3, body, []]
    obtain ⟨t3, M3, ht3, e3⟩ := popHeadBranchBlock_exec pre9 [] r1 [] iPop2 L M2
    have hpre9 : fieldsCost pre9 + 10 = S := rfl
    have hr1_le : r1.length ≤ remFull.length := by simp [r1, remFull]
    have hr2_le : r2.length ≤ remFull.length := by simp [r2, remFull]; omega
    have ht2_b : t2 ≤ 4 * S + 2 := by
      have : fieldsCost ws10 ≤ 2 * S := by rw [show ws10 = pre9 ++ [r1] from rfl, fc_app]; simp [fieldsCost]; omega
      omega
    have ht3_b : t3 ≤ 2 * (2 * S) + 20 * (2 * S) ^ 2 := scale_add_sq_le ht3
      (by simp [pre9, fieldsCost]; omega) (by simp [pre9, fieldsCost]; omega)
    have hs4 : fieldsCost (ws10 ++ [r2]) + 10 ≤ 3 * S := by
      rw [show ws10 = pre9 ++ [r1] from rfl, fc_app, fc_app]; simp [fieldsCost]; omega
    have hst_eq : b2uSpecStep ⟨remFull, 1, vs, body⟩ =
        ⟨rest, 1, addUniqueVar vs v,
          body ++ unaryLitPfx pos ++ List.replicate ((addUniqueVar vs v).idxOf v) true ++ [false]⟩ := by
      change b2uSpecStep ⟨true :: r1, 1, vs, body⟩ = _
      simp [b2uSpecStep, hparse]
    rw [hst_eq]
    have he3_in : pre9 ++ [r1] ++ [[]] = ws10 ++ [[]] := rfl
    have he3_out : pre9 ++ [r1] ++ [[] ++ r2] = ws10 ++ [r2] := rfl
    have he4_in : [p0, remFull, p1, [false], p2, tbl, p3, body, [], r1, natBinPrefix v ++ rest] =
        ws10 ++ [r2] := rfl
    obtain ⟨t4, M4, ht4, e34⟩ : ∃ t4 M4,
        t4 ≤ 300000000000 * (fieldsCost (ws10 ++ [r2]) + 10) ^ 5 ∧
        Executes (step p)
          (base + (pushFieldIrred 9).len + (popHeadBranchBlock 1 7).len + (doneNopBlock 9).len +
            (b2uSimpleEmitBlock [] [false, true, false, false]).len + (pushFieldIrred 10).len,
            L, none, encodeFields (ws10 ++ [[]]) ++ blanks M2)
          (t3 + t4) (exits 0, L, none, encodeFields [packFields [rest, modeWord 1,
            packFields ((addUniqueVar vs v).map natToBits), body ++ unaryLitPfx pos ++
              List.replicate ((addUniqueVar vs v).idxOf v) true ++ [false]]] ++ blanks M4) := by
      cases pos
      · change Executes (step p) _ t3
          (exits3 _ _ _ (1 : Fin 3), L, none, encodeFields (pre9 ++ [r1] ++ [[] ++ r2]) ++ blanks M3) at e3
        rw [exits3_one, entry_of_pos (b2uLitBodyArm_len_pos false), he3_in, he3_out] at e3
        obtain ⟨t4, M4, ht4, e4⟩ :=
          b2uLitBodyArm_exec false p0 remFull p1 [false] p2 tbl p3 body [] r1 vs hnd htbl v rest iRF L M3
        rw [he4_in, show ([false] : Word) = modeWord 1 from rfl] at e4
        exact ⟨t4, M4, ht4, execComp e3 e4⟩
      · change Executes (step p) _ t3
          (exits3 _ _ _ (2 : Fin 3), L, none, encodeFields (pre9 ++ [r1] ++ [[] ++ r2]) ++ blanks M3) at e3
        rw [exits3_two, entry_of_pos (b2uLitBodyArm_len_pos true), he3_in, he3_out] at e3
        obtain ⟨t4, M4, ht4, e4⟩ :=
          b2uLitBodyArm_exec true p0 remFull p1 [false] p2 tbl p3 body [] r1 vs hnd htbl v rest iRT L M3
        rw [he4_in, show ([false] : Word) = modeWord 1 from rfl] at e4
        exact ⟨t4, M4, ht4, execComp e3 e4⟩
    have ht4_b := mul_pow_le ht4 hs4
    have htot := b2uLitStepArm_bound S t0 t1 t2 t3 t4 hS1 ht0_b ht1_b ht2_b ht3_b ht4_b
    have he1' : Executes (step p)
        (base + (pushFieldIrred 9).len, L, none,
          encodeFields ([p0] ++ remFull :: ([p1, [false], p2, tbl, p3, body, []] ++ [[]])) ++ blanks M0)
        t1
        (base + (pushFieldIrred 9).len + (popHeadBranchBlock 1 7).len + (doneNopBlock 9).len +
          (b2uSimpleEmitBlock [] [false, true, false, false]).len, L, none,
          encodeFields ws10 ++ blanks M1) := by
      simpa only [ws10, remFull, r1, List.nil_append, List.append_assoc, List.cons_append] using e1
    exact ⟨t0 + (t1 + (t2 + (t3 + t4))), M4, htot, execComp he0' (execComp he1' (execComp e2 e34))⟩

attribute [irreducible] b2uLitStepArm

/-- One transition step of the binary-to-unary CNF transducer on packed state
`[packFields [rem, modeWord mode, tbl, body]]`. -/
private def b2uStepBlock : Block 1 :=
  lookupUnpack4.seq
    ((pushFieldIrred 8).seq
      (seq3 (popHeadBranchBlock 3 4) b2uClauseArm b2uLitStepArm (doneNopBlock 8)))

private theorem b2uStepBlock_len_pos : 0 < b2uStepBlock.len := by
  simp [b2uStepBlock, lookupUnpack4_len_pos]

private theorem b2uStepBlock_exec {p : Program} (st : B2UState)
    (hnd : st.vs.Nodup) (hval : ValidLitRem st)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed b2uStepBlock p base exits) (L : List Symbol) (M : Nat) :
    let tbl := packFields (st.vs.map natToBits)
    let st' := b2uSpecStep st
    let S := fieldsCost [st.rem, modeWord st.mode, tbl, st.body] + 10
    ∃ t M', t ≤ 100000000000000000000 * S ^ 5 ∧
      Executes (step p)
        (base, L, none, encodeFields [packFields [st.rem, modeWord st.mode, tbl, st.body]] ++ blanks M)
        t (exits 0, L, none,
          encodeFields [packFields [st'.rem, modeWord st'.mode,
            packFields (st'.vs.map natToBits), st'.body]] ++ blanks M') := by
  dsimp only
  rcases st with ⟨rem, mode, vs, body⟩
  set tbl := packFields (vs.map natToBits)
  set mw := modeWord mode
  set S := fieldsCost [rem, mw, tbl, body] + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS4 : S ^ 3 ≤ S ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS5 : S ^ 4 ≤ S ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  unfold b2uStepBlock at h
  have i1 := sl h; have i2 := sl h.seq_right
  obtain ⟨iPop, iClause, iLit, iDone⟩ :=
    seq3_parts h.seq_right.seq_right (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  set p0 := packFields [rem, mw, tbl, body]
  set p1 := packFields [mw, tbl, body]
  set p2 := packFields [tbl, body]
  set p3 := encField body
  set ws8 := [p0, rem, p1, mw, p2, tbl, p3, body]
  obtain ⟨t1, M1, ht1, e1⟩ := lookupUnpack4_exec rem mw tbl body i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 8)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec ws8 rfl i2 L M1
  rw [exits1_app, entry_of_pos (by
    simp [seq3, Block.seq2_len, popHeadBranchBlock_len_pos])] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := popHeadBranchBlock_exec [p0, rem, p1] [p2, tbl, p3, body] mw [] iPop L M2
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hfc8 : fieldsCost ws8 + 10 ≤ 15 * S := lookupWs8_cost_le rem mw tbl body
  have hs9 : fieldsCost (ws8 ++ [[]]) + 10 ≤ 16 * S := by
    rw [fc_app]; simp [fieldsCost]; omega
  have ht1_5 : t1 ≤ 30000 * S ^ 5 := by
    change t1 ≤ 30000 * S ^ 2 at ht1
    have := Nat.mul_le_mul_left 30000 (Nat.le_trans hS3 (Nat.le_trans hS4 hS5))
    omega
  have ht2_5 : t2 ≤ 30 * S ^ 5 := by
    have hsq10 : 10 * S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right S hS10
    have h25 := Nat.le_trans hS3 (Nat.le_trans hS4 hS5)
    omega
  have ht3_5 : t3 ≤ 8000 * S ^ 5 := by
    have hpre : fieldsCost [p0, rem, p1] ≤ 15 * S := by
      have : fieldsCost [p0, rem, p1] ≤ fieldsCost ws8 := by simp [ws8, fieldsCost]
      omega
    have hbd3 : fieldsCost [p0, rem, p1] + fieldsCost [p2, tbl, p3, body] + mw.length +
        ([] : Word).length + 10 ≤ 15 * S := by
      have : fieldsCost [p0, rem, p1] + mw.length + fieldsCost [p2, tbl, p3, body] ≤
          fieldsCost ws8 := by simp [ws8, fieldsCost]; omega
      simp only [List.length_nil]
      omega
    have hht3 := scale_add_sq_le ht3 hpre hbd3
    rw [show 20 * (15 * S) ^ 2 = 4500 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at hht3
    have := Nat.le_trans hS3 (Nat.le_trans hS4 hS5); omega
  have he2' : Executes (step p) (base + lookupUnpack4.len, L, none, encodeFields ws8 ++ blanks M1) t2
      (base + lookupUnpack4.len + (pushFieldIrred 8).len, L, none,
        encodeFields ([p0, rem, p1] ++ mw :: ([p2, tbl, p3, body] ++ [[]])) ++ blanks M2) := by
    simpa only [ws8, List.nil_append, List.append_assoc, List.cons_append] using e2
  rcases mode with ⟨mv, hmv⟩
  rcases mv with _ | _ | _ | mv'
  · have hmw : mw = [] := rfl
    simp only [mw, hmw, List.tail_nil, List.nil_append, exits3_zero] at e3
    rw [entry_of_pos b2uClauseArm_len_pos] at e3
    obtain ⟨t4, M4, ht4, e4⟩ := b2uClauseArm_exec p0 rem p1 p2 tbl p3 body iClause L M3
    have ht4_b : t4 ≤ 8000000 * (16 * S) ^ 3 :=
      Nat.le_trans ht4 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs9 3))
    have c16 : 8000000 * (16 * S) ^ 3 = 32768000000 * S ^ 3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    rw [c16] at ht4_b
    have h35 : 32768000000 * S ^ 3 ≤ 32768000000 * S ^ 5 :=
      Nat.mul_le_mul_left 32768000000 (Nat.le_trans hS4 hS5)
    have hmv0 : (⟨0, hmv⟩ : Fin 3) = 0 := rfl
    rw [hmv0]
    rcases rem with _ | ⟨b, r⟩
    · have hsp : b2uSpecStep ⟨[], 0, vs, body⟩ = ⟨[], 0, vs, body⟩ := rfl
      rw [hsp]
      exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp he2' (execComp
        (by simpa only [hmw, List.nil_append, List.append_assoc, List.cons_append] using e3)
        (by simpa only [p0, mw, hmw, tbl, modeWord] using e4)))⟩
    · cases b
      · have hsp : b2uSpecStep ⟨false :: r, 0, vs, body⟩ =
            ⟨r, 2, vs, body ++ [false, true, false, false]⟩ := rfl
        rw [hsp]
        exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp he2' (execComp
          (by simpa only [hmw, List.nil_append, List.append_assoc, List.cons_append] using e3)
          (by simpa only [tbl, modeWord] using e4)))⟩
      · have hsp : b2uSpecStep ⟨true :: r, 0, vs, body⟩ =
            ⟨r, 1, vs, body ++ [true, false, false, true]⟩ := rfl
        rw [hsp]
        exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp he2' (execComp
          (by simpa only [hmw, List.nil_append, List.append_assoc, List.cons_append] using e3)
          (by simpa only [tbl, modeWord] using e4)))⟩
  · have hmw : mw = [false] := rfl
    have hrem := hval rfl
    simp only [mw, hmw, List.tail_cons, List.nil_append, exits3_one] at e3
    rw [entry_of_pos b2uLitStepArm_len_pos] at e3
    obtain ⟨t4, M4, ht4, e4⟩ := b2uLitStepArm_exec p0 rem p1 p2 tbl p3 body vs hnd rfl rfl hrem iLit L M3
    have ht4_b : t4 ≤ 80000000000000 * (16 * S) ^ 5 := mul_pow_le ht4 hs9
    rw [show 80000000000000 * (16 * S) ^ 5 = 83886080000000000000 * S ^ 5 by
      rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht4_b
    exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp he2'
      (execComp (by simpa only [hmw, List.nil_append, List.append_assoc, List.cons_append] using e3) e4))⟩
  · have hmw : mw = [true] := rfl
    simp only [mw, hmw, List.tail_cons, List.nil_append, exits3_two] at e3
    rw [entry_of_pos (doneNopBlock_len_pos 8)] at e3
    obtain ⟨t4, M4, ht4, e4⟩ := doneNopBlock_exec p0 [rem, p1, [true], p2, tbl, p3, body, []] iDone L M3
    have hfc_dn : fieldsCost [p0, rem, p1, [true], p2, tbl, p3, body, []] + 10 ≤ 17 * S := by
      have hs9' : fieldsCost (ws8 ++ [[]]) + 10 ≤ 16 * S := hs9
      rw [fc_app] at hs9'
      simpa only [ws8, hmw, fieldsCost, Nat.add_assoc, Nat.zero_add] using Nat.le_trans hs9' (by omega)
    have ht4_b : t4 ≤ 400 * (17 * S) ^ 3 := mul_pow_le ht4 hfc_dn
    rw [show 400 * (17 * S) ^ 3 = 1965200 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at ht4_b
    have h35 : 1965200 * S ^ 3 ≤ 1965200 * S ^ 5 := Nat.mul_le_mul_left 1965200 (Nat.le_trans hS4 hS5)
    have hmv2 : (⟨2, hmv⟩ : Fin 3) = 2 := rfl
    rw [hmv2]; dsimp only [b2uSpecStep]
    exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp he2' (execComp
      (by simpa only [hmw, List.nil_append, List.append_assoc, List.cons_append] using e3)
      (by simpa only [p0, mw, hmw, modeWord] using e4)))⟩
  · omega

attribute [irreducible] b2uStepBlock

private def RemShape : B2UState → Prop
  | ⟨r, ⟨0, _⟩, _, _⟩ => ∃ cs : BinCNF, r = encodeFormulaBin cs
  | ⟨r, ⟨1, _⟩, _, _⟩ => ∃ c : BinClause, ∃ cs : BinCNF, r = encodeClauseBin c ++ encodeFormulaBin cs
  | ⟨r, ⟨2, _⟩, _, _⟩ => r = []

private theorem remShape_validLitRem {st : B2UState} (h : RemShape st) : ValidLitRem st := by
  intro hm
  rcases st with ⟨rem, mode, vs, body⟩
  dsimp only at hm
  rw [hm] at h
  obtain ⟨c, cs, rfl⟩ := h
  cases c with
  | nil => right; left; exact ⟨encodeFormulaBin cs, rfl⟩
  | cons l ls => right; right; exact ⟨l.pos, l.var, encodeClauseBin ls ++ encodeFormulaBin cs,
      by simp [encodeClauseBin, encodeLiteralBin, List.append_assoc]⟩

private theorem b2uSpecStep_inv (F : BinCNF) :
    ∀ k : Nat,
      let st := Nat.iterate b2uSpecStep k ⟨encodeFormulaBin F, 0, [], []⟩
      RemShape st ∧ st.vs.Nodup ∧
      st.rem.length + (packFields (st.vs.map natToBits)).length ≤ (encodeFormulaBin F).length ∧
      st.body.length ≤ k * ((encodeFormulaBin F).length + 8)
  | 0 => ⟨⟨F, rfl⟩, List.nodup_nil, by simp [packFields], by simp⟩
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      set st := Nat.iterate b2uSpecStep k ⟨encodeFormulaBin F, 0, [], []⟩
      obtain ⟨hsh0, hnd0, hlen0, hbd0⟩ := b2uSpecStep_inv F k
      have hsh : RemShape st := hsh0
      have hnd : st.vs.Nodup := hnd0
      have hlen : st.rem.length + (packFields (st.vs.map natToBits)).length ≤
          (encodeFormulaBin F).length := hlen0
      have hbd' : st.body.length ≤ k * ((encodeFormulaBin F).length + 8) := hbd0
      clear hsh0 hnd0 hlen0 hbd0
      rcases st with ⟨rem, ⟨mv, hmv⟩, vs, body⟩
      dsimp only at hsh hnd hlen hbd'
      rcases mv with _ | _ | _ | mv'
      · have hm0 : (⟨0, hmv⟩ : Fin 3) = 0 := rfl
        rw [hm0] at hsh ⊢
        dsimp only [RemShape] at hsh
        obtain ⟨cs, rfl⟩ := hsh
        cases cs with
        | nil =>
            have hsp0 : b2uSpecStep ⟨encodeFormulaBin [], 0, vs, body⟩ =
                ⟨[], 2, vs, body ++ [false, true, false, false]⟩ := rfl
            rw [hsp0]
            refine ⟨rfl, hnd, by simpa [encodeFormulaBin] using Nat.le_trans (by omega) hlen, ?_⟩
            simp only [encodeFormulaBin, List.length_append, List.length_cons, List.length_nil]
            rw [Nat.add_mul, Nat.one_mul]; omega
        | cons c cs' =>
            have hspC : b2uSpecStep ⟨encodeFormulaBin (c :: cs'), 0, vs, body⟩ =
                ⟨encodeClauseBin c ++ encodeFormulaBin cs', 1, vs,
                  body ++ [true, false, false, true]⟩ := rfl
            rw [hspC]
            refine ⟨⟨c, cs', rfl⟩, hnd, ?_, ?_⟩
            · simp only [encodeFormulaBin, List.length_append, List.length_cons] at hlen ⊢; omega
            · simp only [encodeFormulaBin, List.length_append, List.length_cons, List.length_nil]
              rw [Nat.add_mul, Nat.one_mul]; omega
      · have hm1 : (⟨1, hmv⟩ : Fin 3) = 1 := rfl
        rw [hm1] at hsh ⊢
        dsimp only [RemShape] at hsh
        obtain ⟨c, cs, rfl⟩ := hsh
        cases c with
        | nil =>
            have hsp1n : b2uSpecStep ⟨encodeClauseBin [] ++ encodeFormulaBin cs, 1, vs, body⟩ =
                ⟨encodeFormulaBin cs, 0, vs, body ++ [false, true, false, false]⟩ := rfl
            rw [hsp1n]
            refine ⟨⟨cs, rfl⟩, hnd, ?_, ?_⟩
            · simp only [encodeClauseBin, List.singleton_append, List.length_cons] at hlen ⊢; omega
            · simp only [encodeClauseBin, List.singleton_append,
                List.length_append, List.length_cons, List.length_nil]
              rw [Nat.add_mul, Nat.one_mul]; omega
        | cons l ls =>
            have hpl : parseLiteralBin (l.pos :: natBinPrefix l.var ++ encodeClauseBin ls ++ encodeFormulaBin cs) =
                some (l, encodeClauseBin ls ++ encodeFormulaBin cs) := by
              simp [parseLiteralBin, parseNatBin_append, List.append_assoc]
            have hpl' : parseLiteralBin (l.pos :: (natBinPrefix l.var ++
                (encodeClauseBin ls ++ encodeFormulaBin cs))) =
                some (l, encodeClauseBin ls ++ encodeFormulaBin cs) := by
              simpa only [List.cons_append, List.append_assoc] using hpl
            have hspec : b2uSpecStep ⟨encodeClauseBin (l :: ls) ++ encodeFormulaBin cs, 1, vs, body⟩ =
                ⟨encodeClauseBin ls ++ encodeFormulaBin cs, 1, addUniqueVar vs l.var,
                  body ++ unaryLitPfx l.pos ++
                    List.replicate ((addUniqueVar vs l.var).idxOf l.var) true ++ [false]⟩ := by
              change b2uSpecStep ⟨true :: l.pos :: natBinPrefix l.var ++ encodeClauseBin ls ++ encodeFormulaBin cs,
                1, vs, body⟩ = _
              simp [b2uSpecStep, hpl', List.append_assoc]
            rw [hspec]
            have h1 := addUniqueVar_spec_local vs l.var
            have hpack_add : (packFields ((addUniqueVar vs l.var).map natToBits)).length ≤
                (packFields (vs.map natToBits)).length + (natBinPrefix l.var).length := by
              by_cases hm : l.var ∈ vs <;>
                simp [addUniqueVar, List.contains_iff_mem, hm, List.map_append, packFields_append,
                  packFields_cons, packFields_nil, encField_length, natBinPrefix_length]
            have hvs_le : vs.length ≤ (packFields (vs.map natToBits)).length := by
              simpa using packFields_map_length_ge (vs.map natToBits)
            have hidx_le : (addUniqueVar vs l.var).idxOf l.var ≤ (encodeFormulaBin F).length := by
              rw [idxOf_addUniqueVar]
              have hle : vs.idxOf l.var ≤ vs.length := by
                by_cases hm : l.var ∈ vs
                · exact Nat.le_of_lt (List.idxOf_lt_length_of_mem hm)
                · rw [idxOf_not_mem vs l.var hm]
              omega
            have hup : (unaryLitPfx l.pos).length ≤ 7 := by cases l.pos <;> decide
            refine ⟨⟨ls, cs, rfl⟩, h1.2.2.1 hnd, ?_, ?_⟩
            · simp only [encodeClauseBin, encodeLiteralBin, List.cons_append, List.length_cons,
                List.length_append] at hlen ⊢
              omega
            · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
              rw [Nat.add_mul, Nat.one_mul]; omega
      · have hm2 : (⟨2, hmv⟩ : Fin 3) = 2 := rfl
        rw [hm2] at hsh ⊢
        refine ⟨hsh, hnd, hlen, ?_⟩
        simp only [b2uSpecStep]; rw [Nat.add_mul, Nat.one_mul]; omega
      · omega

private def clauseSteps : BinClause → Nat
  | [] => 1
  | _ :: ls => clauseSteps ls + 1

private def formulaSteps : BinCNF → Nat
  | [] => 1
  | c :: cs => formulaSteps cs + clauseSteps c + 1

private theorem clauseSteps_le : ∀ c : BinClause, clauseSteps c ≤ (encodeClauseBin c).length
  | [] => le_rfl
  | l :: ls => by
      have ih := clauseSteps_le ls
      simp only [clauseSteps, encodeClauseBin, encodeLiteralBin, List.length_cons,
        List.length_append, natBinPrefix_length]; omega

private theorem formulaSteps_le : ∀ F : BinCNF, formulaSteps F ≤ (encodeFormulaBin F).length
  | [] => le_rfl
  | c :: cs => by
      have ih := formulaSteps_le cs; have hc := clauseSteps_le c
      simp only [formulaSteps, encodeFormulaBin, List.length_cons, List.length_append]; omega

private theorem iterate_b2uSpecStep_done :
    ∀ k r vs body, Nat.iterate b2uSpecStep k ⟨r, 2, vs, body⟩ = ⟨r, 2, vs, body⟩
  | 0, _, _, _ => rfl
  | k + 1, r, vs, body => by rw [Function.iterate_succ_apply]; exact iterate_b2uSpecStep_done k r vs body

private theorem iterate_b2uSpecStep_clause (cs : BinCNF) :
    ∀ (c : BinClause) (vs : List Nat) (acc : Word),
      Nat.iterate b2uSpecStep (clauseSteps c) ⟨encodeClauseBin c ++ encodeFormulaBin cs, 1, vs, acc⟩ =
        let r := c.foldl emitClauseStep (vs, acc)
        ⟨encodeFormulaBin cs, 0, r.1, r.2 ++ [false, true, false, false]⟩
  | [], vs, acc => rfl
  | l :: ls, vs, acc => by
      rw [clauseSteps, Function.iterate_add_apply]
      have hpl' : parseLiteralBin (l.pos :: (natBinPrefix l.var ++
          (encodeClauseBin ls ++ encodeFormulaBin cs))) =
          some (l, encodeClauseBin ls ++ encodeFormulaBin cs) := by
        simpa only [List.cons_append, List.append_assoc] using
          (by simp [parseLiteralBin, parseNatBin_append, List.append_assoc] :
            parseLiteralBin (l.pos :: natBinPrefix l.var ++ encodeClauseBin ls ++ encodeFormulaBin cs) =
              some (l, encodeClauseBin ls ++ encodeFormulaBin cs))
      have h1 : Nat.iterate b2uSpecStep 1 ⟨encodeClauseBin (l :: ls) ++ encodeFormulaBin cs, 1, vs, acc⟩ =
          ⟨encodeClauseBin ls ++ encodeFormulaBin cs, 1, addUniqueVar vs l.var,
            acc ++ unaryLitPfx l.pos ++ List.replicate ((addUniqueVar vs l.var).idxOf l.var) true ++ [false]⟩ := by
        change b2uSpecStep ⟨true :: l.pos :: natBinPrefix l.var ++ encodeClauseBin ls ++ encodeFormulaBin cs,
          1, vs, acc⟩ = _; simp [b2uSpecStep, hpl', List.append_assoc]
      rw [h1, iterate_b2uSpecStep_clause cs ls]
      simp [List.foldl_cons, emitClauseStep, unaryLitPfx, List.append_assoc]

private theorem iterate_b2uSpecStep_formula :
    ∀ (F : BinCNF) (vs : List Nat) (acc : Word),
      Nat.iterate b2uSpecStep (formulaSteps F) ⟨encodeFormulaBin F, 0, vs, acc⟩ =
        ⟨[], 2, (emitCNFAcc vs acc F).1, (emitCNFAcc vs acc F).2⟩
  | [], vs, acc => by simp [formulaSteps, b2uSpecStep, encodeFormulaBin, emitCNFAcc]
  | c :: cs, vs, acc => by
      rw [formulaSteps, Function.iterate_add_apply, Function.iterate_add_apply]
      rw [show Nat.iterate b2uSpecStep 1 ⟨encodeFormulaBin (c :: cs), 0, vs, acc⟩ =
        ⟨encodeClauseBin c ++ encodeFormulaBin cs, 1, vs, acc ++ [true, false, false, true]⟩ from rfl,
        iterate_b2uSpecStep_clause]
      exact iterate_b2uSpecStep_formula cs _ _

private theorem b2uSpecStep_U (F : BinCNF) :
    let U := (encodeFormulaBin F).length + 1
    Nat.iterate b2uSpecStep U ⟨encodeFormulaBin F, 0, [], []⟩ =
      ⟨[], 2, distinctVars F, encodeBody (compressedFormula F)⟩ := by
  intro U
  have hsplit : U = (U - formulaSteps F) + formulaSteps F :=
    (Nat.sub_add_cancel (Nat.le_trans (formulaSteps_le F) (Nat.le_succ _))).symm
  rw [hsplit, Function.iterate_add_apply, iterate_b2uSpecStep_formula, emitCNFAcc_distinctVars,
    iterate_b2uSpecStep_done]

/-- Initialize `[xs] ↦ [xs, replicate (xs.length + 1) true, packFields [xs, [], [], []]]`. -/
private def b2uInitBlock : Block 1 :=
  (pushFieldIrred 1).seq
    ((appendConstIrred 1 [true]).seq
      ((mapScanIrred 0 0 (fun _ => [true])).seq
        ((pushFieldIrred 2).seq
          ((appendEncFieldEnd 0 1).seq
            (appendConstIrred 2 (encField [] ++ encField [] ++ encField []))))))

private theorem b2uInitBlock_len_pos : 0 < b2uInitBlock.len := by
  simp [b2uInitBlock, pushFieldIrred_len_pos]

private theorem b2uInitBlock_exec {p : Program} (xs : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed b2uInitBlock p base exits) (L : List Symbol) (M : Nat) :
    let wU := List.replicate (xs.length + 1) true
    let st0 := packFields [xs, [], [], []]
    let S := xs.length + 10
    ∃ t M', t ≤ 2000 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [xs] ++ blanks M)
        t (exits 0, L, none, encodeFields [xs, wU, st0] ++ blanks M') := by
  dsimp only
  set wU := List.replicate (xs.length + 1) true
  set st0 := packFields [xs, [], [], []]
  set S := xs.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold b2uInitBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [xs] rfl i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 1 [true])] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec [xs] [] [true] rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 0 _)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec [] [] (fun _ => [true]) xs [true] rfl rfl i3 L M2
  have hwU_eq : [true] ++ xs.flatMap (fun _ => [true]) = wU := by
    rw [hmap_true xs, show [true] = List.replicate 1 true from rfl, ← List.replicate_add]; congr 1; omega
  rw [hwU_eq] at e3
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 2)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec [xs, wU] rfl i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (appendEncFieldEnd_len_pos 0 1)] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := appendEncFieldEnd_exec [] xs [wU] [] i5 L M4
  rw [exits1_app, entry_of_pos (appendConstIrred_len_pos 2 _)] at e5
  obtain ⟨t6, M6, ht6, e6⟩ :=
    appendConstIrred_exec [xs, wU] (encField xs) (encField [] ++ encField [] ++ encField []) rfl i6 L M5
  have hst0_eq : encField xs ++ (encField [] ++ encField [] ++ encField []) = st0 := by
    simp [st0, packFields_cons, packFields_nil, List.append_assoc]
  rw [hst0_eq] at e6
  have hwL : wU.length ≤ S := by simp [wU, S]
  have ht1_b : t1 ≤ 10 * S := by simp [fieldsCost] at ht1; omega
  have ht2_b : t2 ≤ 10 * S := by simp [fieldsCost] at ht2; omega
  have ht3_b : t3 ≤ 20 * S ^ 2 := by
    simp only [fieldsCost, List.length_nil, List.length_singleton, Nat.zero_add,
      Nat.max_self, Nat.reduceAdd, Nat.reduceMul, Nat.mul_zero, mul_zero] at ht3
    have hm := Nat.mul_le_mul (show xs.length + 1 ≤ S by omega)
      (show 2 * xs.length + 0 + 2 * (1 + xs.length * 2) + 6 + 16 ≤ 10 * S by omega)
    rw [Nat.mul_left_comm, ← Nat.pow_two] at hm; omega
  have ht4_b : t4 ≤ 10 * S := by simp [fieldsCost] at ht4; omega
  have ht5_b : t5 ≤ 180 * S ^ 2 := by
    have hsub : fieldsCost [] + xs.length + fieldsCost [wU] + ([] : Word).length + 10 ≤ 3 * S := by
      simp [fieldsCost]; omega
    simp only [fieldsCost, List.length_nil] at hsub ht5
    have hm := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hsub 2)
    rw [show 20 * (3 * S) ^ 2 = 180 * S ^ 2 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at hm; omega
  have ht6_b : t6 ≤ 20 * S := by simp [fieldsCost, encField_length] at ht6; omega
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6, by omega,
    execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e1)
      (execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e2)
        (execComp (by simpa only [wU, List.nil_append, List.append_assoc, List.cons_append] using e3)
          (execComp (by simpa only [wU, List.nil_append, List.append_assoc, List.cons_append] using e4)
            (execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e5) e6))))⟩

attribute [irreducible] b2uInitBlock

/-- Finalize `[xs, wU, packFields [[], [true], tbl, body]] ↦ [List.replicate vs.length true ++ false :: body]`
where `tbl = packFields (vs.map natToBits)`. -/
private def b2uFinBlock : Block 1 :=
  (unpackNext 2).seq
    ((unpackNext 4).seq
      ((unpackNext 6).seq
        ((pushTrans1 firstEncStep 8 0).seq
          ((pushTrans1 countEncFieldsStep 7 2).seq
            ((appendConstIrred 10 [false]).seq
              ((mapScanIrred 9 0 (fun b => [b])).seq
                (dropPrefixFields 10)))))))

private theorem b2uFinBlock_len_pos : 0 < b2uFinBlock.len := by
  simp [b2uFinBlock, unpackNext_len_pos]

private theorem b2uFin_bound (S t1 t2 t3 t4 t5 t6 t7 t8 : Nat) (hS1 : 1 ≤ S)
    (ht1 : t1 ≤ 80 * (4 * S ^ 2) ^ 2)
    (ht2 : t2 ≤ 80 * (8 * S ^ 2) ^ 2)
    (ht3 : t3 ≤ 80 * (12 * S ^ 2) ^ 2)
    (ht4 : t4 ≤ 10 * (3 * S ^ 2) * 2 * (16 * S ^ 2))
    (ht5 : t5 ≤ 10 * (2 * S) * 2 * (20 * S ^ 2))
    (ht6 : t6 ≤ 2 * (20 * S ^ 2) + 2 * (2 * S) + 4)
    (ht7 : t7 ≤ 2 * (20 * S ^ 2) + 16 * (S ^ 2) ^ 2)
    (ht8 : t8 ≤ 40 * (25 * S ^ 2) ^ 3) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + t8)))))) ≤ 1000000000 * S ^ 6 := by
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS3 : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS4 : S ^ 3 ≤ S ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS5 : S ^ 4 ≤ S ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hS6 : S ^ 5 ≤ S ^ 6 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have c1 : 80 * (4 * S ^ 2) ^ 2 = 1280 * S ^ 4 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  have c2 : 80 * (8 * S ^ 2) ^ 2 = 5120 * S ^ 4 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  have c3 : 80 * (12 * S ^ 2) ^ 2 = 11520 * S ^ 4 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  have c4 : 10 * (3 * S ^ 2) * 2 * (16 * S ^ 2) = 960 * S ^ 4 := by
    rw [show S ^ 4 = S ^ 2 * S ^ 2 from by rw [← Nat.pow_add]]
    ring
  have c5 : 10 * (2 * S) * 2 * (20 * S ^ 2) = 800 * S ^ 3 := by
    rw [show S ^ 3 = S * S ^ 2 from by rw [Nat.pow_succ, Nat.mul_comm]]
    ring
  have c7 : 16 * (S ^ 2) ^ 2 = 16 * S ^ 4 := by rw [← Nat.pow_mul]
  have c8 : 40 * (25 * S ^ 2) ^ 3 = 625000 * S ^ 6 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  rw [c1] at ht1; rw [c2] at ht2; rw [c3] at ht3; rw [c4] at ht4; rw [c5] at ht5
  rw [c7] at ht7; rw [c8] at ht8
  omega

private theorem b2uFinBlock_exec {p : Program} (xs wU : Word) (vs : List Nat) (body : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed b2uFinBlock p base exits) (L : List Symbol) (M : Nat)
    (hwU : wU.length ≤ xs.length + 10)
    (htbl : (packFields (vs.map natToBits)).length ≤ xs.length + 10)
    (hbody : body.length ≤ (xs.length + 10) ^ 2) :
    let tbl := packFields (vs.map natToBits)
    let st_f := packFields [[], [true], tbl, body]
    let nv_u := List.replicate vs.length true
    let S := xs.length + 10
    ∃ t M', t ≤ 1000000000 * S ^ 6 ∧
      Executes (step p) (base, L, none, encodeFields [xs, wU, st_f] ++ blanks M)
        t (exits 0, L, none, encodeFields [nv_u ++ false :: body] ++ blanks M') := by
  dsimp only
  set tbl := packFields (vs.map natToBits)
  set st_f := packFields [[], [true], tbl, body]
  set nv_u := List.replicate vs.length true
  set S := xs.length + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold b2uFinBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right
  have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have i7 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have i8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  set r2 := encField tbl ++ encField body
  set r1 := encField [true] ++ r2
  have hst : st_f = encField [] ++ r1 := by
    simp [st_f, r1, r2, packFields_cons, packFields_nil, List.append_assoc]
  have hr1 : r1 = encField [true] ++ r2 := rfl
  have hr2 : r2 = encField tbl ++ encField body := rfl
  obtain ⟨t1, M1, ht1, e1⟩ := unpackNext_exec [xs, wU] [] r1 i1 L M
  rw [← hst] at e1 ht1
  rw [exits1_app, entry_seq, entry_of_pos (unpackNext_len_pos 4)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := unpackNext_exec [xs, wU, st_f, []] [true] r2 i2 L M1
  rw [← hr1] at e2 ht2
  rw [exits1_app, entry_seq, entry_of_pos (unpackNext_len_pos 6)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ :=
    unpackNext_exec [xs, wU, st_f, [], r1, [true]] tbl (encField body) i3 L M2
  rw [← hr2] at e3 ht3
  rw [exits1_app, entry_seq, entry_of_pos (pushTrans1_len_pos firstEncStep 8 0)] at e3
  have hm1 : ∀ (s : Fin 3) (b : Bool), (firstEncStep s b).2.length ≤ 1 := by
    intro s b; unfold firstEncStep; split_ifs <;> simp
  obtain ⟨t4, M4, ht4, e4⟩ :=
    pushTrans1_exec (by decide : 0 < 3) firstEncStep hm1
      [xs, wU, st_f, [], r1, [true], r2, tbl] [] (encField body) i4 L M3
  have hfe_eq : ((encField body).foldl (streamFoldStep firstEncStep) (⟨0, by decide⟩, [])).2 = body := by
    rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
    simpa using congrArg Prod.snd (foldl_firstEncStep body [] [])
  rw [hfe_eq] at e4
  rw [exits1_app, entry_seq, entry_of_pos (pushTrans1_len_pos countEncFieldsStep 7 2)] at e4
  have hm2 : ∀ (s : Fin 2) (b : Bool), (countEncFieldsStep s b).2.length ≤ 1 := by
    intro s b; unfold countEncFieldsStep; split_ifs <;> simp
  obtain ⟨t5, M5, ht5, e5⟩ :=
    pushTrans1_exec (by decide : 0 < 2) countEncFieldsStep hm2
      [xs, wU, st_f, [], r1, [true], r2] [encField body, body] tbl i5 L M4
  have hce_eq : (tbl.foldl (streamFoldStep countEncFieldsStep) (⟨0, by decide⟩, [])).2 = nv_u := by
    rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
    simpa [tbl, nv_u] using congrArg Prod.snd (foldl_countEncFieldsStep (vs.map natToBits) [])
  rw [hce_eq] at e5
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 10 [false])] at e5
  set pre10 := [xs, wU, st_f, [], r1, [true], r2, tbl, encField body, body]
  obtain ⟨t6, M6, ht6, e6⟩ := appendConstIrred_exec pre10 nv_u [false] rfl i6 L M5
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 9 0 _)] at e6
  obtain ⟨t7, M7, ht7, e7⟩ :=
    mapScanIrred_exec [xs, wU, st_f, [], r1, [true], r2, tbl, encField body] [] (fun b => [b])
      body (nv_u ++ [false]) rfl rfl i7 L M6
  rw [hflat_id] at e7
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 10)] at e7
  obtain ⟨t8, M8, ht8, e8⟩ := dropPrefixFields_anyL_exec 10 pre10 rfl (nv_u ++ [false] ++ body) i8 L M7
  have h10S : 10 * S ≤ S ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right S hS10
  have htbl_S : tbl.length ≤ S := htbl
  have hvs_le : vs.length ≤ S := by
    have : vs.length ≤ tbl.length := by simpa [tbl] using packFields_map_length_ge (vs.map natToBits)
    omega
  have hnv_le : nv_u.length ≤ S := by simp [nv_u]; omega
  have heb_le : (encField body).length ≤ 3 * S ^ 2 := by
    simp only [encField_length]; omega
  have hr2_le : r2.length ≤ 3 * S ^ 2 := by
    simp only [r2, List.length_append, encField_length]; omega
  have hr1_le : r1.length ≤ 3 * S ^ 2 := by
    simp only [r1, r2, List.length_append, encField_length, List.length_singleton]; omega
  have hst_le : st_f.length ≤ 3 * S ^ 2 := by
    simp only [hst, r1, r2, List.length_append, encField_length,
      List.length_singleton, List.length_nil]; omega
  have hfc10 : fieldsCost pre10 ≤ 20 * S ^ 2 := by simp [pre10, fieldsCost]; omega
  have ht1_b : t1 ≤ 80 * (4 * S ^ 2) ^ 2 := mul_pow_le ht1 (by simp [fieldsCost]; omega)
  have ht2_b : t2 ≤ 80 * (8 * S ^ 2) ^ 2 := mul_pow_le ht2 (by simp [fieldsCost]; omega)
  have ht3_b : t3 ≤ 80 * (12 * S ^ 2) ^ 2 := mul_pow_le ht3 (by simp [fieldsCost]; omega)
  have ht4_b : t4 ≤ 10 * (3 * S ^ 2) * 2 * (16 * S ^ 2) :=
    Nat.le_trans ht4 (Nat.mul_le_mul (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 10
      (by simp [encField_length]; omega))) (by rw [fc_app]; simp [fieldsCost]; omega))
  have ht5_b : t5 ≤ 10 * (2 * S) * 2 * (20 * S ^ 2) :=
    Nat.le_trans ht5 (Nat.mul_le_mul (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 10 (by omega)))
      (by rw [fc_app]; simp [fieldsCost]; omega))
  have ht6_b : t6 ≤ 2 * (20 * S ^ 2) + 2 * (2 * S) + 4 := by simp [fieldsCost] at ht6; omega
  have ht7_b : t7 ≤ 2 * (20 * S ^ 2) + 16 * (S ^ 2) ^ 2 := by
    rw [show max ([false] : Word).length ([true] : Word).length + 1 = 2 from rfl,
      show fieldsCost ([] : List Word) = 0 from rfl] at ht7
    simp only [Nat.mul_zero, Nat.add_zero] at ht7
    have hpre9 : fieldsCost [xs, wU, st_f, [], r1, [true], r2, tbl, encField body] ≤ 20 * S ^ 2 := by
      simp [fieldsCost] at hfc10 ⊢; omega
    have hmul := Nat.mul_le_mul (by omega : body.length + 1 ≤ 2 * S ^ 2)
      (by simp only [List.length_append, List.length_singleton]; omega :
        2 * body.length + 2 * ((nv_u ++ [false]).length + body.length * 2) + 3 * 2 + 16 ≤ 8 * S ^ 2)
    rw [show (2 * S ^ 2) * (8 * S ^ 2) = 16 * (S ^ 2) ^ 2 by rw [Nat.pow_two]; ring] at hmul
    omega
  have ht8_b : t8 ≤ 40 * (25 * S ^ 2) ^ 3 :=
    mul_pow_le ht8 (by simp only [List.length_append, List.length_singleton]; omega)
  have htot := b2uFin_bound S t1 t2 t3 t4 t5 t6 t7 t8 hS1 ht1_b ht2_b ht3_b ht4_b ht5_b ht6_b ht7_b ht8_b
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + t8)))))), M8, htot, ?_⟩
  exact execComp (by simpa only [st_f, r1, r2, List.nil_append, List.append_assoc, List.cons_append] using e1)
    (execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e2)
      (execComp (by simpa only [List.nil_append, List.append_assoc, List.cons_append] using e3)
        (execComp (by simpa only [pre10, List.nil_append, List.append_assoc, List.cons_append] using e4)
          (execComp (by simpa only [pre10, List.nil_append, List.append_assoc, List.cons_append] using e5)
            (execComp (by simpa only [pre10, List.nil_append, List.append_assoc, List.cons_append] using e6)
              (execComp (by simpa only [pre10, List.nil_append,
                List.append_assoc, List.cons_append] using e7)
                (by simpa only [pre10, nv_u, List.cons_append, List.nil_append,
                  List.append_assoc] using e8)))))))

attribute [irreducible] b2uFinBlock

/-- Valid binary-to-unary transducer block (`[encodeFormulaBin F] ↦ [encodeFormula (compressedFormula F)]`). -/
private def binToUnaryValidBlock : Block 1 :=
  b2uInitBlock.seq ((acrossFields1_irred 1 (runWheel b2uStepBlock)).seq b2uFinBlock)

private theorem binToUnaryValidBlock_len_pos : 0 < binToUnaryValidBlock.len := by
  simp [binToUnaryValidBlock, b2uInitBlock_len_pos]

private theorem binToUnaryValid_bound (S U Bnd t1 t2 t3 : Nat) (hS1 : 1 ≤ S)
    (hU : U ≤ S) (hBnd : Bnd = 100000000000000000000 * (4 * S ^ 2) ^ 5)
    (ht1 : t1 ≤ 2000 * S ^ 2)
    (ht2 : t2 ≤ 2 * S + (U + 1) * (Bnd + 4 * U + 12) + 1)
    (ht3 : t3 ≤ 1000000000 * S ^ 6) :
    t1 + (t2 + t3) ≤ 300000000000000000000000 * S ^ 11 := by
  have hS2 : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS6 : S ^ 2 ≤ S ^ 6 := Nat.pow_le_pow_right hS1 (by decide)
  have hS10 : S ^ 6 ≤ S ^ 10 := Nat.pow_le_pow_right hS1 (by decide)
  have hS11 : S ^ 10 ≤ S ^ 11 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have h1_10 : 1 ≤ S ^ 10 := Nat.one_le_pow 10 S hS1
  have hmul : (U + 1) * (Bnd + 4 * U + 12) ≤ (2 * S) * (102400000000000000000020 * S ^ 10) := by
    refine Nat.mul_le_mul (by omega) ?_
    rw [hBnd, show 100000000000000000000 * (4 * S ^ 2) ^ 5 = 102400000000000000000000 * S ^ 10 by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]]; omega
  rw [show (2 * S) * (102400000000000000000020 * S ^ 10) = 204800000000000000000040 * S ^ 11 by
    rw [show S ^ 11 = S * S ^ 10 from by rw [Nat.pow_succ, Nat.mul_comm]]; ring] at hmul
  omega

private theorem binToUnaryValidBlock_exec {p : Program} (F : BinCNF)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed binToUnaryValidBlock p base exits) (L : List Symbol) (M : Nat) :
    let xs := encodeFormulaBin F
    let S := xs.length + 10
    ∃ t M', t ≤ 300000000000000000000000 * S ^ 11 ∧
      Executes (step p) (base, L, none, encodeFields [xs] ++ blanks M)
        t (exits 0, L, none, encodeFields [encodeFormula (compressedFormula F)] ++ blanks M') := by
  dsimp only
  set xs := encodeFormulaBin F
  set S := xs.length + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  unfold binToUnaryValidBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := h.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := b2uInitBlock_exec xs i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 1 _)] at e1
  set U := xs.length + 1; set wU := List.replicate U true; set st0 := packFields [xs, [], [], []]
  let Rel : Nat → List Symbol → Prop := fun k R =>
    let st := Nat.iterate b2uSpecStep k ⟨xs, 0, [], []⟩
    ∃ M_k, R = encodeFields [packFields [st.rem, modeWord st.mode,
      packFields (st.vs.map natToBits), st.body]] ++ blanks M_k
  set Bnd := 100000000000000000000 * (4 * S ^ 2) ^ 5
  obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields1_irred_exec [xs] i2
    (L := L) (R := encodeFields [wU] ++ (encodeFields [st0] ++ blanks M1))
    (P := fun R' => ∃ M', R' = encodeFields [wU] ++
      (let st := Nat.iterate b2uSpecStep U ⟨xs, 0, [], []⟩
       encodeFields [packFields [st.rem, modeWord st.mode,
         packFields (st.vs.map natToBits), st.body]] ++ blanks M'))
    (Bnd := (U + 1) * (Bnd + 4 * U + 12))
    (fun {bW eW} hiW => by
      obtain ⟨tw, Rw, htw, ⟨Mw, hRw⟩, hexw⟩ := runWheel_exec U Rel Bnd
        (fun idx {bI eI} hidx hiI L' R_in hRel => by
          obtain ⟨M_k, rfl⟩ := hRel
          set st := Nat.iterate b2uSpecStep idx ⟨xs, 0, [], []⟩
          obtain ⟨hsh, hnd, hlen, hbd⟩ := b2uSpecStep_inv F idx
          have hst_len : st.rem.length + (packFields (st.vs.map natToBits)).length ≤ xs.length := hlen
          have hst_bd : st.body.length ≤ idx * (xs.length + 8) := hbd
          have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
          have h10S : 10 * S ≤ S ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul_right S hS10
          have hm_le : (modeWord st.mode).length ≤ 1 := by
            rcases st.mode with ⟨mv, _⟩; rcases mv with _ | _ | _ | _ <;> simp [modeWord]; omega
          have hbd_le : st.body.length ≤ S ^ 2 := by
            have := Nat.mul_le_mul (by omega : idx ≤ U) (by dsimp only [S]; omega : xs.length + 8 ≤ S)
            have := Nat.mul_le_mul_right S (by dsimp only [U, S]; omega : U ≤ S)
            rw [Nat.pow_two]; omega
          have hS_step : fieldsCost [st.rem, modeWord st.mode,
              packFields (st.vs.map natToBits), st.body] + 10 ≤ 4 * S ^ 2 := by
            have h100 : 100 ≤ S ^ 2 := by have := Nat.pow_le_pow_left hS10 2; omega
            have hS_eq : xs.length + 10 = S := rfl
            simp only [fieldsCost]; clear * - hst_len h100 hm_le hbd_le hS_eq hS_sq; omega
          obtain ⟨ti, Mi, hti, exi⟩ := b2uStepBlock_exec st hnd (remShape_validLitRem hsh) hiI L' M_k
          rw [entry_of_pos b2uStepBlock_len_pos]
          exact ⟨ti, _, mul_pow_le hti hS_step,
            ⟨Mi, by simp only [Function.iterate_succ_apply', st]⟩, exi⟩)
        hiW (leftStack [xs] L) (encodeFields [st0] ++ blanks M1) ⟨M1, rfl⟩
      rw [hRw] at hexw; exact ⟨tw, _, htw, ⟨Mw, rfl⟩, hexw⟩)
  rw [exits1_app, entry_of_pos b2uFinBlock_len_pos] at e2
  have hstU : Nat.iterate b2uSpecStep U ⟨encodeFormulaBin F, 0, [], []⟩ =
      ⟨[], 2, distinctVars F, encodeBody (compressedFormula F)⟩ := by simpa only [U, xs] using b2uSpecStep_U F
  have hinvU := b2uSpecStep_inv F U
  have htbl_U : (packFields ((distinctVars F).map natToBits)).length ≤ S := by
    have := hinvU.2.2.1; rw [hstU] at this; dsimp only [xs, S] at this ⊢; omega
  have hbd_U : (encodeBody (compressedFormula F)).length ≤ S ^ 2 := by
    have hU_bd := hinvU.2.2.2; rw [hstU] at hU_bd; dsimp only at hU_bd
    have := Nat.mul_le_mul (by dsimp only [U, S]; omega : U ≤ S) (by dsimp only [S]; omega : xs.length + 8 ≤ S)
    rw [Nat.pow_two]; dsimp only [xs] at this ⊢; omega
  obtain ⟨t3, M3, ht3, e3⟩ := b2uFinBlock_exec xs wU (distinctVars F) (encodeBody (compressedFormula F))
    i3 L M2 (by dsimp only [wU, U, S]; simp [List.length_replicate]) htbl_U hbd_U
  have htot := binToUnaryValid_bound S U Bnd t1 t2 t3 hS1 (by dsimp only [U, S]; omega) rfl ht1
    (by have : fieldsCost [xs] ≤ S := by simp [fieldsCost]; dsimp only [S]; omega
        omega) ht3
  rw [show List.replicate (distinctVars F).length true ++ false :: encodeBody (compressedFormula F) =
    encodeFormula (compressedFormula F) by simp [encodeFormula, compressedFormula, unary, List.append_assoc]] at e3
  rw [← List.append_assoc (encodeFields [wU]), ← encodeFields_append,
    ← List.append_assoc (encodeFields [xs]), ← encodeFields_append] at e2
  rw [← List.append_assoc (encodeFields [wU]), ← encodeFields_append,
    ← List.append_assoc (encodeFields [xs]), ← encodeFields_append, hstU] at e2
  exact ⟨t1 + (t2 + t3), M3, htot, execComp (by simpa only [st0, wU] using e1)
    (execComp (by simpa only [xs, modeWord, List.nil_append, List.cons_append, List.append_assoc] using e2) e3)⟩

attribute [irreducible] binToUnaryValidBlock

/-- Pure word map reducing binary-indexed CNF satisfiability `satWordBin` to unary `satWord`
via on-the-fly variable compression (`compressedFormula`) and `badUnary` on malformed words. -/
def binToUnaryMap (xs : Word) : Word :=
  match decodeFormulaBin xs with
  | none => badUnary
  | some F => encodeFormula (compressedFormula F)

/-- Physical `BinaryMachine` transducer realizing `binToUnaryMap`: checks binary CNF framing via
`isWellFormedBinBlock` and either emits `badUnary` or compresses variables via `binToUnaryValidBlock`. -/
def binToUnaryBlock : Block 1 :=
  isWellFormedBinBlock.seq2
    ((pushFieldIrred 1).seq ((appendConstIrred 1 badUnary).seq (dropPrefixFields 1)))
    binToUnaryValidBlock

/-- `binToUnaryBlock` has strictly positive state count. -/
theorem binToUnaryBlock_len_pos : 0 < binToUnaryBlock.len := by
  simp [binToUnaryBlock, isWellFormedBinBlock_len_pos]

/-- `binToUnaryBlock` computes `binToUnaryMap` on arbitrary words in `O(|xs|^11)` physical steps. -/
theorem binToUnaryBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed binToUnaryBlock p base exits) (L : List Symbol) (M : Nat) (xs : Word) :
    ∃ t M', t ≤ 400000000000000000000000 * (xs.length + 10) ^ 11 ∧
      Executes (step p) (base, L, none, encodeFields [xs] ++ blanks M)
        t (exits 0, L, none, encodeFields [binToUnaryMap xs] ++ blanks M') := by
  set S := xs.length + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  obtain ⟨hS1_11, hS2_11, hS3_11⟩ : S ≤ S ^ 11 ∧ S ^ 2 ≤ S ^ 11 ∧ S ^ 3 ≤ S ^ 11 :=
    ⟨Nat.le_self_pow (by decide : 11 ≠ 0) S,
     Nat.pow_le_pow_right hS1 (by decide), Nat.pow_le_pow_right hS1 (by decide)⟩
  unfold binToUnaryBlock at h
  obtain ⟨iWF, iBad, iGood⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := isWellFormedBinBlock_exec iWF xs L M
  change t1 ≤ 30 * S ^ 2 at ht1
  rcases hdec : decodeFormulaBin xs with _ | F
  · simp only [hdec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, exits2_zero, binToUnaryMap] at e1 ⊢
    rw [entry_seq, entry_of_pos (pushFieldIrred_len_pos 1)] at e1
    have j1 := sl iBad; have j2 := sl iBad.seq_right; have j3 := iBad.seq_right.seq_right
    obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [xs] rfl j1 L M1
    rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 1 badUnary)] at e2
    obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec [xs] [] badUnary rfl j2 L M2
    rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 1)] at e3
    obtain ⟨t4, M4, ht4, e4⟩ := dropPrefixFields_anyL_exec 1 [xs] rfl badUnary j3 L M3
    have hbad_le : badUnary.length ≤ 20 := by decide
    have ht2_b : t2 ≤ 2 * S + 2 := by simp [fieldsCost] at ht2; dsimp only [S]; omega
    have ht3_b : t3 ≤ 2 * S + 50 := by simp [fieldsCost] at ht3; dsimp only [S]; omega
    have ht4_b : t4 ≤ 2560 * S ^ 3 := by
      have h4 := mul_pow_le ht4 (by simp [fieldsCost]; dsimp only [S]; omega :
        fieldsCost [xs] + badUnary.length + 10 ≤ 4 * S)
      rwa [show 40 * (4 * S) ^ 3 = 2560 * S ^ 3 by rw [Nat.mul_pow, ← Nat.mul_assoc]] at h4
    have h30 := Nat.mul_le_mul_left 30 hS2_11; have h25 := Nat.mul_le_mul_left 2560 hS3_11
    exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp e2 (execComp e3 e4))⟩
  · have hxs_eq : xs = encodeFormulaBin F := decodeFormulaBin_sound hdec
    simp only [hdec, Option.isSome_some, ↓reduceIte, exits2_one, binToUnaryMap] at e1 ⊢
    rw [entry_of_pos binToUnaryValidBlock_len_pos] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := binToUnaryValidBlock_exec F iGood L M1
    rw [← hxs_eq] at e2 ht2; change t2 ≤ 300000000000000000000000 * S ^ 11 at ht2
    exact ⟨t1 + t2, M2, by have := Nat.mul_le_mul_left 30 hS2_11; omega, execComp e1 e2⟩

attribute [irreducible] binToUnaryBlock

/-- `binToUnaryMap` output length is bounded quadratically: `|(binToUnaryMap xs)| ≤ 30 * (|xs| + 1)^2`. -/
theorem binToUnaryMap_length_le (xs : Word) :
    (binToUnaryMap xs).length ≤ 30 * (xs.length + 1) ^ 2 := by
  have h1 : 1 ≤ (xs.length + 1) ^ 2 := Nat.one_le_pow 2 (xs.length + 1) (by omega)
  rcases hdec : decodeFormulaBin xs with _ | F
  · simp only [binToUnaryMap, hdec]
    exact Nat.le_trans (by decide : badUnary.length ≤ 30) (Nat.le_mul_of_pos_right 30 h1)
  · have hlen := encodeFormula_compressedFormula_length_le F
    rw [(decodeFormulaBin_sound hdec).symm] at hlen
    have hsq : xs.length ^ 2 ≤ (xs.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hlin := Nat.le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide : 2 ≠ 0) (xs.length + 1))
    simp only [binToUnaryMap, hdec]; omega

/-- Semantic preservation of `binToUnaryMap`: `satWordBin xs = SATCertificate.satWord (binToUnaryMap xs)`. -/
theorem satWordBin_eq_satWord_binToUnaryMap (xs : Word) :
    satWordBin xs = SATCertificate.satWord (binToUnaryMap xs) := by
  rcases hdec : decodeFormulaBin xs with _ | F
  · simp only [binToUnaryMap, hdec, satWord_badUnary, satWordBin_malformed hdec]
  · simp only [binToUnaryMap, hdec]
    rw [decodeFormulaBin_sound hdec, Bool.eq_iff_iff, satWordBin_encodeFormulaBin_iff,
      satWord_encodeFormula_iff, satisfiable_compressedFormula_iff]

/-- Unconditional polynomial-time many-one reduction from binary-indexed CNF `SAT` (`satWordBin`)
to unary-indexed propositional `SAT` (`SATCertificate.satWord`) on `BinaryMachine`. -/
theorem polyTimeReduces_satWordBin_satWord : PolyTimeReduces satWordBin SATCertificate.satWord := by
  refine ⟨binToUnaryMap, ⟨binToUnaryBlock, 400000000000000000000000, 11,
    binToUnaryBlock_len_pos, fun x => ?_, fun L M hi x => binToUnaryBlock_exec hi L M x⟩,
    satWordBin_eq_satWord_binToUnaryMap⟩
  exact Nat.le_trans (binToUnaryMap_length_le x) (Nat.le_trans
    (Nat.mul_le_mul_left 30 (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 11)))
    (Nat.mul_le_mul_right _ (by omega)))

end PNP.BinarySATCodecBridge
