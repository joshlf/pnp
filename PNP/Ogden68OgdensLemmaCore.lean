/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ogden68ParseTreeBranchCore
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Ogden's Lemma, Bar-Hillel Specialization, and Non-CFL Separations

This module proves the main technical lemma of William Ogden, *A helpful result for proving
inherent ambiguity*, Mathematical Systems Theory 2(3):191–194 (1968), `doi:10.1007/bf01694004`,
directly on arbitrary finite-nonterminal context-free grammars without altering parse trees,
together with its classical Bar-Hillel specialization and strict separation over Bar-Hillel.

## Main Results

1. **Ogden's Lemma with explicit parse-tree pumping (`ogden68_ogdens_lemma`, `OgdenDecomp`):**
   For any `OgdenCFG N T` (`[Fintype N] [DecidableEq N]`), setting
   `ogdenConst G := G.branchBound ^ (2 * Fintype.card N + 3)`, every valid parse tree `t` whose
   distinguished-position mask marks at least `ogdenConst G` leaves decomposes directly as
   `t.tree = outer.plug (mid.plug inner)` at a repeated nonterminal `A` with:
   - either `(u, v, w)` all marked or `(w, x, y)` all marked (Ogden's 1968 side condition),
   - `1 ≤ marked(v) + marked(x)` and `1 ≤ marked(w)`,
   - `marked(v) + marked(w) + marked(x) ≤ ogdenConst G`, and
   - valid pumped parse trees `d.pumpedTree i : ParseTree G` yielding `u v^i w x^i y` for all
     `i : ℕ` with `d.pumpedTree 1 = t`.
2. **Bar-Hillel Pumping Lemma as a 1-line special case (`ogden68_implies_bar_hillel`):**
   Marking every position (`mask := List.replicate z.length true`) recovers the classical CFG
   pumping lemma immediately.
3. **Non-CFL applications and strict dominance over Bar-Hillel (`not_isCFL_anbncn`,
   `lPump_satisfiesBarHillel`, `not_satisfiesOgden_lPump`, `not_isCFL_lPump`):**
   - Proves `{ a^n b^n c^n | n : ℕ }` is not context-free.
   - Proves `L_pump := { a^i b^j c^k d^l | i = 0 ∨ (j = k ∧ k = l) }` satisfies the classical
     Bar-Hillel pumping property with constant `p = 2` (even with nonempty middle `w`) yet fails
     Ogden's Lemma and is not context-free.
-/

namespace PNP.Ogden68

/-! ## Section 1: Explicit Pumping Constant and Ogden Decomposition -/

/-- Explicit Ogden pumping constant `b ^ (2 * |N| + 3)` where `b = G.branchBound ≥ 2`. -/
def ogdenConst {N T : Type} [Fintype N] (G : OgdenCFG N T) : ℕ :=
  G.branchBound ^ (2 * Fintype.card N + 3)

/-- The Ogden pumping constant is always at least `1`. -/
theorem one_le_ogdenConst {N T : Type} [Fintype N] (G : OgdenCFG N T) :
    1 ≤ ogdenConst G := by
  unfold ogdenConst
  exact Nat.one_le_pow _ _ (by have := G.two_le_branchBound; omega)

/-- The Ogden pumping constant is at least `8`. -/
theorem eight_le_ogdenConst {N T : Type} [Fintype N] (G : OgdenCFG N T) :
    8 ≤ ogdenConst G := by
  unfold ogdenConst
  have hb := G.two_le_branchBound
  have h1 : 2 ^ 3 ≤ 2 ^ (2 * Fintype.card N + 3) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (2 * Fintype.card N + 3) ≤ G.branchBound ^ (2 * Fintype.card N + 3) :=
    Nat.pow_le_pow_left hb _
  omega

/-- For a CNF grammar, `ogdenConst G = 2 ^ (2 * |N| + 3)`. -/
theorem ogdenConst_of_isCNF {N T : Type} [Fintype N] (G : OgdenCFG N T) (hcnf : G.IsCNF) :
    ogdenConst G = 2 ^ (2 * Fintype.card N + 3) := by
  unfold ogdenConst
  rw [G.branchBound_eq_two_of_isCNF hcnf]

/-- Witness structure for Ogden's Lemma on a concrete `ParseTree G` and distinguished-position
Boolean mask `mask`. -/
structure OgdenDecomp {N T : Type} (G : OgdenCFG N T) (t : ParseTree G)
    (mask : List Bool) (p : ℕ) where
  -- Repeated nonterminal along the branch-point spine.
  nt : N
  -- Outer parse-tree context from `G.start` down to the upper occurrence of `nt`.
  outer : RawCtx N T
  -- Non-trivial pumping context from the upper `nt` down to the lower `nt`.
  mid : RawCtx N T
  -- Inner subtree rooted at the lower occurrence of `nt`.
  inner : RawTree N T
  -- Boolean mask slice corresponding to `outer.leftYield` (`u`).
  maskU : List Bool
  -- Boolean mask slice corresponding to `mid.leftYield` (`v`).
  maskV : List Bool
  -- Boolean mask slice corresponding to `inner.yield` (`w`).
  maskW : List Bool
  -- Boolean mask slice corresponding to `mid.rightYield` (`x`).
  maskX : List Bool
  -- Boolean mask slice corresponding to `outer.rightYield` (`y`).
  maskY : List Bool
  -- Exact tree reconstruction `outer[mid[inner]] = t.tree`.
  tree_eq : outer.plug (mid.plug inner) = t.tree
  -- Exact mask decomposition `maskU ++ maskV ++ maskW ++ maskX ++ maskY = mask`.
  mask_eq : maskU ++ maskV ++ maskW ++ maskX ++ maskY = mask
  -- Length match for `u`.
  lenU : maskU.length = outer.leftYield.length
  -- Length match for `v`.
  lenV : maskV.length = mid.leftYield.length
  -- Length match for `w`.
  lenW : maskW.length = inner.yield.length
  -- Length match for `x`.
  lenX : maskX.length = mid.rightYield.length
  -- Length match for `y`.
  lenY : maskY.length = outer.rightYield.length
  -- Validity of `outer` in `G`.
  outer_valid : outer.Valid G (.nt nt)
  -- Root of `outer` matches `G.start`.
  outer_root : outer.rootSym (.nt nt) = .nt G.start
  -- Validity of `mid` in `G`.
  mid_valid : mid.Valid G (.nt nt)
  -- Root of `mid` matches `nt`.
  mid_root : mid.rootSym (.nt nt) = .nt nt
  -- Validity of `inner` in `G`.
  inner_valid : inner.Valid G
  -- Root of `inner` matches `nt`.
  inner_root : inner.rootSym = .nt nt
  -- Ogden's 1968 side condition: either `(u, v, w)` or `(w, x, y)` all carry marks.
  side_marked :
    (0 < maskU.count true ∧ 0 < maskV.count true ∧ 0 < maskW.count true) ∨
    (0 < maskW.count true ∧ 0 < maskX.count true ∧ 0 < maskY.count true)
  -- `v` or `x` contains at least one distinguished position.
  vx_marked : 1 ≤ maskV.count true + maskX.count true
  -- `w` contains at least one distinguished position.
  w_marked : 1 ≤ maskW.count true
  -- `v w x` contains at most `p` distinguished positions.
  vwx_marked_le : maskV.count true + maskW.count true + maskX.count true ≤ p

/-- The `u` factor (`outer.leftYield`) of an `OgdenDecomp`. -/
def OgdenDecomp.u {N T : Type} {G : OgdenCFG N T} {t : ParseTree G} {mask : List Bool} {p : ℕ}
    (d : OgdenDecomp G t mask p) : List T := d.outer.leftYield

/-- The `v` factor (`mid.leftYield`) of an `OgdenDecomp`. -/
def OgdenDecomp.v {N T : Type} {G : OgdenCFG N T} {t : ParseTree G} {mask : List Bool} {p : ℕ}
    (d : OgdenDecomp G t mask p) : List T := d.mid.leftYield

/-- The `w` factor (`inner.yield`) of an `OgdenDecomp`. -/
def OgdenDecomp.w {N T : Type} {G : OgdenCFG N T} {t : ParseTree G} {mask : List Bool} {p : ℕ}
    (d : OgdenDecomp G t mask p) : List T := d.inner.yield

/-- The `x` factor (`mid.rightYield`) of an `OgdenDecomp`. -/
def OgdenDecomp.x {N T : Type} {G : OgdenCFG N T} {t : ParseTree G} {mask : List Bool} {p : ℕ}
    (d : OgdenDecomp G t mask p) : List T := d.mid.rightYield

/-- The `y` factor (`outer.rightYield`) of an `OgdenDecomp`. -/
def OgdenDecomp.y {N T : Type} {G : OgdenCFG N T} {t : ParseTree G} {mask : List Bool} {p : ℕ}
    (d : OgdenDecomp G t mask p) : List T := d.outer.rightYield

/-- The five factors concatenate to `t.yield`. -/
theorem OgdenDecomp.yield_eq {N T : Type} {G : OgdenCFG N T} {t : ParseTree G}
    {mask : List Bool} {p : ℕ} (d : OgdenDecomp G t mask p) :
    d.u ++ d.v ++ d.w ++ d.x ++ d.y = t.yield := by
  have h := congrArg RawTree.yield d.tree_eq
  simp only [RawCtx.plug_yield, List.append_assoc] at h
  simpa [OgdenDecomp.u, OgdenDecomp.v, OgdenDecomp.w, OgdenDecomp.x, OgdenDecomp.y,
    ParseTree.yield, List.append_assoc] using h

/-- Constructs the `i`-th pumped valid `ParseTree G` for any `i : ℕ`. -/
def OgdenDecomp.pumpedTree {N T : Type} {G : OgdenCFG N T} {t : ParseTree G}
    {mask : List Bool} {p : ℕ} (d : OgdenDecomp G t mask p) (i : ℕ) : ParseTree G :=
  pumpTree d.outer d.mid d.inner d.outer_valid d.outer_root d.mid_valid d.mid_root
    d.inner_valid d.inner_root i

/-- Yield of `d.pumpedTree i` is `u ++ v^i ++ w ++ x^i ++ y`. -/
theorem OgdenDecomp.pumpedTree_yield {N T : Type} {G : OgdenCFG N T} {t : ParseTree G}
    {mask : List Bool} {p : ℕ} (d : OgdenDecomp G t mask p) (i : ℕ) :
    (d.pumpedTree i).yield =
      d.u ++ repeatList i d.v ++ d.w ++ repeatList i d.x ++ d.y :=
  pumpTree_yield d.outer d.mid d.inner d.outer_valid d.outer_root d.mid_valid d.mid_root
    d.inner_valid d.inner_root i

/-- At `i = 1`, `d.pumpedTree 1` recovers the original parse tree `t`. -/
theorem OgdenDecomp.pumpedTree_one {N T : Type} {G : OgdenCFG N T} {t : ParseTree G}
    {mask : List Bool} {p : ℕ} (d : OgdenDecomp G t mask p) :
    d.pumpedTree 1 = t := by
  apply ParseTree.ext
  change d.outer.plug ((d.mid.comp .hole).plug d.inner) = t.tree
  simp only [RawCtx.plug_comp, RawCtx.plug, d.tree_eq]

/-- For every `i : ℕ`, `u ++ v^i ++ w ++ x^i ++ y` belongs to `Lang G`. -/
theorem OgdenDecomp.pumped_mem {N T : Type} {G : OgdenCFG N T} {t : ParseTree G}
    {mask : List Bool} {p : ℕ} (d : OgdenDecomp G t mask p) (i : ℕ) :
    Lang G (d.u ++ repeatList i d.v ++ d.w ++ repeatList i d.x ++ d.y) :=
  ⟨d.pumpedTree i, d.pumpedTree_yield i⟩

/-! ## Section 2: Proof of Ogden's Lemma via Branch-Point Spine Pigeonhole -/

/-- Helper: if a list of marked segments has every element satisfying `P` or `Q`, then either
at least `k` elements satisfy `P` or at least `k` satisfy `Q` when length is `≥ 2k - 1`. -/
private theorem exists_side_indices {α : Type} (l : List α) (P Q : α → Bool) (k : ℕ)
    (hlen : 2 * k + 1 ≤ l.length)
    (hcover : ∀ x ∈ l, P x = true ∨ Q x = true) :
    (∃ idxs : List ℕ, idxs.length = k + 1 ∧ idxs.Pairwise (· < ·) ∧
      ∀ i ∈ idxs, ∃ hi : i < l.length, P l[i] = true) ∨
    (∃ idxs : List ℕ, idxs.length = k + 1 ∧ idxs.Pairwise (· < ·) ∧
      ∀ i ∈ idxs, ∃ hi : i < l.length, Q l[i] = true) := by
  let allIdxs := List.range l.length
  let pIdxs := allIdxs.filter (fun i => if hi : i < l.length then P l[i] else false)
  let qIdxs := allIdxs.filter (fun i => if hi : i < l.length then Q l[i] else false)
  have hsum : l.length ≤ pIdxs.length + qIdxs.length := by
    have haux : ∀ (xs : List ℕ) (f g : ℕ → Bool),
        (∀ x ∈ xs, f x = true ∨ g x = true) →
        xs.length ≤ (xs.filter f).length + (xs.filter g).length := by
      intro xs f g hfg
      induction xs with
      | nil => simp
      | cons x rest ih =>
          have hx := hfg x List.mem_cons_self
          have hr := ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
          simp only [List.length_cons, List.filter_cons]
          rcases hx with hf | hg
          · simp only [hf, ↓reduceIte, List.length_cons]
            split <;> simp <;> omega
          · simp only [hg, ↓reduceIte, List.length_cons]
            split <;> simp <;> omega
    have hcov : ∀ i ∈ allIdxs,
        (if hi : i < l.length then P l[i] else false) = true ∨
        (if hi : i < l.length then Q l[i] else false) = true := by
      intro i hi
      have hlt : i < l.length := List.mem_range.mp hi
      simp only [hlt, ↓reduceDIte]
      exact hcover l[i] (List.getElem_mem hlt)
    have hle := haux allIdxs _ _ hcov
    simpa [allIdxs, pIdxs, qIdxs] using hle
  have hrange_pw : allIdxs.Pairwise (· < ·) := List.pairwise_lt_range
  by_cases hp : k + 1 ≤ pIdxs.length
  · left
    refine ⟨pIdxs.take (k + 1), ?_, ?_, ?_⟩
    · rw [List.length_take]; omega
    · exact (hrange_pw.filter _).take
    · intro i hi
      have hmem := List.mem_of_mem_take hi
      rw [List.mem_filter] at hmem
      have hlt : i < l.length := List.mem_range.mp hmem.1
      refine ⟨hlt, ?_⟩
      simpa [hlt] using hmem.2
  · right
    have hq : k + 1 ≤ qIdxs.length := by omega
    refine ⟨qIdxs.take (k + 1), ?_, ?_, ?_⟩
    · rw [List.length_take]; omega
    · exact (hrange_pw.filter _).take
    · intro i hi
      have hmem := List.mem_of_mem_take hi
      rw [List.mem_filter] at hmem
      have hlt : i < l.length := List.mem_range.mp hmem.1
      refine ⟨hlt, ?_⟩
      simpa [hlt] using hmem.2

/-- Helper: given `|N| + 2` strictly increasing indices into a list of `(N × ...)` segments,
extract three indices `i₀ < i₁ < i₂` where `i₁` and `i₂` carry the same nonterminal. -/
private theorem exists_triple_same_nt {N α : Type} [Fintype N]
    (l : List (N × α)) (idxs : List ℕ)
    (hlen : idxs.length = Fintype.card N + 2)
    (hpw : idxs.Pairwise (· < ·))
    (hbd : ∀ i ∈ idxs, i < l.length) :
    ∃ (i₀ i₁ i₂ : ℕ) (_ : i₀ < l.length) (_ : i₁ < l.length) (_ : i₂ < l.length),
      i₀ ∈ idxs ∧ i₁ ∈ idxs ∧ i₂ ∈ idxs ∧ i₀ < i₁ ∧ i₁ < i₂ ∧ l[i₁].1 = l[i₂].1 := by
  cases idxs with
  | nil => simp at hlen
  | cons i₀ rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.pairwise_cons] at hpw
      have h0 : i₀ < l.length := hbd i₀ List.mem_cons_self
      let f : Fin (Fintype.card N + 1) → N := fun r =>
        let idx := rest[r.1]'(by omega)
        have hlt : idx < l.length := hbd idx (List.mem_cons_of_mem _ (List.getElem_mem _))
        l[idx].1
      have hcard : Fintype.card N < Fintype.card (Fin (Fintype.card N + 1)) := by
        simp
      obtain ⟨r₁, r₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hlt_or : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 := by
        have : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
        omega
      have hget_lt : ∀ (a b : Fin (Fintype.card N + 1)), a.1 < b.1 →
          rest[a.1]'(by omega) < rest[b.1]'(by omega) := by
        intro a b hab
        exact List.pairwise_iff_getElem.mp hpw.2 a.1 b.1 (by omega) (by omega) hab
      rcases hlt_or with hlt | hlt
      · let i₁ := rest[r₁.1]'(by omega)
        let i₂ := rest[r₂.1]'(by omega)
        have h1m : i₁ ∈ rest := List.getElem_mem _
        have h2m : i₂ ∈ rest := List.getElem_mem _
        have h1 : i₁ < l.length := hbd i₁ (List.mem_cons_of_mem _ h1m)
        have h2 : i₂ < l.length := hbd i₂ (List.mem_cons_of_mem _ h2m)
        exact ⟨i₀, i₁, i₂, h0, h1, h2, List.mem_cons_self, List.mem_cons_of_mem _ h1m,
          List.mem_cons_of_mem _ h2m, hpw.1 i₁ h1m, hget_lt r₁ r₂ hlt, heq⟩
      · let i₁ := rest[r₂.1]'(by omega)
        let i₂ := rest[r₁.1]'(by omega)
        have h1m : i₁ ∈ rest := List.getElem_mem _
        have h2m : i₂ ∈ rest := List.getElem_mem _
        have h1 : i₁ < l.length := hbd i₁ (List.mem_cons_of_mem _ h1m)
        have h2 : i₂ < l.length := hbd i₂ (List.mem_cons_of_mem _ h2m)
        exact ⟨i₀, i₁, i₂, h0, h1, h2, List.mem_cons_self, List.mem_cons_of_mem _ h1m,
          List.mem_cons_of_mem _ h2m, hpw.1 i₁ h1m, hget_lt r₂ r₁ hlt, heq.symm⟩

/-- Helper: left-yield mark count of `composeSegCtx` is the sum of left-yield mark counts. -/
private theorem leftMarked_composeSegCtx {N T : Type}
    (segs : List (N × RawCtx N (T × Bool))) :
    ((composeSegCtx segs).leftYield.map Prod.snd).count true =
      (segs.map (fun s => (s.2.leftYield.map Prod.snd).count true)).sum := by
  induction segs with
  | nil => simp [composeSegCtx, RawCtx.leftYield]
  | cons hd tl ih =>
      rcases hd with ⟨A, c⟩
      simp [composeSegCtx, RawCtx.comp_leftYield, ih]

/-- Helper: right-yield mark count of `composeSegCtx` is the sum of right-yield mark counts. -/
private theorem rightMarked_composeSegCtx {N T : Type}
    (segs : List (N × RawCtx N (T × Bool))) :
    ((composeSegCtx segs).rightYield.map Prod.snd).count true =
      (segs.map (fun s => (s.2.rightYield.map Prod.snd).count true)).sum := by
  induction segs with
  | nil => simp [composeSegCtx, RawCtx.rightYield]
  | cons hd tl ih =>
      rcases hd with ⟨A, c⟩
      simp only [composeSegCtx, RawCtx.comp_rightYield, List.map_append, List.count_append,
        List.map_cons, List.sum_cons, ih]
      omega

/-- Helper: any element in a list of natural numbers is bounded by the list sum. -/
private theorem mem_le_sum {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hys
      · omega
      · have := ih hys; omega

/-- Helper: splitting a list at two ordered indices `j₁ < j₂`. -/
private theorem list_split_two {α : Type} (l : List α) {j₁ j₂ : ℕ} (h12 : j₁ < j₂) :
    l = l.take j₁ ++ (l.drop j₁).take (j₂ - j₁) ++ l.drop j₂ := by
  have hdrop : l.drop j₁ = (l.drop j₁).take (j₂ - j₁) ++ l.drop j₂ := by
    have h1 := (List.take_append_drop (j₂ - j₁) (l.drop j₁)).symm
    rw [List.drop_drop, Nat.add_sub_cancel' (le_of_lt h12)] at h1
    exact h1
  calc l = l.take j₁ ++ l.drop j₁ := (List.take_append_drop j₁ l).symm
    _ = l.take j₁ ++ ((l.drop j₁).take (j₂ - j₁) ++ l.drop j₂) := by conv_lhs => rw [hdrop]
    _ = l.take j₁ ++ (l.drop j₁).take (j₂ - j₁) ++ l.drop j₂ := by rw [List.append_assoc]

/-- **Ogden's Lemma (`ogden68_ogdens_lemma` — Ogden 1968):**
For any finite-nonterminal CFG `G`, any valid parse tree `t`, and any distinguished-position mask
`mask` marking at least `ogdenConst G` leaves of `t`, there exists a pumping decomposition
`OgdenDecomp G t mask (ogdenConst G)` directly on `t`. -/
theorem ogden68_ogdens_lemma {N T : Type} [Fintype N] [DecidableEq N]
    (G : OgdenCFG N T) (t : ParseTree G) (mask : List Bool)
    (hlen : mask.length = t.yield.length)
    (hmark : ogdenConst G ≤ mask.count true) :
    Nonempty (OgdenDecomp G t mask (ogdenConst G)) := by
  let mt : RawTree N (T × Bool) := annotateTree t.tree mask
  have herase : eraseMarks mt = t.tree := eraseMarks_annotateTree t.tree mask hlen
  have hmyield : mt.yield = t.yield.zip mask := annotateTree_yield t.tree mask hlen
  have hmc : markedCount mt = mask.count true := by
    rw [markedCount_eq_yield_count, hmyield, List.map_snd_zip (by omega)]
  have hbr : mt.maxBranching ≤ G.branchBound := by
    have h1 : mt.maxBranching = t.tree.maxBranching := by
      have hmt := RawTree.mapTerm_maxBranching Prod.fst mt
      rw [← herase]
      exact hmt.symm
    rw [h1]
    exact RawTree.maxBranching_le_branchBound t.valid
  have hp_pos : 0 < markedCount mt := by
    have := one_le_ogdenConst G
    omega
  let sp := extractBranchSpine mt
  rcases extractBranchSpine_spec mt hbr hp_pos with
    ⟨hrecon, hsegLen, htailPos, htop0, hsegs, hsuff⟩
  have hminSegs : 2 * Fintype.card N + 3 ≤ sp.segs.length := by
    rw [hsegLen]
    exact ogden68_branch_path_bound G.two_le_branchBound hbr (by rw [hmc]; exact hmark)
  let m := sp.segs.length
  let start := m - (2 * Fintype.card N + 3)
  let tailSegs := sp.segs.drop start
  have htailLen : tailSegs.length = 2 * Fintype.card N + 3 := by
    simp [tailSegs, start, m]
    omega
  let isLeft : (N × RawCtx N (T × Bool)) → Bool :=
    fun s => decide (0 < (s.2.leftYield.map Prod.snd).count true)
  let isRight : (N × RawCtx N (T × Bool)) → Bool :=
    fun s => decide (0 < (s.2.rightYield.map Prod.snd).count true)
  have hcover : ∀ s ∈ tailSegs, isLeft s = true ∨ isRight s = true := by
    intro s hs
    have hmem : s ∈ sp.segs := List.mem_of_mem_drop hs
    have hpos : 0 < ctxMarkedCount s.2 := (hsegs s hmem).2
    unfold ctxMarkedCount at hpos
    by_cases hl : 0 < (s.2.leftYield.map Prod.snd).count true
    · exact Or.inl (decide_eq_true hl)
    · exact Or.inr (decide_eq_true (by omega))
  -- Build a common builder once we have `(side : Bool)` and `i₀ < i₁ < i₂` in `tailSegs`.
  have hbuild : ∀ (sideLeft : Bool) (i₀ i₁ i₂ : ℕ)
      (h0 : i₀ < tailSegs.length) (h1 : i₁ < tailSegs.length) (h2 : i₂ < tailSegs.length),
      i₀ < i₁ → i₁ < i₂ → tailSegs[i₁].1 = tailSegs[i₂].1 →
      (if sideLeft then isLeft tailSegs[i₀] = true ∧ isLeft tailSegs[i₁] = true
       else isRight tailSegs[i₀] = true ∧ isRight tailSegs[i₁] = true) →
      Nonempty (OgdenDecomp G t mask (ogdenConst G)) := by
    intro sideLeft i₀ i₁ i₂ h0 h1 h2 h01 h12 hntEq hside
    let j₀ := start + i₀
    let j₁ := start + i₁
    let j₂ := start + i₂
    have hj0_lt : j₀ < j₁ := by omega
    have hj12 : j₁ < j₂ := by omega
    have hj2_lt : j₂ < sp.segs.length := by omega
    let segsTop := sp.segs.take j₁
    let segsMid := (sp.segs.drop j₁).take (j₂ - j₁)
    let segsBot := sp.segs.drop j₂
    have hsplit : sp.segs = segsTop ++ segsMid ++ segsBot :=
      list_split_two sp.segs hj12
    let outerM := sp.topCtx.comp (composeSegCtx segsTop)
    let midM := composeSegCtx segsMid
    let innerM := plugSegs segsBot sp.tail
    have hreconM : outerM.plug (midM.plug innerM) = mt := by
      have hp1 : plugSegs sp.segs sp.tail =
          (composeSegCtx segsTop).plug ((composeSegCtx segsMid).plug (plugSegs segsBot sp.tail)) := by
        rw [hsplit, plugSegs_append, composeSegCtx_append, RawCtx.plug_comp]
      simpa [outerM, midM, innerM, RawCtx.plug_comp, ← hp1] using hrecon
    let A := tailSegs[i₁].1
    have hseg_at : ∀ k (hk : k < tailSegs.length),
        tailSegs[k] = sp.segs[start + k]'(by omega) := by
      intro k hk
      simp [tailSegs]
    have hA1 : sp.segs[j₁]'(by omega) = tailSegs[i₁] := (hseg_at i₁ h1).symm
    have hA2 : sp.segs[j₂]'(by omega) = tailSegs[i₂] := (hseg_at i₂ h2).symm
    have hmid_head : ∃ c₁ rest₁, segsMid = (A, c₁) :: rest₁ ∧
        (A, c₁) = sp.segs[j₁]'(by omega) := by
      have hne : segsMid ≠ [] := by
        intro hnil
        have hlenMid : segsMid.length = j₂ - j₁ := by
          simp [segsMid]; omega
        rw [hnil] at hlenMid
        simp at hlenMid
        omega
      cases hsm : segsMid with
      | nil => exact absurd hsm hne
      | cons hd tl =>
          have hget : segsMid[0]'(by rw [hsm]; simp) = sp.segs[j₁]'(by omega) := by
            simp [segsMid]
          have hhd : hd = sp.segs[j₁]'(by omega) := by
            simpa [hsm] using hget
          have hfst : hd.1 = A := by
            rw [hhd, hA1]
          rcases hd with ⟨B, c₁⟩
          simp only at hfst
          subst hfst
          exact ⟨c₁, tl, rfl, hhd⟩
    have hbot_head : ∃ c₂ rest₂, segsBot = (A, c₂) :: rest₂ ∧
        (A, c₂) = sp.segs[j₂]'(by omega) := by
      cases hsb : segsBot with
      | nil =>
          have : segsBot.length = sp.segs.length - j₂ := List.length_drop
          rw [hsb] at this; simp at this; omega
      | cons hd tl =>
          have hget : segsBot[0]'(by rw [hsb]; simp) = sp.segs[j₂]'(by omega) := by
            simp [segsBot]
          have hhd : hd = sp.segs[j₂]'(by omega) := by
            simpa [hsb] using hget
          have hfst : hd.1 = A := by
            rw [hhd, hA2, ← hntEq]
          rcases hd with ⟨B, c₂⟩
          simp only at hfst
          subst hfst
          exact ⟨c₂, tl, rfl, hhd⟩
    rcases hmid_head with ⟨c₁, rest₁, hsmEq, hhd1⟩
    rcases hbot_head with ⟨c₂, rest₂, hsbEq, hhd2⟩
    have hc1_mem : (A, c₁) ∈ sp.segs := by rw [hhd1]; exact List.getElem_mem _
    have hc2_mem : (A, c₂) ∈ sp.segs := by rw [hhd2]; exact List.getElem_mem _
    have hmidM_root : ∀ s, midM.rootSym s = .nt A := by
      intro s
      have hc1r := (hsegs (A, c₁) hc1_mem).1
      cases hc : c₁ with
      | hole =>
          have := hc1r (.tm (t.yield[0]'(by
            have : 0 < mask.length := by
              have h1 := one_le_ogdenConst G
              have h2 : mask.count true ≤ mask.length := List.count_le_length
              omega
            omega), false))
          simp [hc, RawCtx.rootSym] at this
      | step B l sub r =>
          have hBA : B = A := by
            have := hc1r (.nt A)
            simpa [hc, RawCtx.rootSym] using this
          subst hBA
          simp [midM, hsmEq, composeSegCtx, hc, RawCtx.comp, RawCtx.rootSym]
    have hinnerM_root : innerM.rootSym = .nt A := by
      have hc2r := (hsegs (A, c₂) hc2_mem).1
      simp only [innerM, hsbEq, plugSegs_cons, RawCtx.plug_rootSym]
      exact hc2r _
    let outer := eraseMarksCtx outerM
    let mid := eraseMarksCtx midM
    let inner := eraseMarks innerM
    have htree_eq : outer.plug (mid.plug inner) = t.tree := by
      have h1 := congrArg (RawTree.mapTerm Prod.fst) hreconM
      rw [RawCtx.mapTerm_plug, RawCtx.mapTerm_plug] at h1
      change outer.plug (mid.plug inner) = eraseMarks mt at h1
      rw [h1, herase]
    have hinner_root : inner.rootSym = .nt A :=
      RawTree.mapTerm_rootSym_nt Prod.fst innerM A hinnerM_root
    have hmid_root : mid.rootSym (.nt A) = .nt A :=
      RawCtx.mapTerm_rootSym Prod.fst A A midM (hmidM_root (.nt A))
    have hvalid1 : outer.Valid G (mid.plug inner).rootSym ∧ (mid.plug inner).Valid G :=
      RawCtx.valid_of_plug_valid (htree_eq.symm ▸ t.valid)
    have hvalid2 : mid.Valid G inner.rootSym ∧ inner.Valid G :=
      RawCtx.valid_of_plug_valid hvalid1.2
    have houter_valid : outer.Valid G (.nt A) := by
      simpa [RawCtx.plug_rootSym, hinner_root, hmid_root] using hvalid1.1
    have hmid_valid : mid.Valid G (.nt A) := by
      simpa [hinner_root] using hvalid2.1
    have hinner_valid : inner.Valid G := hvalid2.2
    have houter_root : outer.rootSym (.nt A) = .nt G.start := by
      have h1 := congrArg RawTree.rootSym htree_eq
      simpa [RawCtx.plug_rootSym, hinner_root, hmid_root, t.root_eq] using h1
    let maskU := outerM.leftYield.map Prod.snd
    let maskV := midM.leftYield.map Prod.snd
    let maskW := innerM.yield.map Prod.snd
    let maskX := midM.rightYield.map Prod.snd
    let maskY := outerM.rightYield.map Prod.snd
    have hmask_eq : maskU ++ maskV ++ maskW ++ maskX ++ maskY = mask := by
      have h1 := congrArg (fun x => x.yield.map Prod.snd) hreconM
      simp only [RawCtx.plug_yield, List.map_append, List.append_assoc] at h1
      have h2 : mt.yield.map Prod.snd = mask := by
        rw [hmyield, List.map_snd_zip (by omega)]
      simpa [maskU, maskV, maskW, maskX, maskY, List.append_assoc, h2] using h1
    have hlenU : maskU.length = outer.leftYield.length := by
      simp [maskU, outer, eraseMarksCtx, RawCtx.mapTerm_leftYield]
    have hlenV : maskV.length = mid.leftYield.length := by
      simp [maskV, mid, eraseMarksCtx, RawCtx.mapTerm_leftYield]
    have hlenW : maskW.length = inner.yield.length := by
      simp [maskW, inner, eraseMarks, RawTree.mapTerm_yield]
    have hlenX : maskX.length = mid.rightYield.length := by
      simp [maskX, mid, eraseMarksCtx, RawCtx.mapTerm_rightYield]
    have hlenY : maskY.length = outer.rightYield.length := by
      simp [maskY, outer, eraseMarksCtx, RawCtx.mapTerm_rightYield]
    have hw_pos : 0 < maskW.count true := by
      have h1 : markedCount innerM = maskW.count true := markedCount_eq_yield_count innerM
      have h2 : markedCount sp.tail ≤ markedCount innerM := by
        simp only [innerM, plugSegs, markedCount_plug]; omega
      have h3 : 0 < markedCount sp.tail := htailPos
      omega
    have htop_mem0 : tailSegs[i₀] ∈ segsTop := by
      have hget : sp.segs[j₀]'(by omega) ∈ sp.segs.take j₁ := by
        have hlt : j₀ < (sp.segs.take j₁).length := by rw [List.length_take]; omega
        have heq : (sp.segs.take j₁)[j₀]'hlt = sp.segs[j₀]'(by omega) := List.getElem_take
        rw [← heq]
        exact List.getElem_mem hlt
      rw [hseg_at i₀ h0]
      exact hget
    have hmid_mem1 : tailSegs[i₁] ∈ segsMid := by
      rw [hsmEq, hhd1, hA1]
      exact List.mem_cons_self
    have hside_marked :
        (0 < maskU.count true ∧ 0 < maskV.count true ∧ 0 < maskW.count true) ∨
        (0 < maskW.count true ∧ 0 < maskX.count true ∧ 0 < maskY.count true) := by
      cases sideLeft with
      | true =>
          simp only [↓reduceIte, isLeft, decide_eq_true_eq] at hside
          left
          refine ⟨?_, ?_, hw_pos⟩
          · have hu : ((composeSegCtx segsTop).leftYield.map Prod.snd).count true ≤
                maskU.count true := by
              simp only [maskU, outerM, RawCtx.comp_leftYield, List.map_append, List.count_append]
              omega
            rw [leftMarked_composeSegCtx] at hu
            have hmem := mem_le_sum (List.mem_map_of_mem
              (f := fun s : N × RawCtx N (T × Bool) => (s.2.leftYield.map Prod.snd).count true)
              htop_mem0)
            omega
          · have hv : maskV.count true =
                (segsMid.map (fun s => (s.2.leftYield.map Prod.snd).count true)).sum :=
              leftMarked_composeSegCtx segsMid
            have hmem := mem_le_sum (List.mem_map_of_mem
              (f := fun s : N × RawCtx N (T × Bool) => (s.2.leftYield.map Prod.snd).count true)
              hmid_mem1)
            omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, isRight, decide_eq_true_eq] at hside
          right
          refine ⟨hw_pos, ?_, ?_⟩
          · have hx : maskX.count true =
                (segsMid.map (fun s => (s.2.rightYield.map Prod.snd).count true)).sum :=
              rightMarked_composeSegCtx segsMid
            have hmem := mem_le_sum (List.mem_map_of_mem
              (f := fun s : N × RawCtx N (T × Bool) => (s.2.rightYield.map Prod.snd).count true)
              hmid_mem1)
            omega
          · have hy : ((composeSegCtx segsTop).rightYield.map Prod.snd).count true ≤
                maskY.count true := by
              simp only [maskY, outerM, RawCtx.comp_rightYield, List.map_append, List.count_append]
              omega
            rw [rightMarked_composeSegCtx] at hy
            have hmem := mem_le_sum (List.mem_map_of_mem
              (f := fun s : N × RawCtx N (T × Bool) => (s.2.rightYield.map Prod.snd).count true)
              htop_mem0)
            omega
    have hvx_marked : 1 ≤ maskV.count true + maskX.count true := by
      rcases hside_marked with ⟨_, hv, _⟩ | ⟨_, hx, _⟩ <;> omega
    have hvwx_le : maskV.count true + maskW.count true + maskX.count true ≤ ogdenConst G := by
      have hdrop_eq : sp.segs.drop j₁ = segsMid ++ segsBot := by
        have h1 := (List.take_append_drop (j₂ - j₁) (sp.segs.drop j₁)).symm
        rw [List.drop_drop, Nat.add_sub_cancel' (le_of_lt hj12)] at h1
        exact h1
      have hplug_eq : plugSegs (sp.segs.drop j₁) sp.tail = midM.plug innerM := by
        rw [hdrop_eq, plugSegs_append]
      have hlen_sp : j₁ ≤ (extractBranchSpine mt).segs.length := by
        change j₁ ≤ sp.segs.length; omega
      have hsuff_j1 : markedCount (plugSegs (sp.segs.drop j₁) sp.tail) ≤
          G.branchBound ^ (sp.segs.length - j₁) := hsuff j₁ hlen_sp
      rw [hplug_eq, markedCount_plug, markedCount_eq_yield_count] at hsuff_j1
      have hpow_le : G.branchBound ^ (sp.segs.length - j₁) ≤ ogdenConst G := by
        unfold ogdenConst
        exact Nat.pow_le_pow_right (by have := G.two_le_branchBound; omega) (by omega)
      have hsum_eq : ctxMarkedCount midM + (innerM.yield.map Prod.snd).count true =
          maskV.count true + maskW.count true + maskX.count true := by
        unfold ctxMarkedCount
        dsimp [maskV, maskW, maskX]
        omega
      omega
    exact ⟨{
      nt := A
      outer := outer
      mid := mid
      inner := inner
      maskU := maskU
      maskV := maskV
      maskW := maskW
      maskX := maskX
      maskY := maskY
      tree_eq := htree_eq
      mask_eq := hmask_eq
      lenU := hlenU
      lenV := hlenV
      lenW := hlenW
      lenX := hlenX
      lenY := hlenY
      outer_valid := houter_valid
      outer_root := houter_root
      mid_valid := hmid_valid
      mid_root := hmid_root
      inner_valid := hinner_valid
      inner_root := hinner_root
      side_marked := hside_marked
      vx_marked := hvx_marked
      w_marked := hw_pos
      vwx_marked_le := hvwx_le
    }⟩
  rcases exists_side_indices tailSegs isLeft isRight (Fintype.card N + 1)
      (by omega) hcover with ⟨idxs, hlenI, hpw, hP⟩ | ⟨idxs, hlenI, hpw, hQ⟩
  · have hbd : ∀ i ∈ idxs, i < tailSegs.length := fun i hi => (hP i hi).1
    rcases exists_triple_same_nt tailSegs idxs hlenI hpw hbd with
      ⟨i₀, i₁, i₂, h0, h1, h2, hm0, hm1, _, h01, h12, hntEq⟩
    exact hbuild true i₀ i₁ i₂ h0 h1 h2 h01 h12 hntEq
      ⟨(hP i₀ hm0).2, (hP i₁ hm1).2⟩
  · have hbd : ∀ i ∈ idxs, i < tailSegs.length := fun i hi => (hQ i hi).1
    rcases exists_triple_same_nt tailSegs idxs hlenI hpw hbd with
      ⟨i₀, i₁, i₂, h0, h1, h2, hm0, hm1, _, h01, h12, hntEq⟩
    exact hbuild false i₀ i₁ i₂ h0 h1 h2 h01 h12 hntEq
      ⟨(hQ i₀ hm0).2, (hQ i₁ hm1).2⟩

/-- CNF specialization of Ogden's Lemma with explicit pumping constant `2 ^ (2 * |N| + 3)`. -/
theorem ogden68_ogdens_lemma_cnf {N T : Type} [Fintype N] [DecidableEq N]
    (G : OgdenCFG N T) (hcnf : G.IsCNF) (t : ParseTree G) (mask : List Bool)
    (hlen : mask.length = t.yield.length)
    (hmark : 2 ^ (2 * Fintype.card N + 3) ≤ mask.count true) :
    Nonempty (OgdenDecomp G t mask (2 ^ (2 * Fintype.card N + 3))) := by
  have hconst := ogdenConst_of_isCNF G hcnf
  rw [← hconst] at hmark ⊢
  exact ogden68_ogdens_lemma G t mask hlen hmark

/-! ## Section 3: Language-Level Ogden Property and Bar-Hillel Specialization -/

/-- Language-level Ogden pumping property with constant `p`. -/
def SatisfiesOgden {T : Type} (L : List T → Prop) (p : ℕ) : Prop :=
  1 ≤ p ∧ ∀ z, L z → ∀ mask : List Bool, mask.length = z.length → p ≤ mask.count true →
    ∃ u v w x y mU mV mW mX mY,
      u ++ v ++ w ++ x ++ y = z ∧
      mU ++ mV ++ mW ++ mX ++ mY = mask ∧
      mU.length = u.length ∧ mV.length = v.length ∧ mW.length = w.length ∧
      mX.length = x.length ∧ mY.length = y.length ∧
      1 ≤ mV.count true + mX.count true ∧
      1 ≤ mW.count true ∧
      mV.count true + mW.count true + mX.count true ≤ p ∧
      ∀ i : ℕ, L (u ++ repeatList i v ++ w ++ repeatList i x ++ y)

/-- Classical Bar-Hillel CFG pumping property with constant `p` (including `1 ≤ w.length`). -/
def SatisfiesBarHillel {T : Type} (L : List T → Prop) (p : ℕ) : Prop :=
  1 ≤ p ∧ ∀ z, L z → p ≤ z.length →
    ∃ u v w x y,
      u ++ v ++ w ++ x ++ y = z ∧
      1 ≤ v.length + x.length ∧
      1 ≤ w.length ∧
      v.length + w.length + x.length ≤ p ∧
      ∀ i : ℕ, L (u ++ repeatList i v ++ w ++ repeatList i x ++ y)

/-- Every context-free language satisfies Ogden's pumping property. -/
theorem isCFL_satisfiesOgden {T : Type} {L : List T → Prop} (hL : IsCFL L) :
    ∃ p, SatisfiesOgden L p := by
  rcases hL with ⟨N, hF, hD, G, hGL⟩
  refine ⟨ogdenConst G, one_le_ogdenConst G, ?_⟩
  intro z hz mask hlen hmark
  rcases (hGL z).mpr hz with ⟨t, ht⟩
  obtain ⟨d⟩ := ogden68_ogdens_lemma G t mask (by rw [ht]; exact hlen) hmark
  refine ⟨d.u, d.v, d.w, d.x, d.y, d.maskU, d.maskV, d.maskW, d.maskX, d.maskY,
    by rw [d.yield_eq, ht], d.mask_eq, d.lenU, d.lenV, d.lenW, d.lenX, d.lenY,
    d.vx_marked, d.w_marked, d.vwx_marked_le, ?_⟩
  intro i
  exact (hGL _).mp (d.pumped_mem i)

/-- **Bar-Hillel Pumping Lemma as a 1-Line Special Case (`ogden68_implies_bar_hillel`):**
Marking every position in `z` specializes Ogden's Lemma directly to Bar-Hillel's pumping lemma. -/
theorem ogden68_implies_bar_hillel {T : Type} {L : List T → Prop} {p : ℕ}
    (h : SatisfiesOgden L p) : SatisfiesBarHillel L p := by
  refine ⟨h.1, ?_⟩
  intro z hz hlen
  let mask := List.replicate z.length true
  have hmlen : mask.length = z.length := List.length_replicate
  have hmcount : p ≤ mask.count true := by simp [mask, hlen]
  rcases h.2 z hz mask hmlen hmcount with
    ⟨u, v, w, x, y, mU, mV, mW, mX, mY, hzEq, hmEq, _, hlv, hlw, hlx, _, hvx, hw, hvwx, hpump⟩
  have hall : ∀ b ∈ mU ++ mV ++ mW ++ mX ++ mY, b = true := by
    intro b hb
    rw [hmEq] at hb
    exact List.eq_of_mem_replicate hb
  have hcount_len : ∀ l : List Bool, (∀ b ∈ l, b = true) → l.count true = l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a as ih =>
        have ha : a = true := hl a List.mem_cons_self
        subst ha
        simp [ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
  have hcv : mV.count true = v.length := by
    rw [hcount_len mV (fun b hb => hall b (by simp [hb])), hlv]
  have hcw : mW.count true = w.length := by
    rw [hcount_len mW (fun b hb => hall b (by simp [hb])), hlw]
  have hcx : mX.count true = x.length := by
    rw [hcount_len mX (fun b hb => hall b (by simp [hb])), hlx]
  exact ⟨u, v, w, x, y, hzEq, by omega, by omega, by omega, hpump⟩

/-- Every context-free language satisfies the classical Bar-Hillel pumping lemma. -/
theorem isCFL_satisfiesBarHillel {T : Type} {L : List T → Prop} (hL : IsCFL L) :
    ∃ p, SatisfiesBarHillel L p := by
  rcases isCFL_satisfiesOgden hL with ⟨p, hp⟩
  exact ⟨p, ogden68_implies_bar_hillel hp⟩

/-! ## Section 4: Alphabets, Monochromaticity, and Strict Separation over Bar-Hillel -/

/-- Three-letter terminal alphabet `{a, b, c}` for `{ a^n b^n c^n }` and `L_amb`. -/
inductive Alpha3 where
  | a : Alpha3
  | b : Alpha3
  | c : Alpha3
deriving DecidableEq, Repr

/-- Rank function `a ↦ 0, b ↦ 1, c ↦ 2` ordering `Alpha3`. -/
def Alpha3.rank : Alpha3 → ℕ
  | .a => 0
  | .b => 1
  | .c => 2

/-- Four-letter terminal alphabet `{a, b, c, d}` for `L_pump`. -/
inductive Alpha4 where
  | a : Alpha4
  | b : Alpha4
  | c : Alpha4
  | d : Alpha4
deriving DecidableEq, Repr

/-- Rank function `a ↦ 0, b ↦ 1, c ↦ 2, d ↦ 3` ordering `Alpha4`. -/
def Alpha4.rank : Alpha4 → ℕ
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3

/-- Canonical word `a^i ++ b^j ++ c^k` over `Alpha3`. -/
def word3 (i j k : ℕ) : List Alpha3 :=
  List.replicate i .a ++ List.replicate j .b ++ List.replicate k .c

/-- Canonical word `a^i ++ b^j ++ c^k ++ d^l` over `Alpha4`. -/
def word4 (i j k l : ℕ) : List Alpha4 :=
  List.replicate i .a ++ List.replicate j .b ++ List.replicate k .c ++ List.replicate l .d

/-- Exact symbol counts of `word3 i j k`. -/
theorem word3_counts (i j k : ℕ) :
    (word3 i j k).count .a = i ∧
    (word3 i j k).count .b = j ∧
    (word3 i j k).count .c = k := by
  simp [word3, List.count_replicate]

/-- Exact symbol counts of `word4 i j k l`. -/
theorem word4_counts (i j k l : ℕ) :
    (word4 i j k l).count .a = i ∧
    (word4 i j k l).count .b = j ∧
    (word4 i j k l).count .c = k ∧
    (word4 i j k l).count .d = l := by
  simp [word4, List.count_replicate]

/-- Rank-sorted predicate: no symbol of strictly higher rank precedes one of strictly lower rank. -/
def RankSorted {T : Type} (rk : T → ℕ) (xs : List T) : Prop :=
  xs.Pairwise (fun x y => rk x ≤ rk y)

/-- `RankSorted` passes to both factors of a concatenation. -/
theorem rankSorted_append_iff {T : Type} (rk : T → ℕ) (xs ys : List T) :
    RankSorted rk (xs ++ ys) ↔
      RankSorted rk xs ∧ RankSorted rk ys ∧ ∀ x ∈ xs, ∀ y ∈ ys, rk x ≤ rk y :=
  List.pairwise_append

/-- A constant list `List.replicate n x` is `RankSorted` for any rank function. -/
theorem rankSorted_replicate {T : Type} (rk : T → ℕ) (n : ℕ) (x : T) :
    RankSorted rk (List.replicate n x) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
      rw [RankSorted, List.replicate_succ, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro y hy
      rw [List.eq_of_mem_replicate hy]

/-- Every canonical word `word3 i j k` is `RankSorted Alpha3.rank`. -/
theorem word3_rankSorted (i j k : ℕ) : RankSorted Alpha3.rank (word3 i j k) := by
  unfold word3
  rw [rankSorted_append_iff, rankSorted_append_iff]
  refine ⟨⟨rankSorted_replicate _ _ _, rankSorted_replicate _ _ _, ?_⟩,
    rankSorted_replicate _ _ _, ?_⟩
  · intro x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    decide
  · intro x hx y hy
    rw [List.eq_of_mem_replicate hy]
    simp only [List.mem_append] at hx
    rcases hx with hx | hx <;> rw [List.eq_of_mem_replicate hx] <;> decide

/-- Every canonical word `word4 i j k l` is `RankSorted Alpha4.rank`. -/
theorem word4_rankSorted (i j k l : ℕ) : RankSorted Alpha4.rank (word4 i j k l) := by
  unfold word4
  rw [rankSorted_append_iff, rankSorted_append_iff, rankSorted_append_iff]
  refine ⟨⟨⟨rankSorted_replicate _ _ _, rankSorted_replicate _ _ _, ?_⟩,
    rankSorted_replicate _ _ _, ?_⟩, rankSorted_replicate _ _ _, ?_⟩
  · intro x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]; decide
  · intro x hx y hy
    rw [List.eq_of_mem_replicate hy]
    simp only [List.mem_append] at hx
    rcases hx with hx | hx <;> rw [List.eq_of_mem_replicate hx] <;> decide
  · intro x hx y hy
    rw [List.eq_of_mem_replicate hy]
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx <;> rw [List.eq_of_mem_replicate hx] <;> decide

/-- Any `RankSorted` word over `Alpha3` equals `word3` of its symbol counts. -/
theorem eq_word3_of_rankSorted (w : List Alpha3) (hs : RankSorted Alpha3.rank w) :
    w = word3 (w.count .a) (w.count .b) (w.count .c) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      rw [RankSorted, List.pairwise_cons] at hs
      have hxs := ih hs.2
      cases x with
      | a =>
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
            show (Alpha3.a == Alpha3.b) = false from rfl,
            show (Alpha3.a == Alpha3.c) = false from rfl]
          conv_lhs => rw [hxs]
          simp [word3, List.replicate_succ]
      | b =>
          have hnoa : xs.count .a = 0 := by
            rw [List.count_eq_zero]
            intro ha
            have := hs.1 .a ha
            simp [Alpha3.rank] at this
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hnoa,
            show (Alpha3.b == Alpha3.a) = false from rfl,
            show (Alpha3.b == Alpha3.c) = false from rfl]
          conv_lhs => rw [hxs, hnoa]
          simp [word3, List.replicate_succ]
      | c =>
          have hnoa : xs.count .a = 0 := by
            rw [List.count_eq_zero]
            intro ha
            have := hs.1 .a ha
            simp [Alpha3.rank] at this
          have hnob : xs.count .b = 0 := by
            rw [List.count_eq_zero]
            intro hb
            have := hs.1 .b hb
            simp [Alpha3.rank] at this
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hnoa, hnob,
            show (Alpha3.c == Alpha3.a) = false from rfl,
            show (Alpha3.c == Alpha3.b) = false from rfl]
          conv_lhs => rw [hxs, hnoa, hnob]
          simp [word3, List.replicate_succ]

/-- Any `RankSorted` word over `Alpha4` equals `word4` of its symbol counts. -/
theorem eq_word4_of_rankSorted (w : List Alpha4) (hs : RankSorted Alpha4.rank w) :
    w = word4 (w.count .a) (w.count .b) (w.count .c) (w.count .d) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      rw [RankSorted, List.pairwise_cons] at hs
      have hxs := ih hs.2
      cases x with
      | a =>
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
            show (Alpha4.a == Alpha4.b) = false from rfl,
            show (Alpha4.a == Alpha4.c) = false from rfl,
            show (Alpha4.a == Alpha4.d) = false from rfl]
          conv_lhs => rw [hxs]
          simp [word4, List.replicate_succ]
      | b =>
          have hnoa : xs.count .a = 0 := by
            rw [List.count_eq_zero]; intro h; have := hs.1 .a h; simp [Alpha4.rank] at this
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hnoa,
            show (Alpha4.b == Alpha4.a) = false from rfl,
            show (Alpha4.b == Alpha4.c) = false from rfl,
            show (Alpha4.b == Alpha4.d) = false from rfl]
          conv_lhs => rw [hxs, hnoa]
          simp [word4, List.replicate_succ]
      | c =>
          have hnoa : xs.count .a = 0 := by
            rw [List.count_eq_zero]; intro h; have := hs.1 .a h; simp [Alpha4.rank] at this
          have hnob : xs.count .b = 0 := by
            rw [List.count_eq_zero]; intro h; have := hs.1 .b h; simp [Alpha4.rank] at this
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hnoa, hnob,
            show (Alpha4.c == Alpha4.a) = false from rfl,
            show (Alpha4.c == Alpha4.b) = false from rfl,
            show (Alpha4.c == Alpha4.d) = false from rfl]
          conv_lhs => rw [hxs, hnoa, hnob]
          simp [word4, List.replicate_succ]
      | d =>
          have hnoa : xs.count .a = 0 := by
            rw [List.count_eq_zero]; intro h; have := hs.1 .a h; simp [Alpha4.rank] at this
          have hnob : xs.count .b = 0 := by
            rw [List.count_eq_zero]; intro h; have := hs.1 .b h; simp [Alpha4.rank] at this
          have hnoc : xs.count .c = 0 := by
            rw [List.count_eq_zero]; intro h; have := hs.1 .c h; simp [Alpha4.rank] at this
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hnoa, hnob, hnoc,
            show (Alpha4.d == Alpha4.a) = false from rfl,
            show (Alpha4.d == Alpha4.b) = false from rfl,
            show (Alpha4.d == Alpha4.c) = false from rfl]
          conv_lhs => rw [hxs, hnoa, hnob, hnoc]
          simp [word4, List.replicate_succ]

/-- If `v ++ v` is `RankSorted` under an injective rank function `rk`, then `v` is monochromatic:
all elements of `v` are equal. -/
theorem monochromatic_of_rankSorted_sq {T : Type} {rk : T → ℕ}
    (hinj : Function.Injective rk) {v : List T} (hs : RankSorted rk (v ++ v)) :
    ∀ x ∈ v, ∀ y ∈ v, x = y := by
  intro x hx y hy
  rw [rankSorted_append_iff] at hs
  have h1 : rk x ≤ rk y := hs.2.2 x hx y hy
  have h2 : rk y ≤ rk x := hs.2.2 y hy x hx
  exact hinj (le_antisymm h1 h2)

/-- `Alpha3.rank` is injective. -/
theorem alpha3_rank_injective : Function.Injective Alpha3.rank := by
  intro x y h
  cases x <;> cases y <;> simp [Alpha3.rank] at h <;> rfl

/-- `Alpha4.rank` is injective. -/
theorem alpha4_rank_injective : Function.Injective Alpha4.rank := by
  intro x y h
  cases x <;> cases y <;> simp [Alpha4.rank] at h <;> rfl

/-- Extracting `RankSorted` on `v ++ v` and `x ++ x` from `RankSorted (u ++ v^2 ++ w ++ x^2 ++ y)`. -/
theorem rankSorted_pump2_monochromatic {T : Type} {rk : T → ℕ} (hinj : Function.Injective rk)
    {u v w x y : List T}
    (hs : RankSorted rk (u ++ repeatList 2 v ++ w ++ repeatList 2 x ++ y)) :
    (∀ a ∈ v, ∀ b ∈ v, a = b) ∧ (∀ a ∈ x, ∀ b ∈ x, a = b) := by
  simp only [repeatList_succ, repeatList_zero, List.append_nil] at hs
  rw [rankSorted_append_iff] at hs
  have h1 := hs.1
  rw [rankSorted_append_iff] at h1
  have hx2 : RankSorted rk (x ++ x) := h1.2.1
  have h2 := h1.1
  rw [rankSorted_append_iff] at h2
  have h3 := h2.1
  rw [rankSorted_append_iff] at h3
  have hv2 : RankSorted rk (v ++ v) := h3.2.1
  exact ⟨monochromatic_of_rankSorted_sq hinj hv2, monochromatic_of_rankSorted_sq hinj hx2⟩

/-- Two monochromatic lists cannot jointly contain three pairwise distinct symbols. -/
theorem not_three_symbols_in_two_mono {T : Type} {v x : List T} {s₁ s₂ s₃ : T}
    (hv : ∀ a ∈ v, ∀ b ∈ v, a = b) (hx : ∀ a ∈ x, ∀ b ∈ x, a = b)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (hm1 : s₁ ∈ v ++ x) (hm2 : s₂ ∈ v ++ x) (hm3 : s₃ ∈ v ++ x) : False := by
  simp only [List.mem_append] at hm1 hm2 hm3
  rcases hm1 with h1v | h1x
  · rcases hm2 with h2v | h2x
    · exact h12 (hv s₁ h1v s₂ h2v)
    · rcases hm3 with h3v | h3x
      · exact h13 (hv s₁ h1v s₃ h3v)
      · exact h23 (hx s₂ h2x s₃ h3x)
  · rcases hm2 with h2v | h2x
    · rcases hm3 with h3v | h3x
      · exact h23 (hv s₂ h2v s₃ h3v)
      · exact h13 (hx s₁ h1x s₃ h3x)
    · exact h12 (hx s₁ h1x s₂ h2x)

/-- The classic non-context-free language `L_anbncn := { a^n b^n c^n | n : ℕ }`. -/
def L_anbncn (w : List Alpha3) : Prop :=
  ∃ n : ℕ, w = word3 n n n

/-- **Application 1 (`not_isCFL_anbncn`):** `{ a^n b^n c^n | n : ℕ }` is not context-free. -/
theorem not_isCFL_anbncn : ¬ IsCFL L_anbncn := by
  intro hCFL
  rcases isCFL_satisfiesBarHillel hCFL with ⟨p, hp1, hpump⟩
  let z := word3 p p p
  have hz : L_anbncn z := ⟨p, rfl⟩
  have hlen : p ≤ z.length := by simp [z, word3]
  rcases hpump z hz hlen with ⟨u, v, w, x, y, hzEq, hvx, _, _, hiter⟩
  rcases hiter 2 with ⟨m, hm⟩
  have hsorted : RankSorted Alpha3.rank (u ++ repeatList 2 v ++ w ++ repeatList 2 x ++ y) := by
    rw [hm]; exact word3_rankSorted m m m
  rcases rankSorted_pump2_monochromatic alpha3_rank_injective hsorted with ⟨hvM, hxM⟩
  have hcount_eq : ∀ s : Alpha3,
      (u ++ repeatList 2 v ++ w ++ repeatList 2 x ++ y).count s =
      z.count s + (v ++ x).count s := by
    intro s
    rw [← hzEq]
    simp only [List.count_append, repeatList_count]
    omega
  have ha : p + (v ++ x).count .a = m := by
    have h1 := hcount_eq .a
    rw [hm, (word3_counts m m m).1, (word3_counts p p p).1] at h1
    exact h1.symm
  have hb : p + (v ++ x).count .b = m := by
    have h1 := hcount_eq .b
    rw [hm, (word3_counts m m m).2.1, (word3_counts p p p).2.1] at h1
    exact h1.symm
  have hc : p + (v ++ x).count .c = m := by
    have h1 := hcount_eq .c
    rw [hm, (word3_counts m m m).2.2, (word3_counts p p p).2.2] at h1
    exact h1.symm
  have hsum_len : (v ++ x).count .a + (v ++ x).count .b + (v ++ x).count .c = (v ++ x).length := by
    have haux : ∀ l : List Alpha3, l.count .a + l.count .b + l.count .c = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons ch rest ih =>
          cases ch <;> simp <;> omega
    exact haux (v ++ x)
  have hpos_a : 0 < (v ++ x).count .a := by simp only [List.length_append] at hsum_len; omega
  have hpos_b : 0 < (v ++ x).count .b := by omega
  have hpos_c : 0 < (v ++ x).count .c := by omega
  exact not_three_symbols_in_two_mono hvM hxM
    (by decide) (by decide) (by decide)
    (List.count_pos_iff.mp hpos_a)
    (List.count_pos_iff.mp hpos_b)
    (List.count_pos_iff.mp hpos_c)

/-- The classic Bar-Hillel-vs-Ogden separating language
`L_pump := { a^i b^j c^k d^l | i = 0 ∨ (j = k ∧ k = l) }`. -/
def L_pump (w : List Alpha4) : Prop :=
  ∃ i j k l : ℕ, w = word4 i j k l ∧ (i = 0 ∨ (j = k ∧ k = l))

/-- **Bar-Hillel Positive Witness (`lPump_satisfiesBarHillel`):** `L_pump` satisfies the full
classical Bar-Hillel pumping property with constant `p = 2` (even with `1 ≤ w.length`). -/
theorem lPump_satisfiesBarHillel : SatisfiesBarHillel L_pump 2 := by
  refine ⟨by omega, ?_⟩
  intro z hz hlen
  rcases hz with ⟨i, j, k, l, rfl, hcond⟩
  have hsort : RankSorted Alpha4.rank (word4 i j k l) := word4_rankSorted i j k l
  cases hword : word4 i j k l with
  | nil => rw [hword] at hlen; simp at hlen
  | cons c₀ rest =>
      cases rest with
      | nil => rw [hword] at hlen; simp at hlen
      | cons c₁ tail =>
          refine ⟨[], [c₀], [c₁], [], tail, by simp, by simp, by simp, by simp, ?_⟩
          intro m
          have hrep_nil : repeatList m ([] : List Alpha4) = [] := by
            induction m with
            | zero => rfl
            | succ r ih => simpa [repeatList_succ] using ih
          simp only [List.nil_append, repeatList_singleton, hrep_nil, List.append_nil,
            List.append_assoc, List.cons_append]
          have hsort_cons : RankSorted Alpha4.rank (c₀ :: c₁ :: tail) := hword ▸ hsort
          rw [RankSorted, List.pairwise_cons] at hsort_cons
          have hsort_pumped : RankSorted Alpha4.rank (List.replicate m c₀ ++ c₁ :: tail) := by
            rw [rankSorted_append_iff]
            refine ⟨rankSorted_replicate _ _ _, hsort_cons.2, ?_⟩
            intro x hx y hy
            rw [List.eq_of_mem_replicate hx]
            exact hsort_cons.1 y hy
          let w' := List.replicate m c₀ ++ c₁ :: tail
          have hw'_eq := eq_word4_of_rankSorted w' hsort_pumped
          refine ⟨w'.count .a, w'.count .b, w'.count .c, w'.count .d, hw'_eq, ?_⟩
          rcases hcond with rfl | ⟨rfl, rfl⟩
          · left
            have h0 : (word4 0 j k l).count .a = 0 := (word4_counts 0 j k l).1
            rw [hword] at h0
            have hc0 : c₀ ≠ .a := by
              intro h; subst h; simp [List.count_cons] at h0
            have htail : (c₁ :: tail).count .a = 0 := by
              rw [List.count_cons, beq_eq_false_iff_ne.mpr hc0] at h0
              simpa using h0
            simp [w', List.count_append, List.count_replicate, hc0, htail]
          · cases i with
            | zero =>
                left
                have h0 : (word4 0 j j j).count .a = 0 := (word4_counts 0 j j j).1
                rw [hword] at h0
                have hc0 : c₀ ≠ .a := by
                  intro h; subst h; simp [List.count_cons] at h0
                have htail : (c₁ :: tail).count .a = 0 := by
                  rw [List.count_cons, beq_eq_false_iff_ne.mpr hc0] at h0
                  simpa using h0
                simp [w', List.count_append, List.count_replicate, hc0, htail]
            | succ i' =>
                right
                have hc0a : c₀ = .a := by
                  have hhead : word4 (i' + 1) j j j = .a :: (word4 i' j j j) := by
                    simp [word4, List.replicate_succ]
                  rw [hhead] at hword
                  exact (List.cons.inj hword).1.symm
                have hrest_eq : c₁ :: tail = word4 i' j j j := by
                  have hhead : word4 (i' + 1) j j j = .a :: (word4 i' j j j) := by
                    simp [word4, List.replicate_succ]
                  rw [hhead] at hword
                  exact (List.cons.inj hword).2.symm
                simp only [w', hc0a, hrest_eq, List.count_append, List.count_replicate]
                have hcnt := word4_counts i' j j j
                simp [hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2]

/-- **Ogden Refutation (`not_satisfiesOgden_lPump`):** `L_pump` fails Ogden's pumping property for
every constant `p`. -/
theorem not_satisfiesOgden_lPump : ∀ p, ¬ SatisfiesOgden L_pump p := by
  intro p ⟨hp1, hogden⟩
  let z := word4 1 p p p
  have hz : L_pump z := ⟨1, p, p, p, rfl, Or.inr ⟨rfl, rfl⟩⟩
  let mask := [false] ++ List.replicate p true ++ List.replicate p false ++ List.replicate p false
  have hmlen : mask.length = z.length := by
    simp [mask, z, word4]
  have hmcount : p ≤ mask.count true := by
    simp [mask, List.count_append, List.count_replicate]
  rcases hogden z hz mask hmlen hmcount with
    ⟨u, v, w, x, y, mU, mV, mW, mX, mY, hzEq, hmEq, hlu, hlv, hlw, hlx, hly, hvx, _, _, hpump⟩
  -- Every marked position in `z` is a `b`, so `v ++ x` contains at least one `b`.
  have hzip_eq : (u ++ v ++ w ++ x ++ y).zip (mU ++ mV ++ mW ++ mX ++ mY) = z.zip mask := by
    rw [hzEq, hmEq]
  have hzip_split :
      z.zip mask = u.zip mU ++ v.zip mV ++ w.zip mW ++ x.zip mX ++ y.zip mY := by
    rw [← hzip_eq]
    rw [List.zip_append (by simp only [List.length_append]; omega),
      List.zip_append (by simp only [List.length_append]; omega),
      List.zip_append (by simp only [List.length_append]; omega),
      List.zip_append (by omega)]
  have hmark_is_b : ∀ q ∈ z.zip mask, q.2 = true → q.1 = .b := by
    intro q hq htrue
    have hz_mask : z.zip mask =
        ([Alpha4.a].zip [false]) ++
        ((List.replicate p Alpha4.b).zip (List.replicate p true)) ++
        ((List.replicate p Alpha4.c).zip (List.replicate p false)) ++
        ((List.replicate p Alpha4.d).zip (List.replicate p false)) := by
      simp only [z, word4, mask, List.replicate_one]
      rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_append (by simp)]
    rw [hz_mask] at hq
    simp only [List.mem_append] at hq
    rcases hq with ((ha | hb) | hc) | hd
    · simp at ha; subst ha; simp at htrue
    · exact List.eq_of_mem_replicate (List.of_mem_zip hb).1
    · have := List.eq_of_mem_replicate (List.of_mem_zip hc).2
      rw [this] at htrue; cases htrue
    · have := List.eq_of_mem_replicate (List.of_mem_zip hd).2
      rw [this] at htrue; cases htrue
  have hmem_b : Alpha4.b ∈ v ++ x := by
    have hv_or_x : 0 < mV.count true ∨ 0 < mX.count true := by omega
    rcases hv_or_x with hvpos | hxpos
    · have htm : true ∈ mV := List.count_pos_iff.mp hvpos
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem htm
      have hq : (v[idx]'(by omega), mV[idx]'hidx) ∈ v.zip mV := by
        have hlt : idx < (v.zip mV).length := by simp; omega
        have heq : (v.zip mV)[idx]'hlt = (v[idx]'(by omega), mV[idx]'hidx) := List.getElem_zip
        rw [← heq]
        exact List.getElem_mem hlt
      have hb_eq : v[idx]'(by omega) = Alpha4.b :=
        hmark_is_b (v[idx]'(by omega), mV[idx]'hidx) (by rw [hzip_split]; simp [hq]) hget
      have hmemv : v[idx]'(by omega) ∈ v := List.getElem_mem _
      rw [hb_eq] at hmemv
      exact List.mem_append_left x hmemv
    · have htm : true ∈ mX := List.count_pos_iff.mp hxpos
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem htm
      have hq : (x[idx]'(by omega), mX[idx]'hidx) ∈ x.zip mX := by
        have hlt : idx < (x.zip mX).length := by simp; omega
        have heq : (x.zip mX)[idx]'hlt = (x[idx]'(by omega), mX[idx]'hidx) := List.getElem_zip
        rw [← heq]
        exact List.getElem_mem hlt
      have hb_eq : x[idx]'(by omega) = Alpha4.b :=
        hmark_is_b (x[idx]'(by omega), mX[idx]'hidx) (by rw [hzip_split]; simp [hq]) hget
      have hmemx : x[idx]'(by omega) ∈ x := List.getElem_mem _
      rw [hb_eq] at hmemx
      exact List.mem_append_right v hmemx
  -- Pump to `i = 2`: the word still contains at least one `a`, forcing `db = dc = dd ≥ 1`.
  rcases hpump 2 with ⟨i', j', k', l', h2eq, hcond⟩
  have hcount2 : ∀ s : Alpha4,
      (u ++ repeatList 2 v ++ w ++ repeatList 2 x ++ y).count s =
      z.count s + (v ++ x).count s := by
    intro s
    rw [← hzEq]
    simp only [List.count_append, repeatList_count]
    omega
  have hi'_pos : 1 ≤ i' := by
    have h1 := hcount2 .a
    rw [h2eq, (word4_counts i' j' k' l').1, (word4_counts 1 p p p).1] at h1
    omega
  have hjkl : j' = k' ∧ k' = l' := by
    rcases hcond with hi0 | hjk
    · omega
    · exact hjk
  have hsort2 : RankSorted Alpha4.rank (u ++ repeatList 2 v ++ w ++ repeatList 2 x ++ y) := by
    rw [h2eq]; exact word4_rankSorted i' j' k' l'
  rcases rankSorted_pump2_monochromatic alpha4_rank_injective hsort2 with ⟨hvM, hxM⟩
  have hdb : p + (v ++ x).count .b = j' := by
    have h1 := hcount2 .b
    rw [h2eq, (word4_counts i' j' k' l').2.1, (word4_counts 1 p p p).2.1] at h1
    exact h1.symm
  have hdc : p + (v ++ x).count .c = k' := by
    have h1 := hcount2 .c
    rw [h2eq, (word4_counts i' j' k' l').2.2.1, (word4_counts 1 p p p).2.2.1] at h1
    exact h1.symm
  have hdd : p + (v ++ x).count .d = l' := by
    have h1 := hcount2 .d
    rw [h2eq, (word4_counts i' j' k' l').2.2.2, (word4_counts 1 p p p).2.2.2] at h1
    exact h1.symm
  have hpos_b : 0 < (v ++ x).count .b := List.count_pos_iff.mpr hmem_b
  have hpos_c : 0 < (v ++ x).count .c := by omega
  have hpos_d : 0 < (v ++ x).count .d := by omega
  exact not_three_symbols_in_two_mono hvM hxM
    (by decide) (by decide) (by decide)
    hmem_b (List.count_pos_iff.mp hpos_c) (List.count_pos_iff.mp hpos_d)

/-- **Application 2 (`not_isCFL_lPump`):** `L_pump` is not context-free, proved via Ogden's Lemma
even though it satisfies the classical Bar-Hillel pumping lemma. -/
theorem not_isCFL_lPump : ¬ IsCFL L_pump := by
  intro hCFL
  rcases isCFL_satisfiesOgden hCFL with ⟨p, hp⟩
  exact not_satisfiesOgden_lPump p hp

/-- **Ogden Strictly Dominates Bar-Hillel:** There exists a language `L` satisfying the classical
Bar-Hillel pumping lemma (`p = 2`) that fails Ogden's pumping property for every `p` and is not
context-free. -/
theorem ogden68_strictly_stronger_than_bar_hillel :
    ∃ L : List Alpha4 → Prop,
      SatisfiesBarHillel L 2 ∧ (∀ p, ¬ SatisfiesOgden L p) ∧ ¬ IsCFL L :=
  ⟨L_pump, lPump_satisfiesBarHillel, not_satisfiesOgden_lPump, not_isCFL_lPump⟩

end PNP.Ogden68
