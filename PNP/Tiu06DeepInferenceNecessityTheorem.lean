/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Tiu06ForbiddenFourAndRigidityCore

/-!
# Tiu (2006) Deep Inference Necessity Theorem (`αₙ`, `Sₙ`, and Theorem 7.11)

This module constructs Alwen Tiu's deep-inference necessity witness family `Sₙ = αₙ([], ◦, ◦)`
(`LMCS` 2006, §4 / §7) and proves the main impossibility theorem completely without Mathlib and
without `Classical.choice`:

1. **Path-Indexed Witness Family (`Def. 7.2`)**: injective binary-path encoding `encodePath`,
   distinct positive atoms `aAtom u, bAtom u, cAtom u`, raw `αₙ(u, R, T)` (`alpha`), canonical NNF
   `alphaNNF`, `S_struct n`, pairwise atom-distinctness (`NoDupRaw`), and `S0Config` per block.
2. **Deep-Inference Derivability (`Fig. 5`, `Lemmas 7.4–7.5`)**: explicit `BVDeriv` from `[R, T]`
   to `α₀(u, R, T)`, inductive derivation to `αₙ(u, R, T)`, and `BVProvable (S_struct n)`.
3. **Copar-Freedom & Interaction Impossibility (`Lemma 7.6`)**: `S_struct n` is `copar`-free and
   therefore admits no equivalent `ctx.fill [R, R̄]` decomposition for non-unit `R`.
4. **`α₀`-Depth Lower Bound (`Lemma 7.7`)**: every `α₀`-block inside `Sₙ` sits at `NNFCtx.depth`
   equal to `2 * n`.
5. **Inductive Web Rigidity & Main Impossibility (`Lemmas 7.9–7.10`, `Theorem 7.11`)**:
   preserving `α₀`-substructures across a shallow rule implies preserving all structural relations
   of `Sₙ`, yielding `¬ ∃ S : ShallowSystem, S.EquivToBV`.
-/

namespace PNP.Tiu06

open PNP.DeepInference

/-! ## Section 1: Path Encoding, `αₙ` Structures, and Block Invariants (`Def. 7.2`) -/

/-- Positive natural-number encoding of binary paths `u ∈ List Bool` (`[] ↦ 1`). -/
def encodePath : List Bool → Nat
  | [] => 1
  | false :: u => 2 * encodePath u
  | true :: u => 2 * encodePath u + 1

/-- Every encoded path is at least `1`. -/
theorem encodePath_pos : ∀ u : List Bool, 1 ≤ encodePath u
  | [] => Nat.le_refl 1
  | false :: u => Nat.le_trans (encodePath_pos u)
      (by dsimp only [encodePath]; rw [Nat.two_mul]; exact Nat.le_add_right _ _)
  | true :: u => Nat.le_trans (encodePath_pos u)
      (by dsimp only [encodePath]; rw [Nat.two_mul, Nat.add_assoc]; exact Nat.le_add_right _ _)

private theorem two_mul_ne_one {k : Nat} (hk : 1 ≤ k) : 2 * k ≠ 1 := by
  intro h
  have h2 : 2 ≤ 2 * k := by rw [Nat.two_mul]; exact Nat.add_le_add hk hk
  rw [h] at h2; cases h2 with | step h1 => cases h1

private theorem two_mul_succ_ne_one {k : Nat} (hk : 1 ≤ k) : 2 * k + 1 ≠ 1 := by
  intro h
  have h2 : 2 ≤ 2 * k + 1 := Nat.le_trans (by rw [Nat.two_mul]; exact Nat.add_le_add hk hk) (Nat.le_succ _)
  rw [h] at h2; cases h2 with | step h1 => cases h1

private theorem two_mul_ne_two_mul_succ (a b : Nat) : 2 * a ≠ 2 * b + 1 := by
  intro h
  have hm := congrArg (· % 2) h
  rw [Nat.mul_mod_right, Nat.mul_add_mod] at hm
  cases hm

/-- `encodePath` is injective on binary paths. -/
theorem encodePath_inj : ∀ {u v : List Bool}, encodePath u = encodePath v → u = v
  | [], [], _ => rfl
  | [], false :: v, h => absurd h.symm (two_mul_ne_one (encodePath_pos v))
  | [], true :: v, h => absurd h.symm (two_mul_succ_ne_one (encodePath_pos v))
  | false :: u, [], h => absurd h (two_mul_ne_one (encodePath_pos u))
  | true :: u, [], h => absurd h (two_mul_succ_ne_one (encodePath_pos u))
  | false :: u, false :: v, h => by
      dsimp only [encodePath] at h
      exact congrArg (false :: ·) (encodePath_inj (Nat.mul_left_cancel (by decide) h))
  | true :: u, true :: v, h => by
      dsimp only [encodePath] at h
      exact congrArg (true :: ·) (encodePath_inj (Nat.mul_left_cancel (by decide) (Nat.add_right_cancel h)))
  | false :: u, true :: v, h => absurd h (two_mul_ne_two_mul_succ _ _)
  | true :: u, false :: v, h => absurd h.symm (two_mul_ne_two_mul_succ _ _)

/-- Positive atom `a_u` associated with path `u` (`Def. 7.2`). -/
def aAtom (u : List Bool) : BVAtom := BVAtom.pos (3 * encodePath u)

/-- Positive atom `b_u` associated with path `u` (`Def. 7.2`). -/
def bAtom (u : List Bool) : BVAtom := BVAtom.pos (3 * encodePath u + 1)

/-- Positive atom `c_u` associated with path `u` (`Def. 7.2`). -/
def cAtom (u : List Bool) : BVAtom := BVAtom.pos (3 * encodePath u + 2)

private theorem div3_add_lt3 (q r : Nat) (hr : r < 3) : (3 * q + r) / 3 = q ∧ (3 * q + r) % 3 = r := by
  have hMod : (3 * q + r) % 3 = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hDiv : (3 * q + r) / 3 = q := by
    rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hr, Nat.add_zero]
  exact ⟨hDiv, hMod⟩

private theorem abc_id_disjoint_path {u : List Bool} :
    (aAtom u).id ≠ (bAtom u).id ∧ (aAtom u).id ≠ (cAtom u).id ∧ (bAtom u).id ≠ (cAtom u).id := by
  have h0 : (aAtom u).id % 3 = 0 := by
    change (3 * encodePath u) % 3 = 0; exact Nat.mul_mod_right 3 (encodePath u)
  have h1 : (bAtom u).id % 3 = 1 := (div3_add_lt3 (encodePath u) 1 (by decide)).2
  have h2 : (cAtom u).id % 3 = 2 := (div3_add_lt3 (encodePath u) 2 (by decide)).2
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have hm := congrArg (· % 3) e; rw [h0, h1] at hm; cases hm
  · have hm := congrArg (· % 3) e; rw [h0, h2] at hm; cases hm
  · have hm := congrArg (· % 3) e; rw [h1, h2] at hm; cases hm

private theorem abc_id_div3 (u : List Bool) :
    (aAtom u).id / 3 = encodePath u ∧ (bAtom u).id / 3 = encodePath u ∧ (cAtom u).id / 3 = encodePath u :=
  ⟨(div3_add_lt3 (encodePath u) 0 (by decide)).1,
   (div3_add_lt3 (encodePath u) 1 (by decide)).1,
   (div3_add_lt3 (encodePath u) 2 (by decide)).1⟩

private theorem encodePath_append_ge (p u : List Bool) : encodePath u ≤ encodePath (p ++ u) := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons b p ih =>
      dsimp only [List.cons_append]
      cases b with
      | false =>
          dsimp only [encodePath]
          exact Nat.le_trans ih (by rw [Nat.two_mul]; exact Nat.le_add_right _ _)
      | true =>
          dsimp only [encodePath]
          exact Nat.le_trans ih (by rw [Nat.two_mul, Nat.add_assoc]; exact Nat.le_add_right _ _)

private theorem encodePath_lt_cons (b : Bool) (u : List Bool) : encodePath u < encodePath (b :: u) := by
  have hpos : 0 < encodePath u := Nat.lt_of_lt_of_le Nat.zero_lt_one (encodePath_pos u)
  cases b with
  | false => dsimp only [encodePath]; rw [Nat.two_mul]; exact Nat.add_lt_add_left hpos _
  | true =>
      dsimp only [encodePath]; rw [Nat.two_mul]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos _) (Nat.le_succ _)

private theorem append_cons_ne {α : Type} {x y : α} (hxy : x ≠ y) (w₁ w₂ u : List α) :
    w₁ ++ x :: u ≠ w₂ ++ y :: u := by
  intro h
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hr
  exact hxy (List.cons.inj (List.append_cancel_left hr)).1

/-- Recursive deep-inference necessity family `αₙ(u, R, T)` (`Def. 7.2`). -/
def alpha : Nat → List Bool → BVStruct → BVStruct → BVStruct
  | 0, u, R, T =>
      .mkPar (.mkSeq (.mkPar (.leaf (aAtom u)) (.mkPar (.leaf (bAtom u)) R)) (.leaf (cAtom u)))
        (.mkSeq (.leaf (aAtom u).dual)
          (.mkPar (.leaf (bAtom u).dual) (.mkPar (.leaf (cAtom u).dual) T)))
  | n + 1, u, R, T =>
      .mkPar
        (.mkSeq (alpha n (false :: u) (.leaf (aAtom u)) (.mkPar (.leaf (bAtom u)) R))
          (.leaf (cAtom u)))
        (.mkSeq (.leaf (aAtom u).dual)
          (alpha n (true :: u) (.leaf (bAtom u).dual) (.mkPar (.leaf (cAtom u).dual) T)))

/-- The `n`-th counterexample structure `Sₙ = αₙ([], ◦, ◦)` (`Def. 7.2`). -/
def S_struct (n : Nat) : BVStruct := alpha n [] .unit .unit

/-- Left-associating `par` of a mandatory `NNFTree` with an optional tail. -/
def nnfOptPar {α : Type} (x : NNFTree α) : Option (NNFTree α) → NNFTree α
  | none => x
  | some y => .bin .par x y

/-- Direct `NNFTree` normal form corresponding to `alpha n u R T`. -/
def alphaNNF : Nat → List Bool → Option (NNFTree BVAtom) → Option (NNFTree BVAtom) → NNFTree BVAtom
  | 0, u, oR, oT =>
      .bin .par
        (.bin .seq (.bin .par (.leaf (aAtom u)) (nnfOptPar (.leaf (bAtom u)) oR)) (.leaf (cAtom u)))
        (.bin .seq (.leaf (aAtom u).dual)
          (.bin .par (.leaf (bAtom u).dual) (nnfOptPar (.leaf (cAtom u).dual) oT)))
  | n + 1, u, oR, oT =>
      .bin .par
        (.bin .seq (alphaNNF n (false :: u) (some (.leaf (aAtom u)))
          (some (nnfOptPar (.leaf (bAtom u)) oR))) (.leaf (cAtom u)))
        (.bin .seq (.leaf (aAtom u).dual)
          (alphaNNF n (true :: u) (some (.leaf (bAtom u).dual))
            (some (nnfOptPar (.leaf (cAtom u).dual) oT))))

private theorem ofRaw_mkPar_leaf (a : BVAtom) (s : BVStruct) :
    NNFTree.ofRaw BVAtom.dual (.mkPar (.leaf a) s) = some (nnfOptPar (.leaf a) (NNFTree.ofRaw BVAtom.dual s)) := by
  change NNFTree.combineOpt .par (some (.leaf a)) (NNFTree.ofRaw BVAtom.dual s) = _
  cases NNFTree.ofRaw BVAtom.dual s <;> rfl

/-- `ofRaw` evaluates `alpha n u R T` to `some (alphaNNF n u (ofRaw R) (ofRaw T))`. -/
theorem ofRaw_alpha :
    ∀ (n : Nat) (u : List Bool) (R T : BVStruct),
      NNFTree.ofRaw BVAtom.dual (alpha n u R T) =
      some (alphaNNF n u (NNFTree.ofRaw BVAtom.dual R) (NNFTree.ofRaw BVAtom.dual T))
  | 0, u, R, T => by
      dsimp only [alpha, alphaNNF, NNFTree.ofRaw, NNFTree.normOfRaw]
      change NNFTree.combineOpt .par
        (NNFTree.combineOpt .seq
          (NNFTree.combineOpt .par (some (.leaf (aAtom u)))
            (NNFTree.combineOpt .par (some (.leaf (bAtom u))) (NNFTree.ofRaw BVAtom.dual R)))
          (some (.leaf (cAtom u))))
        (NNFTree.combineOpt .seq (some (.leaf (aAtom u).dual))
          (NNFTree.combineOpt .par (some (.leaf (bAtom u).dual))
            (NNFTree.combineOpt .par (some (.leaf (cAtom u).dual)) (NNFTree.ofRaw BVAtom.dual T)))) = _
      have hB : NNFTree.combineOpt .par (some (.leaf (bAtom u))) (NNFTree.ofRaw BVAtom.dual R) =
          some (nnfOptPar (.leaf (bAtom u)) (NNFTree.ofRaw BVAtom.dual R)) := ofRaw_mkPar_leaf (bAtom u) R
      have hC : NNFTree.combineOpt .par (some (.leaf (cAtom u).dual)) (NNFTree.ofRaw BVAtom.dual T) =
          some (nnfOptPar (.leaf (cAtom u).dual) (NNFTree.ofRaw BVAtom.dual T)) :=
        ofRaw_mkPar_leaf (cAtom u).dual T
      rw [hB, hC]; rfl
  | n + 1, u, R, T => by
      dsimp only [alpha, alphaNNF, NNFTree.ofRaw, NNFTree.normOfRaw]
      change NNFTree.combineOpt .par
        (NNFTree.combineOpt .seq
          (NNFTree.ofRaw BVAtom.dual (alpha n (false :: u) (.leaf (aAtom u)) (.mkPar (.leaf (bAtom u)) R)))
          (some (.leaf (cAtom u))))
        (NNFTree.combineOpt .seq (some (.leaf (aAtom u).dual))
          (NNFTree.ofRaw BVAtom.dual (alpha n (true :: u) (.leaf (bAtom u).dual)
            (.mkPar (.leaf (cAtom u).dual) T)))) = _
      rw [ofRaw_alpha n (false :: u), ofRaw_alpha n (true :: u), ofRaw_mkPar_leaf, ofRaw_mkPar_leaf]
      rfl

/-- `alphaNNF` converts back to `alpha` up to `BVEquiv`. -/
theorem bvEquiv_alphaNNF_toRaw (n : Nat) (u : List Bool) (R T : BVStruct) :
    BVEquiv (alphaNNF n u (NNFTree.ofRaw BVAtom.dual R) (NNFTree.ofRaw BVAtom.dual T)).toRaw (alpha n u R T) := by
  have h1 := NNFTree.optToRaw_ofRaw BVAtom.dual_dual (alpha n u R T)
  rw [ofRaw_alpha] at h1; exact h1

private def OptNoDup {α : Type} : Option (NNFTree α) → Prop
  | none => True
  | some t => t.NoDup

private def OptLeaves {α : Type} (x : α) : Option (NNFTree α) → Prop
  | none => False
  | some t => x ∈ t.leaves

private theorem mem_nnfOptPar {α : Type} (y : NNFTree α) (o : Option (NNFTree α)) (x : α) :
    x ∈ (nnfOptPar y o).leaves ↔ x ∈ y.leaves ∨ OptLeaves x o := by
  cases o with
  | none => simp [nnfOptPar, OptLeaves]
  | some t => simp [nnfOptPar, OptLeaves, NNFTree.leaves, List.mem_append]

private def AlphaValidIn (u : List Bool) (oR oT : Option (NNFTree BVAtom)) : Prop :=
  OptNoDup oR ∧ OptNoDup oT ∧
  (∀ x, OptLeaves x oR → x.id / 3 < encodePath u) ∧
  (∀ y, OptLeaves y oT → y.id / 3 < encodePath u) ∧
  (∀ x y, OptLeaves x oR → OptLeaves y oT → x.id ≠ y.id)

private theorem nodup_single {α : Type} (x : α) : ([x] : List α).Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

private theorem alphaValidIn_left {u : List Bool} {oR oT : Option (NNFTree BVAtom)}
    (hv : AlphaValidIn u oR oT) :
    AlphaValidIn (false :: u) (some (.leaf (aAtom u))) (some (nnfOptPar (.leaf (bAtom u)) oR)) := by
  rcases hv with ⟨hndR, _, hLtR, _, _⟩
  refine ⟨nodup_single _, ?_, ?_, ?_, ?_⟩
  · change ((nnfOptPar (.leaf (bAtom u)) oR).leaves).Nodup
    cases oR with
    | none => exact nodup_single _
    | some tR =>
        refine List.nodup_cons.mpr ⟨fun hm => ?_, hndR⟩
        have hlt := hLtR (bAtom u) hm
        rw [(abc_id_div3 u).2.1] at hlt; exact Nat.lt_irrefl _ hlt
  · intro x hx
    simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at hx; subst hx
    rw [(abc_id_div3 u).1]; exact encodePath_lt_cons false u
  · intro y hy
    change y ∈ (nnfOptPar (.leaf (bAtom u)) oR).leaves at hy
    rcases (mem_nnfOptPar (.leaf (bAtom u)) oR y).mp hy with hyB | hyR
    · simp only [NNFTree.leaves, List.mem_singleton] at hyB; subst hyB
      rw [(abc_id_div3 u).2.1]; exact encodePath_lt_cons false u
    · exact Nat.lt_trans (hLtR y hyR) (encodePath_lt_cons false u)
  · intro x y hx hy
    simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at hx; subst hx
    change y ∈ (nnfOptPar (.leaf (bAtom u)) oR).leaves at hy
    rcases (mem_nnfOptPar (.leaf (bAtom u)) oR y).mp hy with hyB | hyR
    · simp only [NNFTree.leaves, List.mem_singleton] at hyB; subst hyB; exact abc_id_disjoint_path.1
    · intro hEq; have hlt := hLtR y hyR; rw [← hEq, (abc_id_div3 u).1] at hlt; exact Nat.lt_irrefl _ hlt

private theorem alphaValidIn_right {u : List Bool} {oR oT : Option (NNFTree BVAtom)}
    (hv : AlphaValidIn u oR oT) :
    AlphaValidIn (true :: u) (some (.leaf (bAtom u).dual)) (some (nnfOptPar (.leaf (cAtom u).dual) oT)) := by
  rcases hv with ⟨_, hndT, _, hLtT, _⟩
  refine ⟨nodup_single _, ?_, ?_, ?_, ?_⟩
  · change ((nnfOptPar (.leaf (cAtom u).dual) oT).leaves).Nodup
    cases oT with
    | none => exact nodup_single _
    | some tT =>
        refine List.nodup_cons.mpr ⟨fun hm => ?_, hndT⟩
        have hlt := hLtT (cAtom u).dual hm
        change (cAtom u).id / 3 < encodePath u at hlt
        rw [(abc_id_div3 u).2.2] at hlt; exact Nat.lt_irrefl _ hlt
  · intro x hx
    simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at hx; subst hx
    change (bAtom u).id / 3 < encodePath (true :: u)
    rw [(abc_id_div3 u).2.1]; exact encodePath_lt_cons true u
  · intro y hy
    change y ∈ (nnfOptPar (.leaf (cAtom u).dual) oT).leaves at hy
    rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT y).mp hy with hyC | hyT
    · simp only [NNFTree.leaves, List.mem_singleton] at hyC; subst hyC
      change (cAtom u).id / 3 < encodePath (true :: u)
      rw [(abc_id_div3 u).2.2]; exact encodePath_lt_cons true u
    · exact Nat.lt_trans (hLtT y hyT) (encodePath_lt_cons true u)
  · intro x y hx hy
    simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at hx; subst hx
    change y ∈ (nnfOptPar (.leaf (cAtom u).dual) oT).leaves at hy
    rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT y).mp hy with hyC | hyT
    · simp only [NNFTree.leaves, List.mem_singleton] at hyC; subst hyC
      change (bAtom u).id ≠ (cAtom u).id; exact abc_id_disjoint_path.2.2
    · intro hEq; have hlt := hLtT y hyT; change (bAtom u).id = y.id at hEq
      rw [← hEq, (abc_id_div3 u).2.1] at hlt; exact Nat.lt_irrefl _ hlt

private theorem alphaNNF_leaves_classify :
    ∀ (n : Nat) (u : List Bool) (oR oT : Option (NNFTree BVAtom)) (x : BVAtom),
      x ∈ (alphaNNF n u oR oT).leaves →
      OptLeaves x oR ∨ OptLeaves x oT ∨
      ∃ w : List Bool, (x = aAtom (w ++ u) ∨ x = (aAtom (w ++ u)).dual ∨
        x = bAtom (w ++ u) ∨ x = (bAtom (w ++ u)).dual ∨
        x = cAtom (w ++ u) ∨ x = (cAtom (w ++ u)).dual)
  | 0, u, oR, oT, x, hx => by
      dsimp only [alphaNNF, NNFTree.leaves] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (((rfl | hxR) | rfl) | (rfl | (rfl | hxT)))
      · exact .inr (.inr ⟨[], .inl rfl⟩)
      · rcases (mem_nnfOptPar (.leaf (bAtom u)) oR x).mp hxR with hxB | hR
        · simp only [NNFTree.leaves, List.mem_singleton] at hxB; exact .inr (.inr ⟨[], .inr (.inr (.inl hxB))⟩)
        · exact .inl hR
      · exact .inr (.inr ⟨[], .inr (.inr (.inr (.inr (.inl rfl))))⟩)
      · exact .inr (.inr ⟨[], .inr (.inl rfl)⟩)
      · exact .inr (.inr ⟨[], .inr (.inr (.inr (.inl rfl)))⟩)
      · rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT x).mp hxT with hxC | hT
        · simp only [NNFTree.leaves, List.mem_singleton] at hxC
          exact .inr (.inr ⟨[], .inr (.inr (.inr (.inr (.inr hxC))))⟩)
        · exact .inr (.inl hT)
  | n + 1, u, oR, oT, x, hx => by
      dsimp only [alphaNNF, NNFTree.leaves] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hxL | rfl) | (rfl | hxR))
      · rcases alphaNNF_leaves_classify n (false :: u) _ _ x hxL with h1 | h1 | ⟨w, hw⟩
        · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h1; exact .inr (.inr ⟨[], .inl h1⟩)
        · change x ∈ (nnfOptPar (.leaf (bAtom u)) oR).leaves at h1
          rcases (mem_nnfOptPar (.leaf (bAtom u)) oR x).mp h1 with hxB | hR
          · simp only [NNFTree.leaves, List.mem_singleton] at hxB; exact .inr (.inr ⟨[], .inr (.inr (.inl hxB))⟩)
          · exact .inl hR
        · refine .inr (.inr ⟨w ++ [false], ?_⟩)
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
      · exact .inr (.inr ⟨[], .inr (.inr (.inr (.inr (.inl rfl))))⟩)
      · exact .inr (.inr ⟨[], .inr (.inl rfl)⟩)
      · rcases alphaNNF_leaves_classify n (true :: u) _ _ x hxR with h1 | h1 | ⟨w, hw⟩
        · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h1
          exact .inr (.inr ⟨[], .inr (.inr (.inr (.inl h1)))⟩)
        · change x ∈ (nnfOptPar (.leaf (cAtom u).dual) oT).leaves at h1
          rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT x).mp h1 with hxC | hT
          · simp only [NNFTree.leaves, List.mem_singleton] at hxC
            exact .inr (.inr ⟨[], .inr (.inr (.inr (.inr (.inr hxC))))⟩)
          · exact .inr (.inl hT)
        · refine .inr (.inr ⟨w ++ [true], ?_⟩)
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw

private theorem alphaAtom_id_div3_ge {w u : List Bool} {x : BVAtom}
    (hx : x = aAtom (w ++ u) ∨ x = (aAtom (w ++ u)).dual ∨ x = bAtom (w ++ u) ∨
      x = (bAtom (w ++ u)).dual ∨ x = cAtom (w ++ u) ∨ x = (cAtom (w ++ u)).dual) :
    encodePath (w ++ u) = x.id / 3 ∧ encodePath u ≤ x.id / 3 := by
  have hDiv : x.id / 3 = encodePath (w ++ u) := by
    have hd := abc_id_div3 (w ++ u)
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hd.1 | exact hd.2.1 | exact hd.2.2
  exact ⟨hDiv.symm, hDiv ▸ encodePath_append_ge w u⟩

private theorem alphaNNF_nodup_in :
    ∀ (n : Nat) (u : List Bool) (oR oT : Option (NNFTree BVAtom)),
      AlphaValidIn u oR oT → (alphaNNF n u oR oT).NoDup
  | 0, u, oR, oT, hv => by
      rcases hv with ⟨hndR, hndT, hLtR, hLtT, hDisjRT⟩
      have haid := abc_id_disjoint_path (u := u)
      have hdiv := abc_id_div3 u
      have hNotR : ∀ y, y ∈ [aAtom u, bAtom u, cAtom u, (aAtom u).dual, (bAtom u).dual, (cAtom u).dual] →
          ¬ OptLeaves y oR := fun y hy hm => by
        have hlt := hLtR y hm
        have hdy : y.id / 3 = encodePath u := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact hdiv.1 | exact hdiv.2.1 | exact hdiv.2.2
        rw [hdy] at hlt; exact Nat.lt_irrefl _ hlt
      have hNotT : ∀ y, y ∈ [aAtom u, bAtom u, cAtom u, (aAtom u).dual, (bAtom u).dual, (cAtom u).dual] →
          ¬ OptLeaves y oT := fun y hy hm => by
        have hlt := hLtT y hm
        have hdy : y.id / 3 = encodePath u := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact hdiv.1 | exact hdiv.2.1 | exact hdiv.2.2
        rw [hdy] at hlt; exact Nat.lt_irrefl _ hlt
      change ((alphaNNF 0 u oR oT).leaves).Nodup
      dsimp only [alphaNNF, NNFTree.leaves]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hdB : ((nnfOptPar (.leaf (bAtom u)) oR).leaves).Nodup := by
        cases oR with
        | none => exact nodup_single _
        | some tR => exact List.nodup_cons.mpr ⟨hNotR (bAtom u) (by simp), hndR⟩
      have hdC : ((nnfOptPar (.leaf (cAtom u).dual) oT).leaves).Nodup := by
        cases oT with
        | none => exact nodup_single _
        | some tT => exact List.nodup_cons.mpr ⟨hNotT (cAtom u).dual (by simp), hndT⟩
      refine List.nodup_cons.mpr ⟨fun m => ?_, List.nodup_append.mpr ⟨hdB,
        List.nodup_cons.mpr ⟨fun m => ?_, List.nodup_cons.mpr ⟨fun m => ?_,
          List.nodup_cons.mpr ⟨fun m => ?_, hdC⟩⟩⟩, fun x hx y hy e => ?_⟩⟩
      · simp only [List.mem_append, List.mem_cons] at m
        rcases m with hxB | heq | heq | heq | hxT
        · rcases (mem_nnfOptPar (.leaf (bAtom u)) oR (aAtom u)).mp hxB with hb | hr
          · simp only [NNFTree.leaves, List.mem_singleton] at hb; exact haid.1 (congrArg BVAtom.id hb)
          · exact hNotR (aAtom u) (by simp) hr
        · exact haid.2.1 (congrArg BVAtom.id heq)
        · exact (BVAtom.dual_ne _).symm heq
        · exact haid.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id heq)
        · rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT (aAtom u)).mp hxT with hc | ht
          · simp only [NNFTree.leaves, List.mem_singleton] at hc
            exact haid.2.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id hc)
          · exact hNotT (aAtom u) (by simp) ht
      · simp only [List.mem_cons] at m
        rcases m with heq | heq | mT
        · exact haid.2.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id heq.symm)
        · exact haid.2.2 (by simpa [BVAtom.dual] using congrArg BVAtom.id heq.symm)
        · rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT (cAtom u)).mp mT with hc | ht
          · simp only [NNFTree.leaves, List.mem_singleton] at hc; exact (BVAtom.dual_ne _).symm hc
          · exact hNotT (cAtom u) (by simp) ht
      · simp only [List.mem_cons] at m
        rcases m with h1 | m1
        · exact haid.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id h1)
        · rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT (aAtom u).dual).mp m1 with hc | ht
          · simp only [NNFTree.leaves, List.mem_singleton] at hc
            exact haid.2.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id hc)
          · exact hNotT (aAtom u).dual (by simp) ht
      · rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT (bAtom u).dual).mp m with hc | ht
        · simp only [NNFTree.leaves, List.mem_singleton] at hc
          exact haid.2.2 (by simpa [BVAtom.dual] using congrArg BVAtom.id hc)
        · exact hNotT (bAtom u).dual (by simp) ht
      · subst e; simp only [List.mem_cons] at hy
        rcases (mem_nnfOptPar (.leaf (bAtom u)) oR x).mp hx with hb | hr
        · simp only [NNFTree.leaves, List.mem_singleton] at hb; subst hb
          rcases hy with h1 | h1 | h1 | h2
          · exact haid.2.2 (congrArg BVAtom.id h1)
          · exact haid.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id h1.symm)
          · exact absurd h1 (BVAtom.dual_ne _).symm
          · rcases (mem_nnfOptPar _ oT _).mp h2 with h2c | h2t
            · simp only [NNFTree.leaves, List.mem_singleton] at h2c
              exact haid.2.2 (by simpa [BVAtom.dual] using congrArg BVAtom.id h2c)
            · exact hNotT _ (by simp) h2t
        · rcases hy with heq | heq | heq | h2
          · exact absurd (heq ▸ hr) (hNotR _ (by simp))
          · exact absurd (heq ▸ hr) (hNotR _ (by simp))
          · exact absurd (heq ▸ hr) (hNotR _ (by simp))
          · rcases (mem_nnfOptPar _ oT x).mp h2 with h2c | ht
            · simp only [NNFTree.leaves, List.mem_singleton] at h2c
              exact absurd (h2c ▸ hr) (hNotR _ (by simp))
            · exact hDisjRT x x hr ht rfl
  | n + 1, u, oR, oT, hv => by
      have hvL := alphaValidIn_left hv
      have hvR := alphaValidIn_right hv
      have hndL := alphaNNF_nodup_in n (false :: u) _ _ hvL
      have hndR := alphaNNF_nodup_in n (true :: u) _ _ hvR
      rcases hv with ⟨_, _, hLtR, hLtT, hDisjRT⟩
      have haid := abc_id_disjoint_path (u := u)
      have hdiv := abc_id_div3 u
      have hcLt : ∀ x, x ∈ (alphaNNF n (false :: u) (some (.leaf (aAtom u)))
          (some (nnfOptPar (.leaf (bAtom u)) oR))).leaves → x ≠ cAtom u := by
        intro x hx e; subst e
        rcases alphaNNF_leaves_classify n (false :: u) _ _ (cAtom u) hx with h1 | h1 | ⟨w, hw⟩
        · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h1
          exact haid.2.1 (congrArg BVAtom.id h1).symm
        · change cAtom u ∈ (nnfOptPar (.leaf (bAtom u)) oR).leaves at h1
          rcases (mem_nnfOptPar (.leaf (bAtom u)) oR (cAtom u)).mp h1 with hb | hr
          · simp only [NNFTree.leaves, List.mem_singleton] at hb
            exact haid.2.2 (congrArg BVAtom.id hb).symm
          · have hlt := hLtR _ hr; rw [hdiv.2.2] at hlt; exact Nat.lt_irrefl _ hlt
        · have hge := (alphaAtom_id_div3_ge hw).2
          rw [hdiv.2.2] at hge; exact Nat.not_lt_of_ge hge (encodePath_lt_cons false u)
      have haNotR : ∀ y, y ∈ (alphaNNF n (true :: u) (some (.leaf (bAtom u).dual))
          (some (nnfOptPar (.leaf (cAtom u).dual) oT))).leaves → y ≠ (aAtom u).dual := by
        intro y hy e; subst e
        rcases alphaNNF_leaves_classify n (true :: u) _ _ (aAtom u).dual hy with h1 | h1 | ⟨w, hw⟩
        · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h1
          exact haid.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id h1)
        · change (aAtom u).dual ∈ (nnfOptPar (.leaf (cAtom u).dual) oT).leaves at h1
          rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT _).mp h1 with hc | ht
          · simp only [NNFTree.leaves, List.mem_singleton] at hc
            exact haid.2.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id hc)
          · have hlt := hLtT _ ht; change (aAtom u).id / 3 < encodePath u at hlt
            rw [hdiv.1] at hlt; exact Nat.lt_irrefl _ hlt
        · have hge := (alphaAtom_id_div3_ge hw).2
          change (aAtom u).id / 3 ≥ encodePath (true :: u) at hge
          rw [hdiv.1] at hge; exact Nat.not_lt_of_ge hge (encodePath_lt_cons true u)
      change ((alphaNNF (n + 1) u oR oT).leaves).Nodup
      dsimp only [alphaNNF, NNFTree.leaves]
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hndL, nodup_single _, fun x hx y hy e => by
        simp only [List.mem_singleton] at hy; subst hy; exact hcLt x hx e⟩,
        List.nodup_cons.mpr ⟨fun m => haNotR (aAtom u).dual m rfl, hndR⟩, fun x hx y hy e => ?_⟩
      subst e
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases List.mem_cons.mp hy with hya | hyR
      · rcases hx with hxL | rfl
        · rcases alphaNNF_leaves_classify n (false :: u) _ _ x hxL with h1 | h1 | ⟨w, hw⟩
          · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h1; rw [h1] at hya
            exact absurd hya (BVAtom.dual_ne _).symm
          · change x ∈ (nnfOptPar (.leaf (bAtom u)) oR).leaves at h1
            rcases (mem_nnfOptPar (.leaf (bAtom u)) oR x).mp h1 with hb | hr
            · simp only [NNFTree.leaves, List.mem_singleton] at hb; rw [hb] at hya
              exact haid.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id hya.symm)
            · rw [hya] at hr; have hlt := hLtR _ hr; change (aAtom u).id / 3 < encodePath u at hlt
              rw [hdiv.1] at hlt; exact Nat.lt_irrefl _ hlt
          · rw [hya] at hw; have hge := (alphaAtom_id_div3_ge hw).2
            change encodePath (false :: u) ≤ (aAtom u).id / 3 at hge
            rw [hdiv.1] at hge; exact Nat.not_lt_of_ge hge (encodePath_lt_cons false u)
        · exact haid.2.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id hya.symm)
      · rcases hx with hxL | rfl
        · rcases alphaNNF_leaves_classify n (false :: u) _ _ x hxL with h1 | h1 | ⟨w, hw⟩
          · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h1; subst h1
            rcases alphaNNF_leaves_classify n (true :: u) _ _ (aAtom u) hyR with h2 | h2 | ⟨w, hw⟩
            · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h2
              exact haid.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id h2)
            · change aAtom u ∈ (nnfOptPar (.leaf (cAtom u).dual) oT).leaves at h2
              rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT _).mp h2 with hc | ht
              · simp only [NNFTree.leaves, List.mem_singleton] at hc
                exact haid.2.1 (by simpa [BVAtom.dual] using congrArg BVAtom.id hc)
              · have hlt := hLtT _ ht; rw [hdiv.1] at hlt; exact Nat.lt_irrefl _ hlt
            · have hge := (alphaAtom_id_div3_ge hw).2
              rw [hdiv.1] at hge; exact Nat.not_lt_of_ge hge (encodePath_lt_cons true u)
          · change x ∈ (nnfOptPar (.leaf (bAtom u)) oR).leaves at h1
            rcases (mem_nnfOptPar (.leaf (bAtom u)) oR x).mp h1 with hb | hr
            · simp only [NNFTree.leaves, List.mem_singleton] at hb; subst hb
              rcases alphaNNF_leaves_classify n (true :: u) _ _ (bAtom u) hyR with h2 | h2 | ⟨w, hw⟩
              · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h2
                exact absurd h2 (BVAtom.dual_ne _).symm
              · change bAtom u ∈ (nnfOptPar (.leaf (cAtom u).dual) oT).leaves at h2
                rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT _).mp h2 with hc | ht
                · simp only [NNFTree.leaves, List.mem_singleton] at hc
                  exact haid.2.2 (by simpa [BVAtom.dual] using congrArg BVAtom.id hc)
                · have hlt := hLtT _ ht; rw [hdiv.2.1] at hlt; exact Nat.lt_irrefl _ hlt
              · have hge := (alphaAtom_id_div3_ge hw).2
                rw [hdiv.2.1] at hge; exact Nat.not_lt_of_ge hge (encodePath_lt_cons true u)
            · rcases alphaNNF_leaves_classify n (true :: u) _ _ x hyR with h2 | h2 | ⟨w, hw⟩
              · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h2; subst h2
                have hlt := hLtR _ hr; change (bAtom u).id / 3 < encodePath u at hlt
                rw [hdiv.2.1] at hlt; exact Nat.lt_irrefl _ hlt
              · change x ∈ (nnfOptPar (.leaf (cAtom u).dual) oT).leaves at h2
                rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT _).mp h2 with hc | ht
                · simp only [NNFTree.leaves, List.mem_singleton] at hc; subst hc
                  have hlt := hLtR _ hr; change (cAtom u).id / 3 < encodePath u at hlt
                  rw [hdiv.2.2] at hlt; exact Nat.lt_irrefl _ hlt
                · exact hDisjRT x x hr ht rfl
              · have hlt := hLtR _ hr; have hge := (alphaAtom_id_div3_ge hw).2
                exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_trans hlt (encodePath_lt_cons true u)) hge)
          · rcases alphaNNF_leaves_classify n (true :: u) _ _ x hyR with h2 | h2 | ⟨w', hw'⟩
            · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h2; subst h2
              have hge := (alphaAtom_id_div3_ge hw).2
              change encodePath (false :: u) ≤ (bAtom u).id / 3 at hge
              rw [hdiv.2.1] at hge; exact Nat.not_lt_of_ge hge (encodePath_lt_cons false u)
            · change x ∈ (nnfOptPar (.leaf (cAtom u).dual) oT).leaves at h2
              rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT _).mp h2 with hc | ht
              · simp only [NNFTree.leaves, List.mem_singleton] at hc; subst hc
                have hge := (alphaAtom_id_div3_ge hw).2
                change encodePath (false :: u) ≤ (cAtom u).id / 3 at hge
                rw [hdiv.2.2] at hge; exact Nat.not_lt_of_ge hge (encodePath_lt_cons false u)
              · have hlt := hLtT _ ht; have hge := (alphaAtom_id_div3_ge hw).2
                exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_trans hlt (encodePath_lt_cons false u)) hge)
            · have d1 := (alphaAtom_id_div3_ge hw).1; have d2 := (alphaAtom_id_div3_ge hw').1
              have heq := encodePath_inj (d1.trans d2.symm)
              exact append_cons_ne (by decide) w w' u heq
        · rcases alphaNNF_leaves_classify n (true :: u) _ _ (cAtom u) hyR with h2 | h2 | ⟨w, hw⟩
          · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h2
            exact haid.2.2 (by simpa [BVAtom.dual] using congrArg BVAtom.id h2.symm)
          · change cAtom u ∈ (nnfOptPar (.leaf (cAtom u).dual) oT).leaves at h2
            rcases (mem_nnfOptPar (.leaf (cAtom u).dual) oT _).mp h2 with hc | ht
            · simp only [NNFTree.leaves, List.mem_singleton] at hc
              exact absurd hc (BVAtom.dual_ne _).symm
            · have hlt := hLtT _ ht; rw [hdiv.2.2] at hlt; exact Nat.lt_irrefl _ hlt
          · have hge := (alphaAtom_id_div3_ge hw).2
            rw [hdiv.2.2] at hge; exact Nat.not_lt_of_ge hge (encodePath_lt_cons true u)

private theorem alphaValidIn_empty (u : List Bool) : AlphaValidIn u none none :=
  ⟨trivial, trivial, fun _ h => False.elim h, fun _ h => False.elim h, fun _ _ h => False.elim h⟩

/-- Every `S_struct n` has pairwise distinct atom occurrences (`NoDupRaw`). -/
theorem noDupRaw_S_struct (n : Nat) : NNFTree.NoDupRaw BVAtom.dual (S_struct n) := by
  dsimp only [NNFTree.NoDupRaw, S_struct]
  rw [ofRaw_alpha]
  exact alphaNNF_nodup_in n [] none none (alphaValidIn_empty [])

private theorem alphaNNF_LR_mem :
    ∀ (n : Nat) (u : List Bool) (oR oT : Option (NNFTree BVAtom)),
      match alphaNNF n u oR oT with
      | .bin .par l r =>
          (∀ x, OptLeaves x oR → x ∈ l.leaves) ∧
          (∀ y, OptLeaves y oT → y ∈ r.leaves) ∧
          aAtom u ∈ l.leaves ∧ bAtom u ∈ l.leaves ∧ cAtom u ∈ l.leaves ∧
          (aAtom u).dual ∈ r.leaves ∧ (bAtom u).dual ∈ r.leaves ∧ (cAtom u).dual ∈ r.leaves
      | _ => True
  | 0, u, oR, oT => by
      dsimp only [alphaNNF, NNFTree.leaves]
      simp only [List.mem_append, List.mem_singleton, mem_nnfOptPar, NNFTree.leaves]
      exact ⟨fun x hx => .inl (.inr (.inr hx)), fun y hy => .inr (.inr (.inr hy)),
        .inl (.inl trivial), .inl (.inr (.inl trivial)), .inr trivial,
        .inl trivial, .inr (.inl trivial), .inr (.inr (.inl trivial))⟩
  | n + 1, u, oR, oT => by
      have ihL := alphaNNF_LR_mem n (false :: u) (some (.leaf (aAtom u)))
        (some (nnfOptPar (.leaf (bAtom u)) oR))
      have ihR := alphaNNF_LR_mem n (true :: u) (some (.leaf (bAtom u).dual))
        (some (nnfOptPar (.leaf (cAtom u).dual) oT))
      dsimp only [alphaNNF]
      cases hL : alphaNNF n (false :: u) (some (.leaf (aAtom u)))
          (some (nnfOptPar (.leaf (bAtom u)) oR)) with
      | leaf _ => exact absurd hL (by cases n <;> simp [alphaNNF])
      | bin cL lL rL =>
          cases cL with
          | copar | seq => exact absurd hL (by cases n <;> simp [alphaNNF])
          | par =>
              cases hR : alphaNNF n (true :: u) (some (.leaf (bAtom u).dual))
                  (some (nnfOptPar (.leaf (cAtom u).dual) oT)) with
              | leaf _ => exact absurd hR (by cases n <;> simp [alphaNNF])
              | bin cR lR rR =>
                  cases cR with
                  | copar | seq => exact absurd hR (by cases n <;> simp [alphaNNF])
                  | par =>
                      rw [hL] at ihL; rw [hR] at ihR; dsimp only at ihL ihR
                      rcases ihL with ⟨hLR, hLT, _⟩; rcases ihR with ⟨hRR, hRT, _⟩
                      refine ⟨fun x hx => ?_, fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · simp only [NNFTree.leaves, List.mem_append]
                        exact .inl (.inr (hLT x ((mem_nnfOptPar _ _ _).mpr (.inr hx))))
                      · simp only [NNFTree.leaves, List.mem_append]
                        exact .inr (.inr (hRT y ((mem_nnfOptPar _ _ _).mpr (.inr hy))))
                      · simp only [NNFTree.leaves, List.mem_append]
                        exact .inl (.inl (hLR _ (by simp [OptLeaves, NNFTree.leaves])))
                      · simp only [NNFTree.leaves, List.mem_append]
                        exact .inl (.inr (hLT _ ((mem_nnfOptPar _ _ _).mpr (.inl (by simp [NNFTree.leaves])))))
                      · simp [NNFTree.leaves]
                      · simp [NNFTree.leaves]
                      · simp only [NNFTree.leaves, List.mem_cons, List.mem_append]
                        exact .inr (.inl (hRR _ (by simp [OptLeaves, NNFTree.leaves])))
                      · simp only [NNFTree.leaves, List.mem_cons, List.mem_append]
                        exact .inr (.inr (hRT _ ((mem_nnfOptPar _ _ _).mpr (.inl (by simp [NNFTree.leaves])))))

private theorem s0Config_rawEquiv {R S : BVStruct} (hndS : NNFTree.NoDupRaw BVAtom.dual S)
    (hEq : BVEquiv R S) {a b c : BVAtom} (hS0 : S0Config R a b c) : S0Config S a b c := by
  have hndR := NNFTree.noDupRaw_equiv BVAtom.dual_dual (.symm hEq) hndS
  have hc : ∀ z, 1 ≤ NNFTree.rawCount BVAtom.dual z R → 1 ≤ NNFTree.rawCount BVAtom.dual z S := fun z h => by
    rwa [← NNFTree.rawCount_equiv BVAtom.dual_dual hEq z]
  have hr : ∀ {u v r}, NNFTree.relRaw BVAtom.dual R u v = some r → NNFTree.relRaw BVAtom.dual S u v = some r :=
    fun {u v _} h => (NNFTree.relRaw_equiv BVAtom.dual_dual hEq hndR u v).symm.trans h
  rcases hS0 with ⟨h1, h2, h3, ha, had, hb, hbd, hc0, hcd, e1, e2, e3, e4, e5,
    e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨h1, h2, h3, hc _ ha, hc _ had, hc _ hb, hc _ hbd, hc _ hc0, hc _ hcd,
    hr e1, hr e2, hr e3, hr e4, hr e5, hr e6, hr e7, hr e8, hr e9, hr e10, hr e11,
    hr e12, hr e13, hr e14, hr e15⟩

private theorem s0Config_inCtx (ctx : NNFCtx BVAtom) (p : NNFTree BVAtom)
    (hnd : (ctx.fillTree p).NoDup) {a b c : BVAtom} (hS0 : S0Config p.toRaw a b c) :
    S0Config (ctx.fillTree p).toRaw a b c := by
  have hndFull : NNFTree.NoDupRaw BVAtom.dual (ctx.toRaw.fill p.toRaw) := by
    rw [← NNFCtx.toRaw_fillTree]; dsimp only [NNFTree.NoDupRaw]; rw [NNFTree.ofRaw_toRaw]; exact hnd
  have hc : ∀ z, 1 ≤ NNFTree.rawCount BVAtom.dual z p.toRaw →
      1 ≤ NNFTree.rawCount BVAtom.dual z (ctx.fillTree p).toRaw := fun z hz => by
    rw [NNFCtx.toRaw_fillTree, rawCount_fill]; exact Nat.le_trans hz (Nat.le_add_left _ _)
  have hr : ∀ {u v r}, 1 ≤ NNFTree.rawCount BVAtom.dual u p.toRaw →
      1 ≤ NNFTree.rawCount BVAtom.dual v p.toRaw →
      NNFTree.relRaw BVAtom.dual p.toRaw u v = some r →
      NNFTree.relRaw BVAtom.dual (ctx.fillTree p).toRaw u v = some r := fun hu hv h => by
    rw [NNFCtx.toRaw_fillTree, relRaw_fill_sub BVAtom.dual ctx.toRaw p.toRaw hndFull hu hv]; exact h
  rcases hS0 with ⟨h1, h2, h3, ha, had, hb, hbd, hc0, hcd, e1, e2, e3, e4, e5,
    e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨h1, h2, h3, hc _ ha, hc _ had, hc _ hb, hc _ hbd, hc _ hc0, hc _ hcd,
    hr ha had e1, hr hb hbd e2, hr hc0 hcd e3, hr ha hb e4, hr hbd hcd e5,
    hr ha hbd e6, hr ha hcd e7, hr hb had e8, hr hb hcd e9, hr hc0 had e10, hr hc0 hbd e11,
    hr ha hc0 e12, hr hb hc0 e13, hr had hbd e14, hr had hcd e15⟩

private theorem alphaNNF_s0 (n : Nat) (u : List Bool) (oR oT : Option (NNFTree BVAtom))
    (hnd : (alphaNNF n u oR oT).NoDup) :
    S0Config (alphaNNF n u oR oT).toRaw (aAtom u) (bAtom u) (cAtom u) := by
  have haid := abc_id_disjoint_path (u := u)
  have hOf : ∀ t : NNFTree BVAtom, NNFTree.ofRaw BVAtom.dual t.toRaw = some t :=
    NNFTree.ofRaw_toRaw BVAtom.dual
  have hMemCnt : ∀ t : NNFTree BVAtom, ∀ z ∈ t.leaves, 1 ≤ NNFTree.rawCount BVAtom.dual z t.toRaw := fun t z hz => by
    change 1 ≤ optCount z (NNFTree.normOfRaw BVAtom.dual true t.toRaw)
    have hE := hOf t; dsimp only [NNFTree.ofRaw] at hE; rw [hE]
    exact NNFTree.mem_leaves_iff_countLeaf_pos.mp hz
  have hRelEq : ∀ t : NNFTree BVAtom, ∀ x y, NNFTree.relRaw BVAtom.dual t.toRaw x y = t.relTree x y := fun t x y => by
    dsimp only [NNFTree.relRaw, NNFTree.relOpt]; rw [hOf t]
  have hCore : ∀ (l₁ l₂ r₁ r₂ : NNFTree BVAtom)
      (hl : l₁ = .bin .seq l₂ (.leaf (cAtom u)))
      (hr : r₁ = .bin .seq (.leaf (aAtom u).dual) r₂),
      (alphaNNF n u oR oT) = .bin .par l₁ r₁ →
      aAtom u ∈ l₂.leaves → bAtom u ∈ l₂.leaves →
      (bAtom u).dual ∈ r₂.leaves → (cAtom u).dual ∈ r₂.leaves →
      (∃ pl pr : NNFTree BVAtom, l₂ = .bin .par pl pr ∧ aAtom u ∈ pl.leaves ∧ bAtom u ∈ pr.leaves) →
      (∃ ql qr : NNFTree BVAtom, r₂ = .bin .par ql qr ∧
        (bAtom u).dual ∈ ql.leaves ∧ (cAtom u).dual ∈ qr.leaves) →
      S0Config (alphaNNF n u oR oT).toRaw (aAtom u) (bAtom u) (cAtom u) := by
    intro l₁ l₂ r₁ r₂ hl hr hTop haL₂ hbL₂ hbdR₂ hcdR₂ ⟨pl, pr, hl₂, haPl, hbPr⟩ ⟨ql, qr, hr₂, hbdQl, hcdQr⟩
    rw [hTop] at hnd ⊢
    have hndL₁ := (List.nodup_append.mp hnd).1; have hndR₁ := (List.nodup_append.mp hnd).2.1
    have hndL₂ := (List.nodup_append.mp (hl ▸ hndL₁)).1; have hndR₂ := (List.nodup_append.mp (hr ▸ hndR₁)).2.1
    have haL₁ : aAtom u ∈ l₁.leaves := by rw [hl]; exact List.mem_append_left _ haL₂
    have hbL₁ : bAtom u ∈ l₁.leaves := by rw [hl]; exact List.mem_append_left _ hbL₂
    have hcL₁ : cAtom u ∈ l₁.leaves := by rw [hl]; exact List.mem_append_right _ List.mem_cons_self
    have hadR₁ : (aAtom u).dual ∈ r₁.leaves := by rw [hr]; exact List.mem_append_left _ List.mem_cons_self
    have hbdR₁ : (bAtom u).dual ∈ r₁.leaves := by rw [hr]; exact List.mem_append_right _ hbdR₂
    have hcdR₁ : (cAtom u).dual ∈ r₁.leaves := by rw [hr]; exact List.mem_append_right _ hcdR₂
    have hPar : ∀ {x y}, x ∈ l₁.leaves → y ∈ r₁.leaves →
        NNFTree.relRaw BVAtom.dual (NNFTree.bin .par l₁ r₁).toRaw x y = some .par := fun {x y} hx hy => by
      rw [hRelEq]; exact NNFTree.relTree_bin_lr .par hnd hx hy
    have hParR : ∀ {x y}, x ∈ l₁.leaves → y ∈ r₁.leaves →
        NNFTree.relRaw BVAtom.dual (NNFTree.bin .par l₁ r₁).toRaw y x = some .par := fun {x y} hx hy => by
      rw [hRelEq]; exact NNFTree.relTree_bin_rl .par hnd hy hx
    have hAB : NNFTree.relRaw BVAtom.dual (NNFTree.bin .par l₁ r₁).toRaw (aAtom u) (bAtom u) = some .par := by
      rw [hRelEq, NNFTree.relTree_bin_ll .par l₁ r₁ haL₁ hbL₁, hl,
        NNFTree.relTree_bin_ll .seq _ _ haL₂ hbL₂, hl₂]
      exact NNFTree.relTree_bin_lr .par (hl₂ ▸ hndL₂) haPl hbPr
    have hBdCd : NNFTree.relRaw BVAtom.dual (NNFTree.bin .par l₁ r₁).toRaw
        (bAtom u).dual (cAtom u).dual = some .par := by
      rw [hRelEq, NNFTree.relTree_bin_rr .par hnd hbdR₁ hcdR₁, hr,
        NNFTree.relTree_bin_rr .seq (hr ▸ hndR₁) hbdR₂ hcdR₂, hr₂]
      exact NNFTree.relTree_bin_lr .par (hr₂ ▸ hndR₂) hbdQl hcdQr
    have hAC : NNFTree.relRaw BVAtom.dual (NNFTree.bin .par l₁ r₁).toRaw (aAtom u) (cAtom u) = some .seqL := by
      rw [hRelEq, NNFTree.relTree_bin_ll .par l₁ r₁ haL₁ hcL₁, hl]
      exact NNFTree.relTree_bin_lr .seq (hl ▸ hndL₁) haL₂ List.mem_cons_self
    have hBC : NNFTree.relRaw BVAtom.dual (NNFTree.bin .par l₁ r₁).toRaw (bAtom u) (cAtom u) = some .seqL := by
      rw [hRelEq, NNFTree.relTree_bin_ll .par l₁ r₁ hbL₁ hcL₁, hl]
      exact NNFTree.relTree_bin_lr .seq (hl ▸ hndL₁) hbL₂ List.mem_cons_self
    have hAdBd : NNFTree.relRaw BVAtom.dual (NNFTree.bin .par l₁ r₁).toRaw
        (aAtom u).dual (bAtom u).dual = some .seqL := by
      rw [hRelEq, NNFTree.relTree_bin_rr .par hnd hadR₁ hbdR₁, hr]
      exact NNFTree.relTree_bin_lr .seq (hr ▸ hndR₁) List.mem_cons_self hbdR₂
    have hAdCd : NNFTree.relRaw BVAtom.dual (NNFTree.bin .par l₁ r₁).toRaw
        (aAtom u).dual (cAtom u).dual = some .seqL := by
      rw [hRelEq, NNFTree.relTree_bin_rr .par hnd hadR₁ hcdR₁, hr]
      exact NNFTree.relTree_bin_lr .seq (hr ▸ hndR₁) List.mem_cons_self hcdR₂
    refine ⟨haid.1, haid.2.1, haid.2.2,
      hMemCnt _ _ (List.mem_append_left _ haL₁), hMemCnt _ _ (List.mem_append_right _ hadR₁),
      hMemCnt _ _ (List.mem_append_left _ hbL₁), hMemCnt _ _ (List.mem_append_right _ hbdR₁),
      hMemCnt _ _ (List.mem_append_left _ hcL₁), hMemCnt _ _ (List.mem_append_right _ hcdR₁),
      hPar haL₁ hadR₁, hPar hbL₁ hbdR₁, hPar hcL₁ hcdR₁, hAB, hBdCd,
      hPar haL₁ hbdR₁, hPar haL₁ hcdR₁, hPar hbL₁ hadR₁, hPar hbL₁ hcdR₁,
      hPar hcL₁ hadR₁, hPar hcL₁ hbdR₁, hAC, hBC, hAdBd, hAdCd⟩
  cases n with
  | zero =>
      refine hCore _ _ _ _ rfl rfl rfl (by simp [NNFTree.leaves])
        (by simp [NNFTree.leaves, mem_nnfOptPar]) (by simp [NNFTree.leaves])
        (by simp [NNFTree.leaves, mem_nnfOptPar])
        ⟨_, _, rfl, by simp [NNFTree.leaves], by simp [NNFTree.leaves, mem_nnfOptPar]⟩
        ⟨_, _, rfl, by simp [NNFTree.leaves], by simp [NNFTree.leaves, mem_nnfOptPar]⟩
  | succ k =>
      have ihL := alphaNNF_LR_mem k (false :: u) (some (.leaf (aAtom u)))
        (some (nnfOptPar (.leaf (bAtom u)) oR))
      have ihR := alphaNNF_LR_mem k (true :: u) (some (.leaf (bAtom u).dual))
        (some (nnfOptPar (.leaf (cAtom u).dual) oT))
      cases hL : alphaNNF k (false :: u) (some (.leaf (aAtom u)))
          (some (nnfOptPar (.leaf (bAtom u)) oR)) with
      | leaf _ => exact absurd hL (by cases k <;> simp [alphaNNF])
      | bin cL lL rL =>
          cases cL with
          | copar | seq => exact absurd hL (by cases k <;> simp [alphaNNF])
          | par =>
              cases hR : alphaNNF k (true :: u) (some (.leaf (bAtom u).dual))
                  (some (nnfOptPar (.leaf (cAtom u).dual) oT)) with
              | leaf _ => exact absurd hR (by cases k <;> simp [alphaNNF])
              | bin cR lR rR =>
                  cases cR with
                  | copar | seq => exact absurd hR (by cases k <;> simp [alphaNNF])
                  | par =>
                      rw [hL] at ihL; rw [hR] at ihR; dsimp only at ihL ihR
                      have haPl := ihL.1 (aAtom u) (by simp [OptLeaves, NNFTree.leaves])
                      have hbPr := ihL.2.1 (bAtom u) ((mem_nnfOptPar _ _ _).mpr (.inl (by simp [NNFTree.leaves])))
                      have hbdQl := ihR.1 (bAtom u).dual (by simp [OptLeaves, NNFTree.leaves])
                      have hcdQr := ihR.2.1 (cAtom u).dual
                        ((mem_nnfOptPar _ _ _).mpr (.inl (by simp [NNFTree.leaves])))
                      refine hCore _ _ _ _ rfl rfl (by simp only [alphaNNF, hL, hR])
                        (List.mem_append_left _ haPl) (List.mem_append_right _ hbPr)
                        (List.mem_append_left _ hbdQl) (List.mem_append_right _ hcdQr)
                        ⟨lL, rL, rfl, haPl, hbPr⟩ ⟨lR, rR, rfl, hbdQl, hcdQr⟩

private theorem alphaNNF_every_atom_s0 :
    ∀ (n : Nat) (u : List Bool) (oR oT : Option (NNFTree BVAtom)), AlphaValidIn u oR oT →
      ∀ (x : BVAtom), x ∈ (alphaNNF n u oR oT).leaves →
      OptLeaves x oR ∨ OptLeaves x oT ∨
      ∃ v : List Bool, (x = aAtom v ∨ x = (aAtom v).dual ∨ x = bAtom v ∨ x = (bAtom v).dual ∨
        x = cAtom v ∨ x = (cAtom v).dual) ∧ S0Config (alphaNNF n u oR oT).toRaw (aAtom v) (bAtom v) (cAtom v)
  | 0, u, oR, oT, hv, x, hx => by
      have hnd := alphaNNF_nodup_in 0 u oR oT hv
      have hs0 := alphaNNF_s0 0 u oR oT hnd
      dsimp only [alphaNNF, NNFTree.leaves] at hx
      simp only [List.mem_append, List.mem_singleton, mem_nnfOptPar, NNFTree.leaves] at hx
      rcases hx with (((rfl | (rfl | hR)) | rfl) | (rfl | (rfl | (rfl | hT))))
      · exact .inr (.inr ⟨u, .inl rfl, hs0⟩)
      · exact .inr (.inr ⟨u, .inr (.inr (.inl rfl)), hs0⟩)
      · exact .inl hR
      · exact .inr (.inr ⟨u, .inr (.inr (.inr (.inr (.inl rfl)))), hs0⟩)
      · exact .inr (.inr ⟨u, .inr (.inl rfl), hs0⟩)
      · exact .inr (.inr ⟨u, .inr (.inr (.inr (.inl rfl))), hs0⟩)
      · exact .inr (.inr ⟨u, .inr (.inr (.inr (.inr (.inr rfl)))), hs0⟩)
      · exact .inr (.inl hT)
  | n + 1, u, oR, oT, hv, x, hx => by
      have hnd := alphaNNF_nodup_in (n + 1) u oR oT hv
      have hs0 := alphaNNF_s0 (n + 1) u oR oT hnd
      let pL := alphaNNF n (false :: u) (some (.leaf (aAtom u))) (some (nnfOptPar (.leaf (bAtom u)) oR))
      let pR := alphaNNF n (true :: u) (some (.leaf (bAtom u).dual)) (some (nnfOptPar (.leaf (cAtom u).dual) oT))
      let ctxL : NNFCtx BVAtom := .connL .par (.connL .seq .hole (.leaf (cAtom u)))
        (.bin .seq (.leaf (aAtom u).dual) pR)
      let ctxR : NNFCtx BVAtom := .connR .par (.bin .seq pL (.leaf (cAtom u)))
        (.connR .seq (.leaf (aAtom u).dual) .hole)
      dsimp only [alphaNNF, NNFTree.leaves] at hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hxL | rfl) | (rfl | hxR))
      · rcases alphaNNF_every_atom_s0 n (false :: u) _ _ (alphaValidIn_left hv) x hxL with
            h1 | h1 | ⟨v, hvMem, hvS0⟩
        · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h1
          exact .inr (.inr ⟨u, .inl h1, hs0⟩)
        · change x ∈ (nnfOptPar (.leaf (bAtom u)) oR).leaves at h1
          rcases (mem_nnfOptPar _ oR x).mp h1 with hB | hR
          · simp only [NNFTree.leaves, List.mem_singleton] at hB
            exact .inr (.inr ⟨u, .inr (.inr (.inl hB)), hs0⟩)
          · exact .inl hR
        · exact .inr (.inr ⟨v, hvMem, s0Config_inCtx ctxL pL hnd hvS0⟩)
      · exact .inr (.inr ⟨u, .inr (.inr (.inr (.inr (.inl rfl)))), hs0⟩)
      · exact .inr (.inr ⟨u, .inr (.inl rfl), hs0⟩)
      · rcases alphaNNF_every_atom_s0 n (true :: u) _ _ (alphaValidIn_right hv) x hxR with
            h1 | h1 | ⟨v, hvMem, hvS0⟩
        · simp only [OptLeaves, NNFTree.leaves, List.mem_singleton] at h1
          exact .inr (.inr ⟨u, .inr (.inr (.inr (.inl h1))), hs0⟩)
        · change x ∈ (nnfOptPar (.leaf (cAtom u).dual) oT).leaves at h1
          rcases (mem_nnfOptPar _ oT x).mp h1 with hC | hT
          · simp only [NNFTree.leaves, List.mem_singleton] at hC
            exact .inr (.inr ⟨u, .inr (.inr (.inr (.inr (.inr hC)))), hs0⟩)
          · exact .inr (.inl hT)
        · exact .inr (.inr ⟨v, hvMem, s0Config_inCtx ctxR pR hnd hvS0⟩)

/-! ## Section 2: Parameterized `S₀` Derivation (`Fig. 5`, `Lemmas 7.4–7.5`) -/

private theorem bv_par_swap4 (w x y z : BVStruct) :
    BVEquiv (.mkPar (.mkPar w x) (.mkPar y z)) (.mkPar (.mkPar w y) (.mkPar x z)) :=
  .trans (.assoc .par w x (.mkPar y z))
    (.trans (.congConn (.refl w) (.trans (.symm (.assoc .par x y z))
      (.trans (.congConn (.commPar x y) (.refl z)) (.assoc .par y x z))))
      (.symm (.assoc .par w y (.mkPar x z))))

/-- **Figure 5 (`Tiu06` p. 11):** Explicit 7-rule `BVDeriv` from `[R, T]` to `α₀(u, R, T)`
for any structures `R, T`. -/
def bvDeriv_alpha0 (u : List Bool) (R T : BVStruct) :
    BVDeriv (.mkPar R T) (alpha 0 u R T) :=
  let a := RawTree.leaf (aAtom u); let ad := RawTree.leaf (aAtom u).dual
  let b := RawTree.leaf (bAtom u); let bd := RawTree.leaf (bAtom u).dual
  let c := RawTree.leaf (cAtom u); let cd := RawTree.leaf (cAtom u).dual
  .eqStep (.trans (.symm (.unitL .par (.mkPar R T))) (.symm (.unitR .seq (.mkPar .unit (.mkPar R T)))))
  (.step (.connL .seq (.connL .par .hole (.mkPar R T)) .unit) (.aiDown (bAtom u)) rfl rfl
  (.step (.connR .seq (.mkPar (.mkPar b bd) (.mkPar R T)) .hole) (.aiDown (cAtom u)) rfl rfl
  (.eqStep (.congConn (.symm (.unitR .par (.mkPar (.mkPar b bd) (.mkPar R T)))) (.refl (.mkPar c cd)))
  (.step .hole (.qDown (.mkPar (.mkPar b bd) (.mkPar R T)) .unit c cd) rfl rfl
  (.eqStep (.congConn (.congConn (bv_par_swap4 b bd R T) (.symm (.unitR .par c))) (.unitL .seq cd))
  (.step (.connL .par .hole cd) (.qDown (.mkPar b R) (.mkPar bd T) c .unit) rfl rfl
  (.eqStep (.trans (.assoc .par _ _ cd)
      (.trans (.congConn (.refl _) (.trans (.congConn (.unitR .seq (.mkPar bd T)) (.refl cd))
        (.trans (.assoc .par bd T cd) (.congConn (.refl bd) (.commPar T cd)))))
        (.symm (.unitL .seq _))))
  (.step (.connL .seq .hole _) (.aiDown (aAtom u)) rfl rfl
  (.step .hole (.qDown a ad (.mkSeq (.mkPar b R) c) (.mkPar bd (.mkPar cd T))) rfl rfl
  (.eqStep (.congConn (.trans (.symm (.assoc .seq a (.mkPar b R) c))
      (.congConn (.congConn (.symm (.unitR .par a)) (.symm (.unitL .par (.mkPar b R)))) (.refl c))) (.refl _))
  (.step (.connL .par (.connL .seq .hole c) (.mkSeq ad (.mkPar bd (.mkPar cd T))))
    (.qDown a .unit .unit (.mkPar b R)) rfl rfl
  (.eqStep (.congConn (.congConn (.congConn (.unitR .seq a) (.unitL .seq (.mkPar b R))) (.refl c)) (.refl _))
    (.refl (alpha 0 u R T))))))))))))))

/-- **Lemma 7.4 (`Tiu06` p. 16):** Explicit `BVDeriv` from `[R, T]` to `αₙ(u, R, T)`
for every `n`, path `u`, and structures `R, T`. -/
def bvDeriv_alpha : ∀ (n : Nat) (u : List Bool) (R T : BVStruct), BVDeriv (.mkPar R T) (alpha n u R T)
  | 0, u, R, T => bvDeriv_alpha0 u R T
  | n + 1, u, R, T =>
      have d0 := bvDeriv_alpha0 u R T
      have dL := (bvDeriv_alpha n (false :: u) (.leaf (aAtom u)) (.mkPar (.leaf (bAtom u)) R)).inCtx
        (.connL .par (.connL .seq .hole (.leaf (cAtom u)))
          (.mkSeq (.leaf (aAtom u).dual) (.mkPar (.leaf (bAtom u).dual) (.mkPar (.leaf (cAtom u).dual) T))))
      have dR := (bvDeriv_alpha n (true :: u) (.leaf (bAtom u).dual) (.mkPar (.leaf (cAtom u).dual) T)).inCtx
        (.connR .par (.mkSeq (alpha n (false :: u) (.leaf (aAtom u)) (.mkPar (.leaf (bAtom u)) R))
          (.leaf (cAtom u))) (.connR .seq (.leaf (aAtom u).dual) .hole))
      d0.trans (dL.trans dR)

/-- **Lemma 7.5 (`Tiu06` p. 16):** Every `S_struct n` is `BV`-provable. -/
theorem bvProvable_S_struct (n : Nat) : BVProvable (S_struct n) :=
  ⟨.eqStep (.symm (.unitL .par .unit)) (bvDeriv_alpha n [] .unit .unit)⟩

/-! ## Section 3: `0`-Copar Non-Interaction (`Lemma 7.6`) and `α₀`-Depth (`Lemma 7.7`) -/

/-- True when an NNF tree contains no `.copar` (`↑`) connective. -/
def coparFree {α : Type} : NNFTree α → Prop
  | .leaf _ => True
  | .bin .copar _ _ => False
  | .bin .par l r | .bin .seq l r => coparFree l ∧ coparFree r

private def optCoparFree {α : Type} : Option (NNFTree α) → Prop
  | none => True
  | some t => coparFree t

private theorem coparFree_nnfOptPar {α : Type} (x : NNFTree α) (o : Option (NNFTree α))
    (hx : coparFree x) (ho : optCoparFree o) : coparFree (nnfOptPar x o) := by
  cases o with
  | none => exact hx
  | some _ => exact ⟨hx, ho⟩

private theorem coparFree_alphaNNF :
    ∀ (n : Nat) (u : List Bool) (oR oT : Option (NNFTree BVAtom)),
      optCoparFree oR → optCoparFree oT → coparFree (alphaNNF n u oR oT)
  | 0, u, oR, oT, hR, hT => by
      dsimp only [alphaNNF, coparFree]
      exact ⟨⟨⟨trivial, coparFree_nnfOptPar _ _ trivial hR⟩, trivial⟩,
        ⟨trivial, ⟨trivial, coparFree_nnfOptPar _ _ trivial hT⟩⟩⟩
  | n + 1, u, oR, oT, hR, hT => by
      dsimp only [alphaNNF, coparFree]
      exact ⟨⟨coparFree_alphaNNF n (false :: u) _ _ trivial (coparFree_nnfOptPar _ _ trivial hR), trivial⟩,
        ⟨trivial, coparFree_alphaNNF n (true :: u) _ _ trivial (coparFree_nnfOptPar _ _ trivial hT)⟩⟩

private theorem coparFree_no_copar {α : Type} [DecidableEq α] :
    ∀ (t : NNFTree α), coparFree t → ∀ x y : α, t.relTree x y ≠ some .copar
  | .leaf _, _, x, y, h => by simp [NNFTree.relTree] at h
  | .bin .copar _ _, hf, _, _, _ => False.elim hf
  | .bin .par l r, ⟨hl, hr⟩, x, y, h | .bin .seq l r, ⟨hl, hr⟩, x, y, h => by
      dsimp only [NNFTree.relTree] at h
      by_cases hxl : x ∈ l.leaves <;> by_cases hyl : y ∈ l.leaves <;>
        by_cases hxr : x ∈ r.leaves <;> by_cases hyr : y ∈ r.leaves <;>
        simp [hxl, hyl, hxr, hyr] at h
      all_goals first
        | exact coparFree_no_copar l hl x y h
        | exact coparFree_no_copar r hr x y h
        | (cases h; cases RelKind.ofConn _ _)
        | exact absurd h (by simp [RelKind.ofConn])

private theorem relTree_dual_par_iff {t : NNFTree BVAtom} (hnd : t.NoDup) {x y : BVAtom} :
    t.relTree x y = some .par ↔ (t.dual BVAtom.dual).relTree x.dual y.dual = some .copar := by
  induction t with
  | leaf _ => simp [NNFTree.dual, NNFTree.relTree]
  | bin c l r ihl ihr =>
      have hnd' := List.nodup_append.mp hnd
      have hMem_iff : ∀ (s : NNFTree BVAtom) (z : BVAtom), z ∈ s.leaves ↔ z.dual ∈ (s.dual BVAtom.dual).leaves :=
        fun s z => by
          rw [NNFTree.leaves_dual]; constructor
          · exact fun hm => List.mem_map_of_mem hm
          · intro hm; rcases List.mem_map.mp hm with ⟨w, hw, e⟩; rwa [← BVAtom.dual_inj e]
      have hndD : (NNFTree.bin c.dual (l.dual BVAtom.dual) (r.dual BVAtom.dual)).NoDup := by
        change (((NNFTree.bin c l r).dual BVAtom.dual).leaves).Nodup
        rw [NNFTree.leaves_dual]
        exact nodup_map_on (fun _ _ _ _ e => BVAtom.dual_inj e) hnd
      by_cases hxl : x ∈ l.leaves <;> by_cases hyl : y ∈ l.leaves <;>
        by_cases hxr : x ∈ r.leaves <;> by_cases hyr : y ∈ r.leaves
      all_goals first
        | exact absurd hxr (fun m => hnd'.2.2 x hxl x m rfl)
        | exact absurd hyr (fun m => hnd'.2.2 y hyl y m rfl)
        | (have h1 := (hMem_iff l x).mp hxl; have h2 := (hMem_iff l y).mp hyl
           rw [NNFTree.relTree_bin_ll c l r hxl hyl]; dsimp only [NNFTree.dual]
           rw [NNFTree.relTree_bin_ll c.dual (l.dual BVAtom.dual) (r.dual BVAtom.dual) h1 h2]
           exact ihl hnd'.1)
        | (have h1 := (hMem_iff l x).mp hxl; have h2 := (hMem_iff r y).mp hyr
           rw [NNFTree.relTree_bin_lr c hnd hxl hyr]; dsimp only [NNFTree.dual]
           rw [NNFTree.relTree_bin_lr c.dual hndD h1 h2]; cases c <;> simp [Conn.dual, RelKind.ofConn])
        | (have h1 := (hMem_iff r x).mp hxr; have h2 := (hMem_iff l y).mp hyl
           rw [NNFTree.relTree_bin_rl c hnd hxr hyl]; dsimp only [NNFTree.dual]
           rw [NNFTree.relTree_bin_rl c.dual hndD h1 h2]; cases c <;> simp [Conn.dual, RelKind.ofConn])
        | (have h1 := (hMem_iff r x).mp hxr; have h2 := (hMem_iff r y).mp hyr
           rw [NNFTree.relTree_bin_rr c hnd hxr hyr]; dsimp only [NNFTree.dual]
           rw [NNFTree.relTree_bin_rr c.dual hndD h1 h2]; exact ihr hnd'.2.1)
        | (have h1 := fun m => hxl ((hMem_iff l x).mpr m); have h2 := fun m => hxr ((hMem_iff r x).mpr m)
           rw [NNFTree.relTree_eq_none_of_not_mem _ (.inl (by simp [NNFTree.leaves, hxl, hxr]))]
           rw [NNFTree.relTree_eq_none_of_not_mem _ (.inl (fun m => by
             rcases List.mem_append.mp m with ml | mr
             · exact h1 ml
             · exact h2 mr))]; exact Iff.intro (fun e => nomatch e) (fun e => nomatch e))
        | (have h1 := fun m => hyl ((hMem_iff l y).mpr m); have h2 := fun m => hyr ((hMem_iff r y).mpr m)
           rw [NNFTree.relTree_eq_none_of_not_mem _ (.inr (by simp [NNFTree.leaves, hyl, hyr]))]
           rw [NNFTree.relTree_eq_none_of_not_mem _ (.inr (fun m => by
             rcases List.mem_append.mp m with ml | mr
             · exact h1 ml
             · exact h2 mr))]; exact Iff.intro (fun e => nomatch e) (fun e => nomatch e))

private theorem nnfTree_dual_dual : ∀ t : NNFTree BVAtom, (t.dual BVAtom.dual).dual BVAtom.dual = t
  | .leaf z => by simp [NNFTree.dual, BVAtom.dual_dual]
  | .bin c l r => by
      dsimp only [NNFTree.dual]
      rw [nnfTree_dual_dual l, nnfTree_dual_dual r]
      cases c <;> rfl

private theorem relTree_dual_copar_to_par {t : NNFTree BVAtom} (hnd : t.NoDup) {x y : BVAtom} :
    (t.dual BVAtom.dual).relTree x y = some .par → t.relTree x.dual y.dual = some .copar := by
  intro h
  have h1 := (relTree_dual_par_iff (t := t.dual BVAtom.dual) (by
    change ((t.dual BVAtom.dual).leaves).Nodup; rw [NNFTree.leaves_dual]
    exact nodup_map_on (fun _ _ _ _ e => BVAtom.dual_inj e) hnd)).mp h
  rwa [nnfTree_dual_dual t] at h1

private theorem normOfRaw_neg_aux : ∀ (p : Bool) (u : BVStruct),
    NNFTree.normOfRaw BVAtom.dual (!p) u = (NNFTree.normOfRaw BVAtom.dual p u).map (NNFTree.dual BVAtom.dual)
  | true, .unit | false, .unit => rfl
  | true, .leaf x => by simp [NNFTree.normOfRaw, NNFTree.dual]
  | false, .leaf x => by simp [NNFTree.normOfRaw, NNFTree.dual, BVAtom.dual_dual]
  | p, .neg u => by cases p with | true => exact normOfRaw_neg_aux false u | false => exact normOfRaw_neg_aux true u
  | p, .conn c l r => by
      have hComb : ∀ (c' : Conn) (o₁ o₂ : Option (NNFTree BVAtom)),
          NNFTree.combineOpt c'.dual (o₁.map (NNFTree.dual BVAtom.dual)) (o₂.map (NNFTree.dual BVAtom.dual)) =
          (NNFTree.combineOpt c' o₁ o₂).map (NNFTree.dual BVAtom.dual) := fun c' o₁ o₂ => by
        cases o₁ <;> cases o₂ <;> rfl
      cases p with
      | true =>
          have hl : NNFTree.normOfRaw BVAtom.dual false l =
              (NNFTree.normOfRaw BVAtom.dual true l).map (NNFTree.dual BVAtom.dual) := normOfRaw_neg_aux true l
          have hr : NNFTree.normOfRaw BVAtom.dual false r =
              (NNFTree.normOfRaw BVAtom.dual true r).map (NNFTree.dual BVAtom.dual) := normOfRaw_neg_aux true r
          change NNFTree.normOfRaw BVAtom.dual false (.conn c l r) =
            (NNFTree.normOfRaw BVAtom.dual true (.conn c l r)).map (NNFTree.dual BVAtom.dual)
          dsimp only [NNFTree.normOfRaw]
          rw [hl, hr, hComb]
      | false =>
          have hl : NNFTree.normOfRaw BVAtom.dual true l =
              (NNFTree.normOfRaw BVAtom.dual false l).map (NNFTree.dual BVAtom.dual) := normOfRaw_neg_aux false l
          have hr : NNFTree.normOfRaw BVAtom.dual true r =
              (NNFTree.normOfRaw BVAtom.dual false r).map (NNFTree.dual BVAtom.dual) := normOfRaw_neg_aux false r
          change NNFTree.normOfRaw BVAtom.dual true (.conn c l r) =
            (NNFTree.normOfRaw BVAtom.dual false (.conn c l r)).map (NNFTree.dual BVAtom.dual)
          dsimp only [NNFTree.normOfRaw]
          rw [hl, hr]
          cases c
          · exact hComb .copar _ _
          · exact hComb .par _ _
          · exact hComb .seq _ _

private theorem normOfRaw_neg_eq (s : BVStruct) :
    NNFTree.ofRaw BVAtom.dual (.neg s) = (NNFTree.ofRaw BVAtom.dual s).map (NNFTree.dual BVAtom.dual) :=
  normOfRaw_neg_aux true s

private theorem optMem_iff_rawCount_m3 {α : Type} [DecidableEq α] (dualLeaf : α → α) (s : RawTree α) (z : α) :
    optMem z (NNFTree.ofRaw dualLeaf s) ↔ 1 ≤ NNFTree.rawCount dualLeaf z s := by
  cases hs : NNFTree.ofRaw dualLeaf s with
  | none =>
      simp only [optMem, NNFTree.rawCount, NNFTree.normCount, NNFTree.ofRaw] at *
      rw [hs]; dsimp only; exact ⟨False.elim, fun h => absurd h (by decide)⟩
  | some t =>
      dsimp only [optMem]; rw [NNFTree.mem_leaves_iff_countLeaf_pos]
      change 1 ≤ optCount z (some t) ↔ 1 ≤ optCount z (NNFTree.ofRaw dualLeaf s); rw [hs]

private theorem mkPar_neg_contra_of_s0 {S : BVStruct} {ctx : BVCtx} {R : BVStruct}
    {tR : NNFTree BVAtom} (hR : NNFTree.ofRaw BVAtom.dual R = some tR)
    (hNoCopar : ∀ x y, NNFTree.relRaw BVAtom.dual S x y ≠ some .copar)
    (hndS : NNFTree.NoDupRaw BVAtom.dual S)
    (hEq : BVEquiv (ctx.fill (.mkPar R (.neg R))) S)
    {a b c : BVAtom} (hS0 : S0Config S a b c)
    {w : BVAtom} (hwR : w ∈ tR.leaves)
    (hwIn : w = a ∨ w = a.dual ∨ w = b ∨ w = b.dual ∨ w = c ∨ w = c.dual) : False := by
  rcases hS0 with ⟨hab_id, hac_id, hbc_id, haS, hadS, hbS, hbdS, hcS, hcdS,
    haa, hbb, hcc, hab, hbdcd, habd, hacd, hbad, hbcd, hc_ad, hcbd, hac, hbc, hadbd, hadcd⟩
  let tD := tR.dual BVAtom.dual
  have hOfPar : NNFTree.ofRaw BVAtom.dual (.mkPar R (.neg R)) =
      some (.bin .par tR tD) := by
    change NNFTree.combineOpt .par (NNFTree.ofRaw BVAtom.dual R) (NNFTree.ofRaw BVAtom.dual (.neg R)) = _
    rw [normOfRaw_neg_eq R, hR]; rfl
  have hndEq : NNFTree.NoDupRaw BVAtom.dual (ctx.fill (.mkPar R (.neg R))) :=
    NNFTree.noDupRaw_equiv BVAtom.dual_dual (.symm hEq) hndS
  have hndPar : (NNFTree.bin .par tR tD).NoDup := by
    have hCnt := (NNFTree.noDup_norm_iff BVAtom.dual true (ctx.fill (.mkPar R (.neg R)))).mp hndEq
    have hInner : NNFTree.NoDupRaw BVAtom.dual (.mkPar R (.neg R)) :=
      (NNFTree.noDup_norm_iff BVAtom.dual true (.mkPar R (.neg R))).mpr fun z => by
        have hz : NNFTree.rawCount BVAtom.dual z (ctx.fill (.mkPar R (.neg R))) ≤ 1 := hCnt z
        rw [rawCount_fill] at hz
        exact Nat.le_trans (Nat.le_add_left _ _) hz
    dsimp only [NNFTree.NoDupRaw] at hInner; rw [hOfPar] at hInner; exact hInner
  have hndR : tR.NoDup := (List.nodup_append.mp hndPar).1
  have hndD : tD.NoDup := (List.nodup_append.mp hndPar).2.1
  have hDualMem : ∀ z, z ∈ tR.leaves ↔ z.dual ∈ tD.leaves := fun z => by
    rw [NNFTree.leaves_dual]; constructor
    · exact fun hm => List.mem_map_of_mem hm
    · intro hm; rcases List.mem_map.mp hm with ⟨u, hu, e⟩; rwa [← BVAtom.dual_inj e]
  have hInCnt : ∀ z, z ∈ tR.leaves ∨ z ∈ tD.leaves →
      1 ≤ NNFTree.rawCount BVAtom.dual z (.mkPar R (.neg R)) := fun z hz => by
    rw [← optMem_iff_rawCount_m3, hOfPar]
    exact List.mem_append.mpr hz
  have hRelPar : ∀ {u v}, (u ∈ tR.leaves ∨ u ∈ tD.leaves) → (v ∈ tR.leaves ∨ v ∈ tD.leaves) →
      NNFTree.relRaw BVAtom.dual S u v = (NNFTree.bin .par tR tD).relTree u v := fun hu hv => by
    rw [← NNFTree.relRaw_equiv BVAtom.dual_dual hEq hndEq,
      relRaw_fill_sub BVAtom.dual ctx (.mkPar R (.neg R)) hndEq (hInCnt _ hu) (hInCnt _ hv)]
    dsimp only [NNFTree.relRaw, NNFTree.relOpt]; rw [hOfPar]
  have hOutHom : ∀ {z u v}, z ∉ tR.leaves → z ∉ tD.leaves →
      1 ≤ NNFTree.rawCount BVAtom.dual z S →
      (u ∈ tR.leaves ∨ u ∈ tD.leaves) → (v ∈ tR.leaves ∨ v ∈ tD.leaves) →
      NNFTree.relRaw BVAtom.dual S z u = NNFTree.relRaw BVAtom.dual S z v := by
    intro z u v hzR hzD hzS hu hv
    have hzOut : NNFTree.rawCount BVAtom.dual z (.mkPar R (.neg R)) = 0 := by
      cases h : NNFTree.rawCount BVAtom.dual z (.mkPar R (.neg R)) with
      | zero => rfl
      | succ k =>
          have hm : optMem z (NNFTree.ofRaw BVAtom.dual (.mkPar R (.neg R))) :=
            (optMem_iff_rawCount_m3 BVAtom.dual (.mkPar R (.neg R)) z).mpr
              (by rw [h]; exact Nat.succ_le_succ (Nat.zero_le _))
          rw [hOfPar] at hm; exact False.elim ((List.mem_append.mp hm).elim hzR hzD)
    have hzFill : 1 ≤ NNFTree.rawCount BVAtom.dual z (ctx.fill (.mkPar R (.neg R))) := by
      rwa [NNFTree.rawCount_equiv BVAtom.dual_dual hEq z]
    rw [← NNFTree.relRaw_equiv BVAtom.dual_dual hEq hndEq z u,
      ← NNFTree.relRaw_equiv BVAtom.dual_dual hEq hndEq z v]
    exact relRaw_fill_homog BVAtom.dual_dual ctx (.mkPar R (.neg R)) hndEq hzFill hzOut
      (hInCnt _ hu) (hInCnt _ hv)
  have hNotParR : ∀ {u v}, u ∈ tR.leaves → v ∈ tR.leaves →
      NNFTree.relRaw BVAtom.dual S u v ≠ some .par := fun hu hv h => by
    rw [hRelPar (.inl hu) (.inl hv), NNFTree.relTree_bin_ll .par tR tD hu hv] at h
    have hCp := (relTree_dual_par_iff hndR).mp h
    rw [← NNFTree.relTree_bin_rr .par hndPar ((hDualMem _).mp hu) ((hDualMem _).mp hv),
      ← hRelPar (.inr ((hDualMem _).mp hu)) (.inr ((hDualMem _).mp hv))] at hCp
    exact hNoCopar _ _ hCp
  have hSameSide : ∀ {u v}, u ∈ tR.leaves → (v ∈ tR.leaves ∨ v ∈ tD.leaves) →
      NNFTree.relRaw BVAtom.dual S u v ≠ some .par → v ∈ tR.leaves := fun hu hv hne =>
    hv.elim id fun hvd => False.elim (hne (by
      rw [hRelPar (.inl hu) (.inr hvd)]; exact NNFTree.relTree_bin_lr .par hndPar hu hvd))
  have hFlip : ∀ {x y : BVAtom}, NNFTree.relRaw BVAtom.dual S x y = some .seqL →
      NNFTree.relRaw BVAtom.dual S y x = some .seqR := fun {x y} h => by
    dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at hndS h ⊢
    cases ho : NNFTree.ofRaw BVAtom.dual S with
    | none => rw [ho] at h; cases h
    | some t => rw [ho] at hndS h; exact (NNFTree.relTree_flip_eq hndS h).trans (by rfl)
  have hFlipPar : ∀ {x y : BVAtom}, NNFTree.relRaw BVAtom.dual S x y = some .par →
      NNFTree.relRaw BVAtom.dual S y x = some .par := fun {x y} h => by
    dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at hndS h ⊢
    cases ho : NNFTree.ofRaw BVAtom.dual S with
    | none => rw [ho] at h; cases h
    | some t => rw [ho] at hndS h; exact NNFTree.relTree_flip_eq hndS h
  have hPull : ∀ {p q : BVAtom}, p ∈ tR.leaves → 1 ≤ NNFTree.rawCount BVAtom.dual q S →
      NNFTree.relRaw BVAtom.dual S q p ≠ NNFTree.relRaw BVAtom.dual S q p.dual →
      NNFTree.relRaw BVAtom.dual S p q ≠ some .par → q ∈ tR.leaves := by
    intro p q hpR hqS hqp_ne hpq_np
    have hpdD := (hDualMem p).mp hpR
    have hqMem : q ∈ tR.leaves ∨ q ∈ tD.leaves := by
      by_cases hqR : q ∈ tR.leaves
      · exact .inl hqR
      · by_cases hqD : q ∈ tD.leaves
        · exact .inr hqD
        · exact False.elim (hqp_ne (hOutHom hqR hqD hqS (.inl hpR) (.inr hpdD)))
    exact hSameSide hpR hqMem hpq_np
  have hca := hFlip hac; have hcb := hFlip hbc
  have hbdad := hFlip hadbd; have hcdad := hFlip hadcd
  have hcda := hFlipPar hacd; have hadc := hFlipPar hc_ad
  have hbda := hFlipPar habd; have hadb := hFlipPar hbad
  have hc_np : ∀ {x y : BVAtom}, NNFTree.relRaw BVAtom.dual S x y = some .seqL →
      NNFTree.relRaw BVAtom.dual S x y ≠ some .par := fun h e => by rw [h] at e; cases e
  have hc_npr : ∀ {x y : BVAtom}, NNFTree.relRaw BVAtom.dual S x y = some .seqR →
      NNFTree.relRaw BVAtom.dual S x y ≠ some .par := fun h e => by rw [h] at e; cases e
  rcases hwIn with rfl | rfl | rfl | rfl | rfl | rfl
  · have hcR := hPull hwR hcS (by rw [hca, hc_ad]; intro e; cases e) (hc_np hac)
    have hbR := hPull hcR hbS (by rw [hbc, hbcd]; intro e; cases e) (hc_npr hcb)
    exact hNotParR hwR hbR hab
  · have hbdR := hPull hwR hbdS
      (by simp only [BVAtom.dual_dual]; rw [hbdad, hbda]; intro e; cases e) (hc_np hadbd)
    have hcdR := hPull hwR hcdS
      (by simp only [BVAtom.dual_dual]; rw [hcdad, hcda]; intro e; cases e) (hc_np hadcd)
    exact hNotParR hbdR hcdR hbdcd
  · have hcR := hPull hwR hcS (by rw [hcb, hcbd]; intro e; cases e) (hc_np hbc)
    have haR := hPull hcR haS (by rw [hac, hacd]; intro e; cases e) (hc_npr hca)
    exact hNotParR haR hwR hab
  · have hadR := hPull hwR hadS
      (by simp only [BVAtom.dual_dual]; rw [hadbd, hadb]; intro e; cases e) (hc_npr hbdad)
    have hcdR := hPull hadR hcdS
      (by simp only [BVAtom.dual_dual]; rw [hcdad, hcda]; intro e; cases e) (hc_np hadcd)
    exact hNotParR hwR hcdR hbdcd
  · have haR := hPull hwR haS (by rw [hac, hacd]; intro e; cases e) (hc_npr hca)
    have hbR := hPull hwR hbS (by rw [hbc, hbcd]; intro e; cases e) (hc_npr hcb)
    exact hNotParR haR hbR hab
  · have hadR := hPull hwR hadS
      (by simp only [BVAtom.dual_dual]; rw [hadcd, hadc]; intro e; cases e) (hc_npr hcdad)
    have hbdR := hPull hadR hbdS
      (by simp only [BVAtom.dual_dual]; rw [hbdad, hbda]; intro e; cases e) (hc_np hadbd)
    exact hNotParR hbdR hwR hbdcd

/-- **Lemma 7.6 (`Tiu06` p. 16):** No `S_struct n` admits an equivalent decomposition
`ctx.fill [R, R̄]` with non-unit `R`. -/
theorem lemma_7_6_no_copar_ctx (n : Nat) (ctx : BVCtx) (R : BVStruct)
    (hRne : NNFTree.ofRaw BVAtom.dual R ≠ none)
    (hEq : BVEquiv (ctx.fill (.mkPar R (.neg R))) (S_struct n)) : False := by
  cases hR : NNFTree.ofRaw BVAtom.dual R with
  | none => exact hRne hR
  | some tR =>
      obtain ⟨w, hwR⟩ := tR.exists_mem_leaves
      have hwPar : 1 ≤ NNFTree.rawCount BVAtom.dual w (.mkPar R (.neg R)) := by
        rw [← optMem_iff_rawCount_m3]
        change optMem w (NNFTree.combineOpt .par (NNFTree.ofRaw BVAtom.dual R) (NNFTree.ofRaw BVAtom.dual (.neg R)))
        rw [normOfRaw_neg_eq R, hR]; change w ∈ tR.leaves ++ (tR.dual BVAtom.dual).leaves
        exact List.mem_append_left _ hwR
      have hwCtx : 1 ≤ NNFTree.rawCount BVAtom.dual w (ctx.fill (.mkPar R (.neg R))) := by
        rw [rawCount_fill]; exact Nat.le_trans hwPar (Nat.le_add_left _ _)
      have hwSn : 1 ≤ NNFTree.rawCount BVAtom.dual w (S_struct n) := by
        rwa [← NNFTree.rawCount_equiv BVAtom.dual_dual hEq w]
      have hOfSn : NNFTree.ofRaw BVAtom.dual (S_struct n) = some (alphaNNF n [] none none) :=
        ofRaw_alpha n [] .unit .unit
      have hwAlpha : w ∈ (alphaNNF n [] none none).leaves := by
        have hm := (optMem_iff_rawCount_m3 BVAtom.dual (S_struct n) w).mpr hwSn
        rw [hOfSn] at hm; exact hm
      rcases alphaNNF_every_atom_s0 n [] none none (alphaValidIn_empty []) w hwAlpha with
          h | h | ⟨v, hvMem, hvS0⟩
      · exact nomatch h
      · exact nomatch h
      · have hndS := noDupRaw_S_struct n
        have hS0 := s0Config_rawEquiv hndS (bvEquiv_alphaNNF_toRaw n [] .unit .unit) hvS0
        have hNoCopar : ∀ x y, NNFTree.relRaw BVAtom.dual (S_struct n) x y ≠ some .copar := by
          intro x y h; dsimp only [NNFTree.relRaw, NNFTree.relOpt] at h; rw [hOfSn] at h
          exact coparFree_no_copar _ (coparFree_alphaNNF n [] none none trivial trivial) x y h
        exact mkPar_neg_contra_of_s0 hR hNoCopar hndS hEq hS0 hwR hvMem

/-- Context composition `outer.comp inner` plugging `inner` into `outer`'s hole. -/
def NNFCtx.comp {α : Type} : NNFCtx α → NNFCtx α → NNFCtx α
  | .hole, inner => inner
  | .connL c ctx r, inner => .connL c (ctx.comp inner) r
  | .connR c l ctx, inner => .connR c l (ctx.comp inner)

/-- `fillTree` distributes over `NNFCtx.comp`. -/
theorem NNFCtx.fillTree_comp {α : Type} (outer inner : NNFCtx α) (s : NNFTree α) :
    (outer.comp inner).fillTree s = outer.fillTree (inner.fillTree s) := by
  induction outer with
  | hole => rfl
  | connL _ _ _ ih | connR _ _ _ ih => simp [NNFCtx.comp, NNFCtx.fillTree, ih]

private def NNFCtx.EndsSeq {α : Type} : NNFCtx α → Prop
  | .hole => True
  | .connL c .hole _ | .connR c _ .hole => c = .seq
  | .connL _ ctx _ | .connR _ _ ctx => ctx.EndsSeq

private theorem NNFCtx.comp_topConn {α : Type} {outer : NNFCtx α} (hne : outer ≠ .hole)
    (inner : NNFCtx α) : (outer.comp inner).topConn = outer.topConn := by
  cases outer with
  | hole => exact absurd rfl hne
  | connL _ _ _ | connR _ _ _ => rfl

private theorem NNFCtx.comp_endsSeq {α : Type} (outer inner : NNFCtx α)
    (hInner : inner ≠ .hole) (hSeq : inner.EndsSeq) : (outer.comp inner).EndsSeq := by
  induction outer with
  | hole => exact hSeq
  | connL c ctx r ih =>
      cases ctx with
      | hole =>
          dsimp only [NNFCtx.comp]
          cases inner with
          | hole => exact absurd rfl hInner
          | connL _ _ _ | connR _ _ _ => exact hSeq
      | connL c' sub r' | connR c' l' sub => exact ih
  | connR c l ctx ih =>
      cases ctx with
      | hole =>
          dsimp only [NNFCtx.comp]
          cases inner with
          | hole => exact absurd rfl hInner
          | connL _ _ _ | connR _ _ _ => exact hSeq
      | connL c' sub r' | connR c' l' sub => exact ih

private theorem nnfCtx_depth_connL {α : Type} (c : Conn) (ctx : NNFCtx α) (r : NNFTree α) :
    (NNFCtx.connL c ctx r).depth = if ctx.topConn = some c then ctx.depth else ctx.depth + 1 := rfl

private theorem nnfCtx_depth_connR {α : Type} (c : Conn) (l : NNFTree α) (ctx : NNFCtx α) :
    (NNFCtx.connR c l ctx).depth = if ctx.topConn = some c then ctx.depth else ctx.depth + 1 := rfl

private theorem NNFCtx.comp_depth_of_endsSeq {α : Type} (outer inner : NNFCtx α)
    (ho : outer.EndsSeq) (hi : inner.topConn = some .par) :
    (outer.comp inner).depth = outer.depth + inner.depth := by
  induction outer with
  | hole => simp [NNFCtx.comp, NNFCtx.depth]
  | connL c ctx r ih =>
      have hCompL : (NNFCtx.connL c ctx r).comp inner = .connL c (ctx.comp inner) r := rfl
      rw [hCompL, nnfCtx_depth_connL, nnfCtx_depth_connL]
      cases ctx with
      | hole =>
          have hc : c = .seq := ho
          subst hc
          change (if inner.topConn = some .seq then inner.depth else inner.depth + 1) =
            (if (NNFCtx.hole : NNFCtx α).topConn = some .seq then 0 else 0 + 1) + inner.depth
          have hNe : inner.topConn ≠ some .seq := by rw [hi]; intro e; cases e
          have hHNe : (NNFCtx.hole : NNFCtx α).topConn ≠ some .seq := by intro e; cases e
          rw [ite_eq_right hNe, ite_eq_right hHNe]; exact Nat.add_comm _ _
      | connL c' sub r' =>
          rw [NNFCtx.comp_topConn (by intro h; cases h), ih ho]
          by_cases ht : (NNFCtx.connL c' sub r').topConn = some c
          · simp [ht]
          · simp [ht, Nat.add_right_comm]
      | connR c' l' sub =>
          rw [NNFCtx.comp_topConn (by intro h; cases h), ih ho]
          by_cases ht : (NNFCtx.connR c' l' sub).topConn = some c
          · simp [ht]
          · simp [ht, Nat.add_right_comm]
  | connR c l ctx ih =>
      have hCompR : (NNFCtx.connR c l ctx).comp inner = .connR c l (ctx.comp inner) := rfl
      rw [hCompR, nnfCtx_depth_connR, nnfCtx_depth_connR]
      cases ctx with
      | hole =>
          have hc : c = .seq := ho
          subst hc
          change (if inner.topConn = some .seq then inner.depth else inner.depth + 1) =
            (if (NNFCtx.hole : NNFCtx α).topConn = some .seq then 0 else 0 + 1) + inner.depth
          have hNe : inner.topConn ≠ some .seq := by rw [hi]; intro e; cases e
          have hHNe : (NNFCtx.hole : NNFCtx α).topConn ≠ some .seq := by intro e; cases e
          rw [ite_eq_right hNe, ite_eq_right hHNe]; exact Nat.add_comm _ _
      | connL c' sub r' =>
          rw [NNFCtx.comp_topConn (by intro h; cases h), ih ho]
          by_cases ht : (NNFCtx.connL c' sub r').topConn = some c
          · simp [ht]
          · simp [ht, Nat.add_right_comm]
      | connR c' l' sub =>
          rw [NNFCtx.comp_topConn (by intro h; cases h), ih ho]
          by_cases ht : (NNFCtx.connR c' l' sub).topConn = some c
          · simp [ht]
          · simp [ht, Nat.add_right_comm]

private def alphaSubCtxAux :
    Nat → List Bool → Option (NNFTree BVAtom) → Option (NNFTree BVAtom) → List Bool →
      NNFCtx BVAtom × Option (NNFTree BVAtom) × Option (NNFTree BVAtom)
  | 0, _, oR, oT, _ => (.hole, oR, oT)
  | _ + 1, _, oR, oT, [] => (.hole, oR, oT)
  | k + 1, u, oR, oT, false :: w =>
      let pR := alphaNNF k (true :: u) (some (.leaf (bAtom u).dual))
        (some (nnfOptPar (.leaf (cAtom u).dual) oT))
      let step : NNFCtx BVAtom := .connL .par (.connL .seq .hole (.leaf (cAtom u)))
        (.bin .seq (.leaf (aAtom u).dual) pR)
      let res := alphaSubCtxAux k (false :: u) (some (.leaf (aAtom u)))
        (some (nnfOptPar (.leaf (bAtom u)) oR)) w
      (step.comp res.1, res.2.1, res.2.2)
  | k + 1, u, oR, oT, true :: w =>
      let pL := alphaNNF k (false :: u) (some (.leaf (aAtom u)))
        (some (nnfOptPar (.leaf (bAtom u)) oR))
      let step : NNFCtx BVAtom := .connR .par (.bin .seq pL (.leaf (cAtom u)))
        (.connR .seq (.leaf (aAtom u).dual) .hole)
      let res := alphaSubCtxAux k (true :: u) (some (.leaf (bAtom u).dual))
        (some (nnfOptPar (.leaf (cAtom u).dual) oT)) w
      (step.comp res.1, res.2.1, res.2.2)

/-- **Lemma 7.7 (`Tiu06` p. 16):** Every `α₀`-block reached along a path `w` of length `n`
inside `S_struct n` occurs at canonical alternation depth `2 * n`. -/
theorem lemma_7_7_alpha0_depth :
    ∀ (n : Nat) (u : List Bool) (oR oT : Option (NNFTree BVAtom)) (w : List Bool),
      w.length = n →
      let res := alphaSubCtxAux n u oR oT w
      res.1.depth = 2 * n ∧
      res.1.fillTree (alphaNNF 0 (w.reverse ++ u) res.2.1 res.2.2) = alphaNNF n u oR oT
  | 0, u, oR, oT, [], _ => ⟨rfl, rfl⟩
  | _ + 1, _, _, _, [], h => nomatch h
  | k + 1, u, oR, oT, b :: w, h => by
      have hw : w.length = k := Nat.succ.inj h
      cases b with
      | false =>
          have ih := lemma_7_7_alpha0_depth k (false :: u) (some (.leaf (aAtom u)))
            (some (nnfOptPar (.leaf (bAtom u)) oR)) w hw
          let pR := alphaNNF k (true :: u) (some (.leaf (bAtom u).dual))
            (some (nnfOptPar (.leaf (cAtom u).dual) oT))
          let step : NNFCtx BVAtom := .connL .par (.connL .seq .hole (.leaf (cAtom u)))
            (.bin .seq (.leaf (aAtom u).dual) pR)
          have hStepD : step.depth = 2 := rfl
          have hStepE : step.EndsSeq := rfl
          let rA := some (NNFTree.leaf (aAtom u))
          let tA := some (nnfOptPar (.leaf (bAtom u)) oR)
          have hDepth : (step.comp (alphaSubCtxAux k (false :: u) rA tA w).1).depth =
              step.depth + (alphaSubCtxAux k (false :: u) rA tA w).1.depth := by
            cases k with
            | zero =>
                cases w with
                | nil => rfl
                | cons _ _ => exact absurd hw (by intro e; cases e)
            | succ k' =>
                cases w with
                | nil => exact absurd hw (by intro e; cases e)
                | cons b' w' =>
                    have hTop : (alphaSubCtxAux (k' + 1) (false :: u) rA tA (b' :: w')).1.topConn = some .par := by
                      cases b' <;> rfl
                    exact NNFCtx.comp_depth_of_endsSeq step _ hStepE hTop
          refine ⟨by
            dsimp only [alphaSubCtxAux]; rw [hDepth, hStepD, ih.1]; rw [Nat.mul_add]; exact Nat.add_comm 2 (2 * k), ?_⟩
          dsimp only [alphaSubCtxAux]
          rw [NNFCtx.fillTree_comp]
          have hRev : (false :: w).reverse ++ u = w.reverse ++ (false :: u) := by
            rw [List.reverse_cons, List.append_assoc]; rfl
          rw [hRev, ih.2]; rfl
      | true =>
          have ih := lemma_7_7_alpha0_depth k (true :: u) (some (.leaf (bAtom u).dual))
            (some (nnfOptPar (.leaf (cAtom u).dual) oT)) w hw
          let pL := alphaNNF k (false :: u) (some (.leaf (aAtom u)))
            (some (nnfOptPar (.leaf (bAtom u)) oR))
          let step : NNFCtx BVAtom := .connR .par (.bin .seq pL (.leaf (cAtom u)))
            (.connR .seq (.leaf (aAtom u).dual) .hole)
          have hStepD : step.depth = 2 := rfl
          have hStepE : step.EndsSeq := rfl
          let rB := some (NNFTree.leaf (bAtom u).dual)
          let tB := some (nnfOptPar (.leaf (cAtom u).dual) oT)
          have hDepth : (step.comp (alphaSubCtxAux k (true :: u) rB tB w).1).depth =
              step.depth + (alphaSubCtxAux k (true :: u) rB tB w).1.depth := by
            cases k with
            | zero =>
                cases w with
                | nil => rfl
                | cons _ _ => exact absurd hw (by intro e; cases e)
            | succ k' =>
                cases w with
                | nil => exact absurd hw (by intro e; cases e)
                | cons b' w' =>
                    have hTop : (alphaSubCtxAux (k' + 1) (true :: u) rB tB (b' :: w')).1.topConn = some .par := by
                      cases b' <;> rfl
                    exact NNFCtx.comp_depth_of_endsSeq step _ hStepE hTop
          refine ⟨by
            dsimp only [alphaSubCtxAux]; rw [hDepth, hStepD, ih.1]; rw [Nat.mul_add]; exact Nat.add_comm 2 (2 * k), ?_⟩
          dsimp only [alphaSubCtxAux]
          rw [NNFCtx.fillTree_comp]
          have hRev : (true :: w).reverse ++ u = w.reverse ++ (true :: u) := by
            rw [List.reverse_cons, List.append_assoc]; rfl
          rw [hRev, ih.2]; rfl

/-! ## Section 4: Inductive Web Rigidity (`Lemmas 7.9–7.10`) and `Theorem 7.11` -/

private theorem relRaw_of_mem_ne_m3 {s : BVStruct} (hnd : NNFTree.NoDupRaw BVAtom.dual s)
    {x y : BVAtom} (hx : 1 ≤ NNFTree.rawCount BVAtom.dual x s)
    (hy : 1 ≤ NNFTree.rawCount BVAtom.dual y s) (hne : x ≠ y) :
    ∃ r : RelKind, NNFTree.relRaw BVAtom.dual s x y = some r := by
  dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at *
  cases ho : NNFTree.ofRaw BVAtom.dual s with
  | none =>
      have hm := (optMem_iff_rawCount_m3 BVAtom.dual s x).mpr hx
      simp [optMem, ho] at hm
  | some t =>
      rw [ho] at hnd
      exact NNFTree.relTree_of_mem_ne hnd
        (by have hm := (optMem_iff_rawCount_m3 BVAtom.dual s x).mpr hx; simp [optMem, ho] at hm; exact hm)
        (by have hm := (optMem_iff_rawCount_m3 BVAtom.dual s y).mpr hy; simp [optMem, ho] at hm; exact hm) hne

private theorem relRaw_symm_none_m3 {s : BVStruct} (hnd : NNFTree.NoDupRaw BVAtom.dual s)
    {x y : BVAtom} (h : NNFTree.relRaw BVAtom.dual s x y = none) :
    NNFTree.relRaw BVAtom.dual s y x = none := by
  dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at hnd h ⊢
  cases ho : NNFTree.ofRaw BVAtom.dual s with
  | none => rfl
  | some t => rw [ho] at hnd h; dsimp only at hnd h ⊢; rw [NNFTree.relTree_symm hnd, h]; rfl

private theorem relRaw_flip_m3 {s : BVStruct} (hnd : NNFTree.NoDupRaw BVAtom.dual s)
    {x y : BVAtom} {r : RelKind} (h : NNFTree.relRaw BVAtom.dual s x y = some r) :
    NNFTree.relRaw BVAtom.dual s y x = some r.flip := by
  dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at *
  cases ho : NNFTree.ofRaw BVAtom.dual s with
  | none => rw [ho] at h; cases h
  | some t => rw [ho] at hnd h; exact (NNFTree.relTree_flip_eq hnd h).trans rfl

private theorem relRaw_triangular_m3 {s : BVStruct} (hnd : NNFTree.NoDupRaw BVAtom.dual s)
    {x y z : BVAtom} {r₁ r₂ r₃ : RelKind}
    (hxy : NNFTree.relRaw BVAtom.dual s x y = some r₁)
    (hyz : NNFTree.relRaw BVAtom.dual s y z = some r₂)
    (hzx : NNFTree.relRaw BVAtom.dual s z x = some r₃) :
    r₁.triClass = r₂.triClass ∨ r₂.triClass = r₃.triClass ∨ r₃.triClass = r₁.triClass := by
  dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at *
  cases ho : NNFTree.ofRaw BVAtom.dual s with
  | none => rw [ho] at hxy; cases hxy
  | some t => rw [ho] at hnd hxy hyz hzx; exact NNFTree.relTree_triangular hnd hxy hyz hzx

private theorem relRaw_square_par_m3 {s : BVStruct} (hnd : NNFTree.NoDupRaw BVAtom.dual s)
    {x y z w : BVAtom} (hxy : NNFTree.relRaw BVAtom.dual s x y = some .par)
    (hxw : NNFTree.relRaw BVAtom.dual s x w = some .par)
    (hzw : NNFTree.relRaw BVAtom.dual s z w = some .par) :
    NNFTree.relRaw BVAtom.dual s x z = some .par ∨
    NNFTree.relRaw BVAtom.dual s y z = some .par ∨
    NNFTree.relRaw BVAtom.dual s y w = some .par := by
  dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at *
  cases ho : NNFTree.ofRaw BVAtom.dual s with
  | none => rw [ho] at hxy; cases hxy
  | some t => rw [ho] at hnd hxy hxw hzw; exact NNFTree.relTree_square_par hnd hxy hxw hzw

private theorem relRaw_inv_square_par_m3 {s : BVStruct} (hnd : NNFTree.NoDupRaw BVAtom.dual s)
    {x y z w : BVAtom} (hnxy : NNFTree.relRaw BVAtom.dual s x y ≠ some .par)
    (hnxw : NNFTree.relRaw BVAtom.dual s x w ≠ some .par)
    (hnzw : NNFTree.relRaw BVAtom.dual s z w ≠ some .par)
    (hxz : NNFTree.relRaw BVAtom.dual s x z = some .par)
    (hyw : NNFTree.relRaw BVAtom.dual s y w = some .par) :
    NNFTree.relRaw BVAtom.dual s y z ≠ some .par := by
  dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at *
  cases ho : NNFTree.ofRaw BVAtom.dual s with
  | none => rw [ho] at hxz; cases hxz
  | some t =>
      rw [ho] at hnd hnxy hnxw hnzw hxz hyw
      exact NNFTree.relTree_inv_square_par hnd hnxy hnxw hnzw hxz hyw

private theorem prec_seqL_cases_m3 {R T : BVStruct} (hPrec : WebPrec BVAtom.dual R T)
    (hndT : NNFTree.NoDupRaw BVAtom.dual T) {x y : BVAtom}
    (hx : 1 ≤ NNFTree.rawCount BVAtom.dual x T) (hy : 1 ≤ NNFTree.rawCount BVAtom.dual y T)
    (hne : x ≠ y) (hR : NNFTree.relRaw BVAtom.dual R x y = some .seqL) :
    NNFTree.relRaw BVAtom.dual T x y = some .seqL ∨
    NNFTree.relRaw BVAtom.dual T x y = some .copar := by
  obtain ⟨rT, hrT⟩ := relRaw_of_mem_ne_m3 hndT hx hy hne
  obtain ⟨rR, hrR, hp⟩ := hPrec x y rT hrT
  rw [hR] at hrR; cases hrR
  rcases RelPrec.seqL_cases hp with rfl | rfl <;> simp [hrT]

private theorem optMem_combineOpt_m3 {α : Type} (c : Conn) (z : α) (oL oR : Option (NNFTree α)) :
    optMem z (NNFTree.combineOpt c oL oR) ↔ optMem z oL ∨ optMem z oR := by
  cases oL <;> cases oR <;> simp [optMem, NNFTree.combineOpt, NNFTree.leaves]

private theorem optMem_instNNF_m3 (σ : Nat → BVStruct) :
    ∀ (t : NNFTree SchemeLeaf) (x : BVAtom),
      optMem x (instNNF σ t) ↔ ∃ lx ∈ t.leaves, instLeaves σ lx x
  | .leaf lx, x => by
      dsimp only [instNNF, NNFTree.leaves, instLeaves]
      exact ⟨fun h => ⟨lx, List.mem_cons_self, h⟩, fun ⟨_, hm, h⟩ => by
        rw [List.mem_singleton.mp hm] at h; exact h⟩
  | .bin c l r, x => by
      dsimp only [instNNF, NNFTree.leaves]
      rw [optMem_combineOpt_m3, optMem_instNNF_m3 σ l x, optMem_instNNF_m3 σ r x]
      exact ⟨fun | .inl ⟨lx, h, hx⟩ => ⟨lx, List.mem_append_left _ h, hx⟩
                 | .inr ⟨lx, h, hx⟩ => ⟨lx, List.mem_append_right _ h, hx⟩,
             fun ⟨lx, hm, hx⟩ => (List.mem_append.mp hm).elim
                 (fun h => .inl ⟨lx, h, hx⟩) (fun h => .inr ⟨lx, h, hx⟩)⟩

private theorem sameLeaves_instScheme (ρ : ShallowRule) (σ : Nat → BVStruct) :
    SameLeaves BVAtom.dual (instScheme σ ρ.prem) (instScheme σ ρ.concl) := by
  intro x
  rw [← optMem_iff_rawCount_m3, ← optMem_iff_rawCount_m3]
  have hP : NNFTree.ofRaw BVAtom.dual (instScheme σ ρ.prem) = instNNF σ ρ.prem_nnf := by
    change NNFTree.normOfRaw BVAtom.dual true (instScheme σ ρ.prem) = _
    have hp := ρ.prem_ofRaw; dsimp only [NNFTree.ofRaw] at hp; rw [normOfRaw_instScheme, hp]; rfl
  have hC : NNFTree.ofRaw BVAtom.dual (instScheme σ ρ.concl) = instNNF σ ρ.concl_nnf := by
    change NNFTree.normOfRaw BVAtom.dual true (instScheme σ ρ.concl) = _
    have hc := ρ.concl_ofRaw; dsimp only [NNFTree.ofRaw] at hc; rw [normOfRaw_instScheme, hc]; rfl
  rw [hP, hC, optMem_instNNF_m3, optMem_instNNF_m3]
  have hMemEquiv : ∀ lx : SchemeLeaf, lx ∈ ρ.prem_nnf.leaves ↔ lx ∈ ρ.concl_nnf.leaves := fun lx => by
    have hp := (optMem_iff_rawCount_m3 SchemeLeaf.dual ρ.prem lx).symm
    have hc := (optMem_iff_rawCount_m3 SchemeLeaf.dual ρ.concl lx).symm
    dsimp only [optMem] at hp hc
    rw [ρ.prem_ofRaw] at hp; rw [ρ.concl_ofRaw] at hc
    dsimp only at hp hc
    rw [← hp, ← hc]; exact (ρ.prec.2.1 lx).symm
  exact ⟨fun ⟨lx, hl, hx⟩ => ⟨lx, (hMemEquiv lx).mp hl, hx⟩,
    fun ⟨lx, hl, hx⟩ => ⟨lx, (hMemEquiv lx).mpr hl, hx⟩⟩

/-- **Lemma 7.9 (`Tiu06` pp. 20–22):** If all internal relations of the immediate `αₙ` children
`P₁` and `P₂` inside an `αₙ₊₁`-block `P` are preserved across a shallow rule instance, then all
structural relations of `P` are preserved. -/
theorem lemma_7_9_preserve_step (ρ : ShallowRule) (σ : Nat → BVStruct)
    (hProvU : BVProvable (instScheme σ ρ.prem))
    (hndT : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.concl))
    {k : Nat} {u : List Bool} {oR oT : Option (NNFTree BVAtom)} {ctxP : NNFCtx BVAtom}
    (hv : AlphaValidIn u oR oT)
    (hndFull : (ctxP.fillTree (alphaNNF (k + 1) u oR oT)).NoDup)
    (hEq : BVEquiv (ctxP.fillTree (alphaNNF (k + 1) u oR oT)).toRaw (instScheme σ ρ.concl))
    (hPresL : ∀ x y,
      x ∈ (alphaNNF k (false :: u) (some (.leaf (aAtom u)))
        (some (nnfOptPar (.leaf (bAtom u)) oR))).leaves →
      y ∈ (alphaNNF k (false :: u) (some (.leaf (aAtom u)))
        (some (nnfOptPar (.leaf (bAtom u)) oR))).leaves →
      NNFTree.relRaw BVAtom.dual (instScheme σ ρ.concl) x y =
      NNFTree.relRaw BVAtom.dual (instScheme σ ρ.prem) x y)
    (hPresR : ∀ x y,
      x ∈ (alphaNNF k (true :: u) (some (.leaf (bAtom u).dual))
        (some (nnfOptPar (.leaf (cAtom u).dual) oT))).leaves →
      y ∈ (alphaNNF k (true :: u) (some (.leaf (bAtom u).dual))
        (some (nnfOptPar (.leaf (cAtom u).dual) oT))).leaves →
      NNFTree.relRaw BVAtom.dual (instScheme σ ρ.concl) x y =
      NNFTree.relRaw BVAtom.dual (instScheme σ ρ.prem) x y) :
    ∀ x y, x ∈ (alphaNNF (k + 1) u oR oT).leaves → y ∈ (alphaNNF (k + 1) u oR oT).leaves →
      NNFTree.relRaw BVAtom.dual (instScheme σ ρ.concl) x y =
      NNFTree.relRaw BVAtom.dual (instScheme σ ρ.prem) x y := by
  let P₁ := alphaNNF k (false :: u) (some (.leaf (aAtom u))) (some (nnfOptPar (.leaf (bAtom u)) oR))
  let P₂ := alphaNNF k (true :: u) (some (.leaf (bAtom u).dual)) (some (nnfOptPar (.leaf (cAtom u).dual) oT))
  let P := alphaNNF (k + 1) u oR oT
  let T₀ := instScheme σ ρ.concl
  let U := instScheme σ ρ.prem
  have hndU : NNFTree.NoDupRaw BVAtom.dual U := noDupRaw_instScheme_prem ρ σ hndT
  have hPrec : WebPrec BVAtom.dual T₀ U := webPrec_instScheme ρ σ hndT
  have hSame : SameLeaves BVAtom.dual T₀ U := fun x => (sameLeaves_instScheme ρ σ x).symm
  have hndP : P.NoDup := alphaNNF_nodup_in (k + 1) u oR oT hv
  have hndCtx : NNFTree.NoDupRaw BVAtom.dual (ctxP.fillTree P).toRaw := by
    dsimp only [NNFTree.NoDupRaw]; rw [NNFTree.ofRaw_toRaw]; exact hndFull
  have hMemCnt : ∀ z ∈ P.leaves, 1 ≤ NNFTree.rawCount BVAtom.dual z P.toRaw := fun z hz => by
    rw [← optMem_iff_rawCount_m3, NNFTree.ofRaw_toRaw]; exact hz
  have hMemT : ∀ z ∈ P.leaves, 1 ≤ NNFTree.rawCount BVAtom.dual z T₀ := fun z hz => by
    rw [← NNFTree.rawCount_equiv BVAtom.dual_dual hEq z, NNFCtx.toRaw_fillTree, rawCount_fill]
    exact Nat.le_trans (hMemCnt z hz) (Nat.le_add_left _ _)
  have hMemU : ∀ z ∈ P.leaves, 1 ≤ NNFTree.rawCount BVAtom.dual z U := fun z hz =>
    (hSame z).mp (hMemT z hz)
  have hRelLift : ∀ {x y}, x ∈ P.leaves → y ∈ P.leaves →
      NNFTree.relRaw BVAtom.dual T₀ x y = P.relTree x y := fun hx hy => by
    have hndFill : NNFTree.NoDupRaw BVAtom.dual (ctxP.toRaw.fill P.toRaw) := by
      rw [← NNFCtx.toRaw_fillTree]; exact hndCtx
    have hEqFill : BVEquiv (ctxP.toRaw.fill P.toRaw) T₀ := by
      rw [← NNFCtx.toRaw_fillTree]; exact hEq
    rw [← NNFTree.relRaw_equiv BVAtom.dual_dual hEqFill hndFill,
      relRaw_fill_sub BVAtom.dual ctxP.toRaw P.toRaw hndFill (hMemCnt _ hx) (hMemCnt _ hy)]
    dsimp only [NNFTree.relRaw, NNFTree.relOpt]; rw [NNFTree.ofRaw_toRaw]
  have hL_in_P : ∀ {z}, z ∈ P₁.leaves → z ∈ P.leaves := fun hz =>
    List.mem_append_left _ (List.mem_append_left _ hz)
  have hR_in_P : ∀ {z}, z ∈ P₂.leaves → z ∈ P.leaves := fun hz =>
    List.mem_append_right _ (List.mem_cons_of_mem _ hz)
  have hMemL := alphaNNF_LR_mem k (false :: u) (some (.leaf (aAtom u))) (some (nnfOptPar (.leaf (bAtom u)) oR))
  have hMemR := alphaNNF_LR_mem k (true :: u) (some (.leaf (bAtom u).dual))
    (some (nnfOptPar (.leaf (cAtom u).dual) oT))
  have hParL_wit : ∀ x ∈ P₁.leaves,
      (P₁.relTree x (aAtom u) = some .par) ∨ (P₁.relTree x (bAtom u) = some .par) := by
    intro x hx
    cases hEqL : P₁ with
    | leaf _ => exact absurd hEqL (by cases k <;> simp [P₁, alphaNNF])
    | bin cL lL rL =>
        cases cL with
        | copar | seq => exact absurd hEqL (by cases k <;> simp [P₁, alphaNNF])
        | par =>
            have hEqL' := hEqL; dsimp only [P₁] at hEqL'; rw [hEqL'] at hMemL; rw [hEqL] at hx
            dsimp only at hMemL
            have haL := hMemL.1 (aAtom u) (by simp [OptLeaves, NNFTree.leaves])
            have hbR := hMemL.2.1 (bAtom u) ((mem_nnfOptPar _ _ _).mpr (.inl (by simp [NNFTree.leaves])))
            have hnd₁ : (NNFTree.bin .par lL rL).NoDup :=
              hEqL ▸ (List.nodup_append.mp (List.nodup_append.mp hndP).1).1
            rcases List.mem_append.mp hx with hxl | hxr
            · exact .inr (NNFTree.relTree_bin_lr .par hnd₁ hxl hbR)
            · exact .inl (NNFTree.relTree_bin_rl .par hnd₁ hxr haL)
  have hParR_wit : ∀ x ∈ P₂.leaves,
      (P₂.relTree x (bAtom u).dual = some .par) ∨ (P₂.relTree x (cAtom u).dual = some .par) := by
    intro x hx
    cases hEqR : P₂ with
    | leaf _ => exact absurd hEqR (by cases k <;> simp [P₂, alphaNNF])
    | bin cR lR rR =>
        cases cR with
        | copar | seq => exact absurd hEqR (by cases k <;> simp [P₂, alphaNNF])
        | par =>
            have hEqR' := hEqR; dsimp only [P₂] at hEqR'; rw [hEqR'] at hMemR; rw [hEqR] at hx
            dsimp only at hMemR
            have hbdL := hMemR.1 (bAtom u).dual (by simp [OptLeaves, NNFTree.leaves])
            have hcdR := hMemR.2.1 (cAtom u).dual ((mem_nnfOptPar _ _ _).mpr (.inl (by simp [NNFTree.leaves])))
            have hnd₂ : (NNFTree.bin .par lR rR).NoDup :=
              hEqR ▸ (List.nodup_append.mp (List.nodup_append.mp hndP).2.1).2.1
            rcases List.mem_append.mp hx with hxl | hxr
            · exact .inr (NNFTree.relTree_bin_lr .par hnd₂ hxl hcdR)
            · exact .inl (NNFTree.relTree_bin_rl .par hnd₂ hxr hbdL)
  have haL_mem : aAtom u ∈ P₁.leaves := by
    cases hEqL : P₁ with
    | leaf _ => exact absurd hEqL (by cases k <;> simp [P₁, alphaNNF])
    | bin cL lL rL => cases cL with
      | copar | seq => exact absurd hEqL (by cases k <;> simp [P₁, alphaNNF])
      | par =>
          have hEqL' := hEqL; dsimp only [P₁] at hEqL'; rw [hEqL'] at hMemL
          exact List.mem_append_left _ (hMemL.1 _ (by simp [OptLeaves, NNFTree.leaves]))
  have hbL_mem : bAtom u ∈ P₁.leaves := by
    cases hEqL : P₁ with
    | leaf _ => exact absurd hEqL (by cases k <;> simp [P₁, alphaNNF])
    | bin cL lL rL => cases cL with
      | copar | seq => exact absurd hEqL (by cases k <;> simp [P₁, alphaNNF])
      | par =>
          have hEqL' := hEqL; dsimp only [P₁] at hEqL'; rw [hEqL'] at hMemL
          exact List.mem_append_right _ (hMemL.2.1 _ ((mem_nnfOptPar _ _ _).mpr (.inl (by simp [NNFTree.leaves]))))
  have hbdR_mem : (bAtom u).dual ∈ P₂.leaves := by
    cases hEqR : P₂ with
    | leaf _ => exact absurd hEqR (by cases k <;> simp [P₂, alphaNNF])
    | bin cR lR rR => cases cR with
      | copar | seq => exact absurd hEqR (by cases k <;> simp [P₂, alphaNNF])
      | par =>
          have hEqR' := hEqR; dsimp only [P₂] at hEqR'; rw [hEqR'] at hMemR
          exact List.mem_append_left _ (hMemR.1 _ (by simp [OptLeaves, NNFTree.leaves]))
  have hcdR_mem : (cAtom u).dual ∈ P₂.leaves := by
    cases hEqR : P₂ with
    | leaf _ => exact absurd hEqR (by cases k <;> simp [P₂, alphaNNF])
    | bin cR lR rR => cases cR with
      | copar | seq => exact absurd hEqR (by cases k <;> simp [P₂, alphaNNF])
      | par =>
          have hEqR' := hEqR; dsimp only [P₂] at hEqR'; rw [hEqR'] at hMemR
          exact List.mem_append_right _ (hMemR.2.1 _ ((mem_nnfOptPar _ _ _).mpr (.inl (by simp [NNFTree.leaves]))))
  have hS0T : S0Config T₀ (aAtom u) (bAtom u) (cAtom u) :=
    s0Config_rawEquiv hndT hEq (s0Config_inCtx ctxP P hndFull (alphaNNF_s0 (k + 1) u oR oT hndP))
  have hS0U := lemma_7_8_shallow ρ σ hProvU hndT hS0T
    (by rw [← hPresL _ _ haL_mem hbL_mem]; exact hS0T.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [← hPresR _ _ hbdR_mem hcdR_mem]; exact hS0T.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hSymPres : ∀ {x y}, NNFTree.relRaw BVAtom.dual T₀ x y = NNFTree.relRaw BVAtom.dual U x y →
      NNFTree.relRaw BVAtom.dual T₀ y x = NNFTree.relRaw BVAtom.dual U y x := fun {x y} he => by
    cases hTxy : NNFTree.relRaw BVAtom.dual T₀ x y with
    | none =>
        rw [hTxy] at he
        rw [relRaw_symm_none_m3 hndT hTxy, relRaw_symm_none_m3 hndU he.symm]
    | some _ => rw [relRaw_flip_m3 hndT hTxy, relRaw_flip_m3 hndU (hTxy ▸ he).symm]
  have hcMem : cAtom u ∈ P.leaves := List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hadMem : (aAtom u).dual ∈ P.leaves := List.mem_append_right _ List.mem_cons_self
  have hndPL : (NNFTree.bin .seq P₁ (.leaf (cAtom u))).NoDup :=
    (List.nodup_append.mp (by dsimp only [P, alphaNNF] at hndP; exact hndP)).1
  have hndPR : (NNFTree.bin .seq (.leaf (aAtom u).dual) P₂).NoDup :=
    (List.nodup_append.mp (by dsimp only [P, alphaNNF] at hndP; exact hndP)).2.1
  have hP_xc : ∀ {x}, x ∈ P₁.leaves → P.relTree x (cAtom u) = some .seqL := fun {x} hx => by
    dsimp only [P, alphaNNF]
    rw [NNFTree.relTree_bin_ll .par _ _ (List.mem_append_left _ hx)
      (List.mem_append_right _ List.mem_cons_self)]
    exact NNFTree.relTree_bin_lr .seq hndPL hx List.mem_cons_self
  have hP_P1 : ∀ {x w}, x ∈ P₁.leaves → w ∈ P₁.leaves → P.relTree x w = P₁.relTree x w := fun {x w} hx hw => by
    dsimp only [P, alphaNNF]
    rw [NNFTree.relTree_bin_ll .par _ _ (List.mem_append_left _ hx) (List.mem_append_left _ hw)]
    exact NNFTree.relTree_bin_ll .seq P₁ (.leaf (cAtom u)) hx hw
  have hP_adx : ∀ {x}, x ∈ P₂.leaves → P.relTree (aAtom u).dual x = some .seqL := fun {x} hx => by
    dsimp only [P, alphaNNF]
    rw [NNFTree.relTree_bin_rr .par hndP List.mem_cons_self (List.mem_cons_of_mem _ hx)]
    exact NNFTree.relTree_bin_lr .seq hndPR List.mem_cons_self hx
  have hP_P2 : ∀ {x w}, x ∈ P₂.leaves → w ∈ P₂.leaves → P.relTree x w = P₂.relTree x w := fun {x w} hx hw => by
    dsimp only [P, alphaNNF]
    rw [NNFTree.relTree_bin_rr .par hndP (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hw)]
    exact NNFTree.relTree_bin_rr .seq hndPR hx hw
  have hCase2 : ∀ x ∈ P₁.leaves,
      NNFTree.relRaw BVAtom.dual T₀ x (cAtom u) = NNFTree.relRaw BVAtom.dual U x (cAtom u) := by
    intro x hx
    have hTxc : NNFTree.relRaw BVAtom.dual T₀ x (cAtom u) = some .seqL := by
      rw [hRelLift (hL_in_P hx) hcMem]; exact hP_xc hx
    have hneXC : x ≠ cAtom u := fun e => by
      rw [hRelLift (hL_in_P hx) hcMem, e, NNFTree.relTree_irrefl] at hTxc; cases hTxc
    rcases prec_seqL_cases_m3 hPrec hndU (hMemU x (hL_in_P hx)) (hMemU _ hcMem) hneXC hTxc with hSeq | hCop
    · rw [hTxc, hSeq]
    · exfalso
      have hRelP1 : ∀ w ∈ P₁.leaves, P₁.relTree x w = some .par →
          NNFTree.relRaw BVAtom.dual U x w = some .par := fun w hw hr => by
        rw [← hPresL x w hx hw, hRelLift (hL_in_P hx) (hL_in_P hw), hP_P1 hx hw, hr]
      rcases hParL_wit x hx with hPa | hPb
      · have htri := relRaw_triangular_m3 hndU (hRelP1 _ haL_mem hPa)
          hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (relRaw_flip_m3 hndU hCop)
        simp [RelKind.triClass, RelKind.flip] at htri
      · have htri := relRaw_triangular_m3 hndU (hRelP1 _ hbL_mem hPb)
          hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (relRaw_flip_m3 hndU hCop)
        simp [RelKind.triClass, RelKind.flip] at htri
  have hCase3 : ∀ x ∈ P₂.leaves,
      NNFTree.relRaw BVAtom.dual T₀ (aAtom u).dual x = NNFTree.relRaw BVAtom.dual U (aAtom u).dual x := by
    intro x hx
    have hTadx : NNFTree.relRaw BVAtom.dual T₀ (aAtom u).dual x = some .seqL := by
      rw [hRelLift hadMem (hR_in_P hx)]; exact hP_adx hx
    have hneAdX : (aAtom u).dual ≠ x := fun e => by
      rw [hRelLift hadMem (hR_in_P hx), ← e, NNFTree.relTree_irrefl] at hTadx; cases hTadx
    rcases prec_seqL_cases_m3 hPrec hndU (hMemU _ hadMem) (hMemU x (hR_in_P hx)) hneAdX hTadx with hSeq | hCop
    · rw [hTadx, hSeq]
    · exfalso
      have hRelP2 : ∀ w ∈ P₂.leaves, P₂.relTree x w = some .par →
          NNFTree.relRaw BVAtom.dual U w x = some .par := fun w hw hr => by
        refine relRaw_flip_m3 (r := .par) hndU ?_
        rw [← hPresR x w hx hw, hRelLift (hR_in_P hx) (hR_in_P hw), hP_P2 hx hw, hr]
      rcases hParR_wit x hx with hPbd | hPcd
      · have htri := relRaw_triangular_m3 hndU hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (hRelP2 _ hbdR_mem hPbd) (relRaw_flip_m3 hndU hCop)
        simp [RelKind.triClass, RelKind.flip] at htri
      · have htri := relRaw_triangular_m3 hndU hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          (hRelP2 _ hcdR_mem hPcd) (relRaw_flip_m3 hndU hCop)
        simp [RelKind.triClass, RelKind.flip] at htri
  have hCase4b : ∀ {x y}, (x = aAtom u ∨ x = bAtom u ∨ x = cAtom u) → y ∈ P₂.leaves →
      NNFTree.relRaw BVAtom.dual U x y = some .par := by
    intro x y hx hy
    have hAdY : NNFTree.relRaw BVAtom.dual U (aAtom u).dual y = some .seqL := by
      rw [← hCase3 y hy, hRelLift hadMem (hR_in_P hy)]; exact hP_adx hy
    have hAdY_np : NNFTree.relRaw BVAtom.dual U (aAtom u).dual y ≠ some .par := by rw [hAdY]; intro h; cases h
    have hAdX : NNFTree.relRaw BVAtom.dual U (aAtom u).dual x = some .par := by
      rcases hx with rfl | rfl | rfl
      · exact relRaw_flip_m3 hndU hS0U.2.2.2.2.2.2.2.2.2.1
      · exact relRaw_flip_m3 hndU hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact relRaw_flip_m3 hndU hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hStep : ∀ {w}, w ∈ P₂.leaves → P₂.relTree y w = some .par →
        NNFTree.relRaw BVAtom.dual U (aAtom u).dual w ≠ some .par →
        NNFTree.relRaw BVAtom.dual U x w = some .par →
        NNFTree.relRaw BVAtom.dual U x y = some .par := by
      intro w hw hr hAdW hXW
      have hWY : NNFTree.relRaw BVAtom.dual U w y = some .par := by
        refine relRaw_flip_m3 (r := .par) hndU ?_
        rw [← hPresR y w hy hw, hRelLift (hR_in_P hy) (hR_in_P hw), hP_P2 hy hw, hr]
      by_cases hxy : NNFTree.relRaw BVAtom.dual U x y = some .par
      · exact hxy
      · exfalso
        exact relRaw_inv_square_par_m3 hndU hAdW hAdY_np hxy hAdX hWY (relRaw_flip_m3 hndU hXW)
    rcases hParR_wit y hy with hBd | hCd
    · refine hStep hbdR_mem hBd (by rw [hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; intro h; cases h) ?_
      rcases hx with rfl | rfl | rfl
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.1
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · refine hStep hcdR_mem hCd (by rw [hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; intro h; cases h) ?_
      rcases hx with rfl | rfl | rfl
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.1
  have hCase4c : ∀ {x y}, x ∈ P₁.leaves → (y = (aAtom u).dual ∨ y = (bAtom u).dual ∨ y = (cAtom u).dual) →
      NNFTree.relRaw BVAtom.dual U x y = some .par := by
    intro x y hx hy
    have hXC : NNFTree.relRaw BVAtom.dual U x (cAtom u) = some .seqL := by
      rw [← hCase2 x hx, hRelLift (hL_in_P hx) hcMem]; exact hP_xc hx
    have hCX_np : NNFTree.relRaw BVAtom.dual U (cAtom u) x ≠ some .par := by
      rw [relRaw_flip_m3 hndU hXC]; intro h; cases h
    have hCY : NNFTree.relRaw BVAtom.dual U (cAtom u) y = some .par := by
      rcases hy with rfl | rfl | rfl
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.1
    have hStep : ∀ {w}, w ∈ P₁.leaves → P₁.relTree x w = some .par →
        NNFTree.relRaw BVAtom.dual U (cAtom u) w ≠ some .par →
        NNFTree.relRaw BVAtom.dual U w y = some .par →
        NNFTree.relRaw BVAtom.dual U x y = some .par := by
      intro w hw hr hCW hWY
      have hWX : NNFTree.relRaw BVAtom.dual U w x = some .par := by
        refine relRaw_flip_m3 (r := .par) hndU ?_
        rw [← hPresL x w hx hw, hRelLift (hL_in_P hx) (hL_in_P hw), hP_P1 hx hw, hr]
      by_cases hxy : NNFTree.relRaw BVAtom.dual U x y = some .par
      · exact hxy
      · exfalso
        exact relRaw_inv_square_par_m3 hndU hCW hCX_np (fun h => hxy (relRaw_flip_m3 hndU h)) hCY hWX hWY
    rcases hParL_wit x hx with hPa | hPb
    · refine hStep haL_mem hPa
        (by rw [relRaw_flip_m3 hndU hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; intro h; cases h) ?_
      rcases hy with rfl | rfl | rfl
      · exact hS0U.2.2.2.2.2.2.2.2.2.1
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · refine hStep hbL_mem hPb
        (by rw [relRaw_flip_m3 hndU hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; intro h; cases h) ?_
      rcases hy with rfl | rfl | rfl
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.1
      · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCase4 : ∀ {x y}, (x ∈ P₁.leaves ∨ x = cAtom u) → (y = (aAtom u).dual ∨ y ∈ P₂.leaves) →
      NNFTree.relRaw BVAtom.dual T₀ x y = NNFTree.relRaw BVAtom.dual U x y := by
    intro x y hx hy
    have hXmem : x ∈ P.leaves := hx.elim hL_in_P (fun e => e ▸ hcMem)
    have hYmem : y ∈ P.leaves := hy.elim (fun e => e ▸ hadMem) hR_in_P
    have hTpar : NNFTree.relRaw BVAtom.dual T₀ x y = some .par := by
      rw [hRelLift hXmem hYmem]
      dsimp only [P, alphaNNF]
      exact NNFTree.relTree_bin_lr .par hndP
        (hx.elim (fun h => List.mem_append_left _ h) (fun e => e ▸ List.mem_append_right _ List.mem_cons_self))
        (hy.elim (fun e => e ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ h))
    rw [hTpar]
    rcases hx with hx1 | rfl <;> rcases hy with rfl | hy2
    · exact (hCase4c hx1 (.inl rfl)).symm
    · have hAdX := relRaw_flip_m3 hndU (hCase4c hx1 (.inl rfl))
      have hAdC := relRaw_flip_m3 hndU hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hYC := relRaw_flip_m3 hndU (hCase4b (.inr (.inr rfl)) hy2)
      have hAdY_np : NNFTree.relRaw BVAtom.dual U (aAtom u).dual y ≠ some .par := by
        have hT : NNFTree.relRaw BVAtom.dual T₀ (aAtom u).dual y = some .seqL := by
          rw [hRelLift hadMem (hR_in_P hy2)]; exact hP_adx hy2
        rw [← hCase3 y hy2, hT]; intro h; cases h
      have hXC_np : NNFTree.relRaw BVAtom.dual U x (cAtom u) ≠ some .par := by
        have hT : NNFTree.relRaw BVAtom.dual T₀ x (cAtom u) = some .seqL := by
          rw [hRelLift hXmem hcMem]; exact hP_xc hx1
        rw [← hCase2 x hx1, hT]; intro h; cases h
      rcases relRaw_square_par_m3 hndU hAdX hAdC hYC with h1 | h1 | h1
      · exact absurd h1 hAdY_np
      · exact h1.symm
      · exact absurd h1 hXC_np
    · exact hS0U.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
    · exact (hCase4b (.inr (.inr rfl)) hy2).symm
  intro x y hx hy
  dsimp only [P, alphaNNF, NNFTree.leaves] at hx hy
  simp only [List.mem_append, List.mem_singleton] at hx hy
  rcases hx with (hx1 | rfl) | (rfl | hx2) <;> rcases hy with (hy1 | rfl) | (rfl | hy2)
  · exact hPresL x y hx1 hy1
  · exact hCase2 x hx1
  · exact hCase4 (.inl hx1) (.inl rfl)
  · exact hCase4 (.inl hx1) (.inr hy2)
  · exact hSymPres (hCase2 y hy1)
  · simp only [NNFTree.relRaw, NNFTree.relOpt]
    cases NNFTree.ofRaw BVAtom.dual T₀ <;> cases NNFTree.ofRaw BVAtom.dual U <;> simp [NNFTree.relTree_irrefl]
  · exact hCase4 (.inr rfl) (.inl rfl)
  · exact hCase4 (.inr rfl) (.inr hy2)
  · exact hSymPres (hCase4 (.inl hy1) (.inl rfl))
  · exact hSymPres (hCase4 (.inr rfl) (.inl rfl))
  · simp only [NNFTree.relRaw, NNFTree.relOpt]
    cases NNFTree.ofRaw BVAtom.dual T₀ <;> cases NNFTree.ofRaw BVAtom.dual U <;> simp [NNFTree.relTree_irrefl]
  · exact hCase3 y hy2
  · exact hSymPres (hCase4 (.inl hy1) (.inr hx2))
  · exact hSymPres (hCase4 (.inr rfl) (.inr hx2))
  · exact hSymPres (hCase3 x hx2)
  · exact hPresR x y hx2 hy2

/-- **Lemma 7.10 (`Tiu06` p. 22):** Preserving all `α₀`-substructures of `S_struct m`
inside a shallow rule instance implies preserving all structural relations of `S_struct m`. -/
theorem lemma_7_10_preserve_alpha (ρ : ShallowRule) (σ : Nat → BVStruct)
    (hProvU : BVProvable (instScheme σ ρ.prem))
    (hndT : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.concl))
    {m : Nat} (hm : ρ.depth < 2 * m)
    (hEq : BVEquiv (S_struct m) (instScheme σ ρ.concl)) :
    ∀ (k : Nat) (u : List Bool) (oR oT : Option (NNFTree BVAtom)) (ctxOut : NNFCtx BVAtom),
      AlphaValidIn u oR oT → ctxOut.EndsSeq →
      ctxOut.fillTree (alphaNNF k u oR oT) = alphaNNF m [] none none →
      ctxOut.depth + 2 * k = 2 * m →
      ∀ x y, x ∈ (alphaNNF k u oR oT).leaves → y ∈ (alphaNNF k u oR oT).leaves →
        NNFTree.relRaw BVAtom.dual (instScheme σ ρ.concl) x y =
        NNFTree.relRaw BVAtom.dual (instScheme σ ρ.prem) x y
  | 0, u, oR, oT, ctxOut, _, _, hFill, hDepth, x, y, hx, hy => by
      have hDepth' : ρ.depth < ctxOut.depth := by
        rw [Nat.mul_zero, Nat.add_zero] at hDepth; rw [hDepth]; exact hm
      have hEqCtx : BVEquiv (ctxOut.toRaw.fill (alphaNNF 0 u oR oT).toRaw) (instScheme σ ρ.concl) := by
        rw [← NNFCtx.toRaw_fillTree, hFill]
        exact .trans (bvEquiv_alphaNNF_toRaw m [] .unit .unit) hEq
      exact lemma_6_6_shallow_preserves ρ σ hndT ctxOut (alphaNNF 0 u oR oT) hDepth' hEqCtx x y hx hy
  | k + 1, u, oR, oT, ctxOut, hv, hSeq, hFill, hDepth, x, y, hx, hy => by
      let P₁ := alphaNNF k (false :: u) (some (.leaf (aAtom u))) (some (nnfOptPar (.leaf (bAtom u)) oR))
      let P₂ := alphaNNF k (true :: u) (some (.leaf (bAtom u).dual)) (some (nnfOptPar (.leaf (cAtom u).dual) oT))
      let stepL : NNFCtx BVAtom := .connL .par (.connL .seq .hole (.leaf (cAtom u)))
        (.bin .seq (.leaf (aAtom u).dual) P₂)
      let stepR : NNFCtx BVAtom := .connR .par (.bin .seq P₁ (.leaf (cAtom u)))
        (.connR .seq (.leaf (aAtom u).dual) .hole)
      have hndFull : (ctxOut.fillTree (alphaNNF (k + 1) u oR oT)).NoDup := by
        rw [hFill]; exact alphaNNF_nodup_in m [] none none (alphaValidIn_empty [])
      have hEqFull : BVEquiv (ctxOut.fillTree (alphaNNF (k + 1) u oR oT)).toRaw (instScheme σ ρ.concl) := by
        rw [hFill]; exact .trans (bvEquiv_alphaNNF_toRaw m [] .unit .unit) hEq
      have hDL : (ctxOut.comp stepL).depth + 2 * k = 2 * m := by
        rw [NNFCtx.comp_depth_of_endsSeq ctxOut stepL hSeq rfl]
        have : stepL.depth = 2 := by simp [stepL, NNFCtx.depth, NNFCtx.topConn]
        rw [this]; rw [Nat.mul_add] at hDepth
        rw [Nat.add_assoc, Nat.add_comm 2 (2 * k)]; exact hDepth
      have hDR : (ctxOut.comp stepR).depth + 2 * k = 2 * m := by
        rw [NNFCtx.comp_depth_of_endsSeq ctxOut stepR hSeq rfl]
        have : stepR.depth = 2 := by simp [stepR, NNFCtx.depth, NNFCtx.topConn]
        rw [this]; rw [Nat.mul_add] at hDepth
        rw [Nat.add_assoc, Nat.add_comm 2 (2 * k)]; exact hDepth
      have hPresL := lemma_7_10_preserve_alpha ρ σ hProvU hndT hm hEq k (false :: u) _ _ (ctxOut.comp stepL)
        (alphaValidIn_left hv) (NNFCtx.comp_endsSeq ctxOut stepL (by intro e; dsimp only [stepL] at e; cases e) rfl)
        (by rw [NNFCtx.fillTree_comp]; exact hFill) hDL
      have hPresR := lemma_7_10_preserve_alpha ρ σ hProvU hndT hm hEq k (true :: u) _ _ (ctxOut.comp stepR)
        (alphaValidIn_right hv) (NNFCtx.comp_endsSeq ctxOut stepR (by intro e; dsimp only [stepR] at e; cases e) rfl)
        (by rw [NNFCtx.fillTree_comp]; exact hFill) hDR
      exact lemma_7_9_preserve_step ρ σ hProvU hndT hv hndFull hEqFull hPresL hPresR x y hx hy

/-- **Theorem 7.11 (`Tiu06` p. 22):** No shallow system of bounded depth can be equivalent
to System `BV` (`¬ ∃ S : ShallowSystem, S.EquivToBV`). -/
theorem tiu06_no_shallow_system_equiv_bv : ¬ ∃ S : ShallowSystem, S.EquivToBV := by
  rintro ⟨S, hEqSys⟩
  let m := S.bound + 1
  have hProvBV : BVProvable (S_struct m) := bvProvable_S_struct m
  have hProvS : ShallowProvable S (S_struct m) := (hEqSys (S_struct m)).mpr hProvBV
  rcases hProvS with ⟨d⟩
  have hndS := noDupRaw_S_struct m
  have hNeUnit : ¬ BVEquiv .unit (S_struct m) := by
    intro hU
    have ha := (alphaNNF_LR_mem m [] none none)
    cases hEqA : alphaNNF m [] none none with
    | leaf _ => exact absurd hEqA (by cases m <;> simp [alphaNNF])
    | bin c l r =>
        cases c with
        | copar | seq => exact absurd hEqA (by cases m <;> simp [alphaNNF])
        | par =>
            rw [hEqA] at ha; dsimp only at ha
            have hm : aAtom [] ∈ (alphaNNF m [] none none).leaves := by rw [hEqA]; exact List.mem_append_left _ ha.2.2.1
            have hCnt := (optMem_iff_rawCount_m3 BVAtom.dual (S_struct m) (aAtom [])).mp (by
              change optMem (aAtom []) (NNFTree.ofRaw BVAtom.dual (S_struct m))
              dsimp only [S_struct]; rw [ofRaw_alpha]; exact hm)
            rw [← NNFTree.rawCount_equiv BVAtom.dual_dual hU (aAtom [])] at hCnt
            exact absurd hCnt (by decide)
  rcases last_nontrivial_step S d hndS hNeUnit with ⟨ctx, R, hRne, hEqI⟩ | ⟨ρ, σ, hρ, ⟨dPre⟩, hConclEq, hNt⟩
  · exact lemma_7_6_no_copar_ctx m ctx R hRne hEqI
  · have hndT : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.concl) :=
      NNFTree.noDupRaw_equiv BVAtom.dual_dual (.symm hConclEq) hndS
    have hndU : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.prem) := noDupRaw_instScheme_prem ρ σ hndT
    have hProvU : BVProvable (instScheme σ ρ.prem) := (hEqSys _).mp ⟨dPre⟩
    have hm : ρ.depth < 2 * m := by
      have hLe := S.depth_le ρ hρ
      dsimp only [m]; rw [Nat.two_mul]
      exact Nat.lt_of_le_of_lt hLe
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self S.bound) (Nat.le_add_right (S.bound + 1) (S.bound + 1)))
    have hAllPres := lemma_7_10_preserve_alpha ρ σ hProvU hndT hm (.symm hConclEq) m [] none none .hole
      (alphaValidIn_empty []) trivial rfl (by dsimp only [NNFCtx.depth]; exact Nat.zero_add _)
    have hSame := sameLeaves_instScheme ρ σ
    have hRelEq : ∀ x y, NNFTree.relRaw BVAtom.dual (instScheme σ ρ.prem) x y =
        NNFTree.relRaw BVAtom.dual (instScheme σ ρ.concl) x y := by
      intro x y
      by_cases hx : 1 ≤ NNFTree.rawCount BVAtom.dual x (instScheme σ ρ.concl)
      · by_cases hy : 1 ≤ NNFTree.rawCount BVAtom.dual y (instScheme σ ρ.concl)
        · have hxA : x ∈ (alphaNNF m [] none none).leaves := by
            have hxS : 1 ≤ NNFTree.rawCount BVAtom.dual x (S_struct m) := by
              rwa [NNFTree.rawCount_equiv BVAtom.dual_dual hConclEq x] at hx
            have hm1 := (optMem_iff_rawCount_m3 BVAtom.dual (S_struct m) x).mpr hxS
            dsimp only [optMem, S_struct] at hm1; rw [ofRaw_alpha] at hm1; exact hm1
          have hyA : y ∈ (alphaNNF m [] none none).leaves := by
            have hyS : 1 ≤ NNFTree.rawCount BVAtom.dual y (S_struct m) := by
              rwa [NNFTree.rawCount_equiv BVAtom.dual_dual hConclEq y] at hy
            have hm1 := (optMem_iff_rawCount_m3 BVAtom.dual (S_struct m) y).mpr hyS
            dsimp only [optMem, S_struct] at hm1; rw [ofRaw_alpha] at hm1; exact hm1
          exact (hAllPres x y hxA hyA).symm
        · have hyU : ¬ 1 ≤ NNFTree.rawCount BVAtom.dual y (instScheme σ ρ.prem) := fun m1 => hy ((hSame y).mp m1)
          have hNone : ∀ {s : BVStruct}, ¬ 1 ≤ NNFTree.rawCount BVAtom.dual y s →
              NNFTree.relRaw BVAtom.dual s x y = none := fun {s} hny => by
            dsimp only [NNFTree.relRaw, NNFTree.relOpt]
            cases ho : NNFTree.ofRaw BVAtom.dual s with
            | none => rfl
            | some t => exact NNFTree.relTree_eq_none_of_not_mem t (.inr fun m1 =>
                hny ((optMem_iff_rawCount_m3 BVAtom.dual s y).mp (by dsimp only [optMem]; rw [ho]; exact m1)))
          rw [hNone hyU, hNone hy]
      · have hxU : ¬ 1 ≤ NNFTree.rawCount BVAtom.dual x (instScheme σ ρ.prem) := fun m1 => hx ((hSame x).mp m1)
        have hNone : ∀ {s : BVStruct}, ¬ 1 ≤ NNFTree.rawCount BVAtom.dual x s →
            NNFTree.relRaw BVAtom.dual s x y = none := fun {s} hnx => by
          dsimp only [NNFTree.relRaw, NNFTree.relOpt]
          cases ho : NNFTree.ofRaw BVAtom.dual s with
          | none => rfl
          | some t => exact NNFTree.relTree_eq_none_of_not_mem t (.inl fun m1 =>
              hnx ((optMem_iff_rawCount_m3 BVAtom.dual s x).mp (by dsimp only [optMem]; rw [ho]; exact m1)))
        rw [hNone hxU, hNone hx]
    exact hNt (CanonBV.bvEquiv_of_sameRelRaw BVAtom.dual_dual hndU hndT hSame hRelEq)

end PNP.Tiu06
