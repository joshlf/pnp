/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.BCS92LeafLanguageAndPltRedCore

/-!
# Bovet–Crescenzi–Silvestri (1992): Relativizable Inclusions and Universal Oracle Separation Engine

This module proves the two flagship characterization theorems of Bovet, Crescenzi, and Silvestri
(1992), *"A uniform approach to define complexity classes"*, *Theoretical Computer Science*
**104**(2):263–283 (`doi:10.1016/0304-3975(92)90125-y`), together with a unified combinatorial
engine deriving relativized separations directly from polylog-time non-reducibility:

1. **Soundness (`bcs92_plt_implies_all_oracle_inclusion`,
   `bcs92_pltPromise_implies_all_oracle_inclusion`):**
   Every polylog-time bit-string reduction `A ≤_m^{plt} B` induces a uniform syntactic oracle
   machine composition yielding `∀ O, LeafP A O ⊆ LeafP B O`.
2. **Completeness via Finite-Extension Diagonalization
   (`bcs92_not_plt_implies_separating_oracle`, `bcs92_all_oracle_inclusion_implies_plt`,
   `bcs92_main_characterization`, `bcs92_main_characterization_promise`):**
   Whenever `¬ PltRed A B` (for total `A` and balanced-nontrivial `B`; or `¬ PltRedPromise A B` for
   promise `A` satisfying `BalancedBaseValid`), an `ω`-stage finite-extension diagonalization builds
   an explicit separating oracle `O*` and language `L_A(O*) ∈ LeafP A O* \ LeafP B O*`.
3. **Combinatorial `≰_m^{plt}` Obstructions and Unified Oracle Separations:**
   Query-adversary and hypercube-parity arguments establish `L_NP ≰_m^{plt} L_coNP`,
   `L_coNP ≰_m^{plt} L_NP`, `L_ParityP ≰_m^{plt} L_NP`, `L_NP ≰_m^{plt} L_ParityP`,
   `L_PP ≰_m^{plt} L_NP`, and `L_NP ≰_m^{plt} L_US`, immediately yielding the corresponding
   relativized class separations in `bcs92_universal_oracle_separation_engine`.
-/

namespace PNP.BCS92

/-! ## Section 1: Soundness — `PltRed` Implies All-Oracle Inclusion -/

/-- Promise-domain polylog-time bit-string reducibility: `R` is only required to halt and map
`A.yes → B.yes`, `A.no → B.no` on balanced strings inside the promise `A.yes ∪ A.no`. For total
leaf languages (`∀ w, A.yes w ∨ A.no w`), this coincides identically with `PltRed`. -/
def PltRedPromise (A B : LeafLangPair) : Prop :=
  ∃ R : PltReduction, ∀ (d : Nat) (w : Word), w.length = 2 ^ d →
    (A.yes w ∨ A.no w) →
    R.HaltsOn d w ∧
    (A.yes w → B.yes (R.evalWord d w)) ∧
    (A.no w → B.no (R.evalWord d w))

/-- Every total-domain `PltRed A B` implies `PltRedPromise A B`. -/
theorem pltRed_imp_pltRedPromise {A B : LeafLangPair} (h : PltRed A B) : PltRedPromise A B := by
  rcases h with ⟨R, hR⟩
  exact ⟨R, fun d w hw _ => hR d w hw⟩

/-- For total leaf languages (`∀ w, A.yes w ∨ A.no w`), `PltRedPromise A B ↔ PltRed A B`. -/
theorem pltRedPromise_iff_pltRed_of_total {A B : LeafLangPair}
    (htot : ∀ w : Word, A.yes w ∨ A.no w) :
    PltRedPromise A B ↔ PltRed A B := by
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨R, fun d w hw => hR d w hw (htot w)⟩
  · exact pltRed_imp_pltRedPromise

/-- Uniform composition of a polylog-time bit-string reduction `R` with a balanced leaf-tree oracle
machine `M`, producing a clocked balanced leaf-tree oracle machine whose leaf string on `(O, x)` is
`R.evalWord (M.depthExpr.eval x.length) (M.leafString O x)`. -/
noncomputable def composePltTree (R : PltReduction) (M : LeafTreeOracleProg) :
    LeafTreeOracleProg where
  prog := composeOracleProg R.prog M.prog M.depthExpr
  depthExpr := .comp R.outDepth M.depthExpr
  timeBound := Classical.choose (exists_poly_composeOracleProg R.prog M.prog M.depthExpr
    R.outDepth R.timeBound M.timeBound)

/-- Exact correctness of `composePltTree R M`: whenever `M` halts on `(O, x)` and `R` halts on
`(M.depthExpr.eval x.length, M.leafString O x)`, `composePltTree R M` halts on `(O, x)` and produces
the exact transformed leaf string `R.evalWord (M.depthExpr.eval x.length) (M.leafString O x)`. -/
theorem composePltTree_spec (R : PltReduction) (M : LeafTreeOracleProg) (O : Oracle) (x : Word)
    (hM : M.HaltsOn O x)
    (hR : R.HaltsOn (M.depthExpr.eval x.length) (M.leafString O x)) :
    (composePltTree R M).HaltsOn O x ∧
      (composePltTree R M).leafString O x =
        R.evalWord (M.depthExpr.eval x.length) (M.leafString O x) := by
  have hspec := Classical.choose_spec (exists_poly_composeOracleProg R.prog M.prog M.depthExpr
    R.outDepth R.timeBound M.timeBound)
  have hbit : ∀ j : Word, j.length = R.outDepth.eval (M.depthExpr.eval x.length) →
      ∃ v, (eval (composePltTree R M).prog O x j [] []
        ((composePltTree R M).timeBound.eval x.length)).val = some v ∧
        v.head?.getD false = R.evalBit (M.depthExpr.eval x.length) (M.leafString O x) j := by
    intro j hj
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hR j hj)
    have hOeq : (fun q => if q.length = M.depthExpr.eval x.length then
        ((eval M.prog O x q [] [] (M.timeBound.eval x.length)).val.getD []).head?.getD false
        else false) = wordOracle (M.depthExpr.eval x.length) (M.leafString O x) := by
      funext q
      simp only [wordOracle_leafString, LeafTreeOracleProg.leafBit]
    have hcomp := hspec O x j hj (fun path hp => hM path hp) v (by rw [hOeq]; exact hv)
    refine ⟨v, ?_, ?_⟩
    · simpa [composePltTree] using hcomp
    · simp [PltReduction.evalBit, hv]
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨v, hv, _⟩ := hbit j (by simpa [composePltTree, DepthExpr.eval] using hj)
    simp [hv]
  · apply List.ext_getElem
    · simp [composePltTree, DepthExpr.eval]
    · intro i h1 h2
      have hi : i < 2 ^ (R.outDepth.eval (M.depthExpr.eval x.length)) := by simpa using h2
      rw [(composePltTree R M).leafString_getElem O x (by simpa [composePltTree, DepthExpr.eval] using hi),
        R.evalWord_getElem (M.depthExpr.eval x.length) (M.leafString O x) hi]
      obtain ⟨v, hv, hvb⟩ := hbit
        (natToBits (R.outDepth.eval (M.depthExpr.eval x.length)) i) (natToBits_length _ _)
      simp only [LeafTreeOracleProg.leafBit, composePltTree, DepthExpr.eval] at hv ⊢
      rw [hv]
      exact hvb

/-- **Flagship Theorem 1 (Promise Soundness, BCS92 Theorem 3.2 `⇐`):**
If `PltRedPromise A B`, then `LeafP A O L → LeafP B O L` for every oracle `O` and language `L`. -/
theorem bcs92_pltPromise_implies_all_oracle_inclusion {A B : LeafLangPair}
    (hred : PltRedPromise A B) :
    ∀ (O : Oracle) (L : Lang), LeafP A O L → LeafP B O L := by
  rcases hred with ⟨R, hR⟩
  intro O L hL
  rcases hL with ⟨M, hM⟩
  refine ⟨composePltTree R M, fun x => ?_⟩
  rcases hM x with ⟨hH, hy, hn⟩
  have hprom : A.yes (M.leafString O x) ∨ A.no (M.leafString O x) := by
    cases hLx : L x
    · exact Or.inr (hn hLx)
    · exact Or.inl (hy hLx)
  rcases hR (M.depthExpr.eval x.length) (M.leafString O x) (M.leafString_length O x) hprom with
    ⟨hRH, hRy, hRn⟩
  rcases composePltTree_spec R M O x hH hRH with ⟨hCH, hCEq⟩
  exact ⟨hCH, fun ht => hCEq ▸ hRy (hy ht), fun hf => hCEq ▸ hRn (hn hf)⟩

/-- **Flagship Theorem 1 (Soundness, BCS92 Theorem 3.2 `⇐`):**
If `A ≤_m^{plt} B` (`PltRed A B`), then `LeafP A O ⊆ LeafP B O` uniformly for EVERY oracle `O`. -/
theorem bcs92_plt_implies_all_oracle_inclusion {A B : LeafLangPair}
    (hred : PltRed A B) :
    ∀ (O : Oracle) (L : Lang), LeafP A O L → LeafP B O L :=
  bcs92_pltPromise_implies_all_oracle_inclusion (pltRed_imp_pltRedPromise hred)

/-! ## Section 2: Block Queries, Finite Oracle Tables, and Syntactic Patch Compilation -/

/-- Disjoint oracle block encoding: block `m`, leaf index `idx` maps to `1^m 0 idx`. -/
def blockQuery (m : Nat) (idx : Word) : Word :=
  List.replicate m true ++ false :: idx

/-- Exact length of `blockQuery m idx`. -/
@[simp] theorem blockQuery_length (m : Nat) (idx : Word) :
    (blockQuery m idx).length = m + 1 + idx.length := by
  simp [blockQuery]; omega

/-- Injectivity of `blockQuery`: `1^m₁ 0 idx₁ = 1^m₂ 0 idx₂` forces `m₁ = m₂` and `idx₁ = idx₂`. -/
theorem blockQuery_injective {m₁ m₂ : Nat} {idx₁ idx₂ : Word}
    (h : blockQuery m₁ idx₁ = blockQuery m₂ idx₂) : m₁ = m₂ ∧ idx₁ = idx₂ := by
  induction m₁ generalizing m₂ with
  | zero =>
      cases m₂ with
      | zero => simpa [blockQuery] using h
      | succ m₂ => simp [blockQuery, List.replicate_succ] at h
  | succ m₁ ih =>
      cases m₂ with
      | zero => simp [blockQuery, List.replicate_succ] at h
      | succ m₂ =>
          simp only [blockQuery, List.replicate_succ, List.cons_append, List.cons.injEq,
            true_and] at h
          rcases ih h with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩

/-- Partial inverse to `blockQuery`: parses leading `true` bits followed by a single `false`
delimiter into `some (m, rest)`. -/
def blockOfQuery : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
      match blockOfQuery rest with
      | some (m, tail) => some (m + 1, tail)
      | none => none

/-- Exact round-trip: `blockOfQuery (blockQuery m idx) = some (m, idx)`. -/
@[simp] theorem blockOfQuery_blockQuery (m : Nat) (idx : Word) :
    blockOfQuery (blockQuery m idx) = some (m, idx) := by
  induction m with
  | zero => simp [blockQuery, blockOfQuery]
  | succ m ih =>
      simp only [blockQuery, List.replicate_succ, List.cons_append, blockOfQuery]
      rw [← blockQuery, ih]

/-- Soundness of `blockOfQuery`: `blockOfQuery q = some (m, idx)` iff `q = blockQuery m idx`. -/
theorem blockOfQuery_eq_some_iff (q : Word) (m : Nat) (idx : Word) :
    blockOfQuery q = some (m, idx) ↔ q = blockQuery m idx := by
  constructor
  · intro h
    induction q generalizing m with
    | nil => simp [blockOfQuery] at h
    | cons b rest ih =>
        cases b with
        | false =>
            simp only [blockOfQuery, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [blockQuery]
        | true =>
            simp only [blockOfQuery] at h
            cases hrest : blockOfQuery rest with
            | none => rw [hrest] at h; simp at h
            | some p =>
                rcases p with ⟨m', tail⟩
                rw [hrest] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hr := ih m' hrest
                simp [blockQuery, List.replicate_succ, hr]
  · rintro rfl; exact blockOfQuery_blockQuery m idx

/-- The `2 ^ m`-bit leaf word stored by oracle `O` inside block `m`. -/
def blockWord (O : Oracle) (m : Nat) : Word :=
  (List.range (2 ^ m)).map (fun i => O (blockQuery m (natToBits m i)))

/-- Exact length of `blockWord O m`. -/
@[simp] theorem blockWord_length (O : Oracle) (m : Nat) :
    (blockWord O m).length = 2 ^ m := by
  simp [blockWord]

/-- Exact entry lookup in `blockWord O m`. -/
theorem blockWord_getElem (O : Oracle) (m : Nat) {i : Nat} (hi : i < 2 ^ m) :
    (blockWord O m)[i]'(by simpa using hi) = O (blockQuery m (natToBits m i)) := by
  simp [blockWord]

/-- Syntactic oracle program that queries `blockQuery |x| idx` (`1^{|x|} 0 idx`). -/
def progBlockReader : OracleProg :=
  .query (.append progToUnary (.cons false .inputIdx))

/-- Balanced leaf-tree machine reading block `|x|` verbatim from oracle `O` at depth `|x|`. -/
def blockReaderTree : LeafTreeOracleProg where
  prog := progBlockReader
  depthExpr := .var
  timeBound := ⟨4, 1, 16⟩

/-- `blockReaderTree` halts on every `(O, x)` and emits `blockWord O x.length` verbatim. -/
theorem blockReaderTree_spec (O : Oracle) (x : Word) :
    blockReaderTree.HaltsOn O x ∧ blockReaderTree.leafString O x = blockWord O x.length := by
  have hbit : ∀ path : Word,
      (eval progBlockReader O x path [] [] (blockReaderTree.timeBound.eval x.length)).val =
        some [O (blockQuery x.length path)] := by
    intro path
    have htb : blockReaderTree.timeBound.eval x.length = 4 * x.length + 16 := by
      simp [blockReaderTree, PolyBound.eval]
    rw [htb]
    have htu := eval_progToUnary O x path [] [] (2 * x.length + 4) (le_refl _)
    have hcons : (eval (.cons false .inputIdx) O x path [] [] 2).val = some (false :: path) := by
      simp [OracleProg.cons, eval, UnOp.apply]
    have happ : (eval (.append progToUnary (.cons false .inputIdx)) O x path [] []
        (4 * x.length + 15)).val = some (blockQuery x.length path) := by
      simp only [OracleProg.append, eval, min_eval_rem_fuel]
      have hm1 := eval_mono_fuel_le htu (fuel' := 4 * x.length + 14) (by omega)
      rw [hm1.1]
      have hrem1 : (eval progToUnary O x path [] [] (4 * x.length + 14)).rem ≥
          2 * x.length + 10 := by rw [hm1.2.2]; omega
      have hm2 := eval_mono_fuel_le hcons
        (fuel' := (eval progToUnary O x path [] [] (4 * x.length + 14)).rem) (by omega)
      rw [hm2.1]
      have hrem2 : (eval (.cons false .inputIdx) O x path [] []
          (eval progToUnary O x path [] [] (4 * x.length + 14)).rem).rem ≥
          2 * x.length + 8 := by rw [hm2.2.2]; omega
      dsimp only
      split_ifs with hle
      · simp [BinOp.apply, blockQuery, unaryWord]
      · exfalso; simp only [unaryWord_length] at hle; omega
    change (eval (.query (.append progToUnary (.cons false .inputIdx))) O x path [] []
      ((4 * x.length + 15) + 1)).val = _
    rw [eval]; dsimp only; rw [happ]
  refine ⟨fun path _ => ?_, ?_⟩
  · change (eval progBlockReader O x path [] [] (blockReaderTree.timeBound.eval x.length)).val.isSome
    rw [hbit path]; rfl
  · apply List.ext_getElem
    · simp [blockReaderTree, DepthExpr.eval]
    · intro i h1 h2
      have hi : i < 2 ^ x.length := by simpa using h2
      rw [blockReaderTree.leafString_getElem O x (by simpa [blockReaderTree, DepthExpr.eval] using hi),
        blockWord_getElem O x.length hi]
      unfold LeafTreeOracleProg.leafBit
      change (((eval progBlockReader O x (natToBits (blockReaderTree.depthExpr.eval x.length) i)
        [] [] (blockReaderTree.timeBound.eval x.length)).val).getD []).head?.getD false = _
      rw [hbit (natToBits (blockReaderTree.depthExpr.eval x.length) i)]
      rfl

/-- Finite-table oracle lookup with uniform default bit `baseBit` (first matching key wins). -/
def tableLookup (baseBit : Bool) : List (Word × Bool) → Word → Bool
  | [], _ => baseBit
  | (k, b) :: rest, q => if q = k then b else tableLookup baseBit rest q

/-- Keys stored in a finite oracle table. -/
def tableKeys (T : List (Word × Bool)) : List Word := T.map Prod.fst

/-- If `q` is not a key in `T`, `tableLookup baseBit T q = baseBit`. -/
theorem tableLookup_eq_base_of_not_mem (baseBit : Bool) (T : List (Word × Bool)) (q : Word)
    (h : q ∉ tableKeys T) : tableLookup baseBit T q = baseBit := by
  induction T with
  | nil => rfl
  | cons kv rest ih =>
      rcases kv with ⟨k, b⟩
      simp only [tableKeys, List.map_cons, List.mem_cons, not_or] at h
      simp only [tableLookup, h.1, ite_false]
      exact ih h.2

/-- Appending entries to the end of `T` preserves `tableLookup` on every key already in `T`. -/
theorem tableLookup_append_of_mem (baseBit : Bool) (T₁ T₂ : List (Word × Bool)) (q : Word)
    (h : q ∈ tableKeys T₁) :
    tableLookup baseBit (T₁ ++ T₂) q = tableLookup baseBit T₁ q := by
  induction T₁ with
  | nil => simp [tableKeys] at h
  | cons kv rest ih =>
      rcases kv with ⟨k, b⟩
      simp only [tableKeys, List.map_cons, List.mem_cons] at h
      simp only [List.cons_append, tableLookup]
      split_ifs with hqk
      · rfl
      · rcases h with rfl | hrest
        · exact absurd rfl hqk
        · exact ih hrest

/-- Appending entries to the end of `T` delegates queries absent from `T` to `T₂`. -/
theorem tableLookup_append_of_not_mem (baseBit : Bool) (T₁ T₂ : List (Word × Bool)) (q : Word)
    (h : q ∉ tableKeys T₁) :
    tableLookup baseBit (T₁ ++ T₂) q = tableLookup baseBit T₂ q := by
  induction T₁ with
  | nil => rfl
  | cons kv rest ih =>
      rcases kv with ⟨k, b⟩
      simp only [tableKeys, List.map_cons, List.mem_cons, not_or] at h
      simp only [List.cons_append, tableLookup, h.1, ite_false]
      exact ih h.2

/-- Single-block patched oracle: answers valid queries in block `m` using `wordOracle m w`, and
all other queries using `tableLookup baseBit T`. -/
def patchOracle (baseBit : Bool) (T : List (Word × Bool)) (m : Nat) (w : Word) : Oracle :=
  fun q =>
    match blockOfQuery q with
    | some (m', idx) =>
        if m' = m ∧ idx.length = m then wordOracle m w idx else tableLookup baseBit T q
    | none => tableLookup baseBit T q

/-- On valid block-`m` queries, `patchOracle baseBit T m w` returns `wordOracle m w idx`. -/
theorem patchOracle_blockQuery_self (baseBit : Bool) (T : List (Word × Bool)) (m : Nat)
    (w idx : Word) (hidx : idx.length = m) :
    patchOracle baseBit T m w (blockQuery m idx) = wordOracle m w idx := by
  simp [patchOracle, hidx]

/-- `blockWord (patchOracle baseBit T m w) m = w` whenever `w.length = 2 ^ m`. -/
theorem blockWord_patchOracle_self (baseBit : Bool) (T : List (Word × Bool)) (m : Nat) (w : Word)
    (hw : w.length = 2 ^ m) :
    blockWord (patchOracle baseBit T m w) m = w := by
  apply List.ext_getElem
  · simp [hw]
  · intro i h1 h2
    have hi : i < 2 ^ m := by simpa [hw] using h2
    rw [blockWord_getElem _ m hi, patchOracle_blockQuery_self _ _ _ _ _ (natToBits_length _ _)]
    exact wordOracle_natToBits hi h2

/-- Outside block `m`, `patchOracle baseBit T m w` agrees with `tableLookup baseBit T`. -/
theorem patchOracle_other (baseBit : Bool) (T : List (Word × Bool)) (m : Nat) (w q : Word)
    (h : ∀ idx : Word, idx.length = m → q ≠ blockQuery m idx) :
    patchOracle baseBit T m w q = tableLookup baseBit T q := by
  unfold patchOracle
  cases hbo : blockOfQuery q with
  | none => rfl
  | some p =>
      rcases p with ⟨m', idx⟩
      dsimp only
      split_ifs with hm
      · exfalso
        rcases hm with ⟨rfl, hlen⟩
        exact h idx hlen ((blockOfQuery_eq_some_iff q m' idx).mp hbo)
      · rfl

/-- Syntactic loop stripping `|inputX|` leading `true` bits from `inputIdx`: maintains
`acc = true :: tail` if all consumed prefix bits were `true`, or `[false]` otherwise. -/
def progStripTrues : OracleProg :=
  .iter .inputX (.cons true .inputIdx)
    (.ite (.headBit (.var 0))
      (.ite (.isNil (.tail (.var 0)))
        (.constWord [false])
        (.ite (.headBit (.tail (.var 0)))
          (.cons true (.tail (.tail (.var 0))))
          (.constWord [false])))
      (.constWord [false]))

-- Step specification for `progStripTrues`.
private theorem evalIter_progStripTrues (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) :
    ∀ (k : Nat) (ok : Bool) (cur : Word) (fuel : Nat),
      (ok = false → cur = []) →
      15 * k + 1 ≤ fuel →
      (evalIter (.ite (.headBit (.var 0))
        (.ite (.isNil (.tail (.var 0)))
          (.constWord [false])
          (.ite (.headBit (.tail (.var 0)))
            (.cons true (.tail (.tail (.var 0))))
            (.constWord [false])))
        (.constWord [false])) O x idx env hs k (ok :: cur) fuel).val =
      some (if ok ∧ cur.take k = List.replicate k true then true :: cur.drop k else [false]) := by
  intro k
  induction k with
  | zero =>
      intro ok cur fuel hcur _
      cases ok with
      | false => rw [hcur rfl]; simp [evalIter]
      | true => simp [evalIter]
  | succ k ih =>
      intro ok cur fuel _ hf
      have hstep :
          (eval (.ite (.headBit (.var 0))
            (.ite (.isNil (.tail (.var 0)))
              (.constWord [false])
              (.ite (.headBit (.tail (.var 0)))
                (.cons true (.tail (.tail (.var 0))))
                (.constWord [false])))
            (.constWord [false])) O x idx ((ok :: cur) :: env) hs 15).val =
          some (match ok, cur with
            | true, true :: rest => true :: rest
            | _, _ => [false]) := by
        cases ok with
        | false => simp [eval, UnOp.apply]
        | true =>
            cases cur with
            | nil => simp [eval, UnOp.apply]
            | cons b rest => cases b <;> simp [eval, UnOp.apply]
      have hm := eval_mono_fuel_le hstep (fuel' := fuel) (by omega)
      have hrem : 15 * k + 1 ≤
          (eval (.ite (.headBit (.var 0))
            (.ite (.isNil (.tail (.var 0)))
              (.constWord [false])
              (.ite (.headBit (.tail (.var 0)))
                (.cons true (.tail (.tail (.var 0))))
                (.constWord [false])))
            (.constWord [false])) O x idx ((ok :: cur) :: env) hs fuel).rem := by
        rw [hm.2.2]; omega
      simp only [evalIter, min_eval_rem_fuel]
      rw [hm.1]
      cases ok with
      | false =>
          dsimp only
          have h0 := ih false [] _ (fun _ => rfl) hrem
          simpa using h0
      | true =>
          cases cur with
          | nil =>
              dsimp only
              have h0 := ih false [] _ (fun _ => rfl) hrem
              simpa [List.replicate_succ] using h0
          | cons b rest =>
              cases b with
              | false =>
                  dsimp only
                  have h0 := ih false [] _ (fun _ => rfl) hrem
                  simpa [List.replicate_succ] using h0
              | true =>
                  dsimp only
                  have h1 := ih true rest _ (by intro h; cases h) hrem
                  simpa [List.replicate_succ] using h1

/-- Exact evaluation of `progStripTrues`: returns `true :: idx.drop x.length` if `idx` starts with
`x.length` `true` bits, and `[false]` otherwise, in `15 * x.length + 6` steps. -/
theorem eval_progStripTrues (O : Oracle) (x idx : Word) (env : List Word)
    (hs : List HandlerFrame) {fuel : Nat} (hf : 15 * x.length + 6 ≤ fuel) :
    (eval progStripTrues O x idx env hs fuel).val =
      some (if idx.take x.length = List.replicate x.length true
        then true :: idx.drop x.length else [false]) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 5 := ⟨fuel - 5, by omega⟩
  simp only [progStripTrues, eval, OracleProg.cons]
  have hm1 : min (f + 3) (f + 4) = f + 3 := by omega
  have hm2 : min (f + 1) (f + 4) = f + 1 := by omega
  rw [hm1]; simp only [eval]; rw [hm2]
  have hiter := evalIter_progStripTrues O x idx env hs x.length true idx (f + 1)
    (by intro h; cases h) (by omega)
  simpa [UnOp.apply] using hiter

/-- Syntactic finite-table lookup program matching `tableLookup baseBit T`. -/
def progTableLookup (baseBit : Bool) : List (Word × Bool) → OracleProg
  | [] => .constWord [baseBit]
  | (k, b) :: rest =>
      .ite (.eqWord .inputIdx (.constWord k)) (.constWord [b]) (progTableLookup baseBit rest)

/-- Maximum key length in a finite oracle table. -/
def maxTableKeyLen : List (Word × Bool) → Nat
  | [] => 0
  | (k, _) :: rest => max k.length (maxTableKeyLen rest)

/-- Exact evaluation of `progTableLookup` in linear fuel `T.length * (q.length + maxTableKeyLen T + 8) + 4`. -/
theorem eval_progTableLookup (baseBit : Bool) (T : List (Word × Bool)) (O : Oracle)
    (x q : Word) (env : List Word) (hs : List HandlerFrame) {fuel : Nat}
    (hf : T.length * (q.length + maxTableKeyLen T + 8) + 4 ≤ fuel) :
    (eval (progTableLookup baseBit T) O x q env hs fuel).val =
      some [tableLookup baseBit T q] := by
  induction T generalizing fuel with
  | nil =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
      simp [progTableLookup, tableLookup, eval]
  | cons kv rest ih =>
      rcases kv with ⟨k, b⟩
      simp only [List.length_cons, maxTableKeyLen] at hf
      have hmax1 : k.length ≤ max k.length (maxTableKeyLen rest) := le_max_left _ _
      have hmax2 : maxTableKeyLen rest ≤ max k.length (maxTableKeyLen rest) := le_max_right _ _
      have hmul : rest.length * (q.length + maxTableKeyLen rest + 8) ≤
          rest.length * (q.length + max k.length (maxTableKeyLen rest) + 8) :=
        Nat.mul_le_mul_left _ (by omega)
      have hdist : (rest.length + 1) * (q.length + max k.length (maxTableKeyLen rest) + 8) =
          rest.length * (q.length + max k.length (maxTableKeyLen rest) + 8) +
            (q.length + max k.length (maxTableKeyLen rest) + 8) := Nat.succ_mul _ _
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      simp only [progTableLookup, eval, min_eval_rem_fuel]
      have heq : (eval (.eqWord .inputIdx (.constWord k)) O x q env hs
          (q.length + k.length + 5)).val = some [decide (q = k)] := by
        simp only [OracleProg.eqWord, eval]
        have hm1 : min (q.length + k.length + 3) (q.length + k.length + 4) =
            q.length + k.length + 3 := by omega
        rw [hm1]
        have hlt : k.length ≤ q.length + k.length + 2 := by omega
        simp only [eval, hlt, ite_true]
        have hlt2 : q.length ≤ q.length + k.length + 2 - k.length := by omega
        simp [hlt2, BinOp.apply]
      have hm := eval_mono_fuel_le heq (fuel' := f) (by omega)
      rw [hm.1]
      have hrem : rest.length * (q.length + maxTableKeyLen rest + 8) + 4 ≤
          (eval (.eqWord .inputIdx (.constWord k)) O x q env hs f).rem := by
        rw [hm.2.2]; omega
      simp only [List.head?_cons, Option.getD_some, tableLookup]
      by_cases hqk : q = k
      · subst hqk
        simp only [decide_true, ite_true]
        obtain ⟨r, hr⟩ : ∃ r, (eval (.eqWord .inputIdx (.constWord q)) O x q env hs f).rem = r + 3 :=
          ⟨(eval (.eqWord .inputIdx (.constWord q)) O x q env hs f).rem - 3, by omega⟩
        rw [hr]; simp [eval]
      · simp only [hqk, decide_false, Bool.false_eq_true, ite_false]
        exact ih hrem

/-- Syntactic oracle handler simulating `patchOracle baseBit T |x| w` against external oracle
`wordOracle |x| w`: checks whether `inputIdx` is `blockQuery |x| idx` with `|idx| = |x|`, querying
the external oracle on `idx` if so and otherwise falling back to `progTableLookup baseBit T`. -/
def progPatchHandler (baseBit : Bool) (T : List (Word × Bool)) : OracleProg :=
  .letIn progStripTrues
    (.ite (.headBit (.var 0))
      (.ite (.isNil (.tail (.var 0)))
        (progTableLookup baseBit T)
        (.ite (.headBit (.tail (.var 0)))
          (progTableLookup baseBit T)
          (.ite (progEqLen (.tail (.tail (.var 0))) .inputX)
            (.query (.tail (.tail (.var 0))))
            (progTableLookup baseBit T))))
      (progTableLookup baseBit T))

-- Helper relating `q.take m = replicate m true ∧ q.drop m = false :: idx` to `blockOfQuery q`.
private theorem take_drop_iff_blockQuery (m : Nat) (q : Word) :
    (q.take m = List.replicate m true ∧ ∃ idx, q.drop m = false :: idx) ↔
      ∃ idx, q = blockQuery m idx := by
  constructor
  · rintro ⟨htake, idx, hdrop⟩
    refine ⟨idx, ?_⟩
    have := List.take_append_drop m q
    rw [htake, hdrop] at this
    simpa [blockQuery] using this.symm
  · rintro ⟨idx, rfl⟩
    refine ⟨?_, idx, ?_⟩
    · simp [blockQuery]
    · simp [blockQuery]

/-- Exact evaluation of `progPatchHandler baseBit T` against `wordOracle m w` on `(unaryWord m, q)`:
returns `[patchOracle baseBit T m w q]` in linear time in `m + q.length`. -/
theorem eval_progPatchHandler (baseBit : Bool) (T : List (Word × Bool)) (m : Nat) (w q : Word)
    (env : List Word) {fuel : Nat}
    (hf : 18 * m + (T.length + 4) * (q.length + maxTableKeyLen T + 8) + 40 ≤ fuel) :
    (eval (progPatchHandler baseBit T) (wordOracle m w) (unaryWord m) q env [] fuel).val =
      some [patchOracle baseBit T m w q] := by
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, by omega⟩
  simp only [progPatchHandler, eval, min_eval_rem_fuel]
  have hst := eval_progStripTrues (wordOracle m w) (unaryWord m) q env []
    (fuel := 15 * m + 6) (by simp only [unaryWord_length]; omega)
  have hmst := eval_mono_fuel_le hst (fuel' := f0) (by omega)
  rw [hmst.1]
  have hrem0 : 3 * m + (T.length + 4) * (q.length + maxTableKeyLen T + 8) + 33 ≤
      (eval progStripTrues (wordOracle m w) (unaryWord m) q env [] f0).rem := by
    rw [hmst.2.2]; omega
  set s := if q.take (unaryWord m).length = List.replicate (unaryWord m).length true
    then true :: q.drop (unaryWord m).length else [false]
  set r0 := (eval progStripTrues (wordOracle m w) (unaryWord m) q env [] f0).rem
  have htlen : T.length * (q.length + maxTableKeyLen T + 8) + 4 * q.length + 32 ≤
      (T.length + 4) * (q.length + maxTableKeyLen T + 8) := by
    nlinarith
  by_cases htake : q.take m = List.replicate m true
  · have hs : s = true :: q.drop m := by simp [s, unaryWord_length, htake]
    rw [hs]
    obtain ⟨r1, hr1⟩ : ∃ r1, r0 = r1 + 3 := ⟨r0 - 3, by omega⟩
    rw [hr1]
    simp only [eval, OracleProg.headBit, Option.map_some, UnOp.apply, List.getD_cons_zero,
      List.head?_cons, Option.getD_some, ite_true]
    have hm1 : min r1 (r1 + 2) = r1 := by omega
    rw [hm1]
    cases hdrop : q.drop m with
    | nil =>
        have hother : patchOracle baseBit T m w q = tableLookup baseBit T q := by
          apply patchOracle_other
          intro idx _ hq
          have := (take_drop_iff_blockQuery m q).mpr ⟨idx, hq⟩
          rcases this.2 with ⟨idx', hidx'⟩
          rw [hdrop] at hidx'; cases hidx'
        rw [hother]
        obtain ⟨r2, hr2⟩ : ∃ r2, r1 = r2 + 4 := ⟨r1 - 4, by omega⟩
        rw [hr2]
        simp only [eval, OracleProg.isNil, OracleProg.tail, Option.map_some, UnOp.apply,
          List.getD_cons_zero, List.tail_cons, List.isEmpty_nil, List.head?_cons, Option.getD_some,
          ite_true]
        have hm2 : min r2 (r2 + 3) = r2 := by omega
        rw [hm2]
        exact eval_progTableLookup baseBit T _ _ _ _ _ (by omega)
    | cons b tail =>
        cases b with
        | true =>
            have hother : patchOracle baseBit T m w q = tableLookup baseBit T q := by
              apply patchOracle_other
              intro idx _ hq
              have := (take_drop_iff_blockQuery m q).mpr ⟨idx, hq⟩
              rcases this.2 with ⟨idx', hidx'⟩
              rw [hdrop] at hidx'; cases hidx'
            rw [hother]
            obtain ⟨r2, hr2⟩ : ∃ r2, r1 = r2 + 8 := ⟨r1 - 8, by omega⟩
            rw [hr2]
            simp only [eval, OracleProg.isNil, OracleProg.tail, Option.map_some,
              UnOp.apply, List.getD_cons_zero, List.tail_cons, List.isEmpty_cons, List.head?_cons,
              Option.getD_some, Bool.false_eq_true, ite_false]
            have hm2 : min (r2 + 4) (r2 + 7) = r2 + 4 := by omega
            have hm3 : min r2 (r2 + 3) = r2 := by omega
            rw [hm2]; simp only [eval, Option.map_some,
              UnOp.apply, List.getD_cons_zero, List.tail_cons, List.head?_cons, Option.getD_some,
              ite_true]
            rw [hm3]
            exact eval_progTableLookup baseBit T _ _ _ _ _ (by omega)
        | false =>
            have hqeq : q = blockQuery m tail := by
              have := List.take_append_drop m q
              rw [htake, hdrop] at this
              simpa [blockQuery] using this.symm
            have htailLe : tail.length ≤ q.length := by rw [hqeq]; simp
            obtain ⟨r2, hr2⟩ : ∃ r2, r1 = r2 + 8 := ⟨r1 - 8, by omega⟩
            rw [hr2]
            simp only [eval, OracleProg.isNil, OracleProg.tail, Option.map_some,
              UnOp.apply, List.getD_cons_zero, List.tail_cons, List.isEmpty_cons, List.head?_cons,
              Option.getD_some, Bool.false_eq_true, ite_false]
            have hm2 : min (r2 + 4) (r2 + 7) = r2 + 4 := by omega
            have hm3 : min r2 (r2 + 3) = r2 := by omega
            rw [hm2]; simp only [eval, Option.map_some,
              UnOp.apply, List.getD_cons_zero, List.tail_cons, List.head?_cons, Option.getD_some,
              Bool.false_eq_true, ite_false]
            rw [hm3]
            obtain ⟨r3, hr3⟩ : ∃ r3, r2 = r3 + 1 := ⟨r2 - 1, by omega⟩
            rw [hr3]
            simp only [eval, min_eval_rem_fuel]
            have ht1 : (eval (.tail (.tail (.var 0))) (wordOracle m w) (unaryWord m) q
                ((true :: false :: tail) :: env) [] 3).val = some tail := by
              simp [OracleProg.tail, eval, UnOp.apply]
            have ht2 : (eval .inputX (wordOracle m w) (unaryWord m) q
                ((true :: false :: tail) :: env) [] 1).val = some (unaryWord m) := by
              simp [eval]
            have heql := eval_progEqLen ht1 ht2 (fuel := 3 * tail.length + 2 * m + 19)
              (by simp only [unaryWord_length]; omega)
            have hmeq := eval_mono_fuel_le heql (fuel' := r3) (by omega)
            rw [hmeq.1]
            have hrem3 : T.length * (q.length + maxTableKeyLen T + 8) + 4 ≤
                (eval (progEqLen (.tail (.tail (.var 0))) .inputX) (wordOracle m w) (unaryWord m) q
                  ((true :: false :: tail) :: env) [] r3).rem := by
              rw [hmeq.2.2]; omega
            simp only [unaryWord_length, List.head?_cons, Option.getD_some]
            by_cases hlen : tail.length = m
            · simp only [hlen, decide_true, ite_true]
              rw [hqeq, patchOracle_blockQuery_self _ _ _ _ _ hlen]
              have hr4' : (eval (progEqLen (.tail (.tail (.var 0))) .inputX)
                  (wordOracle m w) (unaryWord m) (blockQuery m tail)
                  ((true :: false :: tail) :: env) [] r3).rem =
                  ((eval (progEqLen (.tail (.tail (.var 0))) .inputX)
                    (wordOracle m w) (unaryWord m) (blockQuery m tail)
                    ((true :: false :: tail) :: env) [] r3).rem - 4) + 4 := by
                rw [← hqeq]; omega
              rw [hr4']
              simp [OracleProg.tail, eval, UnOp.apply]
            · simp only [hlen, decide_false, Bool.false_eq_true, ite_false]
              have hother : patchOracle baseBit T m w q = tableLookup baseBit T q := by
                apply patchOracle_other
                intro idx hidx hq2
                rw [hqeq] at hq2
                rcases blockQuery_injective hq2 with ⟨_, rfl⟩
                exact hlen hidx
              rw [hother]
              exact eval_progTableLookup baseBit T _ _ _ _ _ hrem3
  · have hs : s = [false] := by simp [s, unaryWord_length, htake]
    rw [hs]
    have hother : patchOracle baseBit T m w q = tableLookup baseBit T q := by
      apply patchOracle_other
      intro idx _ hq
      exact htake ((take_drop_iff_blockQuery m q).mpr ⟨idx, hq⟩).1
    rw [hother]
    obtain ⟨r1, hr1⟩ : ∃ r1, r0 = r1 + 3 := ⟨r0 - 3, by omega⟩
    rw [hr1]
    simp only [eval, OracleProg.headBit, Option.map_some, UnOp.apply, List.getD_cons_zero,
      List.head?_cons, Option.getD_some, Bool.false_eq_true, ite_false]
    have hm1 : min r1 (r1 + 2) = r1 := by omega
    rw [hm1]
    exact eval_progTableLookup baseBit T _ _ _ _ _ (by omega)

/-- Syntactic simulation of a balanced leaf-tree machine `M` on `patchOracle baseBit T |x| w`
using `substOracle`. -/
def progSimPatched (M : LeafTreeOracleProg) (baseBit : Bool) (T : List (Word × Bool)) :
    OracleProg :=
  .substOracle M.prog (progPatchHandler baseBit T)

/-- Polynomial-time simulation theorem for `progSimPatched`: for every fixed `(M, baseBit, T)`,
there is a uniform polynomial `pSim` such that on every `m, w, j` (`|j| = M.depthExpr.eval m`),
whenever `M` halts on `(patchOracle baseBit T m w, unaryWord m)`, `progSimPatched` returns the exact
same output word as `M.prog` in `pSim.eval m` steps against `wordOracle m w`. -/
theorem exists_poly_progSimPatched (M : LeafTreeOracleProg) (baseBit : Bool)
    (T : List (Word × Bool)) :
    ∃ pSim : PolyBound, ∀ (m : Nat) (w j : Word),
      j.length = M.depthExpr.eval m →
      ∀ v : Word,
        (eval M.prog (patchOracle baseBit T m w) (unaryWord m) j [] []
          (M.timeBound.eval m)).val = some v →
        (eval (progSimPatched M baseBit T) (wordOracle m w) (unaryWord m) j [] []
          (pSim.eval m)).val = some v := by
  let pJ := M.depthExpr.polyUpperBound
  let pQ := ((PolyBound.id.add pJ).add M.timeBound).addConst 1
  let kT := T.length + 4
  let pH := ((PolyBound.id.scale 18).add
    ((pQ.addConst (maxTableKeyLen T + 8)).scale kT)).addConst 40
  let pSim := (M.timeBound.mul (pH.addConst 1)).addConst 1
  refine ⟨pSim, fun m w j hj v hv => ?_⟩
  have hjLe : j.length ≤ pJ.eval m := hj ▸ M.depthExpr.eval_le_polyUpperBound m
  have hid : PolyBound.id.eval m = m := by
    simp [PolyBound.id, PolyBound.eval]
  have hQ_ge : max m j.length + M.timeBound.eval m ≤ pQ.eval m := by
    have h1 := PolyBound.le_eval_add PolyBound.id pJ m
    have h2 := PolyBound.le_eval_add (PolyBound.id.add pJ) M.timeBound m
    simp only [pQ, PolyBound.eval_addConst, hid] at h1 h2 ⊢; omega
  have hH_ge : ∀ q : Word, q.length ≤ pQ.eval m →
      18 * m + kT * (q.length + maxTableKeyLen T + 8) + 40 ≤ pH.eval m := by
    intro q hq
    have h1 := PolyBound.le_eval_add (PolyBound.id.scale 18)
      ((pQ.addConst (maxTableKeyLen T + 8)).scale kT) m
    have hmul : kT * (q.length + maxTableKeyLen T + 8) ≤
        kT * (pQ.eval m + (maxTableKeyLen T + 8)) := Nat.mul_le_mul_left _ (by omega)
    simp only [pH, PolyBound.eval_addConst, PolyBound.eval_scale, hid] at h1 ⊢
    omega
  have hSim_ge : M.timeBound.eval m * (pH.eval m + 1) + 1 ≤ pSim.eval m := by
    have h1 := PolyBound.le_eval_mul M.timeBound (pH.addConst 1) m
    simp only [pSim, PolyBound.eval_addConst] at h1 ⊢; omega
  have hQBody : ∀ q ∈ (eval M.prog (patchOracle baseBit T m w) (unaryWord m) j [] []
      (M.timeBound.eval m)).queries, q.length ≤ pQ.eval m := by
    intro q hq
    have hlen := eval_queries_length_le_bound hq
    simp only [unaryWord_length] at hlen; omega
  have hHandler : ∀ q : Word, q.length ≤ pQ.eval m →
      ∃ vh, (eval (progPatchHandler baseBit T) (wordOracle m w) (unaryWord m) q [j] []
        (pH.eval m)).val = some vh ∧ vh.head?.getD false = patchOracle baseBit T m w q := by
    intro q hq
    refine ⟨[patchOracle baseBit T m w q],
      eval_progPatchHandler baseBit T m w q [j] (hH_ge q hq), rfl⟩
  exact eval_substOracle_eq hv hQBody hHandler hSim_ge

/-- All binary words of length `n` (`2 ^ n` elements, deduplicated). -/
def allWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- Exact length of `allWords n`: `2 ^ n`. -/
@[simp] theorem allWords_length (n : Nat) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allWords, ih, Nat.pow_succ]; omega

/-- Membership in `allWords n` is exact: `w ∈ allWords n ↔ w.length = n`. -/
theorem mem_allWords_iff (n : Nat) (w : Word) : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
      cases w <;> simp [allWords]
  | succ n ih =>
      cases w with
      | nil => simp [allWords]
      | cons b rest =>
          cases b <;> simp [allWords, ih]

/-- Every element of `allWords n` is distinct (`(allWords n).Nodup`). -/
theorem allWords_nodup (n : Nat) : (allWords n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
      simp only [allWords, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro a ha b hb hab
      rw [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      cases hab

/-- Syntactic helper reading indices `is` from `wordOracle d w` into a bit list. -/
def progReadWordAux (d : Nat) : List Nat → OracleProg
  | [] => .constWord []
  | i :: is =>
      .ite (.query (.constWord (natToBits d i)))
        (.cons true (progReadWordAux d is))
        (.cons false (progReadWordAux d is))

/-- Evaluation of `progReadWordAux d is` against `wordOracle d w` (with empty handler stack). -/
theorem eval_progReadWordAux (d : Nat) (is : List Nat) (w x idx : Word) (env : List Word)
    {fuel : Nat} (hf : is.length * (d + 6) + 2 ≤ fuel) :
    (eval (progReadWordAux d is) (wordOracle d w) x idx env [] fuel).val =
      some (is.map (fun i => wordOracle d w (natToBits d i))) := by
  induction is generalizing fuel with
  | nil =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      simp [progReadWordAux, eval]
  | cons i rest ih =>
      simp only [List.length_cons] at hf
      have hdist : (rest.length + 1) * (d + 6) = rest.length * (d + 6) + (d + 6) := Nat.succ_mul _ _
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      simp only [progReadWordAux, eval, min_eval_rem_fuel]
      have hq : (eval (.query (.constWord (natToBits d i))) (wordOracle d w) x idx env []
          (d + 3)).val = some [wordOracle d w (natToBits d i)] := by
        simp [eval]
      have hmq := eval_mono_fuel_le hq (fuel' := f) (by omega)
      rw [hmq.1]
      have hrem : rest.length * (d + 6) + 3 ≤
          (eval (.query (.constWord (natToBits d i))) (wordOracle d w) x idx env [] f).rem := by
        rw [hmq.2.2]; omega
      simp only [List.head?_cons, Option.getD_some]
      cases hbit : wordOracle d w (natToBits d i) with
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          obtain ⟨r, hr⟩ : ∃ r, (eval (.query (.constWord (natToBits d i)))
              (wordOracle d w) x idx env [] f).rem = r + 1 :=
            ⟨(eval (.query (.constWord (natToBits d i)))
              (wordOracle d w) x idx env [] f).rem - 1, by omega⟩
          rw [hr]
          simp only [OracleProg.cons, eval]
          rw [ih (by omega)]
          simp [UnOp.apply, hbit]
      | true =>
          simp only [ite_true]
          obtain ⟨r, hr⟩ : ∃ r, (eval (.query (.constWord (natToBits d i)))
              (wordOracle d w) x idx env [] f).rem = r + 1 :=
            ⟨(eval (.query (.constWord (natToBits d i)))
              (wordOracle d w) x idx env [] f).rem - 1, by omega⟩
          rw [hr]
          simp only [OracleProg.cons, eval]
          rw [ih (by omega)]
          simp [UnOp.apply, hbit]

/-- Syntactic program reading the entire `2 ^ d`-bit word `w` from `wordOracle d w` (used only at
finitely many fixed small depths `d < m₀`). -/
def progReadWord (d : Nat) : OracleProg :=
  progReadWordAux d (List.range (2 ^ d))

/-- Exact evaluation of `progReadWord d` on any `w` of length `2 ^ d`. -/
theorem eval_progReadWord (d : Nat) (w x idx : Word) (env : List Word)
    (hw : w.length = 2 ^ d) {fuel : Nat} (hf : 2 ^ d * (d + 6) + 2 ≤ fuel) :
    (eval (progReadWord d) (wordOracle d w) x idx env [] fuel).val = some w := by
  have h1 := eval_progReadWordAux d (List.range (2 ^ d)) w x idx env
    (by simpa [List.length_range] using hf)
  rw [progReadWord, h1]
  congr 1
  apply List.ext_getElem
  · simp [hw]
  · intro i h1' h2'
    have hi : i < 2 ^ d := by simpa [hw] using h2'
    simp only [List.getElem_map, List.getElem_range]
    exact wordOracle_natToBits hi h2'

/-- Syntactic membership test checking whether `var 0` belongs to a fixed finite list `ws : List Word`. -/
def progMemWordList : List Word → OracleProg
  | [] => .constWord [false]
  | u :: rest => .ite (.eqWord (.var 0) (.constWord u)) (.constWord [true]) (progMemWordList rest)

/-- Exact evaluation of `progMemWordList ws` on `var 0 = v`. -/
theorem eval_progMemWordList (ws : List Word) (O : Oracle) (x idx v : Word) (env : List Word)
    (hs : List HandlerFrame) {fuel : Nat}
    (hf : ws.length * (v.length + maxWordLen ws + 8) + 4 ≤ fuel) :
    (eval (progMemWordList ws) O x idx (v :: env) hs fuel).val = some [decide (v ∈ ws)] := by
  induction ws generalizing fuel with
  | nil =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
      simp [progMemWordList, eval]
  | cons u rest ih =>
      simp only [List.length_cons, maxWordLen] at hf
      have hmax1 : u.length ≤ max u.length (maxWordLen rest) := le_max_left _ _
      have hmax2 : maxWordLen rest ≤ max u.length (maxWordLen rest) := le_max_right _ _
      have hmul : rest.length * (v.length + maxWordLen rest + 8) ≤
          rest.length * (v.length + max u.length (maxWordLen rest) + 8) :=
        Nat.mul_le_mul_left _ (by omega)
      have hdist : (rest.length + 1) * (v.length + max u.length (maxWordLen rest) + 8) =
          rest.length * (v.length + max u.length (maxWordLen rest) + 8) +
            (v.length + max u.length (maxWordLen rest) + 8) := Nat.succ_mul _ _
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      simp only [progMemWordList, eval, min_eval_rem_fuel]
      have heq : (eval (.eqWord (.var 0) (.constWord u)) O x idx (v :: env) hs
          (v.length + u.length + 5)).val = some [decide (v = u)] := by
        simp only [OracleProg.eqWord, eval, List.getD_cons_zero]
        have hm1 : min (v.length + u.length + 3) (v.length + u.length + 4) =
            v.length + u.length + 3 := by omega
        rw [hm1]
        have hlt1 : u.length ≤ v.length + u.length + 2 := by omega
        simp only [eval, hlt1, ite_true]
        have hlt2 : v.length ≤ v.length + u.length + 2 - u.length := by omega
        simp [hlt2, BinOp.apply]
      have hm := eval_mono_fuel_le heq (fuel' := f) (by omega)
      rw [hm.1]
      have hrem : rest.length * (v.length + maxWordLen rest + 8) + 4 ≤
          (eval (.eqWord (.var 0) (.constWord u)) O x idx (v :: env) hs f).rem := by
        rw [hm.2.2]; omega
      simp only [List.head?_cons, Option.getD_some]
      by_cases hvu : v = u
      · subst hvu
        simp only [decide_true, ite_true, List.mem_cons, true_or]
        obtain ⟨r, hr⟩ : ∃ r, (eval (.eqWord (.var 0) (.constWord v)) O x idx (v :: env) hs f).rem =
            r + 3 := ⟨(eval (.eqWord (.var 0) (.constWord v)) O x idx (v :: env) hs f).rem - 3, by omega⟩
        rw [hr]; simp [eval]
      · simp only [hvu, decide_false, Bool.false_eq_true, ite_false, List.mem_cons, false_or]
        exact ih hrem

/-- Syntactic lookup of bit `y[bitsToNat inputIdx]` for a fixed `2 ^ d₀`-bit word `y`. -/
def progLookupConstBit (d₀ : Nat) (y : Word) : OracleProg :=
  progTableLookup false
    ((List.range (2 ^ d₀)).map (fun i => (natToBits d₀ i, y[i]?.getD false)))

/-- Exact evaluation of `progLookupConstBit d₀ y` on any index `j` of length `d₀`. -/
theorem eval_progLookupConstBit (d₀ : Nat) (y : Word) (O : Oracle) (x j : Word) (env : List Word)
    (hs : List HandlerFrame) (hj : j.length = d₀) (hy : y.length = 2 ^ d₀) {fuel : Nat}
    (hf : 2 ^ d₀ * (d₀ + d₀ + 8) + 4 ≤ fuel) :
    (eval (progLookupConstBit d₀ y) O x j env hs fuel).val =
      some [y[bitsToNat j]'(by rw [hy, ← hj]; exact bitsToNat_lt j)] := by
  let tbl := (List.range (2 ^ d₀)).map (fun i => (natToBits d₀ i, y[i]?.getD false))
  have hmax : maxTableKeyLen tbl ≤ d₀ := by
    have haux : ∀ is : List Nat, maxTableKeyLen (is.map (fun i => (natToBits d₀ i, y[i]?.getD false))) ≤ d₀ := by
      intro is; induction is with
      | nil => simp [maxTableKeyLen]
      | cons i rest ih => simp [maxTableKeyLen, natToBits_length]; omega
    exact haux (List.range (2 ^ d₀))
  have hlen : tbl.length = 2 ^ d₀ := by simp [tbl]
  have hmul : tbl.length * (j.length + maxTableKeyLen tbl + 8) ≤ 2 ^ d₀ * (d₀ + d₀ + 8) := by
    rw [hlen, hj]; exact Nat.mul_le_mul_left _ (by omega)
  have hev := eval_progTableLookup false tbl O x j env hs (fuel := fuel) (by omega)
  rw [progLookupConstBit, hev]
  congr 1; congr 1
  have hlt : bitsToNat j < 2 ^ d₀ := hj ▸ bitsToNat_lt j
  have hmem : ∀ is : List Nat, (∀ i ∈ is, i < 2 ^ d₀) → bitsToNat j ∈ is →
      tableLookup false (is.map (fun i => (natToBits d₀ i, y[i]?.getD false))) j =
        y[bitsToNat j]?.getD false := by
    intro is hbd hmem
    induction is with
    | nil => cases hmem
    | cons i rest ih =>
        simp only [List.mem_cons] at hmem
        simp only [List.map_cons, tableLookup]
        by_cases hji : j = natToBits d₀ i
        · subst hji
          have hi : i < 2 ^ d₀ := hbd i (List.mem_cons_self ..)
          simp [bitsToNat_natToBits hi]
        · simp only [hji, ite_false]
          rcases hmem with rfl | hrest
          · exact absurd (by rw [← hj, natToBits_bitsToNat]) hji
          · exact ih (fun k hk => hbd k (List.mem_cons_of_mem _ hk)) hrest
  have hval := hmem (List.range (2 ^ d₀)) (fun i hi => List.mem_range.mp hi)
    (List.mem_range.mpr hlt)
  rw [hval, List.getElem?_eq_getElem (by rw [hy]; exact hlt), Option.getD_some]

/-- Syntactic fixed-depth lookup branch for a single small depth `d`: reads `w` (`2 ^ d` bits),
tests `w ∈ yesWords`, and emits `y₁[j]` or `y₀[j]`. -/
def progSmallDepthBranch (d d₀ : Nat) (yesWords : List Word) (y₁ y₀ : Word) : OracleProg :=
  .letIn (progReadWord d)
    (.ite (progMemWordList yesWords) (progLookupConstBit d₀ y₁) (progLookupConstBit d₀ y₀))

/-- Prefix-patched program: handles every depth `d < m₀` by exact finite table lookup and delegates
all `d ≥ m₀` to `fallback`. -/
noncomputable def progPrefixPatch (A : LeafLangPair) (d₀ : Nat) (y₁ y₀ : Word)
    (fallback : OracleProg) : Nat → OracleProg
  | 0 => fallback
  | k + 1 =>
      let yesWords := (allWords (2 ^ k)).filter (fun w => by classical exact decide (A.yes w))
      .ite (progHasLenConst k) (progSmallDepthBranch k d₀ yesWords y₁ y₀)
        (progPrefixPatch A d₀ y₁ y₀ fallback k)

-- Evaluation of `progSmallDepthBranch` in constant fuel depending only on `(d, d₀, yesWords)`.
private theorem eval_progSmallDepthBranch (d d₀ : Nat) (yesWords : List Word) (y₁ y₀ w j : Word)
    (hw : w.length = 2 ^ d) (hj : j.length = d₀) (hy₁ : y₁.length = 2 ^ d₀)
    (hy₀ : y₀.length = 2 ^ d₀) :
    ∃ C : Nat, ∀ fuel : Nat, C ≤ fuel →
      (eval (progSmallDepthBranch d d₀ yesWords y₁ y₀) (wordOracle d w) (unaryWord d) j [] []
        fuel).val =
        some [if w ∈ yesWords
          then y₁[bitsToNat j]'(by rw [hy₁, ← hj]; exact bitsToNat_lt j)
          else y₀[bitsToNat j]'(by rw [hy₀, ← hj]; exact bitsToNat_lt j)] := by
  let C1 := 2 ^ d * (d + 6) + 2
  let C2 := yesWords.length * (2 ^ d + maxWordLen yesWords + 8) + 4
  let C3 := 2 ^ d₀ * (d₀ + d₀ + 8) + 4
  refine ⟨C1 + C2 + C3 + 4, fun fuel hf => ?_⟩
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, by omega⟩
  simp only [progSmallDepthBranch, eval, min_eval_rem_fuel]
  have hr := eval_progReadWord d w (unaryWord d) j [] hw (fuel := C1) (le_refl _)
  have hmr := eval_mono_fuel_le hr (fuel' := f0) (by omega)
  rw [hmr.1]
  have hrem0 : C2 + C3 + 3 ≤
      (eval (progReadWord d) (wordOracle d w) (unaryWord d) j [] [] f0).rem := by
    rw [hmr.2.2]; omega
  obtain ⟨f1, hf1⟩ : ∃ f1,
      (eval (progReadWord d) (wordOracle d w) (unaryWord d) j [] [] f0).rem = f1 + 1 :=
    ⟨(eval (progReadWord d) (wordOracle d w) (unaryWord d) j [] [] f0).rem - 1, by omega⟩
  rw [hf1]
  simp only [eval, min_eval_rem_fuel]
  have hmem := eval_progMemWordList yesWords (wordOracle d w) (unaryWord d) j w [] []
    (fuel := C2) (by dsimp only [C2]; rw [hw])
  have hmm := eval_mono_fuel_le hmem (fuel' := f1) (by omega)
  rw [hmm.1]
  have hrem1 : C3 ≤
      (eval (progMemWordList yesWords) (wordOracle d w) (unaryWord d) j [w] [] f1).rem := by
    rw [hmm.2.2]; omega
  simp only [List.head?_cons, Option.getD_some]
  by_cases hwin : w ∈ yesWords
  · simp only [hwin, decide_true, ite_true]
    exact eval_progLookupConstBit d₀ y₁ (wordOracle d w) (unaryWord d) j [w] [] hj hy₁ hrem1
  · simp only [hwin, decide_false, Bool.false_eq_true, ite_false]
    exact eval_progLookupConstBit d₀ y₀ (wordOracle d w) (unaryWord d) j [w] [] hj hy₀ hrem1

-- Uniform polynomial-time compilation of `progPrefixPatch`: handles `d < m₀` via `y₁`/`y₀` and
-- `d ≥ m₀` via `fallback` with polynomial clock `pFall`.
private theorem exists_poly_progPrefixPatch (A : LeafLangPair) (d₀ : Nat) (y₁ y₀ : Word)
    (hy₁ : y₁.length = 2 ^ d₀) (hy₀ : y₀.length = 2 ^ d₀)
    (fallback : OracleProg) (pFall : PolyBound) (m₀ : Nat) :
    ∃ pTot : PolyBound, ∀ (d : Nat) (w j : Word), w.length = 2 ^ d →
      (d < m₀ → ∀ hj : j.length = d₀,
        (eval (progPrefixPatch A d₀ y₁ y₀ fallback m₀) (wordOracle d w) (unaryWord d) j [] []
          (pTot.eval d)).val =
          some [by classical exact if A.yes w
            then y₁[bitsToNat j]'(by rw [hy₁, ← hj]; exact bitsToNat_lt j)
            else y₀[bitsToNat j]'(by rw [hy₀, ← hj]; exact bitsToNat_lt j)]) ∧
      (m₀ ≤ d → ∀ v : Word,
        (eval fallback (wordOracle d w) (unaryWord d) j [] [] (pFall.eval d)).val = some v →
        (eval (progPrefixPatch A d₀ y₁ y₀ fallback m₀) (wordOracle d w) (unaryWord d) j [] []
          (pTot.eval d)).val = some v) := by
  induction m₀ with
  | zero =>
      refine ⟨pFall, fun d w j _ => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ v hv => hv⟩⟩
  | succ k ih =>
      rcases ih with ⟨pPrev, hpPrev⟩
      let yesWords := (allWords (2 ^ k)).filter (fun w => by classical exact decide (A.yes w))
      have hC : ∃ C : Nat, ∀ (w j : Word), w.length = 2 ^ k → ∀ hj : j.length = d₀,
          (eval (progSmallDepthBranch k d₀ yesWords y₁ y₀) (wordOracle k w) (unaryWord k) j [] []
            C).val =
            some [if w ∈ yesWords
              then y₁[bitsToNat j]'(by rw [hy₁, ← hj]; exact bitsToNat_lt j)
              else y₀[bitsToNat j]'(by rw [hy₀, ← hj]; exact bitsToNat_lt j)] := by
        let C1 := 2 ^ k * (k + 6) + 2
        let C2 := yesWords.length * (2 ^ k + maxWordLen yesWords + 8) + 4
        let C3 := 2 ^ d₀ * (d₀ + d₀ + 8) + 4
        refine ⟨C1 + C2 + C3 + 4, fun w j hw hj => ?_⟩
        obtain ⟨f0, hf0⟩ : ∃ f0, C1 + C2 + C3 + 4 = f0 + 1 := ⟨C1 + C2 + C3 + 3, rfl⟩
        rw [hf0]
        simp only [progSmallDepthBranch, eval, min_eval_rem_fuel]
        have hr := eval_progReadWord k w (unaryWord k) j [] hw (fuel := C1) (le_refl _)
        have hmr := eval_mono_fuel_le hr (fuel' := f0) (by omega)
        rw [hmr.1]
        have hrem0 : C2 + C3 + 3 ≤
            (eval (progReadWord k) (wordOracle k w) (unaryWord k) j [] [] f0).rem := by
          rw [hmr.2.2]; omega
        obtain ⟨f1, hf1⟩ : ∃ f1,
            (eval (progReadWord k) (wordOracle k w) (unaryWord k) j [] [] f0).rem = f1 + 1 :=
          ⟨(eval (progReadWord k) (wordOracle k w) (unaryWord k) j [] [] f0).rem - 1, by omega⟩
        rw [hf1]
        simp only [eval, min_eval_rem_fuel]
        have hmem := eval_progMemWordList yesWords (wordOracle k w) (unaryWord k) j w [] []
          (fuel := C2) (by dsimp only [C2]; rw [hw])
        have hmm := eval_mono_fuel_le hmem (fuel' := f1) (by omega)
        rw [hmm.1]
        have hrem1 : C3 ≤
            (eval (progMemWordList yesWords) (wordOracle k w) (unaryWord k) j [w] [] f1).rem := by
          rw [hmm.2.2]; omega
        simp only [List.head?_cons, Option.getD_some]
        by_cases hwin : w ∈ yesWords
        · simp only [hwin, decide_true, ite_true]
          exact eval_progLookupConstBit d₀ y₁ (wordOracle k w) (unaryWord k) j [w] [] hj hy₁ hrem1
        · simp only [hwin, decide_false, Bool.false_eq_true, ite_false]
          exact eval_progLookupConstBit d₀ y₀ (wordOracle k w) (unaryWord k) j [w] [] hj hy₀ hrem1
      rcases hC with ⟨Cbr, hCbr⟩
      let pTot := (pPrev.add (PolyBound.id.scale 3)).addConst (3 * k + 20 + Cbr)
      refine ⟨pTot, fun d w j hw => ?_⟩
      have hid : PolyBound.id.eval d = d := by simp [PolyBound.id, PolyBound.eval]
      have htot_ge : (3 * d + 3 * k + 18) + max Cbr (pPrev.eval d) + 1 ≤ pTot.eval d := by
        have h1 := PolyBound.le_eval_add pPrev (PolyBound.id.scale 3) d
        simp only [pTot, PolyBound.eval_addConst, PolyBound.eval_scale, hid] at h1 ⊢; omega
      have hhl := eval_progHasLenConst k (wordOracle d w) (unaryWord d) j [] []
        (fuel := 3 * d + 3 * k + 18) (by simp only [unaryWord_length]; omega)
      obtain ⟨f0, hf0⟩ : ∃ f0, pTot.eval d = f0 + 1 := ⟨pTot.eval d - 1, by omega⟩
      have hmhl := eval_mono_fuel_le hhl (fuel' := f0) (by omega)
      have hrem0 : max Cbr (pPrev.eval d) ≤
          (eval (progHasLenConst k) (wordOracle d w) (unaryWord d) j [] [] f0).rem := by
        rw [hmhl.2.2]; omega
      constructor
      · intro hd hj
        rw [hf0]
        simp only [progPrefixPatch, eval, min_eval_rem_fuel]
        rw [hmhl.1]
        simp only [unaryWord_length, List.head?_cons, Option.getD_some]
        by_cases hdk : d = k
        · subst hdk
          simp only [decide_true, ite_true]
          have hbr := hCbr w j hw hj
          have hmbr := eval_mono_fuel_le hbr
            (fuel' := (eval (progHasLenConst d) (wordOracle d w) (unaryWord d) j [] [] f0).rem)
            (by omega)
          rw [hmbr.1]
          have hmem_iff : w ∈ yesWords ↔ A.yes w := by
            simp only [yesWords, List.mem_filter, mem_allWords_iff, hw, true_and, decide_eq_true_eq]
          by_cases hAy : A.yes w
          · have : w ∈ yesWords := hmem_iff.mpr hAy
            simp [hAy, this]
          · have : w ∉ yesWords := fun hm => hAy (hmem_iff.mp hm)
            simp [hAy, this]
        · simp only [hdk, decide_false, Bool.false_eq_true, ite_false]
          have hlt : d < k := by omega
          have hprev := (hpPrev d w j hw).1 hlt hj
          exact (eval_mono_fuel_le hprev
            (fuel' := (eval (progHasLenConst k) (wordOracle d w) (unaryWord d) j [] [] f0).rem)
            (by omega)).1
      · intro hd v hv
        rw [hf0]
        simp only [progPrefixPatch, eval, min_eval_rem_fuel]
        rw [hmhl.1]
        simp only [unaryWord_length, List.head?_cons, Option.getD_some]
        have hne : d ≠ k := by omega
        simp only [hne, decide_false, Bool.false_eq_true, ite_false]
        have hprev := (hpPrev d w j hw).2 (by omega) v hv
        exact (eval_mono_fuel_le hprev
          (fuel' := (eval (progHasLenConst k) (wordOracle d w) (unaryWord d) j [] [] f0).rem)
          (by omega)).1

/-! ## Section 3: Counterexample Extraction and Finite-Extension Diagonalization -/

/-- **Stage Counterexample Lemma:** If `¬ PltRedPromise A B` and `B` is balanced-nontrivial, then
for ANY balanced leaf-tree machine `M`, default bit `baseBit`, finite oracle table `T`, and block
threshold `m₀`, there exists a block `m ≥ m₀` and a valid promise string `w` (`|w| = 2 ^ m`,
`A.yes w ∨ A.no w`) on which `M` fails to compute `A` via `B` against `patchOracle baseBit T m w`
on input `unaryWord m`. -/
theorem exists_stage_counterexample {A B : LeafLangPair} (hB : B.NontrivialBalanced)
    (hnot : ¬ PltRedPromise A B) (M : LeafTreeOracleProg) (baseBit : Bool)
    (T : List (Word × Bool)) (m₀ : Nat) :
    ∃ (m : Nat) (w : Word),
      m₀ ≤ m ∧ w.length = 2 ^ m ∧ (A.yes w ∨ A.no w) ∧
      ¬ (M.HaltsOn (patchOracle baseBit T m w) (unaryWord m) ∧
         (A.yes w → B.yes (M.leafString (patchOracle baseBit T m w) (unaryWord m))) ∧
         (A.no w → B.no (M.leafString (patchOracle baseBit T m w) (unaryWord m)))) := by
  by_contra hall
  push Not at hall
  rcases hB with ⟨d₀, y₁, y₀, hy₁, hy₀, hBy₁, hBy₀⟩
  obtain ⟨pSim, hpSim⟩ := exists_poly_progSimPatched M baseBit T
  obtain ⟨pTot, hpTot⟩ := exists_poly_progPrefixPatch A d₀ y₁ y₀ hy₁ hy₀
    (progSimPatched M baseBit T) pSim m₀
  let R : PltReduction :=
    { prog := progPrefixPatch A d₀ y₁ y₀ (progSimPatched M baseBit T) m₀
      outDepth := .patch (List.replicate m₀ d₀) M.depthExpr
      timeBound := pTot }
  apply hnot
  refine ⟨R, fun d w hw hprom => ?_⟩
  by_cases hdm : d < m₀
  · have hout : R.outDepth.eval d = d₀ := by
      simp [R, DepthExpr.eval, hdm]
    have hbit : ∀ j : Word, ∀ hj : j.length = d₀,
        (eval R.prog (wordOracle d w) (unaryWord d) j [] [] (R.timeBound.eval d)).val =
          some [by classical exact if A.yes w
            then y₁[bitsToNat j]'(by rw [hy₁, ← hj]; exact bitsToNat_lt j)
            else y₀[bitsToNat j]'(by rw [hy₀, ← hj]; exact bitsToNat_lt j)] :=
      fun j hj => (hpTot d w j hw).1 hdm hj
    have hH : R.HaltsOn d w := by
      intro j hj
      rw [hout] at hj
      simp [hbit j hj]
    have heval : R.evalWord d w = by classical exact if A.yes w then y₁ else y₀ := by
      apply List.ext_getElem
      · by_cases hAy : A.yes w <;> simp [hout, hy₁, hy₀, hAy]
      · intro i h1 h2
        have hi : i < 2 ^ d₀ := by simpa [hout] using h1
        rw [R.evalWord_getElem d w (by simpa [hout] using hi)]
        simp only [PltReduction.evalBit, hout]
        rw [hbit (natToBits d₀ i) (natToBits_length _ _)]
        simp only [Option.getD_some, List.head?_cons, bitsToNat_natToBits hi]
        by_cases hAy : A.yes w <;> simp [hAy]
    refine ⟨hH, fun hAy => ?_, fun hAn => ?_⟩
    · rw [heval]; simp [hAy, hBy₁]
    · have hnotAy : ¬ A.yes w := fun h => A.disjoint w ⟨h, hAn⟩
      rw [heval]; simp [hnotAy, hBy₀]
  · have hge : m₀ ≤ d := Nat.le_of_not_lt hdm
    have hout : R.outDepth.eval d = M.depthExpr.eval d := by
      have hnone : (List.replicate m₀ d₀)[d]? = none :=
        List.getElem?_eq_none (by simp only [List.length_replicate]; omega)
      simp [R, DepthExpr.eval, hnone]
    rcases hall d w hge hw hprom with ⟨hMH, hMy, hMn⟩
    have hbit : ∀ j : Word, j.length = M.depthExpr.eval d →
        ∃ v, (eval R.prog (wordOracle d w) (unaryWord d) j [] [] (R.timeBound.eval d)).val =
          some v ∧ v.head?.getD false = M.leafBit (patchOracle baseBit T d w) (unaryWord d) j := by
      intro j hj
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hMH j (by simpa [unaryWord_length] using hj))
      have hv' : (eval M.prog (patchOracle baseBit T d w) (unaryWord d) j [] []
          (M.timeBound.eval d)).val = some v := by simpa [unaryWord_length] using hv
      have hsim := hpSim d w j hj v hv'
      have htot := (hpTot d w j hw).2 hge v hsim
      refine ⟨v, htot, ?_⟩
      simp [LeafTreeOracleProg.leafBit, unaryWord_length, hv']
    have hH : R.HaltsOn d w := by
      intro j hj
      rw [hout] at hj
      obtain ⟨v, hv, _⟩ := hbit j hj
      simp [hv]
    have heval : R.evalWord d w = M.leafString (patchOracle baseBit T d w) (unaryWord d) := by
      apply List.ext_getElem
      · simp [hout, unaryWord_length]
      · intro i h1 h2
        have hi : i < 2 ^ (M.depthExpr.eval d) := by simpa [hout] using h1
        rw [R.evalWord_getElem d w (by simpa [hout] using hi),
          M.leafString_getElem (patchOracle baseBit T d w) (unaryWord d)
            (by simpa [unaryWord_length] using hi)]
        obtain ⟨v, hv, hvb⟩ := hbit (natToBits (M.depthExpr.eval d) i) (natToBits_length _ _)
        simp only [PltReduction.evalBit, hout, unaryWord_length] at hv ⊢
        rw [hv]
        exact hvb
    exact ⟨hH, fun hAy => heval ▸ hMy hAy, fun hAn => heval ▸ hMn hAn⟩

/-- State of the `ω`-stage finite-extension diagonalization: a finite table of frozen oracle bits
and a strict upper bound `nextBlock` above all block indices touched so far. -/
structure DiagState where
  table : List (Word × Bool) -- Chronological frozen oracle query/bit pairs.
  nextBlock : Nat -- All valid block queries in `table` have block index `< nextBlock`.

/-- Maximum block index + 1 among all valid block queries in a list of words. -/
def maxBlockPlusOne : List Word → Nat
  | [] => 0
  | q :: rest =>
      let tailMax := maxBlockPlusOne rest
      match blockOfQuery q with
      | some (m, idx) => if idx.length = m then max (m + 1) tailMax else tailMax
      | none => tailMax

/-- Every valid block query `blockQuery m idx` (`|idx| = m`) in `qs` has `m < maxBlockPlusOne qs`. -/
theorem lt_maxBlockPlusOne_of_mem {qs : List Word} {m : Nat} {idx : Word}
    (hmem : blockQuery m idx ∈ qs) (hidx : idx.length = m) :
    m < maxBlockPlusOne qs := by
  induction qs with
  | nil => cases hmem
  | cons q rest ih =>
      simp only [List.mem_cons] at hmem
      simp only [maxBlockPlusOne]
      rcases hmem with rfl | hrest
      · simp [hidx]
      · have hr := ih hrest
        cases blockOfQuery q with
        | none => exact hr
        | some p => rcases p with ⟨m', idx'⟩; dsimp only; split_ifs <;> omega

/-- All valid block queries in a finite table have block index strictly below `bound`. -/
def AllBlocksLt (T : List (Word × Bool)) (bound : Nat) : Prop :=
  ∀ q ∈ tableKeys T, ∀ m idx, blockOfQuery q = some (m, idx) → idx.length = m → m < bound

/-- Every block `m` under `tableLookup baseBit T` satisfies the promise `A.yes ∨ A.no`. -/
def BlocksValid (A : LeafLangPair) (baseBit : Bool) (T : List (Word × Bool)) : Prop :=
  ∀ m : Nat, A.yes (blockWord (tableLookup baseBit T) m) ∨ A.no (blockWord (tableLookup baseBit T) m)

/-- Freeze all `2 ^ m` oracle entries of block `m` to the bits of `w`. -/
def blockEntries (m : Nat) (w : Word) : List (Word × Bool) :=
  (List.range (2 ^ m)).map (fun i => (blockQuery m (natToBits m i), w[i]?.getD false))

/-- Lookup on `blockEntries m w` at `blockQuery m idx` (`|idx| = m`) returns `wordOracle m w idx`. -/
theorem tableLookup_blockEntries_self (baseBit : Bool) (m : Nat) (w idx : Word)
    (hidx : idx.length = m) :
    tableLookup baseBit (blockEntries m w) (blockQuery m idx) = wordOracle m w idx := by
  have hlt : bitsToNat idx < 2 ^ m := hidx ▸ bitsToNat_lt idx
  have haux : ∀ is : List Nat, (∀ i ∈ is, i < 2 ^ m) → bitsToNat idx ∈ is →
      tableLookup baseBit (is.map (fun i => (blockQuery m (natToBits m i), w[i]?.getD false)))
        (blockQuery m idx) = w[bitsToNat idx]?.getD false := by
    intro is hbd hmem
    induction is with
    | nil => cases hmem
    | cons i rest ih =>
        simp only [List.mem_cons] at hmem
        simp only [List.map_cons, tableLookup]
        by_cases heq : blockQuery m idx = blockQuery m (natToBits m i)
        · rcases blockQuery_injective heq with ⟨_, hidxEq⟩
          have hi : i < 2 ^ m := hbd i (List.mem_cons_self ..)
          have hb : bitsToNat idx = i := by rw [hidxEq, bitsToNat_natToBits hi]
          simp [heq, hb]
        · simp only [heq, ite_false]
          rcases hmem with rfl | hrest
          · exact absurd (by rw [← hidx, natToBits_bitsToNat]) heq
          · exact ih (fun k hk => hbd k (List.mem_cons_of_mem _ hk)) hrest
  have hval := haux (List.range (2 ^ m)) (fun i hi => List.mem_range.mp hi) (List.mem_range.mpr hlt)
  simp [blockEntries, wordOracle, hidx, hval]

/-- Every key in `blockEntries m w` is a valid block-`m` query. -/
theorem mem_tableKeys_blockEntries_iff (m : Nat) (w q : Word) :
    q ∈ tableKeys (blockEntries m w) ↔ ∃ idx : Word, idx.length = m ∧ q = blockQuery m idx := by
  simp only [tableKeys, blockEntries, List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨natToBits m i, natToBits_length _ _, rfl⟩
  · rintro ⟨idx, hidx, rfl⟩
    refine ⟨bitsToNat idx, hidx ▸ bitsToNat_lt idx, ?_⟩
    rw [← hidx, natToBits_bitsToNat]

/-- Recording `(q, O q)` for every `q ∈ qs`. -/
def queryEntries (O : Oracle) (qs : List Word) : List (Word × Bool) :=
  qs.map (fun q => (q, O q))

/-- Lookup on `queryEntries O qs` agrees with `O` on every `q ∈ qs`. -/
theorem tableLookup_queryEntries_of_mem (baseBit : Bool) (O : Oracle) (qs : List Word) (q : Word)
    (h : q ∈ qs) :
    tableLookup baseBit (queryEntries O qs) q = O q := by
  induction qs with
  | nil => cases h
  | cons a rest ih =>
      simp only [List.mem_cons] at h
      simp only [queryEntries, List.map_cons, tableLookup]
      split_ifs with hqa
      · subst hqa; rfl
      · rcases h with rfl | hrest
        · exact absurd rfl hqa
        · exact ih hrest

/-- Every key in `queryEntries O qs` is an element of `qs`. -/
@[simp] theorem tableKeys_queryEntries (O : Oracle) (qs : List Word) :
    tableKeys (queryEntries O qs) = qs := by
  induction qs with
  | nil => rfl
  | cons a rest ih =>
      simp only [tableKeys, queryEntries, List.map_cons]
      exact congrArg (a :: ·) ih

/-- **Core Table-Extension Identity:** When `T` has no keys in block `m`, extending `T` by
`blockEntries m w ++ queryEntries O' qs` (where `O' = patchOracle baseBit T m w`) produces a table
whose `tableLookup` equals `O'` IDENTICALLY at every query `q : Word`. -/
theorem tableLookup_extend_eq_patchOracle (baseBit : Bool) (T : List (Word × Bool))
    (m : Nat) (w : Word) (qs : List Word)
    (hfresh : ∀ idx : Word, idx.length = m → blockQuery m idx ∉ tableKeys T) :
    ∀ q : Word,
      tableLookup baseBit (T ++ blockEntries m w ++ queryEntries (patchOracle baseBit T m w) qs) q =
        patchOracle baseBit T m w q := by
  intro q
  set O' := patchOracle baseBit T m w
  rw [List.append_assoc]
  by_cases hqT : q ∈ tableKeys T
  · rw [tableLookup_append_of_mem _ _ _ _ hqT]
    symm
    apply patchOracle_other
    intro idx hidx hq
    exact hfresh idx hidx (hq ▸ hqT)
  · rw [tableLookup_append_of_not_mem _ _ _ _ hqT]
    by_cases hqB : q ∈ tableKeys (blockEntries m w)
    · rw [tableLookup_append_of_mem _ _ _ _ hqB]
      rcases (mem_tableKeys_blockEntries_iff m w q).mp hqB with ⟨idx, hidx, rfl⟩
      rw [tableLookup_blockEntries_self _ _ _ _ hidx]
      exact (patchOracle_blockQuery_self baseBit T m w idx hidx).symm
    · rw [tableLookup_append_of_not_mem _ _ _ _ hqB]
      have hother : O' q = tableLookup baseBit T q := by
        apply patchOracle_other
        intro idx hidx hq
        exact hqB ((mem_tableKeys_blockEntries_iff m w q).mpr ⟨idx, hidx, hq⟩)
      by_cases hqQ : q ∈ qs
      · exact tableLookup_queryEntries_of_mem baseBit O' qs q hqQ
      · rw [tableLookup_eq_base_of_not_mem _ _ _ (by simpa [tableKeys_queryEntries] using hqQ)]
        rw [hother, tableLookup_eq_base_of_not_mem _ _ _ hqT]

/-- **Flagship Theorem 2a (Promise Completeness / Universal Separating Oracle, BCS92 Theorem 3.2 `⇒`):**
Whenever `A` satisfies `BalancedBaseValid`, `B` is balanced-nontrivial, and `¬ PltRedPromise A B`,
finite-extension diagonalization constructs an explicit oracle `O*` and language `L` with
`LeafP A O* L ∧ ¬ LeafP B O* L`. -/
theorem bcs92_not_pltPromise_implies_separating_oracle {A B : LeafLangPair}
    (hA : A.BalancedBaseValid) (hB : B.NontrivialBalanced) (hnot : ¬ PltRedPromise A B) :
    ∃ (O : Oracle) (L : Lang), LeafP A O L ∧ ¬ LeafP B O L := by
  rcases hA with ⟨baseBit, hbaseValid⟩
  let enum : Nat → LeafTreeOracleProg := fun n =>
    by classical exact if h : ∃ M : LeafTreeOracleProg, encodeLeafTreeOracleProg M = n
      then Classical.choose h else blockReaderTree
  have henum : Function.Surjective enum := by
    intro M
    refine ⟨encodeLeafTreeOracleProg M, ?_⟩
    have hex : ∃ M' : LeafTreeOracleProg, encodeLeafTreeOracleProg M' = encodeLeafTreeOracleProg M :=
      ⟨M, rfl⟩
    simp only [enum, dite_eq_left, hex]
    exact encodeLeafTreeOracleProg_injective (Classical.choose_spec hex)
  -- Construct one diagonalization stage `s → s + 1`, defeating `enum s`.
  let stepFn : Nat → DiagState → DiagState := fun s st =>
    let M := enum s
    let hex := exists_stage_counterexample hB hnot M baseBit st.table st.nextBlock
    let m := Classical.choose hex
    let hwex := Classical.choose_spec hex
    let w := Classical.choose hwex
    let O' := patchOracle baseBit st.table m w
    let qs := M.allQueries O' (unaryWord m)
    { table := st.table ++ blockEntries m w ++ queryEntries O' qs
      nextBlock := max (max st.nextBlock (m + 1)) (maxBlockPlusOne qs) }
  let stage : Nat → DiagState := fun s => Nat.rec ⟨[], 0⟩ stepFn s
  -- Prove the stage invariants simultaneously by induction on `s`.
  have hinv : ∀ s : Nat,
      AllBlocksLt (stage s).table (stage s).nextBlock ∧
      BlocksValid A baseBit (stage s).table ∧
      s ≤ (stage s).nextBlock := by
    intro s
    induction s with
    | zero =>
        refine ⟨fun q hq => by simp [stage, tableKeys] at hq, fun m => ?_, Nat.le_refl 0⟩
        have hbw : blockWord (tableLookup baseBit []) m = List.replicate (2 ^ m) baseBit := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp [blockWord, tableLookup]
        change A.yes (blockWord (tableLookup baseBit []) m) ∨
          A.no (blockWord (tableLookup baseBit []) m)
        rw [hbw]
        exact hbaseValid m
    | succ s ih =>
        rcases ih with ⟨hAll, hVal, hGe⟩
        set st := stage s
        set M := enum s
        set hex := exists_stage_counterexample hB hnot M baseBit st.table st.nextBlock
        set m := Classical.choose hex
        set hwex := Classical.choose_spec hex
        set w := Classical.choose hwex
        have hspec := Classical.choose_spec hwex
        rcases hspec with ⟨hmGe, hwLen, hwProm, _⟩
        set O' := patchOracle baseBit st.table m w
        set qs := M.allQueries O' (unaryWord m)
        have hfresh : ∀ idx : Word, idx.length = m → blockQuery m idx ∉ tableKeys st.table := by
          intro idx hidx hmem
          have hlt := hAll (blockQuery m idx) hmem m idx (blockOfQuery_blockQuery m idx) hidx
          omega
        have hlookup : ∀ q, tableLookup baseBit (stage (s + 1)).table q = O' q := by
          intro q
          exact tableLookup_extend_eq_patchOracle baseBit st.table m w qs hfresh q
        refine ⟨?_, ?_, ?_⟩
        · intro q hq m' idx hbo hidx
          have hqeq : q = blockQuery m' idx := (blockOfQuery_eq_some_iff q m' idx).mp hbo
          change q ∈ tableKeys (st.table ++ blockEntries m w ++ queryEntries O' qs) at hq
          have hq' : q ∈ tableKeys st.table ∨ q ∈ tableKeys (blockEntries m w) ∨
              q ∈ tableKeys (queryEntries O' qs) := by
            simp only [tableKeys, List.map_append, List.mem_append, or_assoc] at hq
            exact hq
          rcases hq' with hq1 | hq2 | hq3
          · have hlt := hAll q hq1 m' idx hbo hidx
            simp only [stage, stepFn]; omega
          · rcases (mem_tableKeys_blockEntries_iff m w q).mp hq2 with ⟨idx', _, hq2'⟩
            rw [hqeq] at hq2'
            rcases blockQuery_injective hq2' with ⟨rfl, _⟩
            simp only [stage, stepFn]; omega
          · rw [tableKeys_queryEntries] at hq3
            have hlt : m' < maxBlockPlusOne qs := lt_maxBlockPlusOne_of_mem (hqeq ▸ hq3) hidx
            exact lt_of_lt_of_le hlt (le_max_right _ _)
        · intro m'
          by_cases hm' : m' = m
          · subst hm'
            have hbw : blockWord (tableLookup baseBit (stage (s + 1)).table) m = w := by
              have hfun : tableLookup baseBit (stage (s + 1)).table = O' := funext hlookup
              rw [hfun]
              exact blockWord_patchOracle_self baseBit st.table m w hwLen
            rw [hbw]
            exact hwProm
          · have hbw : blockWord (tableLookup baseBit (stage (s + 1)).table) m' =
                blockWord (tableLookup baseBit st.table) m' := by
              apply List.ext_getElem
              · simp
              · intro i h1 h2
                have hi : i < 2 ^ m' := by simpa using h1
                rw [blockWord_getElem _ m' hi, blockWord_getElem _ m' hi, hlookup]
                apply patchOracle_other
                intro idx _ hq
                exact hm' (blockQuery_injective hq).1
            rw [hbw]
            exact hVal m'
        · simp only [stage, stepFn]; omega
  -- Monotonicity of `nextBlock` and stability of frozen queries across all later stages.
  have hnext_step : ∀ s : Nat, (stage s).nextBlock ≤ (stage (s + 1)).nextBlock := by
    intro s; simp only [stage, stepFn]; omega
  have hnext_mono : ∀ {s t : Nat}, s ≤ t → (stage s).nextBlock ≤ (stage t).nextBlock := by
    intro s t hst
    induction hst with
    | refl => exact Nat.le_refl _
    | step _ ih => exact le_trans ih (hnext_step _)
  have hstable_step : ∀ (s : Nat) (q : Word),
      (∀ m idx, blockOfQuery q = some (m, idx) → idx.length = m → m < (stage s).nextBlock) →
      tableLookup baseBit (stage (s + 1)).table q = tableLookup baseBit (stage s).table q := by
    intro s q hlt
    set st := stage s
    set M := enum s
    set hex := exists_stage_counterexample hB hnot M baseBit st.table st.nextBlock
    set m := Classical.choose hex
    set hwex := Classical.choose_spec hex
    set w := Classical.choose hwex
    have hspec := Classical.choose_spec hwex
    rcases hspec with ⟨hmGe, _, _, _⟩
    have hfresh : ∀ idx : Word, idx.length = m → blockQuery m idx ∉ tableKeys st.table := by
      intro idx hidx hmem
      have hlt : m < st.nextBlock :=
        (hinv s).1 (blockQuery m idx) hmem m idx (blockOfQuery_blockQuery m idx) hidx
      omega
    rw [tableLookup_extend_eq_patchOracle baseBit st.table m w _ hfresh q]
    apply patchOracle_other
    intro idx hidx hq
    have := hlt m idx (hq ▸ blockOfQuery_blockQuery m idx) hidx
    omega
  have hstable : ∀ {s t : Nat}, s ≤ t → ∀ q : Word,
      (∀ m idx, blockOfQuery q = some (m, idx) → idx.length = m → m < (stage s).nextBlock) →
      tableLookup baseBit (stage t).table q = tableLookup baseBit (stage s).table q := by
    intro s t hst q hlt
    induction hst with
    | refl => rfl
    | @step k hsk ih =>
        have hltk : ∀ m idx, blockOfQuery q = some (m, idx) → idx.length = m →
            m < (stage k).nextBlock := fun m idx hbo hidx =>
          lt_of_lt_of_le (hlt m idx hbo hidx) (hnext_mono hsk)
        rw [hstable_step k q hltk, ih]
  -- Non-block queries always remain `baseBit` at every stage.
  have hnonblock : ∀ (s : Nat) (q : Word),
      (∀ m idx, blockOfQuery q = some (m, idx) → idx.length ≠ m) →
      tableLookup baseBit (stage s).table q = baseBit := by
    intro s q hnb
    have := hstable (Nat.zero_le s) q (fun m idx hbo hidx => absurd hidx (hnb m idx hbo))
    simpa [stage, tableLookup] using this
  -- Define the limit oracle `O*`.
  let Ostar : Oracle := fun q =>
    match blockOfQuery q with
    | some (m, idx) => if idx.length = m then tableLookup baseBit (stage (m + 1)).table q else baseBit
    | none => baseBit
  -- `Ostar` agrees with `stage s` on EVERY query whose block index `< (stage s).nextBlock`.
  have hOstar_agree : ∀ (s : Nat) (q : Word),
      (∀ m idx, blockOfQuery q = some (m, idx) → idx.length = m → m < (stage s).nextBlock) →
      Ostar q = tableLookup baseBit (stage s).table q := by
    intro s q hlt
    cases hbo : blockOfQuery q with
    | none =>
        have hnb : ∀ m idx, blockOfQuery q = some (m, idx) → idx.length ≠ m := by
          intro m idx h; rw [hbo] at h; cases h
        simp only [Ostar, hbo]
        exact (hnonblock s q hnb).symm
    | some p =>
        rcases p with ⟨m, idx⟩
        by_cases hidx : idx.length = m
        · simp only [Ostar, hbo, hidx, ite_true]
          have h1 : m < (stage (m + 1)).nextBlock := lt_of_lt_of_le (Nat.lt_succ_self m) (hinv (m + 1)).2.2
          have h2 : m < (stage s).nextBlock := hlt m idx hbo hidx
          have hm_q1 : ∀ m' idx', blockOfQuery q = some (m', idx') → idx'.length = m' →
              m' < (stage (m + 1)).nextBlock := by
            intro m' idx' h' _; rw [hbo] at h'; cases h'; exact h1
          have hm_q2 : ∀ m' idx', blockOfQuery q = some (m', idx') → idx'.length = m' →
              m' < (stage s).nextBlock := by
            intro m' idx' h' _; rw [hbo] at h'; cases h'; exact h2
          let u := max (m + 1) s
          have e1 := hstable (le_max_left (m + 1) s) q hm_q1
          have e2 := hstable (le_max_right (m + 1) s) q hm_q2
          exact e1.symm.trans e2
        · simp only [Ostar, hbo, hidx, ite_false]
          have hnb : ∀ m' idx', blockOfQuery q = some (m', idx') → idx'.length ≠ m' := by
            intro m' idx' h'; rw [hbo] at h'; cases h'; exact hidx
          exact (hnonblock s q hnb).symm
  -- Define the separating test language `Lstar`.
  let Lstar : Lang := fun x => by classical exact decide (A.yes (blockWord Ostar x.length))
  -- Every block of `Ostar` satisfies the promise `A.yes ∨ A.no`.
  have hOstar_valid : ∀ m : Nat, A.yes (blockWord Ostar m) ∨ A.no (blockWord Ostar m) := by
    intro m
    have hbw : blockWord Ostar m = blockWord (tableLookup baseBit (stage (m + 1)).table) m := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        have hi : i < 2 ^ m := by simpa using h1
        rw [blockWord_getElem _ m hi, blockWord_getElem _ m hi]
        simp [Ostar, natToBits_length]
    rw [hbw]
    exact (hinv (m + 1)).2.1 m
  refine ⟨Ostar, Lstar, ?_, ?_⟩
  · -- `Lstar ∈ LeafP A Ostar`, witnessed by `blockReaderTree`.
    refine ⟨blockReaderTree, fun x => ?_⟩
    rcases blockReaderTree_spec Ostar x with ⟨hH, hls⟩
    refine ⟨hH, fun ht => ?_, fun hf => ?_⟩
    · rw [hls]
      simpa [Lstar, decide_eq_true_eq] using ht
    · rw [hls]
      have hnotAy : ¬ A.yes (blockWord Ostar x.length) := by
        simpa [Lstar, decide_eq_false_iff_not] using hf
      rcases hOstar_valid x.length with hAy | hAn
      · exact absurd hAy hnotAy
      · exact hAn
  · -- `Lstar ∉ LeafP B Ostar`: every `M` fails at its stage `e`.
    rintro ⟨M, hM⟩
    obtain ⟨e, rfl⟩ := henum M
    set st := stage e
    set hex := exists_stage_counterexample hB hnot (enum e) baseBit st.table st.nextBlock
    set m := Classical.choose hex
    set hwex := Classical.choose_spec hex
    set w := Classical.choose hwex
    have hspec := Classical.choose_spec hwex
    rcases hspec with ⟨hmGe, hwLen, hwProm, hdefeat⟩
    set O' := patchOracle baseBit st.table m w
    have hfresh : ∀ idx : Word, idx.length = m → blockQuery m idx ∉ tableKeys st.table := by
      intro idx hidx hmem
      have hlt : m < st.nextBlock :=
        (hinv e).1 (blockQuery m idx) hmem m idx (blockOfQuery_blockQuery m idx) hidx
      omega
    have hlookup : ∀ q, tableLookup baseBit (stage (e + 1)).table q = O' q :=
      tableLookup_extend_eq_patchOracle baseBit st.table m w _ hfresh
    -- `Ostar` agrees with `O'` on `blockQuery m idx` (`|idx| = m`) and on all queries of `enum e`.
    have hO_qs : ∀ q ∈ (enum e).allQueries O' (unaryWord m), Ostar q = O' q := by
      intro q hq
      have hqmem : q ∈ tableKeys (stage (e + 1)).table := by
        have hq' : q ∈ tableKeys (queryEntries O' ((enum e).allQueries O' (unaryWord m))) := by
          rw [tableKeys_queryEntries]; exact hq
        change q ∈ tableKeys (st.table ++ blockEntries m w ++
          queryEntries O' ((enum e).allQueries O' (unaryWord m)))
        simp only [tableKeys, List.map_append, List.mem_append]
        exact Or.inr hq'
      rw [hOstar_agree (e + 1) q (fun m' idx' hbo hidx' => (hinv (e + 1)).1 q hqmem m' idx' hbo hidx')]
      exact hlookup q
    have hO_block : blockWord Ostar m = w := by
      have hbw : blockWord Ostar m = blockWord O' m := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          have hi : i < 2 ^ m := by simpa using h1
          rw [blockWord_getElem _ m hi, blockWord_getElem _ m hi]
          have hqmem : blockQuery m (natToBits m i) ∈ tableKeys (stage (e + 1)).table := by
            change blockQuery m (natToBits m i) ∈ tableKeys (st.table ++ blockEntries m w ++
              queryEntries O' ((enum e).allQueries O' (unaryWord m)))
            simp only [tableKeys, List.map_append, List.mem_append]
            exact Or.inl (Or.inr ((mem_tableKeys_blockEntries_iff m w _).mpr
              ⟨natToBits m i, natToBits_length _ _, rfl⟩))
          rw [hOstar_agree (e + 1) _ (fun m' idx' hbo hidx' =>
            (hinv (e + 1)).1 _ hqmem m' idx' hbo hidx')]
          exact hlookup _
      rw [hbw]
      exact blockWord_patchOracle_self baseBit st.table m w hwLen
    rcases (enum e).agree_on_allQueries O' Ostar (unaryWord m) hO_qs with ⟨hHiff, hlsEq⟩
    rcases hM (unaryWord m) with ⟨hHM, hMy, hMn⟩
    apply hdefeat
    refine ⟨hHiff.mp hHM, fun hAy => ?_, fun hAn => ?_⟩
    · have hLt : Lstar (unaryWord m) = true := by
        simp only [Lstar, unaryWord_length, hO_block, decide_eq_true_eq]
        exact hAy
      rw [← hlsEq]
      exact hMy hLt
    · have hnotAy : ¬ A.yes w := fun h => A.disjoint w ⟨h, hAn⟩
      have hLf : Lstar (unaryWord m) = false := by
        simp only [Lstar, unaryWord_length, hO_block, decide_eq_false_iff_not]
        exact hnotAy
      rw [← hlsEq]
      exact hMn hLf

/-- **Flagship Theorem 2b (Total-Domain Universal Separating Oracle, BCS92 Theorem 3.2 `⇒`):**
For any total leaf language `A` (`∀ w, A.yes w ∨ A.no w`) and balanced-nontrivial `B`,
`¬ PltRed A B → ∃ O L, LeafP A O L ∧ ¬ LeafP B O L`. -/
theorem bcs92_not_plt_implies_separating_oracle {A B : LeafLangPair}
    (hAtot : ∀ w : Word, A.yes w ∨ A.no w) (hB : B.NontrivialBalanced)
    (hnot : ¬ PltRed A B) :
    ∃ (O : Oracle) (L : Lang), LeafP A O L ∧ ¬ LeafP B O L := by
  have hAbase : A.BalancedBaseValid := ⟨false, fun d => hAtot _⟩
  have hnotP : ¬ PltRedPromise A B := fun h => hnot ((pltRedPromise_iff_pltRed_of_total hAtot).mp h)
  exact bcs92_not_pltPromise_implies_separating_oracle hAbase hB hnotP

/-- Contrapositive form: for any total `A` and balanced-nontrivial `B`, relativizable inclusion
`∀ O, LeafP A O ⊆ LeafP B O` forces `PltRed A B`. -/
theorem bcs92_all_oracle_inclusion_implies_plt {A B : LeafLangPair}
    (hAtot : ∀ w : Word, A.yes w ∨ A.no w) (hB : B.NontrivialBalanced)
    (hinc : ∀ (O : Oracle) (L : Lang), LeafP A O L → LeafP B O L) :
    PltRed A B := by
  by_contra hnot
  rcases bcs92_not_plt_implies_separating_oracle hAtot hB hnot with ⟨O, L, hLA, hnotLB⟩
  exact hnotLB (hinc O L hLA)

/-- **Flagship Characterization Theorem (Promise Form, BCS92 Theorem 3.2):**
For every `A` satisfying `BalancedBaseValid` and balanced-nontrivial `B`:
`(∀ O L, LeafP A O L → LeafP B O L) ↔ PltRedPromise A B`. -/
theorem bcs92_main_characterization_promise {A B : LeafLangPair}
    (hA : A.BalancedBaseValid) (hB : B.NontrivialBalanced) :
    (∀ (O : Oracle) (L : Lang), LeafP A O L → LeafP B O L) ↔ PltRedPromise A B := by
  constructor
  · intro hinc
    by_contra hnot
    rcases bcs92_not_pltPromise_implies_separating_oracle hA hB hnot with ⟨O, L, hLA, hnotLB⟩
    exact hnotLB (hinc O L hLA)
  · exact bcs92_pltPromise_implies_all_oracle_inclusion

/-- **Flagship Characterization Theorem (BCS92 Theorem 3.2):**
For every total leaf language `A` and balanced-nontrivial leaf language `B`:
`(∀ O L, LeafP A O L → LeafP B O L) ↔ A ≤_m^{plt} B` (`PltRed A B`). -/
theorem bcs92_main_characterization {A B : LeafLangPair}
    (hAtot : ∀ w : Word, A.yes w ∨ A.no w) (hB : B.NontrivialBalanced) :
    (∀ (O : Oracle) (L : Lang), LeafP A O L → LeafP B O L) ↔ PltRed A B :=
  ⟨bcs92_all_oracle_inclusion_implies_plt hAtot hB, bcs92_plt_implies_all_oracle_inclusion⟩

/-! ## Section 4: Query-Adversary and Hypercube-Parity Toolkit -/

-- Removing a single element from a nodup list reduces its length by at most `1`.
private theorem nodup_filter_ne_length_ge {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (y : α), xs.Nodup →
      xs.length ≤ (xs.filter (fun a => decide (a ≠ y))).length + 1
  | [], _, _ => by simp
  | a :: as, y, hnd => by
      simp only [List.nodup_cons] at hnd
      by_cases hay : a = y
      · subst hay
        have hkeep : as.filter (fun x => decide (x ≠ a)) = as := by
          apply List.filter_eq_self.mpr
          intro x hx
          exact decide_eq_true (fun hxa => hnd.1 (hxa ▸ hx))
        simp only [List.length_cons, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ite_false]
        rw [hkeep]
      · have ih := nodup_filter_ne_length_ge as y hnd.2
        simp only [List.length_cons, List.filter_cons, decide_eq_true hay, ite_true]
        omega

/-- Pigeonhole counting on nodup lists: removing all elements of `ys` from a nodup list `xs` leaves
at least `xs.length - ys.length` elements. -/
theorem nodup_filter_not_mem_length_ge {α : Type} [DecidableEq α] (xs ys : List α) (hnd : xs.Nodup) :
    xs.length ≤ ys.length + (xs.filter (fun a => decide (a ∉ ys))).length := by
  induction ys with
  | nil => simp
  | cons y rest ih =>
      have hsub : xs.filter (fun a => decide (a ∉ y :: rest)) =
          (xs.filter (fun a => decide (a ∉ rest))).filter (fun a => decide (a ≠ y)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro a _
        by_cases h1 : a = y <;> by_cases h2 : a ∈ rest <;> simp [h1, h2]
      have hnd' : (xs.filter (fun a => decide (a ∉ rest))).Nodup := hnd.filter _
      have h1 := nodup_filter_ne_length_ge (xs.filter (fun a => decide (a ∉ rest))) y hnd'
      rw [hsub]
      simp only [List.length_cons]
      omega

/-- If every element of a nodup list `xs` belongs to `ys`, then `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α} (hnd : xs.Nodup)
    (hsub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  have hge := nodup_filter_not_mem_length_ge xs ys hnd
  have hnil : xs.filter (fun a => decide (a ∉ ys)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha; simp [hsub a ha]
  rw [hnil, List.length_nil, Nat.add_zero] at hge
  exact hge

/-- Existence of an element of a nodup list `xs` not appearing in `ys` when `ys.length < xs.length`. -/
theorem exists_not_mem_of_length_lt {α : Type} [DecidableEq α] {xs ys : List α} (hnd : xs.Nodup)
    (hlt : ys.length < xs.length) : ∃ a ∈ xs, a ∉ ys := by
  have hge := nodup_filter_not_mem_length_ge xs ys hnd
  have hpos : 0 < (xs.filter (fun a => decide (a ∉ ys))).length := by omega
  cases hfilt : xs.filter (fun a => decide (a ∉ ys)) with
  | nil => rw [hfilt] at hpos; simp at hpos
  | cons a _ =>
      have hmem : a ∈ xs.filter (fun a => decide (a ∉ ys)) := by rw [hfilt]; exact List.mem_cons_self ..
      rw [List.mem_filter] at hmem
      exact ⟨a, hmem.1, of_decide_eq_true hmem.2⟩

/-- Existence of an unqueried index `i < N` (`N ≤ 2 ^ d`) when `qs.length < N`. -/
theorem exists_unqueried_index {d N : Nat} {qs : List Word} (hN : N ≤ 2 ^ d)
    (hlt : qs.length < N) : ∃ i : Nat, i < N ∧ natToBits d i ∉ qs := by
  let xs := (List.range N).map (natToBits d)
  have hnd : xs.Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hb hab
    have ha' : a < 2 ^ d := lt_of_lt_of_le (List.mem_range.mp ha) hN
    have hb' : b < 2 ^ d := lt_of_lt_of_le (List.mem_range.mp hb) hN
    have := congrArg bitsToNat hab
    rwa [bitsToNat_natToBits ha', bitsToNat_natToBits hb'] at this
  have hxsLen : xs.length = N := by simp [xs]
  obtain ⟨w, hwMem, hwNot⟩ := exists_not_mem_of_length_lt (ys := qs) hnd (by omega)
  simp only [xs, List.mem_map, List.mem_range] at hwMem
  rcases hwMem with ⟨i, hi, rfl⟩
  exact ⟨i, hi, hwNot⟩

/-- Setting bit `i` of a `2 ^ d`-bit word `w` changes `wordOracle d w` ONLY at `natToBits d i`. -/
theorem wordOracle_set_eq_of_ne {d i : Nat} {w q : Word} {b : Bool}
    (_hi : i < 2 ^ d) (hw : w.length = 2 ^ d) (hne : q ≠ natToBits d i) :
    wordOracle d (w.set i b) q = wordOracle d w q := by
  unfold wordOracle
  split_ifs with hq
  · have hlt : bitsToNat q < 2 ^ d := hq ▸ bitsToNat_lt q
    have hneq : i ≠ bitsToNat q := by
      intro heq
      apply hne
      rw [heq, ← hq, natToBits_bitsToNat]
    have hlt1 : bitsToNat q < (w.set i b).length := by simp [hw, hlt]
    have hlt2 : bitsToNat q < w.length := by rw [hw]; exact hlt
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.getD_some,
      Option.getD_some, List.getElem_set_ne hneq]
  · rfl

-- Symmetric orientation of `eval_eq_of_oracle_agree`.
private theorem eval_eq_of_oracle_agree_symm (p : OracleProg) (O₂ O₁ : Oracle) (x idx : Word)
    (env : List Word) (hs : List HandlerFrame) (fuel : Nat)
    (h : ∀ q ∈ (eval p O₁ x idx env hs fuel).queries, O₂ q = O₁ q) :
    eval p O₂ x idx env hs fuel = eval p O₁ x idx env hs fuel :=
  eval_eq_of_oracle_agree p O₁ O₂ x idx env hs fuel h

/-- Adversary invariance: modifying an unqueried position `i` of `w` leaves `R.evalBit d w j`
completely unchanged. -/
theorem evalBit_set_eq_of_not_mem (R : PltReduction) {d i : Nat} {w j : Word} {b : Bool}
    (hi : i < 2 ^ d) (hw : w.length = 2 ^ d)
    (hnot : natToBits d i ∉ (eval R.prog (wordOracle d w) (unaryWord d) j [] []
      (R.timeBound.eval d)).queries) :
    R.evalBit d (w.set i b) j = R.evalBit d w j := by
  have hagree : ∀ q ∈ (eval R.prog (wordOracle d w) (unaryWord d) j [] []
      (R.timeBound.eval d)).queries, wordOracle d (w.set i b) q = wordOracle d w q := by
    intro q hq
    exact wordOracle_set_eq_of_ne hi hw (fun heq => hnot (heq ▸ hq))
  have hev := eval_eq_of_oracle_agree_symm R.prog (wordOracle d (w.set i b)) (wordOracle d w)
    (unaryWord d) j [] [] (R.timeBound.eval d) hagree
  simp [PltReduction.evalBit, hev]

/-- Exact `count true` update when setting position `i` (`w[i] = false`) to `true`. -/
theorem count_true_set_of_false {w : Word} {i : Nat} (hi : i < w.length) (hwi : w[i] = false) :
    (w.set i true).count true = w.count true + 1 := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at hwi
          subst hwi
          simp [List.set]
      | succ i =>
          simp only [List.length_cons] at hi
          simp only [List.getElem_cons_succ] at hwi
          have h1 := ih (by omega) hwi
          cases a <;> simp [List.set, h1]

/-- Exact `count true` update when setting position `i` (`w[i] = true`) to `false`. -/
theorem count_true_set_of_true {w : Word} {i : Nat} (hi : i < w.length) (hwi : w[i] = true) :
    (w.set i false).count true + 1 = w.count true := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at hwi
          subst hwi
          simp [List.set]
      | succ i =>
          simp only [List.length_cons] at hi
          simp only [List.getElem_cons_succ] at hwi
          have h1 := ih (by omega) hwi
          cases a <;> simp [List.set] <;> omega

/-- Commutativity of `List.set` at distinct indices `i ≠ j`. -/
theorem list_set_comm {w : Word} {i j : Nat} {a b : Bool} (hne : i ≠ j) :
    (w.set i a).set j b = (w.set j b).set i a := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hkw : k < w.length := by simpa using hk1
    by_cases hkj : k = j
    · subst hkj
      rw [List.getElem_set_self, List.getElem_set_ne hne, List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hkj)]
      by_cases hki : k = i
      · subst hki
        rw [List.getElem_set_self, List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hki),
          List.getElem_set_ne (Ne.symm hkj)]

-- Splitting `a ++ b = pref ++ q :: suff` into left or right factor.
private theorem list_append_eq_prefix_cons {α : Type} :
    ∀ (a b pref : List α) (q : α) (suff : List α),
      a ++ b = pref ++ q :: suff →
      (∃ suff', a = pref ++ q :: suff') ∨ (∃ pref', pref = a ++ pref' ∧ b = pref' ++ q :: suff)
  | [], b, pref, q, suff, h => Or.inr ⟨pref, rfl, by simpa using h⟩
  | x :: xs, b, [], q, suff, h => by
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact Or.inl ⟨xs, rfl⟩
  | x :: xs, b, y :: ys, q, suff, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, hrest⟩
      rcases list_append_eq_prefix_cons xs b ys q suff hrest with ⟨suff', ha⟩ | ⟨pref', hp, hb⟩
      · exact Or.inl ⟨suff', by simp [ha]⟩
      · exact Or.inr ⟨pref', by simp [hp], hb⟩

-- Deterministic query-prefix invariant: mutual induction on fuel bound `N`.
private theorem eval_prefix_agree_next_query_aux :
    ∀ (N : Nat),
      (∀ (p : OracleProg) (O₁ O₂ : Oracle) (x idx : Word) (env : List Word)
         (hs : List HandlerFrame) (fuel : Nat) (pref suff : List Word) (q : Word),
         fuel ≤ N →
         (eval p O₁ x idx env hs fuel).queries = pref ++ q :: suff →
         (∀ r ∈ pref, O₂ r = O₁ r) →
         q ∈ (eval p O₂ x idx env hs fuel).queries) ∧
      (∀ (step : OracleProg) (O₁ O₂ : Oracle) (x idx : Word) (env : List Word)
         (hs : List HandlerFrame) (k : Nat) (acc : Word) (rem : Nat)
         (pref suff : List Word) (q : Word),
         rem ≤ N →
         (evalIter step O₁ x idx env hs k acc rem).queries = pref ++ q :: suff →
         (∀ r ∈ pref, O₂ r = O₁ r) →
         q ∈ (evalIter step O₂ x idx env hs k acc rem).queries) := by
  intro N
  induction N with
  | zero =>
      refine ⟨fun p O₁ O₂ x idx env hs fuel pref suff q hf hq _ => ?_,
        fun step O₁ O₂ x idx env hs k acc rem pref suff q hr hq _ => ?_⟩
      · have : fuel = 0 := by omega
        subst this; simp [eval] at hq
      · have : rem = 0 := by omega
        subst this; cases k <;> simp [evalIter, eval] at hq
  | succ N ih =>
      have hev : ∀ (p : OracleProg) (O₁ O₂ : Oracle) (x idx : Word) (env : List Word)
          (hs : List HandlerFrame) (fuel : Nat) (pref suff : List Word) (q : Word),
          fuel ≤ N + 1 →
          (eval p O₁ x idx env hs fuel).queries = pref ++ q :: suff →
          (∀ r ∈ pref, O₂ r = O₁ r) →
          q ∈ (eval p O₂ x idx env hs fuel).queries := by
        intro p O₁ O₂ x idx env hs fuel pref suff q hfuel hq hagree
        cases fuel with
        | zero => simp [eval] at hq
        | succ f =>
            have hf : f ≤ N := by omega
            cases p with
            | var _ | inputX | inputIdx => simp [eval] at hq
            | constWord w => simp only [eval] at hq; split_ifs at hq <;> simp at hq
            | unOp op e =>
                simp only [eval] at hq ⊢
                exact ih.1 e O₁ O₂ x idx env hs f pref suff q hf hq hagree
            | binOp op e₁ e₂ =>
                have hrem1 := eval_rem_le e₁ O₁ x idx env hs f
                simp only [eval, min_eval_rem_fuel] at hq ⊢
                cases hv1 : (eval e₁ O₁ x idx env hs f).val with
                | none =>
                    rw [hv1] at hq; dsimp only at hq
                    have hq1 := ih.1 e₁ O₁ O₂ x idx env hs f pref suff q hf hq hagree
                    cases hv1' : (eval e₁ O₂ x idx env hs f).val with
                    | none => exact hq1
                    | some v₁' =>
                        dsimp only
                        cases (eval e₂ O₂ x idx env hs (eval e₁ O₂ x idx env hs f).rem).val with
                        | none => exact List.mem_append_left _ hq1
                        | some v₂' => dsimp only; split_ifs <;> exact List.mem_append_left _ hq1
                | some v₁ =>
                    rw [hv1] at hq; dsimp only at hq
                    have hsplit : ∃ l₂, (eval e₁ O₁ x idx env hs f).queries ++ l₂ = pref ++ q :: suff ∧
                        l₂ = (eval e₂ O₁ x idx env hs (eval e₁ O₁ x idx env hs f).rem).queries := by
                      cases hv2 : (eval e₂ O₁ x idx env hs (eval e₁ O₁ x idx env hs f).rem).val with
                      | none => rw [hv2] at hq; exact ⟨_, hq, rfl⟩
                      | some v₂ => rw [hv2] at hq; dsimp only at hq; split_ifs at hq <;> exact ⟨_, hq, rfl⟩
                    rcases hsplit with ⟨l₂, hqeq, rfl⟩
                    rcases list_append_eq_prefix_cons _ _ pref q suff hqeq with
                      ⟨suff', h1⟩ | ⟨pref', hp, h2⟩
                    · have hq1 := ih.1 e₁ O₁ O₂ x idx env hs f pref suff' q hf h1 hagree
                      cases hv1' : (eval e₁ O₂ x idx env hs f).val with
                      | none => exact hq1
                      | some v₁' =>
                          dsimp only
                          cases (eval e₂ O₂ x idx env hs (eval e₁ O₂ x idx env hs f).rem).val with
                          | none => exact List.mem_append_left _ hq1
                          | some v₂' => dsimp only; split_ifs <;> exact List.mem_append_left _ hq1
                    · have hag1 : ∀ r ∈ (eval e₁ O₁ x idx env hs f).queries, O₂ r = O₁ r :=
                        fun r hr => hagree r (by rw [hp]; exact List.mem_append_left _ hr)
                      have heq1 := eval_eq_of_oracle_agree_symm e₁ O₂ O₁ x idx env hs f hag1
                      rw [heq1, hv1]; dsimp only
                      have hag2 : ∀ r ∈ pref', O₂ r = O₁ r :=
                        fun r hr => hagree r (by rw [hp]; exact List.mem_append_right _ hr)
                      have hq2 := ih.1 e₂ O₁ O₂ x idx env hs (eval e₁ O₁ x idx env hs f).rem
                        pref' suff q (by omega) h2 hag2
                      cases (eval e₂ O₂ x idx env hs (eval e₁ O₁ x idx env hs f).rem).val with
                      | none => exact List.mem_append_right _ hq2
                      | some v₂' => dsimp only; split_ifs <;> exact List.mem_append_right _ hq2
            | ite c t fbr =>
                have hrem1 := eval_rem_le c O₁ x idx env hs f
                simp only [eval, min_eval_rem_fuel] at hq ⊢
                cases hvc : (eval c O₁ x idx env hs f).val with
                | none =>
                    rw [hvc] at hq; dsimp only at hq
                    have hq1 := ih.1 c O₁ O₂ x idx env hs f pref suff q hf hq hagree
                    cases (eval c O₂ x idx env hs f).val with
                    | none => exact hq1
                    | some vc' => exact List.mem_append_left _ hq1
                | some vc =>
                    rw [hvc] at hq; dsimp only at hq
                    rcases list_append_eq_prefix_cons _ _ pref q suff hq with
                      ⟨suff', h1⟩ | ⟨pref', hp, h2⟩
                    · have hq1 := ih.1 c O₁ O₂ x idx env hs f pref suff' q hf h1 hagree
                      cases (eval c O₂ x idx env hs f).val with
                      | none => exact hq1
                      | some vc' => exact List.mem_append_left _ hq1
                    · have hag1 : ∀ r ∈ (eval c O₁ x idx env hs f).queries, O₂ r = O₁ r :=
                        fun r hr => hagree r (by rw [hp]; exact List.mem_append_left _ hr)
                      have heq1 := eval_eq_of_oracle_agree_symm c O₂ O₁ x idx env hs f hag1
                      rw [heq1, hvc]; dsimp only
                      have hag2 : ∀ r ∈ pref', O₂ r = O₁ r :=
                        fun r hr => hagree r (by rw [hp]; exact List.mem_append_right _ hr)
                      exact List.mem_append_right _ (ih.1 (if vc.head?.getD false then t else fbr)
                        O₁ O₂ x idx env hs (eval c O₁ x idx env hs f).rem pref' suff q (by omega)
                        h2 hag2)
            | letIn e body =>
                have hrem1 := eval_rem_le e O₁ x idx env hs f
                simp only [eval, min_eval_rem_fuel] at hq ⊢
                cases hve : (eval e O₁ x idx env hs f).val with
                | none =>
                    rw [hve] at hq; dsimp only at hq
                    have hq1 := ih.1 e O₁ O₂ x idx env hs f pref suff q hf hq hagree
                    cases (eval e O₂ x idx env hs f).val with
                    | none => exact hq1
                    | some ve' => exact List.mem_append_left _ hq1
                | some ve =>
                    rw [hve] at hq; dsimp only at hq
                    rcases list_append_eq_prefix_cons _ _ pref q suff hq with
                      ⟨suff', h1⟩ | ⟨pref', hp, h2⟩
                    · have hq1 := ih.1 e O₁ O₂ x idx env hs f pref suff' q hf h1 hagree
                      cases (eval e O₂ x idx env hs f).val with
                      | none => exact hq1
                      | some ve' => exact List.mem_append_left _ hq1
                    · have hag1 : ∀ r ∈ (eval e O₁ x idx env hs f).queries, O₂ r = O₁ r :=
                        fun r hr => hagree r (by rw [hp]; exact List.mem_append_left _ hr)
                      have heq1 := eval_eq_of_oracle_agree_symm e O₂ O₁ x idx env hs f hag1
                      rw [heq1, hve]; dsimp only
                      have hag2 : ∀ r ∈ pref', O₂ r = O₁ r :=
                        fun r hr => hagree r (by rw [hp]; exact List.mem_append_right _ hr)
                      exact List.mem_append_right _ (ih.1 body O₁ O₂ x idx (ve :: env) hs
                        (eval e O₁ x idx env hs f).rem pref' suff q (by omega) h2 hag2)
            | iter bound init step =>
                have hrem1 := eval_rem_le bound O₁ x idx env hs f
                simp only [eval, min_eval_rem_fuel] at hq ⊢
                cases hvb : (eval bound O₁ x idx env hs f).val with
                | none =>
                    rw [hvb] at hq; dsimp only at hq
                    have hq1 := ih.1 bound O₁ O₂ x idx env hs f pref suff q hf hq hagree
                    cases (eval bound O₂ x idx env hs f).val with
                    | none => exact hq1
                    | some vb' =>
                        dsimp only
                        cases (eval init O₂ x idx env hs (eval bound O₂ x idx env hs f).rem).val with
                        | none => exact List.mem_append_left _ hq1
                        | some vi' => exact List.mem_append_left _ (List.mem_append_left _ hq1)
                | some vb =>
                    rw [hvb] at hq; dsimp only at hq
                    have hrem2 := eval_rem_le init O₁ x idx env hs (eval bound O₁ x idx env hs f).rem
                    cases hvi : (eval init O₁ x idx env hs (eval bound O₁ x idx env hs f).rem).val with
                    | none =>
                        rw [hvi] at hq; dsimp only at hq
                        rcases list_append_eq_prefix_cons _ _ pref q suff hq with
                          ⟨suff', h1⟩ | ⟨pref', hp, h2⟩
                        · have hq1 := ih.1 bound O₁ O₂ x idx env hs f pref suff' q hf h1 hagree
                          cases (eval bound O₂ x idx env hs f).val with
                          | none => exact hq1
                          | some vb' =>
                              dsimp only
                              cases (eval init O₂ x idx env hs (eval bound O₂ x idx env hs f).rem).val with
                              | none => exact List.mem_append_left _ hq1
                              | some vi' => exact List.mem_append_left _ (List.mem_append_left _ hq1)
                        · have hag1 : ∀ r ∈ (eval bound O₁ x idx env hs f).queries, O₂ r = O₁ r :=
                            fun r hr => hagree r (by rw [hp]; exact List.mem_append_left _ hr)
                          have heq1 := eval_eq_of_oracle_agree_symm bound O₂ O₁ x idx env hs f hag1
                          rw [heq1, hvb]; dsimp only
                          have hag2 : ∀ r ∈ pref', O₂ r = O₁ r :=
                            fun r hr => hagree r (by rw [hp]; exact List.mem_append_right _ hr)
                          have hq2 := ih.1 init O₁ O₂ x idx env hs (eval bound O₁ x idx env hs f).rem
                            pref' suff q (by omega) h2 hag2
                          cases (eval init O₂ x idx env hs (eval bound O₁ x idx env hs f).rem).val with
                          | none => exact List.mem_append_right _ hq2
                          | some vi' => exact List.mem_append_left _ (List.mem_append_right _ hq2)
                    | some vi =>
                        rw [hvi] at hq; dsimp only at hq
                        have hmin2 : min (eval init O₁ x idx env hs
                            (eval bound O₁ x idx env hs f).rem).rem f =
                            (eval init O₁ x idx env hs (eval bound O₁ x idx env hs f).rem).rem := by
                          omega
                        rw [hmin2] at hq
                        rcases list_append_eq_prefix_cons _ _ pref q suff hq with
                          ⟨suff12, h12⟩ | ⟨pref3, hp3, h3⟩
                        · rcases list_append_eq_prefix_cons _ _ pref q suff12 h12 with
                            ⟨suff1, h1⟩ | ⟨pref2, hp2, h2⟩
                          · have hq1 := ih.1 bound O₁ O₂ x idx env hs f pref suff1 q hf h1 hagree
                            cases (eval bound O₂ x idx env hs f).val with
                            | none => exact hq1
                            | some vb' =>
                                dsimp only
                                cases (eval init O₂ x idx env hs (eval bound O₂ x idx env hs f).rem).val with
                                | none => exact List.mem_append_left _ hq1
                                | some vi' => exact List.mem_append_left _ (List.mem_append_left _ hq1)
                          · have hag1 : ∀ r ∈ (eval bound O₁ x idx env hs f).queries, O₂ r = O₁ r :=
                              fun r hr => hagree r (by rw [hp2]; exact List.mem_append_left _ hr)
                            have heq1 := eval_eq_of_oracle_agree_symm bound O₂ O₁ x idx env hs f hag1
                            rw [heq1, hvb]; dsimp only
                            have hag2 : ∀ r ∈ pref2, O₂ r = O₁ r :=
                              fun r hr => hagree r (by rw [hp2]; exact List.mem_append_right _ hr)
                            have hq2 := ih.1 init O₁ O₂ x idx env hs (eval bound O₁ x idx env hs f).rem
                              pref2 suff12 q (by omega) h2 hag2
                            cases (eval init O₂ x idx env hs (eval bound O₁ x idx env hs f).rem).val with
                            | none => exact List.mem_append_right _ hq2
                            | some vi' => exact List.mem_append_left _ (List.mem_append_right _ hq2)
                        · have hag1 : ∀ r ∈ (eval bound O₁ x idx env hs f).queries, O₂ r = O₁ r :=
                            fun r hr => hagree r (by rw [hp3]; exact List.mem_append_left _ (List.mem_append_left _ hr))
                          have heq1 := eval_eq_of_oracle_agree_symm bound O₂ O₁ x idx env hs f hag1
                          rw [heq1, hvb]; dsimp only
                          have hag2 : ∀ r ∈ (eval init O₁ x idx env hs (eval bound O₁ x idx env hs f).rem).queries,
                              O₂ r = O₁ r :=
                            fun r hr => hagree r
                              (by rw [hp3]; exact List.mem_append_left _ (List.mem_append_right _ hr))
                          have heq2 := eval_eq_of_oracle_agree_symm init O₂ O₁ x idx env hs
                            (eval bound O₁ x idx env hs f).rem hag2
                          rw [heq2, hvi]; dsimp only
                          rw [hmin2]
                          have hag3 : ∀ r ∈ pref3, O₂ r = O₁ r :=
                            fun r hr => hagree r (by rw [hp3]; exact List.mem_append_right _ hr)
                          exact List.mem_append_right _ (ih.2 step O₁ O₂ x idx env hs vb.length vi
                            (eval init O₁ x idx env hs (eval bound O₁ x idx env hs f).rem).rem
                            pref3 suff q (by omega) h3 hag3)
            | query qExpr =>
                have hrem1 := eval_rem_le qExpr O₁ x idx env hs f
                simp only [eval, min_eval_rem_fuel] at hq ⊢
                cases hvq : (eval qExpr O₁ x idx env hs f).val with
                | none =>
                    rw [hvq] at hq; dsimp only at hq
                    have hq1 := ih.1 qExpr O₁ O₂ x idx env hs f pref suff q hf hq hagree
                    cases (eval qExpr O₂ x idx env hs f).val with
                    | none => exact hq1
                    | some vq' =>
                        dsimp only
                        cases hs with
                        | nil => exact List.mem_append_left _ hq1
                        | cons fr rest => rcases fr with ⟨h, hx, hidx, henv⟩; exact List.mem_append_left _ hq1
                | some vq =>
                    rw [hvq] at hq; dsimp only at hq
                    cases hs with
                    | nil =>
                        dsimp only at hq ⊢
                        rcases list_append_eq_prefix_cons _ _ pref q suff hq with
                          ⟨suff', h1⟩ | ⟨pref', hp, h2⟩
                        · have hq1 := ih.1 qExpr O₁ O₂ x idx env [] f pref suff' q hf h1 hagree
                          cases (eval qExpr O₂ x idx env [] f).val with
                          | none => exact hq1
                          | some vq' => exact List.mem_append_left _ hq1
                        · have hag1 : ∀ r ∈ (eval qExpr O₁ x idx env [] f).queries, O₂ r = O₁ r :=
                            fun r hr => hagree r (by rw [hp]; exact List.mem_append_left _ hr)
                          have heq1 := eval_eq_of_oracle_agree_symm qExpr O₂ O₁ x idx env [] f hag1
                          rw [heq1, hvq]; dsimp only
                          cases pref' with
                          | nil =>
                              simp only [List.nil_append, List.cons.injEq] at h2
                              rcases h2 with ⟨rfl, _⟩
                              exact List.mem_append_right _ (List.mem_singleton_self _)
                          | cons a as =>
                              simp only [List.cons_append, List.cons.injEq] at h2
                              have hlen := congrArg List.length h2.2
                              simp at hlen
                    | cons fr rest =>
                        rcases fr with ⟨h, hx, hidx, henv⟩
                        dsimp only at hq ⊢
                        rcases list_append_eq_prefix_cons _ _ pref q suff hq with
                          ⟨suff', h1⟩ | ⟨pref', hp, h2⟩
                        · have hq1 := ih.1 qExpr O₁ O₂ x idx env ((h, hx, hidx, henv) :: rest) f
                            pref suff' q hf h1 hagree
                          cases (eval qExpr O₂ x idx env ((h, hx, hidx, henv) :: rest) f).val with
                          | none => exact hq1
                          | some vq' => exact List.mem_append_left _ hq1
                        · have hag1 : ∀ r ∈ (eval qExpr O₁ x idx env ((h, hx, hidx, henv) :: rest) f).queries,
                              O₂ r = O₁ r :=
                            fun r hr => hagree r (by rw [hp]; exact List.mem_append_left _ hr)
                          have heq1 := eval_eq_of_oracle_agree_symm qExpr O₂ O₁ x idx env
                            ((h, hx, hidx, henv) :: rest) f hag1
                          rw [heq1, hvq]; dsimp only
                          have hag2 : ∀ r ∈ pref', O₂ r = O₁ r :=
                            fun r hr => hagree r (by rw [hp]; exact List.mem_append_right _ hr)
                          exact List.mem_append_right _ (ih.1 h O₁ O₂ hx vq (hidx :: henv) rest
                            (eval qExpr O₁ x idx env ((h, hx, hidx, henv) :: rest) f).rem
                            pref' suff q (by omega) h2 hag2)
            | subCall sub argX argIdx =>
                have hrem1 := eval_rem_le argX O₁ x idx env hs f
                simp only [eval, min_eval_rem_fuel] at hq ⊢
                cases hvx : (eval argX O₁ x idx env hs f).val with
                | none =>
                    rw [hvx] at hq; dsimp only at hq
                    have hq1 := ih.1 argX O₁ O₂ x idx env hs f pref suff q hf hq hagree
                    cases (eval argX O₂ x idx env hs f).val with
                    | none => exact hq1
                    | some vx' =>
                        dsimp only
                        cases (eval argIdx O₂ x idx env hs (eval argX O₂ x idx env hs f).rem).val with
                        | none => exact List.mem_append_left _ hq1
                        | some vi' => exact List.mem_append_left _ (List.mem_append_left _ hq1)
                | some vx =>
                    rw [hvx] at hq; dsimp only at hq
                    have hrem2 := eval_rem_le argIdx O₁ x idx env hs (eval argX O₁ x idx env hs f).rem
                    cases hvi : (eval argIdx O₁ x idx env hs (eval argX O₁ x idx env hs f).rem).val with
                    | none =>
                        rw [hvi] at hq; dsimp only at hq
                        rcases list_append_eq_prefix_cons _ _ pref q suff hq with
                          ⟨suff', h1⟩ | ⟨pref', hp, h2⟩
                        · have hq1 := ih.1 argX O₁ O₂ x idx env hs f pref suff' q hf h1 hagree
                          cases (eval argX O₂ x idx env hs f).val with
                          | none => exact hq1
                          | some vx' =>
                              dsimp only
                              cases (eval argIdx O₂ x idx env hs (eval argX O₂ x idx env hs f).rem).val with
                              | none => exact List.mem_append_left _ hq1
                              | some vi' => exact List.mem_append_left _ (List.mem_append_left _ hq1)
                        · have hag1 : ∀ r ∈ (eval argX O₁ x idx env hs f).queries, O₂ r = O₁ r :=
                            fun r hr => hagree r (by rw [hp]; exact List.mem_append_left _ hr)
                          have heq1 := eval_eq_of_oracle_agree_symm argX O₂ O₁ x idx env hs f hag1
                          rw [heq1, hvx]; dsimp only
                          have hag2 : ∀ r ∈ pref', O₂ r = O₁ r :=
                            fun r hr => hagree r (by rw [hp]; exact List.mem_append_right _ hr)
                          have hq2 := ih.1 argIdx O₁ O₂ x idx env hs (eval argX O₁ x idx env hs f).rem
                            pref' suff q (by omega) h2 hag2
                          cases (eval argIdx O₂ x idx env hs (eval argX O₁ x idx env hs f).rem).val with
                          | none => exact List.mem_append_right _ hq2
                          | some vi' => exact List.mem_append_left _ (List.mem_append_right _ hq2)
                    | some vi =>
                        rw [hvi] at hq; dsimp only at hq
                        have hmin2 : min (eval argIdx O₁ x idx env hs
                            (eval argX O₁ x idx env hs f).rem).rem f =
                            (eval argIdx O₁ x idx env hs (eval argX O₁ x idx env hs f).rem).rem := by
                          omega
                        rw [hmin2] at hq
                        rcases list_append_eq_prefix_cons _ _ pref q suff hq with
                          ⟨suff12, h12⟩ | ⟨pref3, hp3, h3⟩
                        · rcases list_append_eq_prefix_cons _ _ pref q suff12 h12 with
                            ⟨suff1, h1⟩ | ⟨pref2, hp2, h2⟩
                          · have hq1 := ih.1 argX O₁ O₂ x idx env hs f pref suff1 q hf h1 hagree
                            cases (eval argX O₂ x idx env hs f).val with
                            | none => exact hq1
                            | some vx' =>
                                dsimp only
                                cases (eval argIdx O₂ x idx env hs (eval argX O₂ x idx env hs f).rem).val with
                                | none => exact List.mem_append_left _ hq1
                                | some vi' => exact List.mem_append_left _ (List.mem_append_left _ hq1)
                          · have hag1 : ∀ r ∈ (eval argX O₁ x idx env hs f).queries, O₂ r = O₁ r :=
                              fun r hr => hagree r (by rw [hp2]; exact List.mem_append_left _ hr)
                            have heq1 := eval_eq_of_oracle_agree_symm argX O₂ O₁ x idx env hs f hag1
                            rw [heq1, hvx]; dsimp only
                            have hag2 : ∀ r ∈ pref2, O₂ r = O₁ r :=
                              fun r hr => hagree r (by rw [hp2]; exact List.mem_append_right _ hr)
                            have hq2 := ih.1 argIdx O₁ O₂ x idx env hs (eval argX O₁ x idx env hs f).rem
                              pref2 suff12 q (by omega) h2 hag2
                            cases (eval argIdx O₂ x idx env hs (eval argX O₁ x idx env hs f).rem).val with
                            | none => exact List.mem_append_right _ hq2
                            | some vi' => exact List.mem_append_left _ (List.mem_append_right _ hq2)
                        · have hag1 : ∀ r ∈ (eval argX O₁ x idx env hs f).queries, O₂ r = O₁ r :=
                            fun r hr => hagree r (by rw [hp3]; exact List.mem_append_left _ (List.mem_append_left _ hr))
                          have heq1 := eval_eq_of_oracle_agree_symm argX O₂ O₁ x idx env hs f hag1
                          rw [heq1, hvx]; dsimp only
                          have hag2 : ∀ r ∈ (eval argIdx O₁ x idx env hs (eval argX O₁ x idx env hs f).rem).queries,
                              O₂ r = O₁ r :=
                            fun r hr => hagree r
                              (by rw [hp3]; exact List.mem_append_left _ (List.mem_append_right _ hr))
                          have heq2 := eval_eq_of_oracle_agree_symm argIdx O₂ O₁ x idx env hs
                            (eval argX O₁ x idx env hs f).rem hag2
                          rw [heq2, hvi]; dsimp only
                          rw [hmin2]
                          have hag3 : ∀ r ∈ pref3, O₂ r = O₁ r :=
                            fun r hr => hagree r (by rw [hp3]; exact List.mem_append_right _ hr)
                          exact List.mem_append_right _ (ih.1 sub O₁ O₂ vx vi [] hs
                            (eval argIdx O₁ x idx env hs (eval argX O₁ x idx env hs f).rem).rem
                            pref3 suff q (by omega) h3 hag3)
            | substOracle body handler =>
                simp only [eval] at hq ⊢
                exact ih.1 body O₁ O₂ x idx env ((handler, x, idx, env) :: hs) f pref suff q hf hq hagree
      refine ⟨hev, fun step O₁ O₂ x idx env hs k acc rem pref suff q hr hq hagree => ?_⟩
      induction k generalizing acc rem pref with
      | zero => simp [evalIter] at hq
      | succ k ihk =>
          have hrem1 := eval_rem_le step O₁ x idx (acc :: env) hs rem
          simp only [evalIter, min_eval_rem_fuel] at hq ⊢
          cases hvs : (eval step O₁ x idx (acc :: env) hs rem).val with
          | none =>
              rw [hvs] at hq; dsimp only at hq
              have hq1 := hev step O₁ O₂ x idx (acc :: env) hs rem pref suff q hr hq hagree
              cases (eval step O₂ x idx (acc :: env) hs rem).val with
              | none => exact hq1
              | some acc' => exact List.mem_append_left _ hq1
          | some acc' =>
              rw [hvs] at hq; dsimp only at hq
              rcases list_append_eq_prefix_cons _ _ pref q suff hq with
                ⟨suff', h1⟩ | ⟨pref', hp, h2⟩
              · have hq1 := hev step O₁ O₂ x idx (acc :: env) hs rem pref suff' q hr h1 hagree
                cases (eval step O₂ x idx (acc :: env) hs rem).val with
                | none => exact hq1
                | some acc2 => exact List.mem_append_left _ hq1
              · have hag1 : ∀ r ∈ (eval step O₁ x idx (acc :: env) hs rem).queries, O₂ r = O₁ r :=
                  fun r hr => hagree r (by rw [hp]; exact List.mem_append_left _ hr)
                have heq1 := eval_eq_of_oracle_agree_symm step O₂ O₁ x idx (acc :: env) hs rem hag1
                rw [heq1, hvs]; dsimp only
                have hag2 : ∀ r ∈ pref', O₂ r = O₁ r :=
                  fun r hr => hagree r (by rw [hp]; exact List.mem_append_right _ hr)
                exact List.mem_append_right _ (ihk acc' (eval step O₁ x idx (acc :: env) hs rem).rem
                  pref' (by omega) h2 hag2)

/-- **Deterministic Query-Prefix Invariant:** If oracle `O₂` agrees with `O₁` on every query before
`q` in `(eval p O₁ ...).queries`, then `O₂` also issues `q`. -/
theorem eval_prefix_agree_next_query {p : OracleProg} {O₁ O₂ : Oracle} {x idx : Word}
    {env : List Word} {hs : List HandlerFrame} {fuel : Nat} {pref suff : List Word} {q : Word}
    (hq : (eval p O₁ x idx env hs fuel).queries = pref ++ q :: suff)
    (hagree : ∀ r ∈ pref, O₂ r = O₁ r) :
    q ∈ (eval p O₂ x idx env hs fuel).queries :=
  (eval_prefix_agree_next_query_aux fuel).1 p O₁ O₂ x idx env hs fuel pref suff q
    (le_refl fuel) hq hagree

/-- Test whether a word `w` satisfies every coordinate assignment `(i, b)` in `ρ`. -/
def matchesAssign (ρ : List (Nat × Bool)) (w : Word) : Bool :=
  ρ.all (fun ib => decide (w[ib.1]?.getD false = ib.2))

/-- Domain membership test for a partial coordinate assignment `ρ`. -/
def assignHasKey (ρ : List (Nat × Bool)) (i : Nat) : Bool :=
  ρ.any (fun ib => decide (ib.1 = i))

/-- Subcube of all `N`-bit words matching partial assignment `ρ`. -/
def subcubeWords (N : Nat) (ρ : List (Nat × Bool)) : List Word :=
  (allWords N).filter (matchesAssign ρ)

-- Splitting `subcubeWords N ρ` on a fresh coordinate `i < N` into `false` and `true` halves.
private theorem subcubeWords_split_card (N : Nat) (ρ : List (Nat × Bool)) (i : Nat)
    (f : Word → Bool) :
    ((subcubeWords N ρ).filter f).length =
      ((subcubeWords N ((i, false) :: ρ)).filter f).length +
      ((subcubeWords N ((i, true) :: ρ)).filter f).length := by
  have haux : ∀ ws : List Word,
      (ws.filter (fun w => matchesAssign ρ w && f w)).length =
        (ws.filter (fun w => matchesAssign ((i, false) :: ρ) w && f w)).length +
        (ws.filter (fun w => matchesAssign ((i, true) :: ρ) w && f w)).length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w rest ih =>
        simp only [List.filter_cons]
        have hhead :
            (matchesAssign ((i, false) :: ρ) w && f w) =
              (decide (w[i]?.getD false = false) && matchesAssign ρ w && f w) ∧
            (matchesAssign ((i, true) :: ρ) w && f w) =
              (decide (w[i]?.getD false = true) && matchesAssign ρ w && f w) := by
          simp [matchesAssign, List.all_cons, Bool.and_assoc]
        rw [hhead.1, hhead.2]
        cases hwi : w[i]?.getD false <;> cases hρ : matchesAssign ρ w <;>
          cases hfw : f w <;> simp [ih] <;> omega
  simpa only [subcubeWords, List.filter_filter, Bool.and_comm] using haux (allWords N)

-- Exact size of a subcube fixing `ρ.length` distinct coordinates `< N`: `2 ^ (N - ρ.length)`.
private theorem subcubeWords_length (N : Nat) :
    ∀ (ρ : List (Nat × Bool)),
      (ρ.map Prod.fst).Nodup → (∀ ib ∈ ρ, ib.1 < N) →
      (subcubeWords N ρ).length = 2 ^ (N - ρ.length) := by
  intro ρ
  induction ρ with
  | nil =>
      intro _ _
      have hall : (allWords N).filter (matchesAssign []) = allWords N := by
        apply List.filter_eq_self.mpr
        intro w _; rfl
      simp [subcubeWords, hall]
  | cons ib rest ih =>
      rcases ib with ⟨i, b⟩
      intro hnd hlt
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hi : i < N := hlt (i, b) (List.mem_cons_self ..)
      have hlt' : ∀ p ∈ rest, p.1 < N := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
      have hih := ih hnd.2 hlt'
      have hlen_le : rest.length + 1 ≤ N := by
        have hsub : (i :: rest.map Prod.fst).length ≤ (List.range N).length := by
          have hsub2 : ∀ a ∈ (i :: rest.map Prod.fst), a ∈ List.range N := by
            intro a ha
            rw [List.mem_range]
            simp only [List.mem_cons, List.mem_map] at ha
            rcases ha with rfl | ⟨p, hp, rfl⟩
            · exact hi
            · exact hlt' p hp
          have hrev : (i :: rest.map Prod.fst).length ≤
              (List.range N).length +
                ((i :: rest.map Prod.fst).filter (fun a => decide (a ∉ List.range N))).length :=
            nodup_filter_not_mem_length_ge _ _ (List.nodup_cons.mpr hnd)
          have hzero : ((i :: rest.map Prod.fst).filter (fun a => decide (a ∉ List.range N))) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro a ha; simp [hsub2 a ha]
          rw [hzero, List.length_nil] at hrev; omega
        simp only [List.length_cons, List.length_map, List.length_range] at hsub; omega
      -- Bijection between `subcubeWords N ((i, false) :: rest)` and `subcubeWords N ((i, true) :: rest)`
      -- via flipping bit `i`: both have the exact same length, summing to `2 ^ (N - rest.length)`.
      have hsplit := subcubeWords_split_card N rest i (fun _ => true)
      simp only [List.filter_true] at hsplit
      have hflip : ∀ c : Bool,
          (subcubeWords N ((i, c) :: rest)).length ≤ (subcubeWords N ((i, !c) :: rest)).length := by
        intro c
        let flipFn : Word → Word := fun w => w.set i (!c)
        have hmem_map : ∀ w ∈ subcubeWords N ((i, c) :: rest),
            flipFn w ∈ subcubeWords N ((i, !c) :: rest) := by
          intro w hw
          simp only [subcubeWords, List.mem_filter, mem_allWords_iff, matchesAssign, List.all_cons,
            Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw ⊢
          refine ⟨by simp [flipFn, hw.1], ?_, ?_⟩
          · have hltw : i < (w.set i (!c)).length := by simp [hw.1, hi]
            simp [flipFn, List.getElem?_eq_getElem hltw]
          · intro p hp
            have hne : i ≠ p.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hp)
            have hlt1 : p.1 < (w.set i (!c)).length := by simp [hw.1, hlt' p hp]
            have hlt2 : p.1 < w.length := by rw [hw.1]; exact hlt' p hp
            have hp0 := hw.2.2 p hp
            rw [List.getElem?_eq_getElem hlt2, Option.getD_some] at hp0
            dsimp only [flipFn]
            rw [List.getElem?_eq_getElem hlt1, Option.getD_some, List.getElem_set_ne hne, hp0]
        have hinj : ∀ w₁ ∈ subcubeWords N ((i, c) :: rest), ∀ w₂ ∈ subcubeWords N ((i, c) :: rest),
            flipFn w₁ = flipFn w₂ → w₁ = w₂ := by
          intro w₁ hw₁ w₂ hw₂ heq
          simp only [subcubeWords, List.mem_filter, mem_allWords_iff, matchesAssign, List.all_cons,
            Bool.and_eq_true, decide_eq_true_eq] at hw₁ hw₂
          apply List.ext_getElem
          · rw [hw₁.1, hw₂.1]
          · intro k hk1 hk2
            by_cases hki : k = i
            · subst hki
              have h1 := hw₁.2.1; have h2 := hw₂.2.1
              rw [List.getElem?_eq_getElem hk1, Option.getD_some] at h1
              rw [List.getElem?_eq_getElem hk2, Option.getD_some] at h2
              rw [h1, h2]
            · have hget := congrArg (fun u => u[k]?) heq
              have h1 : k < (w₁.set i (!c)).length := by simp [hk1]
              have h2 : k < (w₂.set i (!c)).length := by simp [hk2]
              dsimp only [flipFn] at hget
              rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq,
                List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hki)] at hget
              exact hget
        have hnd_src : (subcubeWords N ((i, c) :: rest)).Nodup := (allWords_nodup N).filter _
        have hnd_img : ((subcubeWords N ((i, c) :: rest)).map flipFn).Nodup :=
          hnd_src.map_on hinj
        have hsub_img : ∀ a ∈ (subcubeWords N ((i, c) :: rest)).map flipFn,
            a ∈ subcubeWords N ((i, !c) :: rest) := by
          intro a ha
          rw [List.mem_map] at ha
          rcases ha with ⟨w, hw, rfl⟩
          exact hmem_map w hw
        have hle := nodup_length_le_of_subset hnd_img hsub_img
        simpa [List.length_map] using hle
      have heq_halves :
          (subcubeWords N ((i, false) :: rest)).length =
            (subcubeWords N ((i, true) :: rest)).length := by
        have h1 := hflip false
        have h2 := hflip true
        simp only [Bool.not_false, Bool.not_true] at h1 h2
        omega
      have hpow : 2 ^ (N - rest.length) = 2 * 2 ^ (N - (rest.length + 1)) := by
        have hsub : N - rest.length = (N - (rest.length + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ]; omega
      cases b <;> simp only [List.length_cons] <;> omega

-- Extract the first element of `xs` satisfying predicate `P` as `xs = pref ++ q :: suff`.
private theorem exists_first_split {α : Type} (P : α → Bool) (xs : List α)
    (h : ∃ x ∈ xs, P x = true) :
    ∃ (pref suff : List α) (q : α),
      xs = pref ++ q :: suff ∧ P q = true ∧ ∀ r ∈ pref, P r = false := by
  induction xs with
  | nil => rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons a rest ih =>
      cases hPa : P a with
      | true => exact ⟨[], rest, a, rfl, hPa, fun _ hr => nomatch hr⟩
      | false =>
          have hrest : ∃ x ∈ rest, P x = true := by
            rcases h with ⟨x, hx, hPx⟩
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hmem
            · rw [hPa] at hPx; cases hPx
            · exact ⟨x, hmem, hPx⟩
          rcases ih hrest with ⟨pref, suff, q, heq, hPq, hall⟩
          refine ⟨a :: pref, suff, q, by simp [heq], hPq, fun r hr => ?_⟩
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr'
          · exact hPa
          · exact hall r hr'

-- Counting `true` outputs of a depth-`t` (`t < 2 ^ d`) oracle program on a subcube is always EVEN.
private theorem decision_tree_even_parity_aux (p : OracleProg) (d : Nat) (j : Word) (t : Nat) :
    ∀ (m : Nat) (ρ : List (Nat × Bool)),
      (ρ.map Prod.fst).Nodup →
      (∀ ib ∈ ρ, ib.1 < 2 ^ d) →
      ρ.length + m < 2 ^ d →
      (∀ w ∈ subcubeWords (2 ^ d) ρ,
        ((eval p (wordOracle d w) (unaryWord d) j [] [] t).queries.filter
          (fun q => decide (q.length = d ∧ assignHasKey ρ (bitsToNat q) = false))).length ≤ m) →
      ((subcubeWords (2 ^ d) ρ).filter (fun w =>
        ((eval p (wordOracle d w) (unaryWord d) j [] [] t).val.getD []).head?.getD false)).length % 2 = 0 := by
  intro m
  induction m with
  | zero =>
      intro ρ hnd hlt hlen hqbd
      cases hsub : subcubeWords (2 ^ d) ρ with
      | nil => simp
      | cons w₀ rest =>
          have hw₀Mem : w₀ ∈ subcubeWords (2 ^ d) ρ := by rw [hsub]; exact List.mem_cons_self ..
          have hq0 := hqbd w₀ hw₀Mem
          have hnoFree : ∀ q ∈ (eval p (wordOracle d w₀) (unaryWord d) j [] [] t).queries,
              q.length = d → assignHasKey ρ (bitsToNat q) = true := by
            intro q hq hqd
            by_contra hne
            have hfalse : assignHasKey ρ (bitsToNat q) = false := by
              cases h : assignHasKey ρ (bitsToNat q) <;> simp_all
            have hmemf : q ∈ (eval p (wordOracle d w₀) (unaryWord d) j [] [] t).queries.filter
                (fun q => decide (q.length = d ∧ assignHasKey ρ (bitsToNat q) = false)) := by
              rw [List.mem_filter]; exact ⟨hq, by simp [hqd, hfalse]⟩
            have hpos : 0 < ((eval p (wordOracle d w₀) (unaryWord d) j [] [] t).queries.filter
                (fun q => decide (q.length = d ∧ assignHasKey ρ (bitsToNat q) = false))).length :=
              List.length_pos_of_mem hmemf
            omega
          have hconst : ∀ w ∈ subcubeWords (2 ^ d) ρ,
              ((eval p (wordOracle d w) (unaryWord d) j [] [] t).val.getD []).head?.getD false =
              ((eval p (wordOracle d w₀) (unaryWord d) j [] [] t).val.getD []).head?.getD false := by
            intro w hw
            have hagree : ∀ q ∈ (eval p (wordOracle d w₀) (unaryWord d) j [] [] t).queries,
                wordOracle d w q = wordOracle d w₀ q := by
              intro q hq
              unfold wordOracle
              split_ifs with hqd
              · have hk := hnoFree q hq hqd
                simp only [assignHasKey, List.any_eq_true, decide_eq_true_eq] at hk
                rcases hk with ⟨⟨i, b⟩, hib, hiEq⟩
                simp only [subcubeWords, List.mem_filter, matchesAssign, List.all_eq_true,
                  decide_eq_true_eq] at hw hw₀Mem
                have h1 := hw.2 (i, b) hib
                have h2 := hw₀Mem.2 (i, b) hib
                rw [← hiEq, h1, h2]
              · rfl
            have hev := eval_eq_of_oracle_agree_symm p (wordOracle d w) (wordOracle d w₀)
              (unaryWord d) j [] [] t hagree
            rw [hev]
          cases hb₀ : ((eval p (wordOracle d w₀) (unaryWord d) j [] [] t).val.getD []).head?.getD false with
          | false =>
              have hnil : (subcubeWords (2 ^ d) ρ).filter (fun w =>
                  ((eval p (wordOracle d w) (unaryWord d) j [] [] t).val.getD []).head?.getD false) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro w hw; rw [hconst w hw, hb₀]; decide
              rw [← hsub, hnil]; simp
          | true =>
              have hall : (subcubeWords (2 ^ d) ρ).filter (fun w =>
                  ((eval p (wordOracle d w) (unaryWord d) j [] [] t).val.getD []).head?.getD false) =
                  subcubeWords (2 ^ d) ρ := by
                apply List.filter_eq_self.mpr
                intro w hw; rw [hconst w hw, hb₀]
              rw [← hsub, hall, subcubeWords_length (2 ^ d) ρ hnd hlt]
              have hpos : 1 ≤ 2 ^ d - ρ.length := by omega
              obtain ⟨k, hk⟩ : ∃ k, 2 ^ d - ρ.length = k + 1 := ⟨2 ^ d - ρ.length - 1, by omega⟩
              rw [hk, Nat.pow_succ]; omega
  | succ m ih =>
      intro ρ hnd hlt hlen hqbd
      cases hsub : subcubeWords (2 ^ d) ρ with
      | nil => simp
      | cons w₀ rest =>
          have hw₀Mem : w₀ ∈ subcubeWords (2 ^ d) ρ := by rw [hsub]; exact List.mem_cons_self ..
          let P : Word → Bool := fun q => decide (q.length = d ∧ assignHasKey ρ (bitsToNat q) = false)
          by_cases hex : ∃ q ∈ (eval p (wordOracle d w₀) (unaryWord d) j [] [] t).queries, P q = true
          · rcases exists_first_split P _ hex with ⟨pref, suff, q₀, hqSplit, hPq₀, hPrefFalse⟩
            have hq₀Len : q₀.length = d := (of_decide_eq_true hPq₀).1
            have hq₀Fresh : assignHasKey ρ (bitsToNat q₀) = false := (of_decide_eq_true hPq₀).2
            set i := bitsToNat q₀
            have hiLt : i < 2 ^ d := hq₀Len ▸ bitsToNat_lt q₀
            have hiNotMem : i ∉ ρ.map Prod.fst := by
              intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨ib, hib, hibEq⟩
              have ht : assignHasKey ρ i = true := by
                simp only [assignHasKey, List.any_eq_true, decide_eq_true_eq]
                exact ⟨ib, hib, hibEq⟩
              rw [ht] at hq₀Fresh; cases hq₀Fresh
            -- Every `w ∈ subcubeWords (2 ^ d) ρ` agrees with `w₀` on `pref`, so it also issues `q₀`!
            have hall_q₀ : ∀ w ∈ subcubeWords (2 ^ d) ρ,
                q₀ ∈ (eval p (wordOracle d w) (unaryWord d) j [] [] t).queries := by
              intro w hw
              apply eval_prefix_agree_next_query hqSplit
              intro r hr
              unfold wordOracle
              split_ifs with hrd
              · have hPf := hPrefFalse r hr
                have hk : assignHasKey ρ (bitsToNat r) = true := by
                  cases h : assignHasKey ρ (bitsToNat r)
                  · simp [P, hrd, h] at hPf
                  · rfl
                simp only [assignHasKey, List.any_eq_true, decide_eq_true_eq] at hk
                rcases hk with ⟨⟨k, b⟩, hkb, hkEq⟩
                simp only [subcubeWords, List.mem_filter, matchesAssign, List.all_eq_true,
                  decide_eq_true_eq] at hw hw₀Mem
                rw [← hkEq, hw.2 (k, b) hkb, hw₀Mem.2 (k, b) hkb]
              · rfl
            -- Adding `(i, b)` drops `q₀` from the unfixed queries of EVERY `w` matching `(i, b) :: ρ`.
            have hstep : ∀ b : Bool,
                ((subcubeWords (2 ^ d) ((i, b) :: ρ)).filter (fun w =>
                  ((eval p (wordOracle d w) (unaryWord d) j [] [] t).val.getD
                    []).head?.getD false)).length % 2 = 0 := by
              intro b
              apply ih ((i, b) :: ρ)
              · simp [List.nodup_cons, hiNotMem, hnd]
              · intro ib hib
                simp only [List.mem_cons] at hib
                rcases hib with rfl | hrest
                · exact hiLt
                · exact hlt ib hrest
              · simp only [List.length_cons]; omega
              · intro w hw
                have hwρ : w ∈ subcubeWords (2 ^ d) ρ := by
                  simp only [subcubeWords, List.mem_filter, matchesAssign, List.all_cons,
                    Bool.and_eq_true] at hw ⊢
                  exact ⟨hw.1, hw.2.2⟩
                have hbd := hqbd w hwρ
                have hq₀In : q₀ ∈ (eval p (wordOracle d w) (unaryWord d) j [] [] t).queries :=
                  hall_q₀ w hwρ
                -- Strict filter drop: `q₀` satisfies the old predicate `P` but NOT the new predicate `P'`.
                let P' : Word → Bool :=
                  fun q => decide (q.length = d ∧ assignHasKey ((i, b) :: ρ) (bitsToNat q) = false)
                have hdrop : ∀ qs : List Word, q₀ ∈ qs → P q₀ = true → P' q₀ = false →
                    (∀ q, P' q = true → P q = true) →
                    (qs.filter P').length + 1 ≤ (qs.filter P).length := by
                  intro qs
                  induction qs with
                  | nil => intro hmem; cases hmem
                  | cons a as iha =>
                      intro hmem hPq hP'q hsubP
                      simp only [List.mem_cons] at hmem
                      rcases hmem with rfl | hrest
                      · simp only [List.filter_cons, hPq, hP'q, ite_true, Bool.false_eq_true,
                          ite_false, List.length_cons]
                        have hle : ∀ l : List Word, (l.filter P').length ≤ (l.filter P).length := by
                          intro l; induction l with
                          | nil => simp
                          | cons u us ihu =>
                              cases h1 : P' u <;> cases h2 : P u
                              · simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ite_false]; exact ihu
                              · simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ite_false,
                                  ite_true, List.length_cons]; omega
                              · have := hsubP u h1; rw [h2] at this; cases this
                              · simp only [List.filter_cons, h1, h2, ite_true, List.length_cons]; omega
                        exact Nat.succ_le_succ (hle as)
                      · have hr := iha hrest hPq hP'q hsubP
                        cases h1 : P' a <;> cases h2 : P a
                        · simp [h1, h2, hr]
                        · simp [h1, h2]; omega
                        · have := hsubP a h1; rw [h2] at this; cases this
                        · simp [h1, h2, hr]
                have hP'q₀ : P' q₀ = false := by
                  simp [P', assignHasKey, i]
                have hsubP : ∀ q, P' q = true → P q = true := by
                  intro q hq'
                  have hq1 := of_decide_eq_true hq'
                  apply decide_eq_true
                  refine ⟨hq1.1, ?_⟩
                  have h2 := hq1.2
                  simp only [assignHasKey, List.any_cons] at h2 ⊢
                  cases h1 : decide (i = bitsToNat q) <;>
                    cases h3 : ρ.any (fun ib => decide (ib.1 = bitsToNat q)) <;> simp_all
                have hltDrop := hdrop _ hq₀In hPq₀ hP'q₀ hsubP
                dsimp only [P, P'] at hltDrop
                omega
            rw [← hsub, subcubeWords_split_card (2 ^ d) ρ i]
            have h0 := hstep false
            have h1 := hstep true
            omega
          · -- No unfixed valid-length query on `w₀`: identical constant-on-subcube argument!
            have hconst : ∀ w ∈ subcubeWords (2 ^ d) ρ,
                ((eval p (wordOracle d w) (unaryWord d) j [] [] t).val.getD []).head?.getD false =
                ((eval p (wordOracle d w₀) (unaryWord d) j [] [] t).val.getD []).head?.getD false := by
              intro w hw
              have hagree : ∀ q ∈ (eval p (wordOracle d w₀) (unaryWord d) j [] [] t).queries,
                  wordOracle d w q = wordOracle d w₀ q := by
                intro q hq
                unfold wordOracle
                split_ifs with hqd
                · have hk : assignHasKey ρ (bitsToNat q) = true := by
                    cases h : assignHasKey ρ (bitsToNat q)
                    · exfalso; exact hex ⟨q, hq, by simp [P, hqd, h]⟩
                    · rfl
                  simp only [assignHasKey, List.any_eq_true, decide_eq_true_eq] at hk
                  rcases hk with ⟨⟨k, b⟩, hkb, hkEq⟩
                  simp only [subcubeWords, List.mem_filter, matchesAssign, List.all_eq_true,
                    decide_eq_true_eq] at hw hw₀Mem
                  rw [← hkEq, hw.2 (k, b) hkb, hw₀Mem.2 (k, b) hkb]
                · rfl
              have hev := eval_eq_of_oracle_agree_symm p (wordOracle d w) (wordOracle d w₀)
                (unaryWord d) j [] [] t hagree
              rw [hev]
            cases hb₀ : ((eval p (wordOracle d w₀) (unaryWord d) j [] [] t).val.getD []).head?.getD false with
            | false =>
                have hnil : (subcubeWords (2 ^ d) ρ).filter (fun w =>
                    ((eval p (wordOracle d w) (unaryWord d) j [] [] t).val.getD []).head?.getD false) = [] := by
                  apply List.filter_eq_nil_iff.mpr
                  intro w hw; rw [hconst w hw, hb₀]; decide
                rw [← hsub, hnil]; simp
            | true =>
                have hall : (subcubeWords (2 ^ d) ρ).filter (fun w =>
                    ((eval p (wordOracle d w) (unaryWord d) j [] [] t).val.getD []).head?.getD false) =
                    subcubeWords (2 ^ d) ρ := by
                  apply List.filter_eq_self.mpr
                  intro w hw; rw [hconst w hw, hb₀]
                rw [← hsub, hall, subcubeWords_length (2 ^ d) ρ hnd hlt]
                obtain ⟨k, hk⟩ : ∃ k, 2 ^ d - ρ.length = k + 1 := ⟨2 ^ d - ρ.length - 1, by omega⟩
                rw [hk, Nat.pow_succ]; omega

/-- **Hypercube Parity Lemma:** Every `PltReduction` running in `< 2 ^ d` steps accepts an EVEN
number of `2 ^ d`-bit inputs at every fixed output bit index `j`. -/
theorem decision_tree_even_parity (R : PltReduction) {d : Nat} (j : Word)
    (hlt : R.timeBound.eval d < 2 ^ d) :
    ((allWords (2 ^ d)).filter (fun w => R.evalBit d w j)).length % 2 = 0 := by
  have h := decision_tree_even_parity_aux R.prog d j (R.timeBound.eval d) (R.timeBound.eval d) []
    (by simp) (fun _ hmem => nomatch hmem) (by simpa using hlt)
    (fun w _ => le_trans (List.length_filter_le _ _) (pltRed_query_bound R d w j))
  have hsub : subcubeWords (2 ^ d) [] = allWords (2 ^ d) := by
    simp [subcubeWords, matchesAssign]
  rw [hsub] at h
  exact h

/-! ## Section 5: Combinatorial `≰_m^{plt}` Obstructions -/

-- Helper: `L_NP.yes (R.evalWord d w)` iff some output index `k < 2 ^ outDepth(d)` evaluates to `true`.
private theorem L_NP_yes_evalWord_iff (R : PltReduction) (d : Nat) (w : Word) :
    L_NP.yes (R.evalWord d w) ↔
      ∃ k : Nat, k < 2 ^ (R.outDepth.eval d) ∧ R.evalBit d w (natToBits (R.outDepth.eval d) k) = true := by
  simp only [L_NP, LeafLangPair.ofTotal, L_NP_bool, PltReduction.evalWord, List.any_eq_true,
    List.mem_map, List.mem_range, id_eq]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, htrue⟩; exact ⟨k, hk, htrue⟩
  · rintro ⟨k, hk, htrue⟩; exact ⟨true, ⟨k, hk, htrue⟩, rfl⟩

-- Helper: `L_NP.no (R.evalWord d w)` iff every output index `k < 2 ^ outDepth(d)` evaluates to `false`.
private theorem L_NP_no_evalWord_iff (R : PltReduction) (d : Nat) (w : Word) :
    L_NP.no (R.evalWord d w) ↔
      ∀ k : Nat, k < 2 ^ (R.outDepth.eval d) → R.evalBit d w (natToBits (R.outDepth.eval d) k) = false := by
  simp only [L_NP, LeafLangPair.ofTotal, L_NP_bool, PltReduction.evalWord, List.any_eq_false,
    List.mem_map, List.mem_range, id_eq, Bool.not_eq_true]
  constructor
  · intro h k hk; exact h _ ⟨k, hk, rfl⟩
  · rintro h _ ⟨k, hk, rfl⟩; exact h k hk

-- Helper: `L_coNP.yes (R.evalWord d w)` iff every output index `k < 2 ^ outDepth(d)` evaluates to `true`.
private theorem L_coNP_yes_evalWord_iff (R : PltReduction) (d : Nat) (w : Word) :
    L_coNP.yes (R.evalWord d w) ↔
      ∀ k : Nat, k < 2 ^ (R.outDepth.eval d) → R.evalBit d w (natToBits (R.outDepth.eval d) k) = true := by
  simp only [L_coNP, LeafLangPair.ofTotal, L_coNP_bool, PltReduction.evalWord, List.all_eq_true,
    List.mem_map, List.mem_range, id_eq]
  constructor
  · intro h k hk; exact h _ ⟨k, hk, rfl⟩
  · rintro h _ ⟨k, hk, rfl⟩; exact h k hk

-- Helper: `L_coNP.no (R.evalWord d w)` iff some output index `k < 2 ^ outDepth(d)` evaluates to `false`.
private theorem L_coNP_no_evalWord_iff (R : PltReduction) (d : Nat) (w : Word) :
    L_coNP.no (R.evalWord d w) ↔
      ∃ k : Nat, k < 2 ^ (R.outDepth.eval d) ∧ R.evalBit d w (natToBits (R.outDepth.eval d) k) = false := by
  simp only [L_coNP, LeafLangPair.ofTotal, L_coNP_bool, PltReduction.evalWord, List.all_eq_false,
    List.mem_map, List.mem_range, id_eq, Bool.not_eq_true]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hfalse⟩; exact ⟨k, hk, hfalse⟩
  · rintro ⟨k, hk, hfalse⟩; exact ⟨false, ⟨k, hk, hfalse⟩, rfl⟩

/-- **Obstruction 1:** `L_NP ≰_m^{plt} L_coNP` — flipping one unqueried `0 → 1` bit switches
`L_NP` from `no` to `yes` while freezing a rejecting `L_coNP` output leaf at `false`. -/
theorem not_pltRed_NP_coNP : ¬ PltRed L_NP L_coNP := by
  rintro ⟨R, hR⟩
  obtain ⟨d, hd0⟩ := exp_dominates_poly R.timeBound
  have hd : R.timeBound.eval d < 2 ^ d := hd0 d (le_refl d)
  let w₀ : Word := List.replicate (2 ^ d) false
  have hw₀Len : w₀.length = 2 ^ d := List.length_replicate
  rcases hR d w₀ hw₀Len with ⟨_, _, hno₀⟩
  have hNPno : L_NP.no w₀ := by
    simp [L_NP, LeafLangPair.ofTotal, L_NP_bool, w₀]
  have hcoNPno : L_coNP.no (R.evalWord d w₀) := hno₀ hNPno
  rcases (L_coNP_no_evalWord_iff R d w₀).mp hcoNPno with ⟨k, hk, hbitFalse⟩
  set j := natToBits (R.outDepth.eval d) k
  have hqLen : (eval R.prog (wordOracle d w₀) (unaryWord d) j [] [] (R.timeBound.eval d)).queries.length <
      2 ^ d := lt_of_le_of_lt (pltRed_query_bound R d w₀ j) hd
  obtain ⟨i, hi, hnotQ⟩ := exists_unqueried_index (le_refl (2 ^ d)) hqLen
  let w₁ : Word := w₀.set i true
  have hw₁Len : w₁.length = 2 ^ d := by simp [w₁, hw₀Len]
  have hNPyes : L_NP.yes w₁ := by
    simp only [L_NP, LeafLangPair.ofTotal, L_NP_bool, List.any_eq_true, id_eq]
    refine ⟨true, ?_, rfl⟩
    have hi' : i < w₁.length := by rw [hw₁Len]; exact hi
    have hget : w₁[i]'hi' = true := by simp [w₁]
    have hmem := List.getElem_mem hi'
    rwa [hget] at hmem
  rcases hR d w₁ hw₁Len with ⟨_, hyes₁, _⟩
  have hbitTrue : R.evalBit d w₁ j = true :=
    (L_coNP_yes_evalWord_iff R d w₁).mp (hyes₁ hNPyes) k hk
  have hsame := evalBit_set_eq_of_not_mem R hi hw₀Len hnotQ (b := true)
  rw [hbitTrue, hbitFalse] at hsame
  cases hsame

/-- **Obstruction 2:** `L_coNP ≰_m^{plt} L_NP` — flipping one unqueried `1 → 0` bit switches
`L_coNP` from `yes` to `no` while freezing an accepting `L_NP` output leaf at `true`. -/
theorem not_pltRed_coNP_NP : ¬ PltRed L_coNP L_NP := by
  rintro ⟨R, hR⟩
  obtain ⟨d, hd0⟩ := exp_dominates_poly R.timeBound
  have hd : R.timeBound.eval d < 2 ^ d := hd0 d (le_refl d)
  let w₀ : Word := List.replicate (2 ^ d) true
  have hw₀Len : w₀.length = 2 ^ d := List.length_replicate
  rcases hR d w₀ hw₀Len with ⟨_, hyes₀, _⟩
  have hcoNPyes : L_coNP.yes w₀ := by
    simp [L_coNP, LeafLangPair.ofTotal, L_coNP_bool, w₀]
  rcases (L_NP_yes_evalWord_iff R d w₀).mp (hyes₀ hcoNPyes) with ⟨k, hk, hbitTrue⟩
  set j := natToBits (R.outDepth.eval d) k
  have hqLen : (eval R.prog (wordOracle d w₀) (unaryWord d) j [] [] (R.timeBound.eval d)).queries.length <
      2 ^ d := lt_of_le_of_lt (pltRed_query_bound R d w₀ j) hd
  obtain ⟨i, hi, hnotQ⟩ := exists_unqueried_index (le_refl (2 ^ d)) hqLen
  let w₁ : Word := w₀.set i false
  have hw₁Len : w₁.length = 2 ^ d := by simp [w₁, hw₀Len]
  have hcoNPno : L_coNP.no w₁ := by
    simp only [L_coNP, LeafLangPair.ofTotal, L_coNP_bool, List.all_eq_false, id_eq,
      Bool.not_eq_true]
    refine ⟨false, ?_, rfl⟩
    have hi' : i < w₁.length := by rw [hw₁Len]; exact hi
    have hget : w₁[i]'hi' = false := by simp [w₁]
    have hmem := List.getElem_mem hi'
    rwa [hget] at hmem
  rcases hR d w₁ hw₁Len with ⟨_, _, hno₁⟩
  have hbitFalse : R.evalBit d w₁ j = false :=
    (L_NP_no_evalWord_iff R d w₁).mp (hno₁ hcoNPno) k hk
  have hsame := evalBit_set_eq_of_not_mem R hi hw₀Len hnotQ (b := false)
  rw [hbitFalse, hbitTrue] at hsame
  cases hsame

/-- **Obstruction 3:** `L_ParityP ≰_m^{plt} L_NP` — toggling one unqueried bit flips parity from
odd (`1`) to even (`0` or `2`) while fixing an accepting `L_NP` witness leaf at `true`. -/
theorem not_pltRed_ParityP_NP : ¬ PltRed L_ParityP L_NP := by
  rintro ⟨R, hR⟩
  obtain ⟨d, hd0⟩ := exp_dominates_poly_scaled R.timeBound 1
  have hd : 1 * R.timeBound.eval d + 1 < 2 ^ d := hd0 d (le_refl d)
  have hdPos : 1 ≤ 2 ^ d := Nat.two_pow_pos d
  let w₀ : Word := (List.replicate (2 ^ d) false).set 0 true
  have hw₀Len : w₀.length = 2 ^ d := by simp [w₀]
  have hw₀Count : w₀.count true = 1 := by
    have h0 : 0 < (List.replicate (2 ^ d) false).length := by simp
    have hget : (List.replicate (2 ^ d) false)[0]'h0 = false := by simp
    rw [count_true_set_of_false h0 hget]
    simp [List.count_replicate]
  rcases hR d w₀ hw₀Len with ⟨_, hyes₀, _⟩
  have hParYes : L_ParityP.yes w₀ := by
    simp [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool, hw₀Count]
  rcases (L_NP_yes_evalWord_iff R d w₀).mp (hyes₀ hParYes) with ⟨k, hk, hbitTrue⟩
  set j := natToBits (R.outDepth.eval d) k
  have hqLen : (eval R.prog (wordOracle d w₀) (unaryWord d) j [] [] (R.timeBound.eval d)).queries.length <
      2 ^ d := lt_of_le_of_lt (pltRed_query_bound R d w₀ j) (by omega)
  obtain ⟨i, hi, hnotQ⟩ := exists_unqueried_index (le_refl (2 ^ d)) hqLen
  have hiw : i < w₀.length := by rw [hw₀Len]; exact hi
  let b' := !w₀[i]'hiw
  let w₁ : Word := w₀.set i b'
  have hw₁Len : w₁.length = 2 ^ d := by simp [w₁, hw₀Len]
  have hw₁Even : w₁.count true % 2 = 0 := by
    cases hwi : w₀[i]'hiw with
    | false =>
        have hb' : b' = true := by simp [b', hwi]
        have hc := count_true_set_of_false hiw hwi
        have : w₁.count true = 2 := by simp [w₁, hb', hc, hw₀Count]
        omega
    | true =>
        have hb' : b' = false := by simp [b', hwi]
        have hc := count_true_set_of_true hiw hwi
        have : w₁.count true = 0 := by
          have : (w₀.set i false).count true = 0 := by omega
          simpa [w₁, hb'] using this
        omega
  have hParNo : L_ParityP.no w₁ := by
    simp [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool, hw₁Even]
  rcases hR d w₁ hw₁Len with ⟨_, _, hno₁⟩
  have hbitFalse : R.evalBit d w₁ j = false :=
    (L_NP_no_evalWord_iff R d w₁).mp (hno₁ hParNo) k hk
  have hsame := evalBit_set_eq_of_not_mem R hi hw₀Len hnotQ (b := b')
  rw [hbitFalse, hbitTrue] at hsame
  cases hsame

-- Double-counting helper: summing `(ks.map (f w)).count true` over `w ∈ ws` equals summing
-- `(ws.filter (fun w => f w k)).length` over `k ∈ ks`.
private theorem sum_count_eq_sum_filter {α β : Type} (ws : List α) (ks : List β) (f : α → β → Bool) :
    (ws.map (fun w => (ks.map (f w)).count true)).sum =
      (ks.map (fun k => (ws.filter (fun w => f w k)).length)).sum := by
  induction ks with
  | nil => simp
  | cons k rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hstep : ∀ l : List α,
          (l.map (fun w => (f w k :: rest.map (f w)).count true)).sum =
            (l.filter (fun w => f w k)).length + (l.map (fun w => (rest.map (f w)).count true)).sum := by
        intro l; induction l with
        | nil => simp
        | cons w us ihu =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons, ihu]
            cases hfw : f w k <;> simp <;> omega
      rw [hstep ws, ih]

-- Parity of a list sum equals parity of the number of odd entries.
private theorem sum_mod_two_eq_count_odd :
    ∀ ns : List Nat, ns.sum % 2 = (ns.filter (fun n => decide (n % 2 = 1))).length % 2
  | [] => rfl
  | n :: rest => by
      have ih := sum_mod_two_eq_count_odd rest
      simp only [List.sum_cons, List.filter_cons]
      by_cases hn : n % 2 = 1 <;> simp [hn] <;> omega

/-- **Obstruction 4:** `L_NP ≰_m^{plt} L_ParityP` — by the Hypercube Parity Lemma, every
`< 2 ^ d`-query reduction outputs an odd-weight string on an EVEN number of `2 ^ d`-bit inputs,
whereas `L_NP` accepts `2 ^ (2 ^ d) - 1` (an ODD number of) inputs. -/
theorem not_pltRed_NP_ParityP : ¬ PltRed L_NP L_ParityP := by
  rintro ⟨R, hR⟩
  obtain ⟨d, hd0⟩ := exp_dominates_poly R.timeBound
  have hd : R.timeBound.eval d < 2 ^ d := hd0 d (le_refl d)
  let ws := allWords (2 ^ d)
  let ks := List.range (2 ^ (R.outDepth.eval d))
  -- Double count total `true` output bits across all `(w, k)`.
  have hdc := sum_count_eq_sum_filter ws ks (fun w k => R.evalBit d w (natToBits (R.outDepth.eval d) k))
  -- Each column `k` has EVEN count by `decision_tree_even_parity`, so RHS sum is EVEN.
  have hrhs_even : (ks.map (fun k => (ws.filter (fun w =>
      R.evalBit d w (natToBits (R.outDepth.eval d) k))).length)).sum % 2 = 0 := by
    have haux : ∀ l : List Nat,
        (l.map (fun k => (ws.filter (fun w =>
          R.evalBit d w (natToBits (R.outDepth.eval d) k))).length)).sum % 2 = 0 := by
      intro l; induction l with
      | nil => simp
      | cons k rest ih =>
          have hk : (ws.filter (fun w => R.evalBit d w (natToBits (R.outDepth.eval d) k))).length % 2 = 0 :=
            decision_tree_even_parity R (natToBits (R.outDepth.eval d) k) hd
          simp only [List.map_cons, List.sum_cons]; omega
    exact haux ks
  have hlhs_even : (ws.map (fun w => (R.evalWord d w).count true)).sum % 2 = 0 := by
    simpa only [PltReduction.evalWord] using hdc.symm ▸ hrhs_even
  -- By `sum_mod_two_eq_count_odd`, the number of `w ∈ ws` with `L_ParityP (R.evalWord d w)` is EVEN.
  have hodd_even : (ws.filter (fun w => decide ((R.evalWord d w).count true % 2 = 1))).length % 2 = 0 := by
    have h1 := sum_mod_two_eq_count_odd (ws.map (fun w => (R.evalWord d w).count true))
    rw [hlhs_even, List.filter_map] at h1
    simpa [List.length_map, Function.comp_def] using h1.symm
  -- On every `w ∈ ws`, `L_ParityP (R.evalWord d w) ↔ L_NP w`.
  have hfilt_eq : ws.filter (fun w => decide ((R.evalWord d w).count true % 2 = 1)) =
      ws.filter (fun w => L_NP_bool w) := by
    apply List.filter_congr
    intro w hw
    have hwLen : w.length = 2 ^ d := (mem_allWords_iff _ w).mp hw
    rcases hR d w hwLen with ⟨_, hyes, hno⟩
    cases hNP : L_NP_bool w with
    | true =>
        have h := hyes hNP
        simpa [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool] using h
    | false =>
        have h := hno hNP
        simpa [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool] using h
  -- Count `ws.filter L_NP_bool`: every word except `0^{2^d}` is accepted, so count = `2 ^ (2 ^ d) - 1`.
  let zeroW : Word := List.replicate (2 ^ d) false
  have hfilt_ne : ws.filter (fun w => L_NP_bool w) = ws.filter (fun w => decide (w ≠ zeroW)) := by
    apply List.filter_congr
    intro w hw
    have hwLen : w.length = 2 ^ d := (mem_allWords_iff _ w).mp hw
    cases hNP : L_NP_bool w with
    | true =>
        symm; apply decide_eq_true
        intro heq; subst heq; simp [L_NP_bool, zeroW] at hNP
    | false =>
        symm; apply decide_eq_false
        push Not
        apply List.ext_getElem
        · simp [zeroW, hwLen]
        · intro i h1 h2
          simp only [L_NP_bool, List.any_eq_false, id_eq, Bool.not_eq_true] at hNP
          have hmem := hNP (w[i]'h1) (List.getElem_mem h1)
          simp [zeroW, hmem]
  have hzeroMem : zeroW ∈ ws := (mem_allWords_iff _ _).mpr (by simp [zeroW])
  have hcount_ne : (ws.filter (fun w => decide (w ≠ zeroW))).length + 1 = ws.length := by
    have haux : ∀ l : List Word, l.Nodup → zeroW ∈ l →
        (l.filter (fun w => decide (w ≠ zeroW))).length + 1 = l.length := by
      intro l hnd hmem
      induction l with
      | nil => cases hmem
      | cons a rest ih =>
          simp only [List.nodup_cons, List.mem_cons] at hnd hmem
          by_cases ha : a = zeroW
          · subst ha
            have hkeep : rest.filter (fun w => decide (w ≠ zeroW)) = rest := by
              apply List.filter_eq_self.mpr
              intro x hx; exact decide_eq_true (fun hxa => hnd.1 (hxa ▸ hx))
            simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true, ite_false, List.length_cons]
            rw [hkeep]
          · rcases hmem with rfl | hrest
            · exact absurd rfl ha
            · have := ih hnd.2 hrest
              simp only [List.filter_cons, decide_eq_true ha, ite_true, List.length_cons]
              omega
    exact haux ws (allWords_nodup _) hzeroMem
  have hwsLen : ws.length = 2 ^ (2 ^ d) := allWords_length (2 ^ d)
  have hwsEven : ws.length % 2 = 0 := by
    rw [hwsLen]
    have hpos : 1 ≤ 2 ^ d := Nat.two_pow_pos d
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ d = k + 1 := ⟨2 ^ d - 1, by omega⟩
    rw [hk, Nat.pow_succ]; omega
  rw [hfilt_eq, hfilt_ne] at hodd_even
  omega

/-- **Obstruction 5:** `L_PP ≰_m^{plt} L_NP` — starting from a `2 ^ (d - 1) + 1`-ones threshold
string, flipping one unqueried `1 → 0` drops the count to `2 ^ (d - 1)` (exiting strict majority)
while freezing an accepting `L_NP` output leaf at `true`. -/
theorem not_pltRed_PP_NP : ¬ PltRed L_PP L_NP := by
  rintro ⟨R, hR⟩
  obtain ⟨d0, hd0⟩ := exp_dominates_poly_scaled R.timeBound 2
  let d := max d0 1
  have hd : 2 * R.timeBound.eval d + 2 < 2 ^ d := hd0 d (le_max_left _ _)
  have hdGe1 : 1 ≤ d := le_max_right _ _
  let half := 2 ^ (d - 1)
  have h2half : 2 * half = 2 ^ d := by
    have : d = (d - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.pow_succ]
    omega
  have hhalfPos : 1 ≤ half := Nat.two_pow_pos (d - 1)
  let w₀ : Word := List.replicate (half + 1) true ++ List.replicate (half - 1) false
  have hw₀Len : w₀.length = 2 ^ d := by simp [w₀]; omega
  have hw₀Count : w₀.count true = half + 1 := by
    simp [w₀, List.count_append, List.count_replicate]
  rcases hR d w₀ hw₀Len with ⟨_, hyes₀, _⟩
  have hPPyes : L_PP.yes w₀ := by
    simp only [L_PP, LeafLangPair.ofTotal, L_PP_bool, hw₀Len, hw₀Count, decide_eq_true_eq]
    omega
  rcases (L_NP_yes_evalWord_iff R d w₀).mp (hyes₀ hPPyes) with ⟨k, hk, hbitTrue⟩
  set j := natToBits (R.outDepth.eval d) k
  have hqLen : (eval R.prog (wordOracle d w₀) (unaryWord d) j [] [] (R.timeBound.eval d)).queries.length <
      half + 1 := by
    have hqb := pltRed_query_bound R d w₀ j
    omega
  obtain ⟨i, hi, hnotQ⟩ := exists_unqueried_index (d := d) (N := half + 1) (by omega) hqLen
  have hiw : i < w₀.length := by rw [hw₀Len]; omega
  have hwiTrue : w₀[i]'hiw = true := by
    simp only [w₀]
    rw [List.getElem_append_left (by simp; omega)]
    simp
  let w₁ : Word := w₀.set i false
  have hw₁Len : w₁.length = 2 ^ d := by simp [w₁, hw₀Len]
  have hw₁Count : w₁.count true = half := by
    have hc := count_true_set_of_true hiw hwiTrue
    dsimp only [w₁]; omega
  have hPPno : L_PP.no w₁ := by
    simp only [L_PP, LeafLangPair.ofTotal, L_PP_bool, hw₁Len, hw₁Count, decide_eq_false_iff_not]
    omega
  rcases hR d w₁ hw₁Len with ⟨_, _, hno₁⟩
  have hbitFalse : R.evalBit d w₁ j = false :=
    (L_NP_no_evalWord_iff R d w₁).mp (hno₁ hPPno) k hk
  have hsame := evalBit_set_eq_of_not_mem R (by omega : i < 2 ^ d) hw₀Len hnotQ (b := false)
  rw [hbitFalse, hbitTrue] at hsame
  cases hsame

-- Helper: a list with two distinct `true` positions has `count true ≥ 2`.
private theorem count_true_ge_two_of_two_indices {w : Word} {k₁ k₂ : Nat}
    (hk₁ : k₁ < w.length) (hk₂ : k₂ < w.length) (hne : k₁ ≠ k₂)
    (h1 : w[k₁]'hk₁ = true) (h2 : w[k₂]'hk₂ = true) :
    2 ≤ w.count true := by
  induction w generalizing k₁ k₂ with
  | nil => simp at hk₁
  | cons a rest ih =>
      cases k₁ with
      | zero =>
          cases k₂ with
          | zero => exact absurd rfl hne
          | succ k₂ =>
              simp only [List.getElem_cons_zero] at h1
              simp only [List.getElem_cons_succ] at h2
              subst h1
              have hmem : true ∈ rest := h2 ▸ List.getElem_mem (by simp at hk₂; omega)
              have hpos : 0 < rest.count true := List.count_pos_iff.mpr hmem
              simp; omega
      | succ k₁ =>
          cases k₂ with
          | zero =>
              simp only [List.getElem_cons_zero] at h2
              simp only [List.getElem_cons_succ] at h1
              subst h2
              have hmem : true ∈ rest := h1 ▸ List.getElem_mem (by simp at hk₁; omega)
              have hpos : 0 < rest.count true := List.count_pos_iff.mpr hmem
              simp; omega
          | succ k₂ =>
              have hrec := ih (by simp at hk₁; omega) (by simp at hk₂; omega)
                (by omega) h1 h2
              cases a
              · simp; exact hrec
              · rw [List.count_cons_self]; omega

-- Helper: a list with `count true ≥ 2` has two distinct `true` positions.
private theorem exists_two_true_indices_of_count_ge_two :
    ∀ w : Word, 2 ≤ w.count true →
      ∃ (k₁ k₂ : Nat) (hk₁ : k₁ < w.length) (hk₂ : k₂ < w.length),
        k₁ ≠ k₂ ∧ w[k₁]'hk₁ = true ∧ w[k₂]'hk₂ = true
  | [], h => by simp at h
  | false :: rest, h => by
      simp at h
      rcases exists_two_true_indices_of_count_ge_two rest h with ⟨k₁, k₂, hk₁, hk₂, hne, h1, h2⟩
      exact ⟨k₁ + 1, k₂ + 1, Nat.succ_lt_succ hk₁, Nat.succ_lt_succ hk₂, by omega, h1, h2⟩
  | true :: rest, h => by
      rw [List.count_cons_self] at h
      have hpos : 0 < rest.count true := by omega
      have hmem : true ∈ rest := List.count_pos_iff.mp hpos
      obtain ⟨k₂, hk₂, h2⟩ := List.getElem_of_mem hmem
      exact ⟨0, k₂ + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hk₂, Nat.zero_ne_add_one _, rfl, h2⟩

/-- **Obstruction 6:** `L_NP ≰_m^{plt} L_US` — either `R(0^N)` already has `≥ 2` accepting leaves
(which stay `true` after flipping an unqueried `0 → 1`), or `R(0^N) = 0^{2^{d'}}` and a conflict-free
pair `(i₁, i₂)` of weight-1 inputs produces `≥ 2` accepting leaves on the weight-2 input `e_{i₁,i₂}`. -/
theorem not_pltRed_NP_US : ¬ PltRed L_NP L_US := by
  rintro ⟨R, hR⟩
  obtain ⟨d, hd0⟩ := exp_dominates_poly_scaled R.timeBound 4
  have hd : 4 * R.timeBound.eval d + 4 < 2 ^ d := hd0 d (le_refl d)
  let N := 2 ^ d
  let t := R.timeBound.eval d
  let w₀ : Word := List.replicate N false
  have hw₀Len : w₀.length = N := List.length_replicate
  have hNpos : 4 * t + 4 < N := hd
  rcases hR d w₀ hw₀Len with ⟨_, _, hno₀⟩
  have hNPno₀ : L_NP.no w₀ := by simp [L_NP, LeafLangPair.ofTotal, L_NP_bool, w₀]
  have hUSno₀ : L_US.no (R.evalWord d w₀) := hno₀ hNPno₀
  have hcnt_ne1 : (R.evalWord d w₀).count true ≠ 1 := by
    simpa [L_US, LeafLangPair.ofTotal, L_US_bool, decide_eq_false_iff_not] using hUSno₀
  by_cases hge2 : 2 ≤ (R.evalWord d w₀).count true
  · -- Case 1: `R(w₀)` already has `≥ 2` `true` leaves; freeze both and flip an unqueried `0 → 1`.
    rcases exists_two_true_indices_of_count_ge_two (R.evalWord d w₀) hge2 with
      ⟨k₁, k₂, hk₁, hk₂, hne, h1, h2⟩
    have hk₁' : k₁ < 2 ^ (R.outDepth.eval d) := by simpa using hk₁
    have hk₂' : k₂ < 2 ^ (R.outDepth.eval d) := by simpa using hk₂
    rw [R.evalWord_getElem d w₀ hk₁'] at h1
    rw [R.evalWord_getElem d w₀ hk₂'] at h2
    let j₁ := natToBits (R.outDepth.eval d) k₁
    let j₂ := natToBits (R.outDepth.eval d) k₂
    let qs1 := (eval R.prog (wordOracle d w₀) (unaryWord d) j₁ [] [] t).queries
    let qs2 := (eval R.prog (wordOracle d w₀) (unaryWord d) j₂ [] [] t).queries
    have hqLen : (qs1 ++ qs2).length < N := by
      have h1l : qs1.length ≤ t := pltRed_query_bound R d w₀ j₁
      have h2l : qs2.length ≤ t := pltRed_query_bound R d w₀ j₂
      simp only [List.length_append]; omega
    obtain ⟨i, hi, hnotQ⟩ := exists_unqueried_index (d := d) (N := N) (le_refl _) hqLen
    have hnot1 : natToBits d i ∉ qs1 := fun h => hnotQ (List.mem_append_left _ h)
    have hnot2 : natToBits d i ∉ qs2 := fun h => hnotQ (List.mem_append_right _ h)
    let w₁ := w₀.set i true
    have hw₁Len : w₁.length = N := by simp [w₁, hw₀Len]
    have hNPyes : L_NP.yes w₁ := by
      simp only [L_NP, LeafLangPair.ofTotal, L_NP_bool, List.any_eq_true, id_eq]
      refine ⟨true, ?_, rfl⟩
      have hi' : i < w₁.length := by rw [hw₁Len]; exact hi
      have hget : w₁[i]'hi' = true := by simp [w₁]
      rw [← hget]; exact List.getElem_mem hi'
    rcases hR d w₁ hw₁Len with ⟨_, hyes₁, _⟩
    have hUSyes : (R.evalWord d w₁).count true = 1 := by
      simpa [L_US, LeafLangPair.ofTotal, L_US_bool, decide_eq_true_eq] using hyes₁ hNPyes
    have hb1 : R.evalBit d w₁ j₁ = true := (evalBit_set_eq_of_not_mem R hi hw₀Len hnot1).trans h1
    have hb2 : R.evalBit d w₁ j₂ = true := (evalBit_set_eq_of_not_mem R hi hw₀Len hnot2).trans h2
    have hge2' : 2 ≤ (R.evalWord d w₁).count true :=
      count_true_ge_two_of_two_indices (by simpa using hk₁') (by simpa using hk₂') hne
        (by rw [R.evalWord_getElem d w₁ hk₁']; exact hb1)
        (by rw [R.evalWord_getElem d w₁ hk₂']; exact hb2)
    omega
  · -- Case 2: `R(w₀)` has `0` `true` leaves.
    have hcnt0 : (R.evalWord d w₀).count true = 0 := by omega
    have hall0 : ∀ k, k < 2 ^ (R.outDepth.eval d) →
        R.evalBit d w₀ (natToBits (R.outDepth.eval d) k) = false := by
      intro k hk
      by_contra hneF
      have htBit : R.evalBit d w₀ (natToBits (R.outDepth.eval d) k) = true := by
        cases h : R.evalBit d w₀ (natToBits (R.outDepth.eval d) k) <;> simp_all
      have hmem : true ∈ R.evalWord d w₀ := by
        have hk' : k < (R.evalWord d w₀).length := by simpa using hk
        have := R.evalWord_getElem d w₀ hk
        rw [htBit] at this
        rw [← this]; exact List.getElem_mem hk'
      have hpos : 0 < (R.evalWord d w₀).count true := List.count_pos_iff.mpr hmem
      omega
    -- For every `i < N`, `e i := w₀.set i true ∈ L_NP.yes` has a unique accepting output index `kOf i`.
    have hex_k : ∀ i : Nat, i < N →
        ∃ k : Nat, k < 2 ^ (R.outDepth.eval d) ∧
          R.evalBit d (w₀.set i true) (natToBits (R.outDepth.eval d) k) = true := by
      intro i hi
      have hlen : (w₀.set i true).length = N := by simp [hw₀Len]
      have hNPyes : L_NP.yes (w₀.set i true) := by
        simp only [L_NP, LeafLangPair.ofTotal, L_NP_bool, List.any_eq_true, id_eq]
        refine ⟨true, ?_, rfl⟩
        have hi' : i < (w₀.set i true).length := by rw [hlen]; exact hi
        have hget : (w₀.set i true)[i]'hi' = true := by simp
        have hmem := List.getElem_mem hi'
        rwa [hget] at hmem
      have hUSyes : (R.evalWord d (w₀.set i true)).count true = 1 := by
        simpa [L_US, LeafLangPair.ofTotal, L_US_bool, decide_eq_true_eq] using
          (hR d (w₀.set i true) hlen).2.1 hNPyes
      have hmem : true ∈ R.evalWord d (w₀.set i true) :=
        List.count_pos_iff.mp (by omega)
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
      have hk' : k < 2 ^ (R.outDepth.eval d) := by simpa using hk
      rw [R.evalWord_getElem d (w₀.set i true) hk'] at hget
      exact ⟨k, hk', hget⟩
    let kOf : Nat → Nat := fun i =>
      by classical exact if h : i < N then Classical.choose (hex_k i h) else 0
    have hkOf_lt : ∀ {i : Nat}, i < N → kOf i < 2 ^ (R.outDepth.eval d) := by
      intro i hi; simp only [kOf, dite_eq_left, hi]; exact (Classical.choose_spec (hex_k i hi)).1
    have hkOf_true : ∀ {i : Nat}, i < N →
        R.evalBit d (w₀.set i true) (natToBits (R.outDepth.eval d) (kOf i)) = true := by
      intro i hi; simp only [kOf, dite_eq_left, hi]; exact (Classical.choose_spec (hex_k i hi)).2
    -- Build the list of all bad ordered pairs `(i₁, i₂)` on `range N × range N` (at most `N * (3 * t + 1)`).
    let qOf : Nat → List Word := fun i =>
      (eval R.prog (wordOracle d (w₀.set i true)) (unaryWord d)
        (natToBits (R.outDepth.eval d) (kOf i)) [] [] t).queries
    let q0Of : Nat → List Word := fun i =>
      (eval R.prog (wordOracle d w₀) (unaryWord d)
        (natToBits (R.outDepth.eval d) (kOf i)) [] [] t).queries
    let badPairs : List (Nat × Nat) :=
      (List.range N).map (fun i => (i, i)) ++
      ((List.range N).map (fun i₁ => (qOf i₁).map (fun q => (i₁, bitsToNat q)))).flatten ++
      ((List.range N).map (fun i₂ => (qOf i₂).map (fun q => (bitsToNat q, i₂)))).flatten ++
      ((List.range N).map (fun i₁ => (q0Of i₁).map (fun q => (i₁, bitsToNat q)))).flatten
    let allPairs : List (Nat × Nat) :=
      ((List.range N).map (fun i₁ => (List.range N).map (fun i₂ => (i₁, i₂)))).flatten
    have hflat_le : ∀ (f : Nat → List (Nat × Nat)) (M : Nat),
        (∀ i, (f i).length ≤ M) → (((List.range N).map f).flatten).length ≤ N * M := by
      intro f M hf
      have haux : ∀ l : List Nat, ((l.map f).flatten).length ≤ l.length * M := by
        intro l; induction l with
        | nil => simp
        | cons a rest ih =>
            simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
              Nat.succ_mul]
            have := hf a; omega
      simpa [List.length_range] using haux (List.range N)
    have hbadLen : badPairs.length ≤ N + N * t + N * t + N * t := by
      simp only [badPairs, List.length_append, List.length_map, List.length_range]
      have h1 := hflat_le (fun i₁ => (qOf i₁).map (fun q => (i₁, bitsToNat q))) t
        (fun i₁ => by simp only [List.length_map]; exact pltRed_query_bound R d _ _)
      have h2 := hflat_le (fun i₂ => (qOf i₂).map (fun q => (bitsToNat q, i₂))) t
        (fun i₂ => by simp only [List.length_map]; exact pltRed_query_bound R d _ _)
      have h3 := hflat_le (fun i₁ => (q0Of i₁).map (fun q => (i₁, bitsToNat q))) t
        (fun i₁ => by simp only [List.length_map]; exact pltRed_query_bound R d _ _)
      omega
    have hallLen : allPairs.length = N * N := by
      have haux : ∀ l : List Nat,
          ((l.map (fun i₁ => (List.range N).map (fun i₂ => (i₁, i₂)))).flatten).length = l.length * N := by
        intro l; induction l with
        | nil => simp
        | cons a rest ih =>
            simp [List.length_append, List.length_map, List.length_range, ih, Nat.succ_mul]; omega
      simpa [allPairs, List.length_range] using haux (List.range N)
    have hallNodup : allPairs.Nodup := by
      have haux : ∀ l : List Nat, l.Nodup →
          ((l.map (fun i₁ => (List.range N).map (fun i₂ => (i₁, i₂)))).flatten).Nodup := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a rest ih =>
            simp only [List.nodup_cons] at hnd
            simp only [List.map_cons, List.flatten_cons, List.nodup_append]
            refine ⟨List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2), ih hnd.2, ?_⟩
            intro p hp1 q hp2 hpq
            subst hpq
            simp only [List.mem_map] at hp1
            simp only [List.mem_flatten, List.mem_map] at hp2
            rcases hp1 with ⟨i₂, _, rfl⟩
            rcases hp2 with ⟨row, ⟨b, hb, rfl⟩, hmem⟩
            simp only [List.mem_map] at hmem
            rcases hmem with ⟨_, _, heq⟩
            exact hnd.1 ((Prod.mk.inj heq).1 ▸ hb)
      exact haux (List.range N) List.nodup_range
    have hltPairs : badPairs.length < allPairs.length := by
      rw [hallLen]
      have : N * (4 * t + 4) < N * N := Nat.mul_lt_mul_of_pos_left hNpos (by omega)
      nlinarith
    obtain ⟨p, hpairMem, hpairNot⟩ := exists_not_mem_of_length_lt hallNodup hltPairs
    simp only [allPairs, List.mem_flatten] at hpairMem
    rcases hpairMem with ⟨row, hrow, hmem⟩
    simp only [List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨i₁, ha₁, rfl⟩
    simp only [List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨i₂, ha₂, rfl⟩
    -- Extract the four conflict-free conditions on `(i₁, i₂)`.
    have hne : i₁ ≠ i₂ := by
      intro heq; subst heq
      apply hpairNot
      simp only [badPairs, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl ⟨i₁, ha₁, rfl⟩))
    have hnotQ1 : natToBits d i₂ ∉ qOf i₁ := by
      intro hmem
      apply hpairNot
      simp only [badPairs, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨(qOf i₁).map (fun q => (i₁, bitsToNat q)),
        ⟨i₁, ha₁, rfl⟩, List.mem_map.mpr ⟨natToBits d i₂, hmem, by rw [bitsToNat_natToBits ha₂]⟩⟩))
    have hnotQ2 : natToBits d i₁ ∉ qOf i₂ := by
      intro hmem
      apply hpairNot
      simp only [badPairs, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨(qOf i₂).map (fun q => (bitsToNat q, i₂)),
        ⟨i₂, ha₂, rfl⟩, List.mem_map.mpr ⟨natToBits d i₁, hmem, by rw [bitsToNat_natToBits ha₁]⟩⟩)
    have hnotQ0 : natToBits d i₂ ∉ q0Of i₁ := by
      intro hmem
      apply hpairNot
      simp only [badPairs, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
      exact Or.inr ⟨(q0Of i₁).map (fun q => (i₁, bitsToNat q)),
        ⟨i₁, ha₁, rfl⟩, List.mem_map.mpr ⟨natToBits d i₂, hmem, by rw [bitsToNat_natToBits ha₂]⟩⟩
    -- Crucially `kOf i₁ ≠ kOf i₂` because `e_{i₂}` agrees with `w₀` at `kOf i₁`!
    have hkNe : kOf i₁ ≠ kOf i₂ := by
      intro heq
      have hsame := evalBit_set_eq_of_not_mem R ha₂ hw₀Len hnotQ0 (b := true)
      have h0 := hall0 (kOf i₁) (hkOf_lt ha₁)
      have h1 := hkOf_true ha₂
      rw [← heq] at h1
      rw [h1, h0] at hsame
      cases hsame
    -- Evaluate `R` on weight-2 input `w₁₂ := (w₀.set i₁ true).set i₂ true` (`∈ L_NP.yes`).
    let w₁₂ := (w₀.set i₁ true).set i₂ true
    have hw₁₂Len : w₁₂.length = N := by simp [w₁₂, hw₀Len]
    have hNPyes₁₂ : L_NP.yes w₁₂ := by
      simp only [L_NP, LeafLangPair.ofTotal, L_NP_bool, List.any_eq_true, id_eq]
      refine ⟨true, ?_, rfl⟩
      have hi' : i₂ < w₁₂.length := by rw [hw₁₂Len]; exact ha₂
      have hget : w₁₂[i₂]'hi' = true := by simp [w₁₂]
      rw [← hget]; exact List.getElem_mem hi'
    have hUSyes₁₂ : (R.evalWord d w₁₂).count true = 1 := by
      simpa [L_US, LeafLangPair.ofTotal, L_US_bool, decide_eq_true_eq] using
        (hR d w₁₂ hw₁₂Len).2.1 hNPyes₁₂
    have hb1 : R.evalBit d w₁₂ (natToBits (R.outDepth.eval d) (kOf i₁)) = true :=
      (evalBit_set_eq_of_not_mem R ha₂ (by simp [hw₀Len, N]) hnotQ1 (b := true)).trans (hkOf_true ha₁)
    have hb2 : R.evalBit d w₁₂ (natToBits (R.outDepth.eval d) (kOf i₂)) = true := by
      have hcomm : w₁₂ = (w₀.set i₂ true).set i₁ true := list_set_comm hne
      rw [hcomm]
      exact (evalBit_set_eq_of_not_mem R ha₁ (by simp [hw₀Len, N]) hnotQ2 (b := true)).trans
        (hkOf_true ha₂)
    have hge2' : 2 ≤ (R.evalWord d w₁₂).count true :=
      count_true_ge_two_of_two_indices
        (by simpa using hkOf_lt ha₁) (by simpa using hkOf_lt ha₂) hkNe
        (by rw [R.evalWord_getElem d w₁₂ (hkOf_lt ha₁)]; exact hb1)
        (by rw [R.evalWord_getElem d w₁₂ (hkOf_lt ha₂)]; exact hb2)
    omega

/-! ## Section 6: Unified Relativized Separation Corollaries -/

-- Helper: every `LeafLangPair.ofTotal L` is total (`∀ w, yes w ∨ no w`).
private theorem ofTotal_isTotal (L : Word → Bool) :
    ∀ w : Word, (LeafLangPair.ofTotal L).yes w ∨ (LeafLangPair.ofTotal L).no w := by
  intro w
  cases h : L w
  · exact Or.inr h
  · exact Or.inl h

/-- **Relativized Separation 1 (Baker–Gill–Solovay / BCS92):** `∃ O, NP^O ⊄ co-NP^O`. -/
theorem exists_oracle_NP_not_subset_coNP :
    ∃ (O : Oracle) (L : Lang), NP_O O L ∧ ¬ coNP_O O L := by
  rcases bcs92_not_plt_implies_separating_oracle (ofTotal_isTotal L_NP_bool)
    L_coNP_nontrivial not_pltRed_NP_coNP with ⟨O, L, hA, hnotB⟩
  exact ⟨O, L, (leafP_L_NP_iff O L).mp hA, fun h => hnotB ((leafP_L_coNP_iff O L).mpr h)⟩

/-- **Relativized Separation 2:** `∃ O, co-NP^O ⊄ NP^O`. -/
theorem exists_oracle_coNP_not_subset_NP :
    ∃ (O : Oracle) (L : Lang), coNP_O O L ∧ ¬ NP_O O L := by
  rcases bcs92_not_plt_implies_separating_oracle (ofTotal_isTotal L_coNP_bool)
    L_NP_nontrivial not_pltRed_coNP_NP with ⟨O, L, hA, hnotB⟩
  exact ⟨O, L, (leafP_L_coNP_iff O L).mp hA, fun h => hnotB ((leafP_L_NP_iff O L).mpr h)⟩

/-- **Relativized Separation 3:** `∃ O, ⊕P^O ⊄ NP^O`. -/
theorem exists_oracle_ParityP_not_subset_NP :
    ∃ (O : Oracle) (L : Lang), ParityP_O O L ∧ ¬ NP_O O L := by
  rcases bcs92_not_plt_implies_separating_oracle (ofTotal_isTotal L_ParityP_bool)
    L_NP_nontrivial not_pltRed_ParityP_NP with ⟨O, L, hA, hnotB⟩
  exact ⟨O, L, (leafP_L_ParityP_iff O L).mp hA, fun h => hnotB ((leafP_L_NP_iff O L).mpr h)⟩

/-- **Relativized Separation 4:** `∃ O, NP^O ⊄ ⊕P^O`. -/
theorem exists_oracle_NP_not_subset_ParityP :
    ∃ (O : Oracle) (L : Lang), NP_O O L ∧ ¬ ParityP_O O L := by
  rcases bcs92_not_plt_implies_separating_oracle (ofTotal_isTotal L_NP_bool)
    L_ParityP_nontrivial not_pltRed_NP_ParityP with ⟨O, L, hA, hnotB⟩
  exact ⟨O, L, (leafP_L_NP_iff O L).mp hA, fun h => hnotB ((leafP_L_ParityP_iff O L).mpr h)⟩

/-- **Relativized Separation 5:** `∃ O, PP^O ⊄ NP^O`. -/
theorem exists_oracle_PP_not_subset_NP :
    ∃ (O : Oracle) (L : Lang), PP_O O L ∧ ¬ NP_O O L := by
  rcases bcs92_not_plt_implies_separating_oracle (ofTotal_isTotal L_PP_bool)
    L_NP_nontrivial not_pltRed_PP_NP with ⟨O, L, hA, hnotB⟩
  exact ⟨O, L, (leafP_L_PP_iff O L).mp hA, fun h => hnotB ((leafP_L_NP_iff O L).mpr h)⟩

/-- **Relativized Separation 6:** `∃ O, NP^O ⊄ US^O`. -/
theorem exists_oracle_NP_not_subset_US :
    ∃ (O : Oracle) (L : Lang), NP_O O L ∧ ¬ US_O O L := by
  rcases bcs92_not_plt_implies_separating_oracle (ofTotal_isTotal L_NP_bool)
    L_US_nontrivial not_pltRed_NP_US with ⟨O, L, hA, hnotB⟩
  exact ⟨O, L, (leafP_L_NP_iff O L).mp hA, fun h => hnotB ((leafP_L_US_iff O L).mpr h)⟩

/-- **Unified Universal Oracle Separation Engine (BCS92):**
Simultaneously packages six relativized complexity class separations derived uniformly from
combinatorial `≰_m^{plt}` query-adversary and hypercube-parity obstructions. -/
theorem bcs92_universal_oracle_separation_engine :
    (∃ O L, NP_O O L ∧ ¬ coNP_O O L) ∧
    (∃ O L, coNP_O O L ∧ ¬ NP_O O L) ∧
    (∃ O L, ParityP_O O L ∧ ¬ NP_O O L) ∧
    (∃ O L, NP_O O L ∧ ¬ ParityP_O O L) ∧
    (∃ O L, PP_O O L ∧ ¬ NP_O O L) ∧
    (∃ O L, NP_O O L ∧ ¬ US_O O L) :=
  ⟨exists_oracle_NP_not_subset_coNP, exists_oracle_coNP_not_subset_NP,
   exists_oracle_ParityP_not_subset_NP, exists_oracle_NP_not_subset_ParityP,
   exists_oracle_PP_not_subset_NP, exists_oracle_NP_not_subset_US⟩

end PNP.BCS92


