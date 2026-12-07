/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.Gill77ProbMachineAndClassesCore

/-!
# Gill (1977) PP Complementation, Parsimonious MAJ-SAT Completeness, and Closures

This module formalizes the second half of John Gill (1977),
*"Computational Complexity of Probabilistic Turing Machines"*,
*SIAM J. Comput.* **6**(4):675–695 (`doi:10.1137/0206049`):

1. **Section 1 (`PP = co-PP` and Strict-Majority Tie-Breaking):**
   The exact 2-coin unconditional tie-breaking shift `2 * accCount + 2^m - 1` out of `2^{m+2}`
   (strictly odd numerator vs. even midpoint `2^{m+1}` for all `m ≥ 1`), proving
   `InPP L ↔ InPPStrict L` and `gill77_pp_closed_under_complement`, together with the 1-coin
   shift lemma (`2 * accCount - 1` out of `2^{m+1}`) when `0^m` is accepting.
2. **Section 2 (`MAJ_SAT`, `THRESHOLD_SAT`, and `PP` Membership):**
   Canonical definitions of `MAJ_SAT`, `THRESHOLD_SAT`, polynomial-time many-one reducibility
   `PolyManyOneRed` backed by concrete `WordTrans`, `PPHard`, `PPComplete`, and proofs that
   `MAJ_SAT ∈ PP` and `THRESHOLD_SAT ∈ PP`.
3. **Section 3 (Parsimonious Tseitin Compilation and `PP`-Completeness):**
   Exact DAG circuit evaluation correctness for `compileToGates` / `compileToCircuit`,
   unique auxiliary-wire extension `satCount (tseitinCNF C) = C.accCount`, exact single-selector
   majority padding `satCount (padMajCNF φ₀ m) = satCount φ₀ + 2^{V} - 2^{m - 1}`,
   `gill77_majsat_pp_complete`, `gill77_threshold_sat_pp_complete`, and
   `p_eq_pp_iff_majsat_in_p`.
4. **Section 4 (`≤_m^p`, Boolean, and `P^{PP[1]}` Closures):**
   Closure of `P`, `ZPP`, `RP`, `co-RP`, `BPP`, `NP`, and `PP` under `PolyManyOneRed`
   (`gill77_pp_closed_under_many_one`), Boolean closures of `ZPP`, `BPP`, `RP`, and `co-RP`,
   and `P^{PP[1]} = PP`.
-/

namespace PNP.Gill77PPCompletenessAndClosuresCore

open PNP.Gill77ProbMachineModelCore
open PNP.Gill77ProbMachineAndClassesCore

/-! ## Section 1: Exact Tie-Breaking, `PP = StrictPP`, and `PP = co-PP` -/

/-- Transfer `Finset.univ.filter` cardinality across an equivalence `e : α ≃ β`. -/
private theorem card_filter_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q (e a)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  simpa only [Fintype.card_subtype] using Fintype.card_congr (Equiv.subtypeEquiv e h)

/-- Helper: in-bounds `getD` of `bitsOfFin m r` equals `r.val.testBit i`. -/
private theorem bitsOfFin_getD_of_lt (m : Nat) (r : Fin (2 ^ m)) (i : Nat) (hi : i < m) :
    (bitsOfFin m r).getD i false = r.val.testBit i := by
  rw [bitsOfFin_getD m r i]
  simp [hi]

/-- Helper: `bitsOfFin` of a `Fin (2 ^ m)` constructed from `natOfBits w` recovers `w`. -/
private theorem bitsOfFin_mk_natOfBits {m : Nat} (w : Word) (hw : w.length = m) :
    bitsOfFin m ⟨natOfBits w, hw ▸ natOfBits_lt_two_pow w⟩ = w := by
  subst hw; exact bitsOfFin_natOfBits w

/-- Helper: splitting off 1 leading selector coin in `ite (coinBit 0) pTrue pFalse`. -/
private theorem accCount_ite_coin0_local (pTrue pFalse : WordProg) (cBound : PolyBound)
    (x : Word) (hge : 1 ≤ cBound.eval x.length) :
    let mTot := cBound.eval x.length
    (ProbProg.mk (.ite (.coinBit 0) pTrue pFalse) cBound).accCount x =
      (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
        pTrue.eval x (true :: bitsOfFin (mTot - 1) u) = true).card +
      (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
        pFalse.eval x (false :: bitsOfFin (mTot - 1) u) = true).card := by
  intro mTot
  set r := mTot - 1
  have hsum : 1 + r = mTot := by omega
  unfold ProbProg.accCount ProbProg.coins
  change (Finset.univ.filter fun z : Fin (2 ^ mTot) =>
      (WordProg.ite (.coinBit 0) pTrue pFalse).eval x (bitsOfFin mTot z) = true).card = _
  have hcast :
      (Finset.univ.filter fun z : Fin (2 ^ mTot) =>
        (WordProg.ite (.coinBit 0) pTrue pFalse).eval x (bitsOfFin mTot z) = true).card =
      (Finset.univ.filter fun z : Fin (2 ^ (1 + r)) =>
        (WordProg.ite (.coinBit 0) pTrue pFalse).eval x (bitsOfFin (1 + r) z) = true).card := by
    revert hsum; generalize mTot = mt; intro hs; subst hs; rfl
  rw [hcast]
  have hbij := card_filter_equiv (splitCoinEquiv 1 r)
    (fun z => (WordProg.ite (.coinBit 0) pTrue pFalse).eval x (bitsOfFin (1 + r) z) = true)
    (fun p => (WordProg.ite (.coinBit 0) pTrue pFalse).eval x
      (bitsOfFin 1 p.1 ++ bitsOfFin r p.2) = true)
    (fun z => by
      have hz : z = (splitCoinEquiv 1 r).symm (splitCoinEquiv 1 r z) := by simp
      conv_lhs => rw [hz, bitsOfFin_splitCoinEquiv_symm])
  rw [hbij]
  have hdisj :
      (Finset.univ.filter fun p : Fin (2 ^ 1) × Fin (2 ^ r) =>
        (WordProg.ite (.coinBit 0) pTrue pFalse).eval x
          (bitsOfFin 1 p.1 ++ bitsOfFin r p.2) = true) =
      (Finset.univ.filter fun p : Fin (2 ^ 1) × Fin (2 ^ r) =>
        p.1 = ⟨1, by omega⟩ ∧ pTrue.eval x (true :: bitsOfFin r p.2) = true) ∪
      (Finset.univ.filter fun p : Fin (2 ^ 1) × Fin (2 ^ r) =>
        p.1 = ⟨0, by omega⟩ ∧ pFalse.eval x (false :: bitsOfFin r p.2) = true) := by
    ext ⟨b, u⟩
    have hb : b = ⟨0, by decide⟩ ∨ b = ⟨1, by decide⟩ := by
      rcases b with ⟨bv, hbv⟩
      rcases bv with _ | _ | bv
      · left; rfl
      · right; rfl
      · omega
    rcases hb with rfl | rfl
    · have h0 : bitsOfFin 1 ⟨0, by decide⟩ = [false] := by decide
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, h0]
      simp [WordProg.eval]
    · have h1 : bitsOfFin 1 ⟨1, by decide⟩ = [true] := by decide
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, h1]
      simp [WordProg.eval]
  rw [hdisj, Finset.card_union_of_disjoint]
  · congr 1
    · have hp1 :
          (Finset.univ.filter fun p : Fin (2 ^ 1) × Fin (2 ^ r) =>
            p.1 = ⟨1, by omega⟩ ∧ pTrue.eval x (true :: bitsOfFin r p.2) = true) =
          ({(⟨1, by omega⟩ : Fin (2 ^ 1))} : Finset (Fin (2 ^ 1))) ×ˢ
            (Finset.univ.filter fun u : Fin (2 ^ r) =>
              pTrue.eval x (true :: bitsOfFin r u) = true) := by
        ext ⟨b, u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton]
      rw [hp1, Finset.card_product, Finset.card_singleton, Nat.one_mul]
    · have hp0 :
          (Finset.univ.filter fun p : Fin (2 ^ 1) × Fin (2 ^ r) =>
            p.1 = ⟨0, by omega⟩ ∧ pFalse.eval x (false :: bitsOfFin r p.2) = true) =
          ({(⟨0, by omega⟩ : Fin (2 ^ 1))} : Finset (Fin (2 ^ 1))) ×ˢ
            (Finset.univ.filter fun u : Fin (2 ^ r) =>
              pFalse.eval x (false :: bitsOfFin r u) = true) := by
        ext ⟨b, u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton]
      rw [hp0, Finset.card_product, Finset.card_singleton, Nat.one_mul]
  · rw [Finset.disjoint_left]
    intro ⟨b, u⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have := h1.1.symm.trans h2.1
    simp at this

/-- Helper: counting strings `u : Fin (2 ^ (m + d))` whose `m`-bit prefix satisfies `p`. -/
private theorem card_filter_take_prefix (m d : Nat) (p : Word → Prop) [DecidablePred p] :
    (Finset.univ.filter fun u : Fin (2 ^ (m + d)) => p ((bitsOfFin (m + d) u).take m)).card =
      (Finset.univ.filter fun w : Fin (2 ^ m) => p (bitsOfFin m w)).card * 2 ^ d := by
  have hbij := card_filter_equiv (splitCoinEquiv m d)
    (fun u => p ((bitsOfFin (m + d) u).take m))
    (fun q => p (bitsOfFin m q.1))
    (fun u => by
      have hu : u = (splitCoinEquiv m d).symm (splitCoinEquiv m d u) := by simp
      conv_lhs => rw [hu, bitsOfFin_splitCoinEquiv_symm, List.take_left' (bitsOfFin_length m _)])
  rw [hbij]
  have hprod :
      (Finset.univ.filter fun q : Fin (2 ^ m) × Fin (2 ^ d) => p (bitsOfFin m q.1)) =
      (Finset.univ.filter fun w : Fin (2 ^ m) => p (bitsOfFin m w)) ×ˢ
        (Finset.univ : Finset (Fin (2 ^ d))) := by
    ext q; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Helper: counting strings `u : Fin (2 ^ (k + r))` whose suffix after dropping `k` bits satisfies
predicate `p`. -/
private theorem card_filter_drop_prefix (k r : Nat) (p : Word → Prop) [DecidablePred p] :
    (Finset.univ.filter fun u : Fin (2 ^ (k + r)) => p ((bitsOfFin (k + r) u).drop k)).card =
      2 ^ k * (Finset.univ.filter fun v : Fin (2 ^ r) => p (bitsOfFin r v)).card := by
  have hbij := card_filter_equiv (splitCoinEquiv k r)
    (fun u => p ((bitsOfFin (k + r) u).drop k))
    (fun q => p (bitsOfFin r q.2))
    (fun u => by
      have hu : u = (splitCoinEquiv k r).symm (splitCoinEquiv k r u) := by simp
      conv_lhs => rw [hu, bitsOfFin_splitCoinEquiv_symm, List.drop_left' (bitsOfFin_length k _)])
  rw [hbij]
  have hprod :
      (Finset.univ.filter fun q : Fin (2 ^ k) × Fin (2 ^ r) => p (bitsOfFin r q.2)) =
      (Finset.univ : Finset (Fin (2 ^ k))) ×ˢ
        (Finset.univ.filter fun v : Fin (2 ^ r) => p (bitsOfFin r v)) := by
    ext q; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Helper: `bitsOfFin m 0 = List.replicate m false`. -/
private theorem bitsOfFin_zero_eq_replicate (m : Nat) :
    bitsOfFin m ⟨0, Nat.two_pow_pos m⟩ = List.replicate m false := by
  apply List.ext_getElem <;> simp [bitsOfFin]

/-- Helper: `coinAllFalse 2 lenB` on `true :: false :: bitsOfFin r u` tests whether the first `m`
bits of `u` are all `false`. -/
private theorem coinAllFalse_two_iff (lenB : PolyBound) (x : Word) {r : Nat}
    (hm : lenB.eval x.length ≤ r) (u : Fin (2 ^ r)) :
    (WordProg.coinAllFalse 2 lenB).eval x (true :: false :: bitsOfFin r u) = true ↔
      (bitsOfFin r u).take (lenB.eval x.length) = List.replicate (lenB.eval x.length) false := by
  set m := lenB.eval x.length
  simp only [WordProg.eval, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro h
    apply List.ext_getElem
    · rw [List.length_take, bitsOfFin_length, List.length_replicate]; omega
    · intro j hj1 hj2
      rw [List.length_replicate] at hj2
      have hj := h j hj2
      have hj' : j < (bitsOfFin r u).length := by rw [bitsOfFin_length]; omega
      have hget : (true :: false :: bitsOfFin r u).getD (2 + j) false =
          ((bitsOfFin r u).take m)[j]'hj1 := by
        rw [show 2 + j = (j + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
          List.getElem_take]
      rw [← hget, hj]; simp
  · intro h j hj
    have hjm : j < m := hj
    have hlen : ((bitsOfFin r u).take m).length = m := by
      rw [List.length_take, bitsOfFin_length]; omega
    have hj' : j < (bitsOfFin r u).length := by rw [bitsOfFin_length]; omega
    have hget : (true :: false :: bitsOfFin r u).getD (2 + j) false =
        ((bitsOfFin r u).take m)[j]'(by omega) := by
      rw [show 2 + j = (j + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
        List.getElem_take]
    rw [hget]
    have he := congrArg (fun l => l[j]?) h
    rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hjm)] at he
    simpa using Option.some.inj he

/-- **Gill (1977) Unconditional 2-Coin Tie-Breaker Shift:**
Given any `M : ProbProg` with `1 ≤ M.coins x.length` (achieved for arbitrary `M` by padding 1
unused coin), adding 2 leading selector coins `(b₀, b₁)` gives a machine `M'` whose acceptance
probability is `(2 * M.accCount x + 2^m - 1) / 2^{m + 2}`: strictly `> 1/2` whenever
`M.accProb x > 1/2`, and strictly `< 1/2` whenever `M.accProb x ≤ 1/2` (eliminating ALL exact
`1/2` ties!). -/
theorem pp_tie_breaker_shift (M : ProbProg) :
    let m1Bound : PolyBound := M.coinBound.add (PolyBound.const 1)
    let M1 : ProbProg := ⟨.takeCoinsPoly M.coinBound M.prog, m1Bound⟩
    let cBound : PolyBound := (PolyBound.const 2).add m1Bound
    let M' : ProbProg :=
      ⟨.ite (.coinBit 0)
          (.ite (.coinBit 1) (.const false) (.not (.coinAllFalse 2 m1Bound)))
          (.shiftCoinsPoly (PolyBound.const 2) (.takeCoinsPoly m1Bound M1.prog)),
       cBound⟩
    ∀ x : Word,
      (M'.accProb x =
        ((2 * M1.accCount x + (2 ^ M1.coins x.length - 1) : Nat) : ℚ) /
          (2 ^ (M1.coins x.length + 2) : ℚ)) ∧
      ((1 / 2 : ℚ) < M.accProb x → (1 / 2 : ℚ) < M'.accProb x) ∧
      (M.accProb x ≤ 1 / 2 → M'.accProb x < 1 / 2) := by
  intro m1Bound M1 cBound M' x
  set m := M1.coins x.length
  set mTot := cBound.eval x.length
  have hm1 : 1 ≤ m := by
    have h := PolyBound.eval_add_ge M.coinBound (PolyBound.const 1) x.length
    rw [PolyBound.eval_const] at h
    exact le_trans (Nat.le_add_left 1 _) h
  have hmTot_ge : 2 + m ≤ mTot := by
    have h := PolyBound.eval_add_ge (PolyBound.const 2) m1Bound x.length
    rw [PolyBound.eval_const] at h
    exact h
  set d := mTot - (2 + m)
  have hsum : 2 + (m + d) = mTot := by omega
  have hM1prob : M1.accProb x = M.accProb x := accProb_pad_tail_coins M (PolyBound.const 1) x
  -- Compute `M'.accCount x = (2 * M1.accCount x + (2 ^ m - 1)) * 2 ^ d`.
  have hcnt : M'.accCount x = (2 * M1.accCount x + (2 ^ m - 1)) * 2 ^ d := by
    unfold ProbProg.accCount ProbProg.coins
    change (Finset.univ.filter fun z : Fin (2 ^ mTot) =>
        M'.prog.eval x (bitsOfFin mTot z) = true).card = _
    have hcast :
        (Finset.univ.filter fun z : Fin (2 ^ mTot) =>
          M'.prog.eval x (bitsOfFin mTot z) = true).card =
        (Finset.univ.filter fun z : Fin (2 ^ (2 + (m + d))) =>
          M'.prog.eval x (bitsOfFin (2 + (m + d)) z) = true).card := by
      revert hsum; generalize mTot = mt; intro hs; subst hs; rfl
    rw [hcast]
    have hbij := card_filter_equiv (splitCoinEquiv 2 (m + d))
      (fun z => M'.prog.eval x (bitsOfFin (2 + (m + d)) z) = true)
      (fun p => M'.prog.eval x (bitsOfFin 2 p.1 ++ bitsOfFin (m + d) p.2) = true)
      (fun z => by
        have hz : z = (splitCoinEquiv 2 (m + d)).symm (splitCoinEquiv 2 (m + d) z) := by simp
        conv_lhs => rw [hz, bitsOfFin_splitCoinEquiv_symm])
    rw [hbij]
    -- Partition `p.1 : Fin 4` into `0, 1, 2, 3` (`00`, `10`, `01`, `11` in LSB-first bit order).
    -- Note: `bitsOfFin 2 0 = [false, false]`, `bitsOfFin 2 1 = [true, false]`,
    -- `bitsOfFin 2 2 = [false, true]`, `bitsOfFin 2 3 = [true, true]`.
    have hb0 : bitsOfFin 2 ⟨0, by decide⟩ = [false, false] := by decide
    have hb1 : bitsOfFin 2 ⟨1, by decide⟩ = [true, false] := by decide
    have hb2 : bitsOfFin 2 ⟨2, by decide⟩ = [false, true] := by decide
    have hb3 : bitsOfFin 2 ⟨3, by decide⟩ = [true, true] := by decide
    set S0 := Finset.univ.filter fun u : Fin (2 ^ (m + d)) =>
      M1.prog.eval x ((bitsOfFin (m + d) u).take m) = true
    set S1 := Finset.univ.filter fun u : Fin (2 ^ (m + d)) =>
      (bitsOfFin (m + d) u).take m ≠ List.replicate m false
    have hpart :
        (Finset.univ.filter fun p : Fin (2 ^ 2) × Fin (2 ^ (m + d)) =>
          M'.prog.eval x (bitsOfFin 2 p.1 ++ bitsOfFin (m + d) p.2) = true) =
        (({(⟨0, by decide⟩ : Fin (2 ^ 2))} ×ˢ S0) ∪
         ({(⟨2, by decide⟩ : Fin (2 ^ 2))} ×ˢ S0)) ∪
        ({(⟨1, by decide⟩ : Fin (2 ^ 2))} ×ˢ S1) := by
      ext ⟨b, u⟩
      rcases b with ⟨bv, hbv⟩
      rcases bv with _ | _ | _ | _ | bv
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, Finset.mem_singleton, hb0, List.cons_append, List.nil_append]
        dsimp only [S0]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [M', M1, WordProg.eval, PolyBound.eval_const, m, ProbProg.coins]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, Finset.mem_singleton, hb1, List.cons_append, List.nil_append]
        have hcaf := coinAllFalse_two_iff m1Bound x (Nat.le_add_right m d) u
        simp only [WordProg.eval] at hcaf
        dsimp only [S1]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [M', WordProg.eval, List.getD_cons_zero, List.getD_cons_succ,
          ↓reduceIte, Bool.false_eq_true, Bool.not_eq_true', Fin.mk.injEq,
          show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide, false_and,
          false_or]
        constructor
        · intro hf heq
          have ht := hcaf.mpr heq
          rw [hf] at ht; cases ht
        · intro hne
          cases hc : (List.range (m1Bound.eval x.length)).all
              (fun j => !(true :: false :: bitsOfFin (m + d) u).getD (2 + j) false)
          · rfl
          · exact absurd (hcaf.mp hc) hne
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, Finset.mem_singleton, hb2, List.cons_append, List.nil_append]
        dsimp only [S0]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [M', M1, WordProg.eval, PolyBound.eval_const, m, ProbProg.coins]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, Finset.mem_singleton, hb3, List.cons_append, List.nil_append]
        simp [M', WordProg.eval]
      · omega
    have hdisj1 : Disjoint ({(⟨0, by decide⟩ : Fin (2 ^ 2))} ×ˢ S0)
        ({(⟨2, by decide⟩ : Fin (2 ^ 2))} ×ˢ S0) := by
      rw [Finset.disjoint_left]
      intro ⟨b, u⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      rw [h1.1] at h2; cases h2.1
    have hdisj2 : Disjoint (({(⟨0, by decide⟩ : Fin (2 ^ 2))} ×ˢ S0) ∪
          ({(⟨2, by decide⟩ : Fin (2 ^ 2))} ×ˢ S0))
        ({(⟨1, by decide⟩ : Fin (2 ^ 2))} ×ˢ S1) := by
      rw [Finset.disjoint_left]
      intro ⟨b, u⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at h1 h2
      rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [h1] at h2; cases h2.1)
    rw [hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_singleton, Finset.card_singleton, Finset.card_singleton]
    simp only [Nat.one_mul]
    have hS0 : S0.card = M1.accCount x * 2 ^ d := by
      simpa [S0, ProbProg.accCount, ProbProg.coins, m] using
        card_filter_take_prefix m d (fun w => M1.prog.eval x w = true)
    have hS1 : S1.card = (2 ^ m - 1) * 2 ^ d := by
      have h1 := card_filter_take_prefix m d (fun w => w ≠ List.replicate m false)
      have hcard_ne :
          (Finset.univ.filter fun w : Fin (2 ^ m) =>
            bitsOfFin m w ≠ List.replicate m false).card = 2 ^ m - 1 := by
        have hset :
            (Finset.univ.filter fun w : Fin (2 ^ m) =>
              bitsOfFin m w ≠ List.replicate m false) =
            Finset.univ \ {(⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_singleton, ← bitsOfFin_zero_eq_replicate m]
          exact ⟨fun h hEq => h (congrArg (bitsOfFin m) hEq),
            fun h hEq => h (bitsOfFin_injective m hEq)⟩
        rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_singleton]
      simpa [S1, hcard_ne] using h1
    rw [hS0, hS1]
    unfold ProbProg.accCount ProbProg.coins
    ring
  have hprob : M'.accProb x =
      ((2 * M1.accCount x + (2 ^ m - 1) : Nat) : ℚ) / (2 ^ (m + 2) : ℚ) := by
    unfold ProbProg.accProb
    rw [hcnt]
    change (((2 * M1.accCount x + (2 ^ m - 1)) * 2 ^ d : Nat) : ℚ) / (2 ^ mTot : ℚ) = _
    have hmt : mTot = (m + 2) + d := by omega
    rw [hmt, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hdpos : (2 ^ d : ℚ) ≠ 0 := by positivity
    rw [mul_div_mul_right _ _ hdpos]
  refine ⟨hprob, fun hgt => ?_, fun hle => ?_⟩
  · rw [← hM1prob, ProbProg.half_lt_accProb_iff] at hgt
    have hgt' : 2 ^ m < 2 * M1.accCount x := hgt
    have h2m_even : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hnum_gt : 2 ^ (m + 1) < 2 * M1.accCount x + (2 ^ m - 1) := by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    rw [hprob]
    have hpos : (0 : ℚ) < (2 ^ (m + 2) : ℚ) := by positivity
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hpos]
    have hcast : 2 ^ (m + 2) < 2 * (2 * M1.accCount x + (2 ^ m - 1)) := by
      have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hcastQ : (2 ^ (m + 2) : ℚ) < 2 * ((2 * M1.accCount x + (2 ^ m - 1) : Nat) : ℚ) := by
      exact_mod_cast hcast
    linarith
  · have hle' : 2 * M1.accCount x ≤ 2 ^ m := by
      by_contra hlt; push Not at hlt
      have hgt := (ProbProg.half_lt_accProb_iff M1 x).mpr hlt
      rw [hM1prob] at hgt; linarith
    have hnum_lt : 2 * M1.accCount x + (2 ^ m - 1) < 2 ^ (m + 1) := by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    rw [hprob]
    have hpos : (0 : ℚ) < (2 ^ (m + 2) : ℚ) := by positivity
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℚ) < 2)]
    have hcast : 2 * (2 * M1.accCount x + (2 ^ m - 1)) < 2 ^ (m + 2) := by
      have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hcastQ : 2 * ((2 * M1.accCount x + (2 ^ m - 1) : Nat) : ℚ) < (2 ^ (m + 2) : ℚ) := by
      exact_mod_cast hcast
    linarith

/-- **Gill (1977) 1-Coin Tie-Breaker Shift (when `0^m` is accepting):**
If `M` accepts the all-zeros coin string `0^m` (`1 ≤ M.accCount x`), adding 1 selector coin `b`
that rejects ONLY on `(b = true, r = 0^m)` and otherwise runs `M` shifts `M.accCount x / 2^m` to
`(2 * M.accCount x - 1) / 2^{m + 1}` (e.g., `2/4 → 3/8 < 1/2` and `3/4 → 5/8 > 1/2`). -/
theorem pp_one_coin_shift_of_zero_accepts (M : ProbProg) (x : Word)
    (h0 : M.prog.eval x (List.replicate (M.coins x.length) false) = true) :
    let cBound : PolyBound := (PolyBound.const 1).add M.coinBound
    let M' : ProbProg :=
      ⟨.ite (.coinBit 0)
          (.ite (.coinAllFalse 1 M.coinBound) (.const false)
            (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly M.coinBound M.prog)))
          (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly M.coinBound M.prog)),
       cBound⟩
    M'.accProb x = ((2 * M.accCount x - 1 : Nat) : ℚ) / (2 ^ (M.coins x.length + 1) : ℚ) := by
  intro cBound M'
  set m := M.coins x.length
  set mTot := cBound.eval x.length
  have hm1 : 1 + m ≤ mTot := by
    have h := PolyBound.eval_add_ge (PolyBound.const 1) M.coinBound x.length
    rw [PolyBound.eval_const] at h; exact h
  have hge1 : 1 ≤ mTot := by omega
  set d := (mTot - 1) - m
  have hmd : m + d = mTot - 1 := by omega
  have hite := accCount_ite_coin0_local
    (.ite (.coinAllFalse 1 M.coinBound) (.const false)
      (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly M.coinBound M.prog)))
    (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly M.coinBound M.prog))
    cBound x hge1
  have hposA : 1 ≤ M.accCount x := by
    unfold ProbProg.accCount ProbProg.coins
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    refine ⟨⟨0, Nat.two_pow_pos m⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change M.prog.eval x (bitsOfFin m ⟨0, Nat.two_pow_pos m⟩) = true
    rw [bitsOfFin_zero_eq_replicate m]; exact h0
  have hfalse :
      (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
        (WordProg.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly M.coinBound M.prog)).eval x
          (false :: bitsOfFin (mTot - 1) u) = true).card = M.accCount x * 2 ^ d := by
    have hdrop : ∀ u : Fin (2 ^ (mTot - 1)),
        (WordProg.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly M.coinBound M.prog)).eval x
          (false :: bitsOfFin (mTot - 1) u) =
        M.prog.eval x ((bitsOfFin (mTot - 1) u).take m) := fun u => by
      simp [WordProg.eval, PolyBound.eval_const, m, ProbProg.coins]
    simp_rw [hdrop]
    have hcast :
        (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
          M.prog.eval x ((bitsOfFin (mTot - 1) u).take m) = true).card =
        (Finset.univ.filter fun u : Fin (2 ^ (m + d)) =>
          M.prog.eval x ((bitsOfFin (m + d) u).take m) = true).card := by
      revert hmd; generalize mTot - 1 = r; intro hr; subst hr; rfl
    rw [hcast]
    simpa [ProbProg.accCount, ProbProg.coins, m] using
      card_filter_take_prefix m d (fun w => M.prog.eval x w = true)
  have htrue :
      (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
        (WordProg.ite (.coinAllFalse 1 M.coinBound) (.const false)
          (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly M.coinBound M.prog))).eval x
          (true :: bitsOfFin (mTot - 1) u) = true).card =
      (M.accCount x - 1) * 2 ^ d := by
    have hev : ∀ u : Fin (2 ^ (mTot - 1)),
        (WordProg.ite (.coinAllFalse 1 M.coinBound) (.const false)
          (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly M.coinBound M.prog))).eval x
          (true :: bitsOfFin (mTot - 1) u) = true ↔
        ((bitsOfFin (mTot - 1) u).take m ≠ List.replicate m false ∧
          M.prog.eval x ((bitsOfFin (mTot - 1) u).take m) = true) := by
      intro u
      have hcaf :
          (WordProg.coinAllFalse 1 M.coinBound).eval x (true :: bitsOfFin (mTot - 1) u) = true ↔
            (bitsOfFin (mTot - 1) u).take m = List.replicate m false := by
        simp only [WordProg.eval, List.all_eq_true, List.mem_range, Bool.not_eq_true']
        constructor
        · intro h
          apply List.ext_getElem
          · rw [List.length_take, bitsOfFin_length, List.length_replicate]; omega
          · intro j hj1 hj2
            rw [List.length_replicate] at hj2
            have hj := h j hj2
            have hj' : j < (bitsOfFin (mTot - 1) u).length := by rw [bitsOfFin_length]; omega
            have hget : (true :: bitsOfFin (mTot - 1) u).getD (1 + j) false =
                ((bitsOfFin (mTot - 1) u).take m)[j]'hj1 := by
              rw [Nat.add_comm 1 j, List.getD_cons_succ, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_take]
            rw [← hget, hj]; simp
        · intro h j hj
          have hjm : j < m := hj
          have hlen : ((bitsOfFin (mTot - 1) u).take m).length = m := by
            rw [List.length_take, bitsOfFin_length]; omega
          have hj' : j < (bitsOfFin (mTot - 1) u).length := by rw [bitsOfFin_length]; omega
          have hget : (true :: bitsOfFin (mTot - 1) u).getD (1 + j) false =
              ((bitsOfFin (mTot - 1) u).take m)[j]'(by omega) := by
            rw [Nat.add_comm 1 j, List.getD_cons_succ, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_take]
          rw [hget]
          have he := congrArg (fun l => l[j]?) h
          rw [List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hjm)] at he
          simpa using Option.some.inj he
      simp only [WordProg.eval] at hcaf
      simp only [WordProg.eval, PolyBound.eval_const, List.drop_succ_cons, List.drop_zero]
      split_ifs with hc
      · simp [hcaf.mp hc]
      · exact ⟨fun h => ⟨fun heq => hc (hcaf.mpr heq), h⟩, fun h => h.2⟩
    have hcast :
        (Finset.univ.filter fun u : Fin (2 ^ (mTot - 1)) =>
          (WordProg.ite (.coinAllFalse 1 M.coinBound) (.const false)
            (.shiftCoinsPoly (PolyBound.const 1) (.takeCoinsPoly M.coinBound M.prog))).eval x
            (true :: bitsOfFin (mTot - 1) u) = true).card =
        (Finset.univ.filter fun u : Fin (2 ^ (m + d)) =>
          (bitsOfFin (m + d) u).take m ≠ List.replicate m false ∧
            M.prog.eval x ((bitsOfFin (m + d) u).take m) = true).card := by
      have h1 := congrArg Finset.card (Finset.filter_congr (s := Finset.univ) fun u _ => hev u)
      rw [h1]
      revert hmd; generalize mTot - 1 = r; intro hr; subst hr; rfl
    rw [hcast, card_filter_take_prefix m d
      (fun w => w ≠ List.replicate m false ∧ M.prog.eval x w = true)]
    congr 1
    have hsdiff :
        (Finset.univ.filter fun w : Fin (2 ^ m) =>
          bitsOfFin m w ≠ List.replicate m false ∧ M.prog.eval x (bitsOfFin m w) = true) =
        (Finset.univ.filter fun w : Fin (2 ^ m) => M.prog.eval x (bitsOfFin m w) = true) \
          {(⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_singleton, ← bitsOfFin_zero_eq_replicate m]
      exact ⟨fun ⟨hne, ha⟩ => ⟨ha, fun heq => hne (congrArg (bitsOfFin m) heq)⟩,
        fun ⟨ha, hne⟩ => ⟨fun heq => hne (bitsOfFin_injective m heq), ha⟩⟩
    rw [hsdiff, Finset.card_sdiff]
    have hinter :
        ({(⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))} ∩
          Finset.univ.filter (fun w : Fin (2 ^ m) => M.prog.eval x (bitsOfFin m w) = true)) =
        {(⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, bitsOfFin_zero_eq_replicate m]; exact h0⟩⟩
    rw [hinter, Finset.card_singleton]; rfl
  have hcnt : M'.accCount x = (2 * M.accCount x - 1) * 2 ^ d := by
    have h1 : M'.accCount x = (M.accCount x - 1) * 2 ^ d + M.accCount x * 2 ^ d := by
      change (ProbProg.mk _ cBound).accCount x = _
      rw [hite, htrue, hfalse]
    rw [h1, ← Nat.add_mul]
    congr 1; omega
  unfold ProbProg.accProb
  rw [hcnt]
  change (((2 * M.accCount x - 1) * 2 ^ d : Nat) : ℚ) / (2 ^ mTot : ℚ) = _
  have hmt : mTot = (m + 1) + d := by omega
  rw [hmt, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hdpos : (2 ^ d : ℚ) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ hdpos]

/-- **Gill (1977) Strict-Majority Equivalence (`PP = StrictPP`):**
Every `PP` language admits a tie-free `ProbProg` whose acceptance probability is never `1/2`. -/
theorem gill77_pp_iff_strict_pp (L : Word → Bool) :
    InPP L ↔ InPPStrict L := by
  constructor
  · rintro ⟨M, hM⟩
    set m1Bound : PolyBound := M.coinBound.add (PolyBound.const 1)
    set M1 : ProbProg := ⟨.takeCoinsPoly M.coinBound M.prog, m1Bound⟩
    set cBound : PolyBound := (PolyBound.const 2).add m1Bound
    set M' : ProbProg :=
      ⟨.ite (.coinBit 0)
          (.ite (.coinBit 1) (.const false) (.not (.coinAllFalse 2 m1Bound)))
          (.shiftCoinsPoly (PolyBound.const 2) (.takeCoinsPoly m1Bound M1.prog)),
       cBound⟩
    refine ⟨M', fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
    · exact (pp_tie_breaker_shift M x).2.1 ((hM x).mp hLx)
    · have hle : M.accProb x ≤ 1 / 2 := by
        by_contra hlt; push Not at hlt
        have hLt := (hM x).mpr hlt
        rw [hLx] at hLt; cases hLt
      exact (pp_tie_breaker_shift M x).2.2 hle
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ⟨(hM x).1, fun hgt => ?_⟩⟩
    by_contra hne
    have hLf : L x = false := by cases h : L x <;> simp_all
    linarith [(hM x).2 hLf]

/-- **Gill (1977) Flagship Theorem (`PP = co-PP`):**
`PP` is closed under complementation via the exact 2-coin tie-breaking shift followed by
output-bit negation. -/
theorem gill77_pp_closed_under_complement {L : Word → Bool} (hPP : InPP L) :
    InPP (complLang L) := by
  obtain ⟨M, hM⟩ := (gill77_pp_iff_strict_pp L).mp hPP
  refine ⟨⟨.not M.prog, M.coinBound⟩, fun x => ?_⟩
  rw [ProbProg.accProb_not]
  simp only [complLang, Bool.not_eq_true']
  constructor
  · intro hLf; linarith [(hM x).2 hLf]
  · intro hgt
    by_contra hne
    have hLt : L x = true := by cases h : L x <;> simp_all
    linarith [(hM x).1 hLt]

/-! ## Section 2: `MAJ_SAT`, `THRESHOLD_SAT`, `PolyManyOneRed`, and `PP` Membership -/

/-- The canonical majority-satisfiability language `MAJ_SAT`: well-formed encoded CNF formulas
strictly more than half of whose `2^{numVars}` assignments satisfy `φ`. -/
def MAJ_SAT (x : Word) : Bool :=
  match decodeCNF x with
  | some φ => decide (2 ^ φ.numVars < 2 * satCount φ)
  | none => false

/-- The canonical threshold-satisfiability language `THRESHOLD_SAT`: well-formed encoded pairs
`(φ, k)` having strictly more than `k` satisfying assignments. -/
def THRESHOLD_SAT (x : Word) : Bool :=
  match decodeThreshold x with
  | some (φ, k) => decide (k < satCount φ)
  | none => false

/-- Polynomial-time many-one reducibility `A ≤_m^p B` witnessed by a concrete clocked
polynomial-time transducer `WordTrans`. -/
def PolyManyOneRed (A B : Word → Bool) : Prop :=
  ∃ f : WordTrans, ∀ x : Word, A x = B (f.eval x)

/-- `PP`-hardness under concrete `WordTrans` polynomial-time many-one reductions. -/
def PPHard (B : Word → Bool) : Prop :=
  ∀ A : Word → Bool, InPP A → PolyManyOneRed A B

/-- `PP`-completeness: membership in `PP` plus `PP`-hardness under `≤_m^p`. -/
def PPComplete (B : Word → Bool) : Prop :=
  InPP B ∧ PPHard B

/-- `MAJ_SAT ∈ PP`: witnessed by `WordProg.cnfEval` with `|x| + 1` uniform random coin bits. -/
theorem majsat_in_pp : InPP MAJ_SAT := by
  set M : ProbProg := ⟨.cnfEval, PolyBound.idPlusOne⟩
  refine ⟨M, fun x => ?_⟩
  rw [ProbProg.half_lt_accProb_iff]
  unfold MAJ_SAT
  set m := M.coins x.length
  have hm_eq : m = x.length + 1 := by
    simp [m, M, ProbProg.coins, PolyBound.idPlusOne, PolyBound.eval]
  cases hdec : decodeCNF x with
  | none =>
      have h0 : M.accCount x = 0 := by
        unfold ProbProg.accCount ProbProg.coins
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _
        simp [M, WordProg.eval, hdec]
      simp [h0]
  | some φ =>
      obtain ⟨hwf, hlen⟩ := decodeCNF_sound hdec
      have hnle : φ.numVars ≤ m := by omega
      set d := m - φ.numVars
      have hsum : φ.numVars + d = m := by omega
      have hcnt : M.accCount x = satCount φ * 2 ^ d := by
        unfold ProbProg.accCount ProbProg.coins
        change (Finset.univ.filter fun r : Fin (2 ^ m) =>
            WordProg.cnfEval.eval x (bitsOfFin m r) = true).card = _
        have hcast :
            (Finset.univ.filter fun r : Fin (2 ^ m) =>
              WordProg.cnfEval.eval x (bitsOfFin m r) = true).card =
            (Finset.univ.filter fun r : Fin (2 ^ (φ.numVars + d)) =>
              WordProg.cnfEval.eval x (bitsOfFin (φ.numVars + d) r) = true).card := by
          revert hsum; generalize m = mt; intro hs; subst hs; rfl
        rw [hcast]
        have hfilt :
            (Finset.univ.filter fun r : Fin (2 ^ (φ.numVars + d)) =>
              WordProg.cnfEval.eval x (bitsOfFin (φ.numVars + d) r) = true) =
            (Finset.univ.filter fun r : Fin (2 ^ (φ.numVars + d)) =>
              φ.eval (fun i => ((bitsOfFin (φ.numVars + d) r).take φ.numVars).getD i false) =
                true) := by
          refine Finset.filter_congr fun r _ => ?_
          have hlen_r : (bitsOfFin (φ.numVars + d) r).length = φ.numVars + d := bitsOfFin_length _ _
          have hle_r : φ.numVars ≤ (bitsOfFin (φ.numVars + d) r).length := by omega
          simp only [WordProg.eval, hdec, hle_r, ↓reduceIte]
          have hcongr : φ.eval (fun i => (bitsOfFin (φ.numVars + d) r).getD i false) =
              φ.eval (fun i => ((bitsOfFin (φ.numVars + d) r).take φ.numVars).getD i false) := by
            apply CNFFormula.eval_congr hwf
            intro i hi
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt hi]
          rw [hcongr]
        rw [hfilt, card_filter_take_prefix φ.numVars d
          (fun w => φ.eval (fun i => w.getD i false) = true)]
        congr 1
        unfold satCount
        refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
        have hcongr : φ.eval (fun i => (bitsOfFin φ.numVars w).getD i false) =
            φ.eval (fun i => w.val.testBit i) := by
          apply CNFFormula.eval_congr hwf
          intro i hi
          exact bitsOfFin_getD_of_lt φ.numVars w i hi
        rw [hcongr]
      rw [hcnt, ← hsum, Nat.pow_add, decide_eq_true_eq]
      have hdpos : 0 < 2 ^ d := Nat.two_pow_pos d
      constructor
      · intro hlt
        have := Nat.mul_lt_mul_of_pos_right hlt hdpos
        linarith
      · intro hlt
        by_contra hge; push Not at hge
        have := Nat.mul_le_mul_right (2 ^ d) hge
        linarith

/-- `THRESHOLD_SAT ∈ PP`: witnessed by `WordProg.thresholdEval` with `|x| + 1` random coins. -/
theorem threshold_sat_in_pp : InPP THRESHOLD_SAT := by
  set M : ProbProg := ⟨.thresholdEval, PolyBound.idPlusOne⟩
  refine ⟨M, fun x => ?_⟩
  rw [ProbProg.half_lt_accProb_iff]
  unfold THRESHOLD_SAT
  set m := M.coins x.length
  have hm_eq : m = x.length + 1 := by
    simp [m, M, ProbProg.coins, PolyBound.idPlusOne, PolyBound.eval]
  cases hdec : decodeThreshold x with
  | none =>
      have h0 : M.accCount x = 0 := by
        unfold ProbProg.accCount ProbProg.coins
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _
        simp [M, WordProg.eval, hdec]
      simp [h0]
  | some p =>
      rcases p with ⟨φ, k⟩
      obtain ⟨hwf, hlen⟩ := decodeThreshold_sound hdec
      have hge1 : 1 ≤ m := by omega
      have hnm : φ.numVars + 1 ≤ m := by omega
      by_cases hk : k < 2 ^ φ.numVars
      · set d := (m - 1) - φ.numVars
        have hmd : φ.numVars + d = m - 1 := by omega
        have hsum : 1 + (φ.numVars + d) = m := by omega
        -- Split off the leading coin `r[0]`.
        have hcnt : M.accCount x = (satCount φ + (2 ^ φ.numVars - k)) * 2 ^ d := by
          unfold ProbProg.accCount ProbProg.coins
          change (Finset.univ.filter fun r : Fin (2 ^ m) =>
              WordProg.thresholdEval.eval x (bitsOfFin m r) = true).card = _
          have hcast :
              (Finset.univ.filter fun r : Fin (2 ^ m) =>
                WordProg.thresholdEval.eval x (bitsOfFin m r) = true).card =
              (Finset.univ.filter fun r : Fin (2 ^ (1 + (φ.numVars + d))) =>
                WordProg.thresholdEval.eval x (bitsOfFin (1 + (φ.numVars + d)) r) = true).card := by
            revert hsum; generalize m = mt; intro hs; subst hs; rfl
          rw [hcast]
          have hbij := card_filter_equiv (splitCoinEquiv 1 (φ.numVars + d))
            (fun r => WordProg.thresholdEval.eval x (bitsOfFin (1 + (φ.numVars + d)) r) = true)
            (fun q => WordProg.thresholdEval.eval x
              (bitsOfFin 1 q.1 ++ bitsOfFin (φ.numVars + d) q.2) = true)
            (fun r => by
              have hr : r = (splitCoinEquiv 1 (φ.numVars + d)).symm
                (splitCoinEquiv 1 (φ.numVars + d) r) := by simp
              conv_lhs => rw [hr, bitsOfFin_splitCoinEquiv_symm])
          rw [hbij]
          have hb0 : bitsOfFin 1 ⟨0, by decide⟩ = [false] := by decide
          have hb1 : bitsOfFin 1 ⟨1, by decide⟩ = [true] := by decide
          set Sfalse := Finset.univ.filter fun u : Fin (2 ^ (φ.numVars + d)) =>
            φ.eval (fun i => ((bitsOfFin (φ.numVars + d) u).take φ.numVars).getD i false) = true
          set Strue := Finset.univ.filter fun u : Fin (2 ^ (φ.numVars + d)) =>
            natOfBits ((bitsOfFin (φ.numVars + d) u).take φ.numVars) < 2 ^ φ.numVars - k
          have hpart :
              (Finset.univ.filter fun q : Fin (2 ^ 1) × Fin (2 ^ (φ.numVars + d)) =>
                WordProg.thresholdEval.eval x
                  (bitsOfFin 1 q.1 ++ bitsOfFin (φ.numVars + d) q.2) = true) =
              ({(⟨0, by decide⟩ : Fin (2 ^ 1))} ×ˢ Sfalse) ∪
              ({(⟨1, by decide⟩ : Fin (2 ^ 1))} ×ˢ Strue) := by
            ext ⟨b, u⟩
            rcases b with ⟨bv, hbv⟩
            rcases bv with _ | _ | bv
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_product, Finset.mem_singleton, hb0]
              have hlen_u : (false :: bitsOfFin (φ.numVars + d) u).length = 1 + (φ.numVars + d) := by
                simp [bitsOfFin_length]; omega
              have hcond : φ.numVars + 1 ≤ (false :: bitsOfFin (φ.numVars + d) u).length ∧
                  k < 2 ^ φ.numVars := ⟨by omega, hk⟩
              dsimp only [Sfalse]
              simp only [List.singleton_append, WordProg.eval, hdec, hcond, and_self, ↓reduceIte,
                List.getD_cons_zero, Bool.false_eq_true, Fin.mk.injEq,
                show (0 : Nat) ≠ 1 by decide, false_and, or_false, true_and,
                Finset.mem_filter, Finset.mem_univ]
              have hcongr : φ.eval (fun i => (false :: bitsOfFin (φ.numVars + d) u).getD (1 + i) false) =
                  φ.eval (fun i => ((bitsOfFin (φ.numVars + d) u).take φ.numVars).getD i false) := by
                apply CNFFormula.eval_congr hwf
                intro i hi
                rw [Nat.add_comm 1 i, List.getD_cons_succ, List.getD_eq_getElem?_getD,
                  List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
              rw [hcongr]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_product, Finset.mem_singleton, hb1]
              have hlen_u : (true :: bitsOfFin (φ.numVars + d) u).length = 1 + (φ.numVars + d) := by
                simp [bitsOfFin_length]; omega
              have hcond : φ.numVars + 1 ≤ (true :: bitsOfFin (φ.numVars + d) u).length ∧
                  k < 2 ^ φ.numVars := ⟨by omega, hk⟩
              dsimp only [Strue]
              simp only [List.singleton_append, WordProg.eval, hdec, hcond, and_self, ↓reduceIte,
                List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, decide_eq_true_eq,
                Fin.mk.injEq, show (1 : Nat) ≠ 0 by decide, false_and, false_or, true_and,
                Finset.mem_filter, Finset.mem_univ]
            · omega
          have hdisj : Disjoint ({(⟨0, by decide⟩ : Fin (2 ^ 1))} ×ˢ Sfalse)
              ({(⟨1, by decide⟩ : Fin (2 ^ 1))} ×ˢ Strue) := by
            rw [Finset.disjoint_left]
            intro ⟨b, u⟩ h1 h2
            simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
            rw [h1.1] at h2; cases h2.1
          rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
            Finset.card_singleton, Finset.card_singleton, Nat.one_mul, Nat.one_mul]
          have hSf : Sfalse.card = satCount φ * 2 ^ d := by
            rw [card_filter_take_prefix φ.numVars d
              (fun w => φ.eval (fun i => w.getD i false) = true)]
            congr 1
            unfold satCount
            refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
            have hcongr : φ.eval (fun i => (bitsOfFin φ.numVars w).getD i false) =
                φ.eval (fun i => w.val.testBit i) := by
              apply CNFFormula.eval_congr hwf
              intro i hi; exact bitsOfFin_getD_of_lt φ.numVars w i hi
            rw [hcongr]
          have hSt : Strue.card = (2 ^ φ.numVars - k) * 2 ^ d := by
            rw [card_filter_take_prefix φ.numVars d (fun w => natOfBits w < 2 ^ φ.numVars - k)]
            congr 1
            have hfilt :
                (Finset.univ.filter fun w : Fin (2 ^ φ.numVars) =>
                  natOfBits (bitsOfFin φ.numVars w) < 2 ^ φ.numVars - k) =
                (Finset.univ.filter fun w : Fin (2 ^ φ.numVars) =>
                  w.val < 2 ^ φ.numVars - k) := by
              refine Finset.filter_congr fun w _ => ?_
              rw [natOfBits_bitsOfFin]
            rw [hfilt]
            have hcard_lt : (Finset.univ.filter fun w : Fin (2 ^ φ.numVars) =>
                w.val < 2 ^ φ.numVars - k).card = 2 ^ φ.numVars - k := by
              have hle_b : 2 ^ φ.numVars - k ≤ 2 ^ φ.numVars := Nat.sub_le _ _
              have hbij := Finset.card_bij
                (s := Finset.univ.filter fun w : Fin (2 ^ φ.numVars) => w.val < 2 ^ φ.numVars - k)
                (t := (Finset.univ : Finset (Fin (2 ^ φ.numVars - k))))
                (fun w hw => ⟨w.val, (Finset.mem_filter.mp hw).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ hab => Fin.ext (Fin.mk.inj hab))
                (fun y _ => ⟨⟨y.val, lt_of_lt_of_le y.isLt hle_b⟩, by simp [y.isLt], rfl⟩)
              simpa [Finset.card_univ, Fintype.card_fin] using hbij
            exact hcard_lt
          rw [hSf, hSt, ← Nat.add_mul]
        rw [hcnt, ← hsum, Nat.pow_add, Nat.pow_add, Nat.pow_one, decide_eq_true_eq]
        have hdpos : 0 < 2 ^ d := Nat.two_pow_pos d
        constructor
        · intro hlt
          have h1 : 2 ^ φ.numVars < satCount φ + (2 ^ φ.numVars - k) := by omega
          have h2 := Nat.mul_lt_mul_of_pos_right h1 hdpos
          linarith
        · intro hlt
          by_contra hge; push Not at hge
          have h1 : satCount φ + (2 ^ φ.numVars - k) ≤ 2 ^ φ.numVars := by omega
          have h2 := Nat.mul_le_mul_right (2 ^ d) h1
          linarith
      · -- `2 ^ φ.numVars ≤ k`: both `k < satCount φ` and `thresholdEval` are false!
        have hsat_le : satCount φ ≤ 2 ^ φ.numVars := satCount_le_two_pow φ
        have h0 : M.accCount x = 0 := by
          unfold ProbProg.accCount ProbProg.coins
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _
          simp [M, WordProg.eval, hdec, hk]
        have hpos_m : 0 < 2 ^ m := Nat.two_pow_pos m
        rw [h0, decide_eq_true_eq]
        constructor <;> intro h <;> omega

/-! ## Section 3: Parsimonious Tseitin Compilation and `PP`-Completeness -/

/-- Well-formedness predicate for an accumulated gate list `gs` over `numIn` primary inputs. -/
def GatesWF (numIn : Nat) (gs : List Gate) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).WellFormed numIn (numIn + i)

/-- Appending gates preserves wire values on all previously defined indices `< numIn + gs.length`. -/
private theorem evalGatesEnv_extends {numIn : Nat} {gs ext : List Gate}
    (env : Nat → Bool) {u : Nat} (hu : u < numIn + gs.length) :
    evalGatesEnv env (gs ++ ext) numIn u = evalGatesEnv env gs numIn u := by
  rw [evalGatesEnv_append, evalGatesEnv_lt _ ext (numIn + gs.length) u hu]

/-- Specification of `pushGate`: extends `gs` by one gate, preserves `GatesWF`, and evaluates the
new wire to `g.eval` on the prior wire environment. -/
private theorem pushGate_spec {numIn : Nat} {gs : List Gate} {g : Gate}
    (hwf : GatesWF numIn gs) (hg : g.WellFormed numIn (numIn + gs.length)) :
    let res := pushGate numIn gs g
    (∃ ext, res.1 = gs ++ ext) ∧
    GatesWF numIn res.1 ∧
    res.2 < numIn + res.1.length ∧
    (∀ env : Nat → Bool,
      evalGatesEnv env res.1 numIn res.2 = g.eval (evalGatesEnv env gs numIn)) := by
  refine ⟨⟨[g], rfl⟩, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only [pushGate] at hi ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]; exact hwf i hlt
    · have heq : i = gs.length := by omega
      subst heq
      rw [List.getElem_append_right (le_refl _)]
      simpa using hg
  · simp [pushGate]
  · intro env
    simp only [pushGate, evalGatesEnv_append, evalGatesEnv]
    simp

/-- Helper: `buildLitCirc` extends `gs`, preserves `GatesWF`, and evaluates literal `l` on the
coin slice `(off, len)`. -/
private theorem buildLitCirc_spec {numIn off len : Nat} (hinv : len = 0 ∨ off + len ≤ numIn)
    (l : Lit) {gs : List Gate} (hwf : GatesWF numIn gs) :
    let res := buildLitCirc numIn off len l gs
    (∃ ext, res.1 = gs ++ ext) ∧
    GatesWF numIn res.1 ∧
    res.2 < numIn + res.1.length ∧
    (∀ r : Word, r.length = numIn →
      evalGatesEnv (fun i => r.getD i false) res.1 numIn res.2 =
        l.eval (fun i => ((r.drop off).take len).getD i false)) := by
  unfold buildLitCirc
  set p1 :=
    if l.var < len ∧ off + l.var < numIn then pushGate numIn gs (.input (off + l.var))
    else pushGate numIn gs (.const false)
  have hp1 : (∃ ext, p1.1 = gs ++ ext) ∧ GatesWF numIn p1.1 ∧ p1.2 < numIn + p1.1.length ∧
      (∀ r : Word, r.length = numIn →
        evalGatesEnv (fun i => r.getD i false) p1.1 numIn p1.2 =
          ((r.drop off).take len).getD l.var false) := by
    by_cases hc : l.var < len ∧ off + l.var < numIn
    · have hpg := pushGate_spec (g := .input (off + l.var)) hwf ⟨hc.2, by omega⟩
      have hp1_eq : p1 = pushGate numIn gs (.input (off + l.var)) := by simp [p1, hc]
      rw [hp1_eq]
      refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r hr => ?_⟩
      rw [hpg.2.2.2]
      simp only [Gate.eval, evalGatesEnv_lt _ gs numIn (off + l.var) hc.2]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hc.1, List.getElem?_drop]
    · have hpg := pushGate_spec (g := .const false) hwf trivial
      have hp1_eq : p1 = pushGate numIn gs (.const false) := by simp [p1, hc]
      rw [hp1_eq]
      refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r hr => ?_⟩
      rw [hpg.2.2.2]
      simp only [Gate.eval]
      have hge : len ≤ l.var := by
        rcases hinv with rfl | hle
        · omega
        · by_contra hlt; push Not at hlt; exact hc ⟨hlt, by omega⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_take]; omega)]
      rfl
  rcases hp1d : p1 with ⟨gs1, baseW⟩
  rw [hp1d] at hp1; dsimp only at hp1 ⊢
  cases hneg : l.neg with
  | false =>
      simpa [hneg, Lit.eval] using hp1
  | true =>
      have hpg2 := pushGate_spec (g := .not baseW) hp1.2.1 hp1.2.2.1
      rcases hp1.1 with ⟨e1, he1⟩
      rcases hpg2.1 with ⟨e2, he2⟩
      simp only [↓reduceIte]
      refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hpg2.2.1, hpg2.2.2.1,
        fun r hr => ?_⟩
      simp only [Lit.eval, hneg, ↓reduceIte]
      rw [hpg2.2.2.2, Gate.eval, hp1.2.2.2 r hr]

/-- Helper: `buildClauseCirc` evaluates a clause on coin slice `(off, len)`. -/
private theorem buildClauseCirc_spec {numIn off len : Nat} (hinv : len = 0 ∨ off + len ≤ numIn)
    (c : Clause) {gs : List Gate} (hwf : GatesWF numIn gs) :
    let res := buildClauseCirc numIn off len c gs
    (∃ ext, res.1 = gs ++ ext) ∧
    GatesWF numIn res.1 ∧
    res.2 < numIn + res.1.length ∧
    (∀ r : Word, r.length = numIn →
      evalGatesEnv (fun i => r.getD i false) res.1 numIn res.2 =
        Clause.eval (fun i => ((r.drop off).take len).getD i false) c) := by
  induction c generalizing gs with
  | nil =>
      have hpg := pushGate_spec (g := .const false) hwf trivial
      refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
      simpa [buildClauseCirc, Clause.eval, Gate.eval] using hpg.2.2.2 (fun i => r.getD i false)
  | cons l ls ih =>
      simp only [buildClauseCirc]
      have h1 := buildLitCirc_spec hinv l hwf
      rcases hp1 : buildLitCirc numIn off len l gs with ⟨gs1, w1⟩
      rw [hp1] at h1; dsimp only at h1 ⊢
      have h2 := ih h1.2.1
      rcases hp2 : buildClauseCirc numIn off len ls gs1 with ⟨gs2, w2⟩
      rw [hp2] at h2; dsimp only at h2 ⊢
      rcases h1.1 with ⟨e1, he1⟩
      rcases h2.1 with ⟨e2, he2⟩
      have hw1_lt : w1 < numIn + gs2.length := by
        rw [he2, List.length_append]; have := h1.2.2.1; omega
      have h3 := pushGate_spec (g := .or w1 w2) h2.2.1 ⟨hw1_lt, h2.2.2.1⟩
      rcases h3.1 with ⟨e3, he3⟩
      refine ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp only [List.append_assoc]⟩,
        h3.2.1, h3.2.2.1, fun r hr => ?_⟩
      rw [h3.2.2.2, Gate.eval, he2, evalGatesEnv_extends _ h1.2.2.1, ← he2,
        h1.2.2.2 r hr, h2.2.2.2 r hr]
      rfl

/-- Helper: `buildClausesCirc` evaluates a CNF clause list on coin slice `(off, len)`. -/
private theorem buildClausesCirc_spec {numIn off len : Nat} (hinv : len = 0 ∨ off + len ≤ numIn)
    (cs : List Clause) {gs : List Gate} (hwf : GatesWF numIn gs) :
    let res := buildClausesCirc numIn off len cs gs
    (∃ ext, res.1 = gs ++ ext) ∧
    GatesWF numIn res.1 ∧
    res.2 < numIn + res.1.length ∧
    (∀ r : Word, r.length = numIn →
      evalGatesEnv (fun i => r.getD i false) res.1 numIn res.2 =
        cs.all (Clause.eval (fun i => ((r.drop off).take len).getD i false))) := by
  induction cs generalizing gs with
  | nil =>
      have hpg := pushGate_spec (g := .const true) hwf trivial
      refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
      simpa [buildClausesCirc, Gate.eval] using hpg.2.2.2 (fun i => r.getD i false)
  | cons c cs ih =>
      simp only [buildClausesCirc]
      have h1 := buildClauseCirc_spec hinv c hwf
      rcases hp1 : buildClauseCirc numIn off len c gs with ⟨gs1, w1⟩
      rw [hp1] at h1; dsimp only at h1 ⊢
      have h2 := ih h1.2.1
      rcases hp2 : buildClausesCirc numIn off len cs gs1 with ⟨gs2, w2⟩
      rw [hp2] at h2; dsimp only at h2 ⊢
      rcases h1.1 with ⟨e1, he1⟩
      rcases h2.1 with ⟨e2, he2⟩
      have hw1_lt : w1 < numIn + gs2.length := by
        rw [he2, List.length_append]; have := h1.2.2.1; omega
      have h3 := pushGate_spec (g := .and w1 w2) h2.2.1 ⟨hw1_lt, h2.2.2.1⟩
      rcases h3.1 with ⟨e3, he3⟩
      refine ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp only [List.append_assoc]⟩,
        h3.2.1, h3.2.2.1, fun r hr => ?_⟩
      rw [h3.2.2.2, Gate.eval, he2, evalGatesEnv_extends _ h1.2.2.1, ← he2,
        h1.2.2.2 r hr, h2.2.2.2 r hr]
      simp

/-- Helper: `buildAllFalseCirc` evaluates `(List.range cnt).all (fun j => !(slice.getD (start+j) false))`. -/
private theorem buildAllFalseCirc_spec {numIn off len : Nat} (hinv : len = 0 ∨ off + len ≤ numIn)
    (start cnt : Nat) {gs : List Gate} (hwf : GatesWF numIn gs) :
    let res := buildAllFalseCirc numIn off len start cnt gs
    (∃ ext, res.1 = gs ++ ext) ∧
    GatesWF numIn res.1 ∧
    res.2 < numIn + res.1.length ∧
    (∀ r : Word, r.length = numIn →
      evalGatesEnv (fun i => r.getD i false) res.1 numIn res.2 =
        (List.range cnt).all (fun j => !(((r.drop off).take len).getD (start + j) false))) := by
  induction cnt generalizing gs with
  | zero =>
      have hpg := pushGate_spec (g := .const true) hwf trivial
      refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
      simpa [buildAllFalseCirc, Gate.eval] using hpg.2.2.2 (fun i => r.getD i false)
  | succ cnt ih =>
      simp only [buildAllFalseCirc]
      set j := start + cnt
      set p1 :=
        if j < len ∧ off + j < numIn then pushGate numIn gs (.input (off + j))
        else pushGate numIn gs (.const false)
      have hp1 : (∃ ext, p1.1 = gs ++ ext) ∧ GatesWF numIn p1.1 ∧ p1.2 < numIn + p1.1.length ∧
          (∀ r : Word, r.length = numIn →
            evalGatesEnv (fun i => r.getD i false) p1.1 numIn p1.2 =
              ((r.drop off).take len).getD j false) := by
        by_cases hc : j < len ∧ off + j < numIn
        · have hpg := pushGate_spec (g := .input (off + j)) hwf ⟨hc.2, by omega⟩
          have hp1_eq : p1 = pushGate numIn gs (.input (off + j)) := by simp [p1, hc]
          rw [hp1_eq]
          refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r hr => ?_⟩
          rw [hpg.2.2.2]
          simp only [Gate.eval, evalGatesEnv_lt _ gs numIn (off + j) hc.2]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hc.1, List.getElem?_drop]
        · have hpg := pushGate_spec (g := .const false) hwf trivial
          have hp1_eq : p1 = pushGate numIn gs (.const false) := by simp [p1, hc]
          rw [hp1_eq]
          refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r hr => ?_⟩
          rw [hpg.2.2.2]
          simp only [Gate.eval]
          have hge : len ≤ j := by
            rcases hinv with rfl | hle
            · omega
            · by_contra hlt; push Not at hlt; exact hc ⟨hlt, by omega⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_take]; omega)]
          rfl
      rcases hp1d : p1 with ⟨gs1, w1⟩
      rw [hp1d] at hp1; dsimp only at hp1 ⊢
      have hnot := pushGate_spec (g := .not w1) hp1.2.1 hp1.2.2.1
      rcases hp2d : pushGate numIn gs1 (.not w1) with ⟨gs2, w2⟩
      rw [hp2d] at hnot; dsimp only at hnot ⊢
      have hrest := ih hnot.2.1
      rcases hp3d : buildAllFalseCirc numIn off len start cnt gs2 with ⟨gs3, w3⟩
      rw [hp3d] at hrest; dsimp only at hrest ⊢
      rcases hp1.1 with ⟨e1, he1⟩
      rcases hnot.1 with ⟨e2, he2⟩
      rcases hrest.1 with ⟨e3, he3⟩
      have hw2_lt : w2 < numIn + gs3.length := by
        rw [he3, List.length_append]; have := hnot.2.2.1; omega
      have hand := pushGate_spec (g := .and w2 w3) hrest.2.1 ⟨hw2_lt, hrest.2.2.1⟩
      rcases hand.1 with ⟨e4, he4⟩
      refine ⟨⟨e1 ++ e2 ++ e3 ++ e4, by
        rw [he4, he3, he2, he1]; simp only [List.append_assoc]⟩,
        hand.2.1, hand.2.2.1, fun r hr => ?_⟩
      rw [hand.2.2.2, Gate.eval, he3, evalGatesEnv_extends _ hnot.2.2.1, ← he3,
        hnot.2.2.2, Gate.eval, hp1.2.2.2 r hr, hrest.2.2.2 r hr,
        List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_comm]

/-- Arithmetic helper for `natOfBits` of a `take (w + 1)` prefix: splits off the MSB at index `w`. -/
private theorem natOfBits_take_succ (bs : Word) (w : Nat) (hw : w < bs.length) :
    natOfBits (bs.take (w + 1)) =
      natOfBits (bs.take w) + (if bs.getD w false then 2 ^ w else 0) := by
  have h1 : bs.take (w + 1) = bs.take w ++ [bs[w]'hw] := List.take_succ_eq_append_getElem hw
  rw [h1, natOfBits_append, List.length_take, Nat.min_eq_left (le_of_lt hw)]
  have hget : bs.getD w false = bs[w]'hw := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]
  rw [hget]
  cases bs[w]'hw <;> simp [natOfBits]

/-- Helper: `buildLtCirc` evaluates `decide (natOfBits ((r.drop off).take w) < bound)` whenever
`off + w ≤ numIn`. -/
private theorem buildLtCirc_spec {numIn off w : Nat} (hw : off + w ≤ numIn)
    (bound : Nat) {gs : List Gate} (hwf : GatesWF numIn gs) :
    let res := buildLtCirc numIn off w bound gs
    (∃ ext, res.1 = gs ++ ext) ∧
    GatesWF numIn res.1 ∧
    res.2 < numIn + res.1.length ∧
    (∀ r : Word, r.length = numIn →
      evalGatesEnv (fun i => r.getD i false) res.1 numIn res.2 =
        decide (natOfBits ((r.drop off).take w) < bound)) := by
  induction w generalizing bound gs with
  | zero =>
      have hpg := pushGate_spec (g := .const (decide (0 < bound))) hwf trivial
      refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
      simpa [buildLtCirc, Gate.eval, natOfBits] using hpg.2.2.2 (fun i => r.getD i false)
  | succ w ih =>
      simp only [buildLtCirc]
      have hbit_lt : off + w < numIn := by omega
      have hpg1 := pushGate_spec (g := .input (off + w)) hwf ⟨hbit_lt, by omega⟩
      have hif : (if off + w < numIn then pushGate numIn gs (.input (off + w))
          else pushGate numIn gs (.const false)) = pushGate numIn gs (.input (off + w)) := by
        simp [hbit_lt]
      rw [hif]
      rcases hp1 : pushGate numIn gs (.input (off + w)) with ⟨gs1, w1⟩
      rw [hp1] at hpg1; dsimp only at hpg1 ⊢
      have hpg2 := pushGate_spec (g := .not w1) hpg1.2.1 hpg1.2.2.1
      rcases hp2 : pushGate numIn gs1 (.not w1) with ⟨gs2, w2⟩
      rw [hp2] at hpg2; dsimp only at hpg2 ⊢
      rcases hpg1.1 with ⟨e1, he1⟩
      rcases hpg2.1 with ⟨e2, he2⟩
      by_cases hpow : 2 ^ w ≤ bound
      · simp only [hpow, ↓reduceIte]
        have hsub := ih (by omega) (bound - 2 ^ w) hpg2.2.1
        rcases hp3 : buildLtCirc numIn off w (bound - 2 ^ w) gs2 with ⟨gs3, w3⟩
        rw [hp3] at hsub; dsimp only at hsub ⊢
        rcases hsub.1 with ⟨e3, he3⟩
        have hw2_lt : w2 < numIn + gs3.length := by
          rw [he3, List.length_append]; have := hpg2.2.2.1; omega
        have hor := pushGate_spec (g := .or w2 w3) hsub.2.1 ⟨hw2_lt, hsub.2.2.1⟩
        rcases hor.1 with ⟨e4, he4⟩
        refine ⟨⟨e1 ++ e2 ++ e3 ++ e4, by
          rw [he4, he3, he2, he1]; simp only [List.append_assoc]⟩,
          hor.2.1, hor.2.2.1, fun r hr => ?_⟩
        rw [hor.2.2.2, Gate.eval, he3, evalGatesEnv_extends _ hpg2.2.2.1, ← he3,
          hpg2.2.2.2, Gate.eval, hpg1.2.2.2, Gate.eval,
          evalGatesEnv_lt _ gs numIn (off + w) hbit_lt, hsub.2.2.2 r hr]
        have hdrop_len : w < (r.drop off).length := by rw [List.length_drop, hr]; omega
        rw [natOfBits_take_succ (r.drop off) w hdrop_len]
        have hget : (r.drop off).getD w false = r.getD (off + w) false := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [hget]
        have hlt_low : natOfBits ((r.drop off).take w) < 2 ^ w := by
          have h1 := natOfBits_lt_two_pow ((r.drop off).take w)
          rw [List.length_take, Nat.min_eq_left (le_of_lt hdrop_len)] at h1
          exact h1
        cases r.getD (off + w) false
        · simp [show natOfBits ((r.drop off).take w) < bound by omega]
        · simp only [Bool.not_true, Bool.false_or, ite_true, decide_eq_decide]; omega
      · simp only [hpow, ↓reduceIte]
        have hsub := ih (by omega) bound hpg2.2.1
        rcases hp3 : buildLtCirc numIn off w bound gs2 with ⟨gs3, w3⟩
        rw [hp3] at hsub; dsimp only at hsub ⊢
        rcases hsub.1 with ⟨e3, he3⟩
        have hw2_lt : w2 < numIn + gs3.length := by
          rw [he3, List.length_append]; have := hpg2.2.2.1; omega
        have hand := pushGate_spec (g := .and w2 w3) hsub.2.1 ⟨hw2_lt, hsub.2.2.1⟩
        rcases hand.1 with ⟨e4, he4⟩
        refine ⟨⟨e1 ++ e2 ++ e3 ++ e4, by
          rw [he4, he3, he2, he1]; simp only [List.append_assoc]⟩,
          hand.2.1, hand.2.2.1, fun r hr => ?_⟩
        rw [hand.2.2.2, Gate.eval, he3, evalGatesEnv_extends _ hpg2.2.2.1, ← he3,
          hpg2.2.2.2, Gate.eval, hpg1.2.2.2, Gate.eval,
          evalGatesEnv_lt _ gs numIn (off + w) hbit_lt, hsub.2.2.2 r hr]
        have hdrop_len : w < (r.drop off).length := by rw [List.length_drop, hr]; omega
        rw [natOfBits_take_succ (r.drop off) w hdrop_len]
        have hget : (r.drop off).getD w false = r.getD (off + w) false := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [hget]
        cases r.getD (off + w) false
        · simp
        · simp only [Bool.not_true, Bool.false_and, ite_true]
          symm; rw [decide_eq_false_iff_not]; omega

/-- Helper: `buildThreshInit` builds `[true, false, ..., false]` of length `thresh + 1`. -/
private theorem buildThreshInit_spec (numIn thresh : Nat) {gs : List Gate}
    (hwf : GatesWF numIn gs) :
    let res := buildThreshInit numIn gs thresh
    (∃ ext, res.1 = gs ++ ext) ∧
    GatesWF numIn res.1 ∧
    res.2.length = thresh + 1 ∧
    (∀ j ≤ thresh, res.2.getD j 0 < numIn + res.1.length) ∧
    (∀ (env : Nat → Bool) (j : Nat), j ≤ thresh →
      evalGatesEnv env res.1 numIn (res.2.getD j 0) = decide (j = 0)) := by
  induction thresh generalizing gs with
  | zero =>
      simp only [buildThreshInit]
      have hpg := pushGate_spec (g := .const true) hwf trivial
      rcases hp : pushGate numIn gs (.const true) with ⟨gs1, tW⟩
      rw [hp] at hpg; dsimp only at hpg ⊢
      refine ⟨hpg.1, hpg.2.1, rfl, fun j hj => ?_, fun env j hj => ?_⟩
      · have : j = 0 := by omega
        subst this; exact hpg.2.2.1
      · have : j = 0 := by omega
        subst this; simpa [Gate.eval] using hpg.2.2.2 env
  | succ k ih =>
      simp only [buildThreshInit]
      have hlo := ih hwf
      rcases hp1 : buildThreshInit numIn gs k with ⟨gs1, rowLo⟩
      rw [hp1] at hlo; dsimp only at hlo ⊢
      have hpg := pushGate_spec (g := .const false) hlo.2.1 trivial
      rcases hp2 : pushGate numIn gs1 (.const false) with ⟨gs2, fW⟩
      rw [hp2] at hpg; dsimp only at hpg ⊢
      rcases hlo.1 with ⟨e1, he1⟩
      rcases hpg.1 with ⟨e2, he2⟩
      refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hpg.2.1,
        by simp [hlo.2.2.1], fun j hj => ?_, fun env j hj => ?_⟩
      · by_cases hjk : j ≤ k
        · have hget : (rowLo ++ [fW]).getD j 0 = rowLo.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          rw [hget, he2, List.length_append]
          have := hlo.2.2.2.1 j hjk; omega
        · have heq : j = k + 1 := by omega
          subst heq
          have hget : (rowLo ++ [fW]).getD (k + 1) 0 = fW := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              hlo.2.2.1, Nat.sub_self]; rfl
          rw [hget]; exact hpg.2.2.1
      · by_cases hjk : j ≤ k
        · have hget : (rowLo ++ [fW]).getD j 0 = rowLo.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          rw [hget, he2, evalGatesEnv_extends _ (hlo.2.2.2.1 j hjk)]
          exact hlo.2.2.2.2 env j hjk
        · have heq : j = k + 1 := by omega
          subst heq
          have hget : (rowLo ++ [fW]).getD (k + 1) 0 = fW := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              hlo.2.2.1, Nat.sub_self]; rfl
          rw [hget, hpg.2.2.2]; simp [Gate.eval]

/-- Helper: `buildThreshStep` advances the DP threshold row by incorporating wire `w`. -/
private theorem buildThreshStep_spec (numIn w : Nat) (prev : List Nat) (thresh : Nat)
    {gs : List Gate} (hwf : GatesWF numIn gs) (hw : w < numIn + gs.length)
    (hprev : ∀ j ≤ thresh, prev.getD j 0 < numIn + gs.length) :
    let res := buildThreshStep numIn w prev gs thresh
    (∃ ext, res.1 = gs ++ ext) ∧
    GatesWF numIn res.1 ∧
    res.2.length = thresh + 1 ∧
    (∀ j ≤ thresh, res.2.getD j 0 < numIn + res.1.length) ∧
    (∀ (env : Nat → Bool) (j : Nat), j ≤ thresh →
      evalGatesEnv env res.1 numIn (res.2.getD j 0) =
        if j = 0 then true
        else (evalGatesEnv env gs numIn w && evalGatesEnv env gs numIn (prev.getD (j - 1) 0)) ||
          evalGatesEnv env gs numIn (prev.getD j 0)) := by
  induction thresh generalizing gs with
  | zero =>
      simp only [buildThreshStep]
      have hpg := pushGate_spec (g := .const true) hwf trivial
      rcases hp : pushGate numIn gs (.const true) with ⟨gs1, tW⟩
      rw [hp] at hpg; dsimp only at hpg ⊢
      refine ⟨hpg.1, hpg.2.1, rfl, fun j hj => ?_, fun env j hj => ?_⟩
      · have : j = 0 := by omega
        subst this; exact hpg.2.2.1
      · have : j = 0 := by omega
        subst this; simpa [Gate.eval] using hpg.2.2.2 env
  | succ k ih =>
      simp only [buildThreshStep]
      have hlo := ih hwf hw (fun j hj => hprev j (by omega))
      rcases hp1 : buildThreshStep numIn w prev gs k with ⟨gs1, rowLo⟩
      rw [hp1] at hlo; dsimp only at hlo ⊢
      rcases hlo.1 with ⟨e1, he1⟩
      have hw_p1 : w < numIn + gs1.length := by rw [he1, List.length_append]; omega
      have hpk_p1 : prev.getD k 0 < numIn + gs1.length := by
        rw [he1, List.length_append]; have := hprev k (by omega); omega
      have hpk1_p1 : prev.getD (k + 1) 0 < numIn + gs1.length := by
        rw [he1, List.length_append]; have := hprev (k + 1) (le_refl _); omega
      have hand := pushGate_spec (g := .and w (prev.getD k 0)) hlo.2.1 ⟨hw_p1, hpk_p1⟩
      rcases hp2 : pushGate numIn gs1 (.and w (prev.getD k 0)) with ⟨gs2, andW⟩
      rw [hp2] at hand; dsimp only at hand ⊢
      rcases hand.1 with ⟨e2, he2⟩
      have hpk1_p2 : prev.getD (k + 1) 0 < numIn + gs2.length := by
        rw [he2, List.length_append]; omega
      have hor := pushGate_spec (g := .or andW (prev.getD (k + 1) 0)) hand.2.1
        ⟨hand.2.2.1, hpk1_p2⟩
      rcases hp3 : pushGate numIn gs2 (.or andW (prev.getD (k + 1) 0)) with ⟨gs3, orW⟩
      rw [hp3] at hor; dsimp only at hor ⊢
      rcases hor.1 with ⟨e3, he3⟩
      refine ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp only [List.append_assoc]⟩,
        hor.2.1, by simp [hlo.2.2.1], fun j hj => ?_, fun env j hj => ?_⟩
      · by_cases hjk : j ≤ k
        · have hget : (rowLo ++ [orW]).getD j 0 = rowLo.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          rw [hget, he3, he2, List.length_append, List.length_append]
          have := hlo.2.2.2.1 j hjk; omega
        · have heq : j = k + 1 := by omega
          subst heq
          have hget : (rowLo ++ [orW]).getD (k + 1) 0 = orW := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              hlo.2.2.1, Nat.sub_self]; rfl
          rw [hget]; exact hor.2.2.1
      · by_cases hjk : j ≤ k
        · have hget : (rowLo ++ [orW]).getD j 0 = rowLo.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          have hrow_gs2 : rowLo.getD j 0 < numIn + gs2.length := by
            rw [he2, List.length_append]
            have := hlo.2.2.2.1 j hjk; omega
          rw [hget, he3, evalGatesEnv_extends _ hrow_gs2,
            he2, evalGatesEnv_extends _ (hlo.2.2.2.1 j hjk)]
          exact hlo.2.2.2.2 env j hjk
        · have heq : j = k + 1 := by omega
          subst heq
          have hget : (rowLo ++ [orW]).getD (k + 1) 0 = orW := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              hlo.2.2.1, Nat.sub_self]; rfl
          rw [hget, hor.2.2.2, Gate.eval, hand.2.2.2, Gate.eval,
            he2, evalGatesEnv_extends _ hpk1_p1,
            he1, evalGatesEnv_extends _ hw,
            evalGatesEnv_extends _ (hprev k (by omega)),
            evalGatesEnv_extends _ (hprev (k + 1) (le_refl _))]
          simp

/-- Helper: `buildAtLeastCirc` evaluates `decide (thresh ≤ count of true wires in ws)`. -/
private theorem buildAtLeastCirc_spec (numIn thresh : Nat) (ws : List Nat) {gs : List Gate}
    (hwf : GatesWF numIn gs) (hws : ∀ w ∈ ws, w < numIn + gs.length) :
    let res := buildAtLeastCirc numIn thresh ws gs
    (∃ ext, res.1 = gs ++ ext) ∧
    GatesWF numIn res.1 ∧
    res.2 < numIn + res.1.length ∧
    (∀ env : Nat → Bool,
      evalGatesEnv env res.1 numIn res.2 =
        decide (thresh ≤ (ws.filter (fun w => evalGatesEnv env gs numIn w)).length)) := by
  unfold buildAtLeastCirc
  have hinit := buildThreshInit_spec numIn thresh hwf
  rcases hinit_d : buildThreshInit numIn gs thresh with ⟨gs0, row0⟩
  rw [hinit_d] at hinit; dsimp only at hinit ⊢
  -- Induct over `ws` maintaining the full DP row invariant for all `j ≤ thresh`.
  have hfold : ∀ (ls : List Nat) (cur : List Gate × List Nat),
      (∃ ext, cur.1 = gs ++ ext) →
      GatesWF numIn cur.1 →
      (∀ j ≤ thresh, cur.2.getD j 0 < numIn + cur.1.length) →
      (∀ w ∈ ls, w < numIn + gs.length) →
      ∀ (prevCnt : (Nat → Bool) → Nat),
      (∀ (env : Nat → Bool) (j : Nat), j ≤ thresh →
        evalGatesEnv env cur.1 numIn (cur.2.getD j 0) = decide (j ≤ prevCnt env)) →
      let fin := ls.foldl (fun (a : List Gate × List Nat) w =>
        buildThreshStep numIn w a.2 a.1 thresh) cur
      (∃ ext, fin.1 = gs ++ ext) ∧
      GatesWF numIn fin.1 ∧
      (∀ j ≤ thresh, fin.2.getD j 0 < numIn + fin.1.length) ∧
      (∀ (env : Nat → Bool) (j : Nat), j ≤ thresh →
        evalGatesEnv env fin.1 numIn (fin.2.getD j 0) =
          decide (j ≤ prevCnt env + (ls.filter (fun w => evalGatesEnv env gs numIn w)).length)) := by
    intro ls
    induction ls with
    | nil =>
        intro cur hext hwfC hrow _ prevCnt hinv
        refine ⟨hext, hwfC, hrow, fun env j hj => by simpa using hinv env j hj⟩
    | cons w rest ih =>
        intro cur hext hwfC hrow hls prevCnt hinv
        rcases hext with ⟨eC, heC⟩
        have hw_gs : w < numIn + gs.length := hls w (List.mem_cons_self ..)
        have hw_cur : w < numIn + cur.1.length := by rw [heC, List.length_append]; omega
        have hstep := buildThreshStep_spec numIn w cur.2 thresh hwfC hw_cur hrow
        set nxt := buildThreshStep numIn w cur.2 cur.1 thresh
        rcases hstep.1 with ⟨eS, heS⟩
        have hres := ih nxt
          ⟨eC ++ eS, by rw [heS, heC, List.append_assoc]⟩
          hstep.2.1 hstep.2.2.2.1
          (fun u hu => hls u (List.mem_cons_of_mem _ hu))
          (fun env => prevCnt env + if evalGatesEnv env gs numIn w then 1 else 0)
          (fun env j hj => by
            rw [hstep.2.2.2.2 env j hj, heC, evalGatesEnv_extends _ hw_gs, ← heC]
            by_cases hj0 : j = 0
            · subst hj0; simp
            · simp only [hj0, ↓reduceIte]
              rw [hinv env (j - 1) (by omega), hinv env j hj]
              cases evalGatesEnv env gs numIn w <;>
                simp only [Bool.true_and, Bool.false_and, Bool.false_or, ite_true]
              · rfl
              · by_cases h1 : j - 1 ≤ prevCnt env <;> by_cases h2 : j ≤ prevCnt env <;>
                  simp [h1, h2] <;> omega)
        refine ⟨hres.1, hres.2.1, hres.2.2.1, fun env j hj => ?_⟩
        have hr := hres.2.2.2 env j hj
        have hfilt : (List.filter (fun u => evalGatesEnv env gs numIn u) (w :: rest)).length =
            (if evalGatesEnv env gs numIn w then 1 else 0) +
              (rest.filter (fun u => evalGatesEnv env gs numIn u)).length := by
          cases hb : evalGatesEnv env gs numIn w <;> simp [hb]; omega
        rw [hfilt, ← Nat.add_assoc]
        exact hr
  have hfin := hfold ws (gs0, row0) hinit.1 hinit.2.1 hinit.2.2.2.1 hws (fun _ => 0)
    (fun env j hj => by rw [hinit.2.2.2.2 env j hj]; simp)
  rcases hfin_d : ws.foldl (fun (acc : List Gate × List Nat) w =>
      buildThreshStep numIn w acc.2 acc.1 thresh) (gs0, row0) with ⟨gsFin, rowFin⟩
  rw [hfin_d] at hfin; dsimp only at hfin ⊢
  exact ⟨hfin.1, hfin.2.1, hfin.2.2.1 thresh (le_refl _),
    fun env => by simpa using hfin.2.2.2 env thresh (le_refl _)⟩

/-- **Exact DAG Compilation Correctness for `compileToGates`:**
Every `WordProg` compiles into a well-formed DAG gate list extending `gs` whose output wire
evaluates identically to `p.eval x ((r.drop off).take len)` for every `numIn`-bit coin word `r`. -/
theorem compileToGates_spec (p : WordProg) (x : Word) (numIn off len : Nat)
    (hinv : len = 0 ∨ off + len ≤ numIn) (gs : List Gate) (hwf : GatesWF numIn gs) :
    let res := compileToGates p x numIn off len gs
    (∃ ext, res.1 = gs ++ ext) ∧
    GatesWF numIn res.1 ∧
    res.2 < numIn + res.1.length ∧
    (∀ r : Word, r.length = numIn →
      evalGatesEnv (fun i => r.getD i false) res.1 numIn res.2 =
        p.eval x ((r.drop off).take len)) := by
  cases p with
  | const b =>
      simp only [compileToGates, WordProg.eval]
      have hpg := pushGate_spec (g := .const b) hwf trivial
      refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
      simpa [Gate.eval] using hpg.2.2.2 (fun i => r.getD i false)
  | inBit i =>
      simp only [compileToGates, WordProg.eval]
      have hpg := pushGate_spec (g := .const (x.getD i false)) hwf trivial
      refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
      simpa [Gate.eval] using hpg.2.2.2 (fun k => r.getD k false)
  | coinBit j =>
      simp only [compileToGates, WordProg.eval]
      by_cases hc : j < len ∧ off + j < numIn
      · simp only [hc, and_self, ↓reduceIte]
        have hpg := pushGate_spec (g := .input (off + j)) hwf ⟨hc.2, by omega⟩
        refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
        rw [hpg.2.2.2, Gate.eval, evalGatesEnv_lt _ gs numIn (off + j) hc.2]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hc.1, List.getElem?_drop]
      · simp only [hc, ↓reduceIte]
        have hpg := pushGate_spec (g := .const false) hwf trivial
        refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
        rw [hpg.2.2.2, Gate.eval]
        have hge : len ≤ j := by
          rcases hinv with rfl | hle
          · omega
          · by_contra hlt; push Not at hlt; exact hc ⟨hlt, by omega⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_take]; omega)]
        rfl
  | inLenLe k =>
      simp only [compileToGates, WordProg.eval]
      have hpg := pushGate_spec (g := .const (decide (x.length ≤ k))) hwf trivial
      refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
      simpa [Gate.eval] using hpg.2.2.2 (fun i => r.getD i false)
  | eqInput w =>
      simp only [compileToGates, WordProg.eval]
      have hpg := pushGate_spec (g := .const (decide (x = w))) hwf trivial
      refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
      simpa [Gate.eval] using hpg.2.2.2 (fun i => r.getD i false)
  | dfaInput init stepF stepT accept =>
      simp only [compileToGates, WordProg.eval]
      have hpg := pushGate_spec (g := .const (runDFATable stepF stepT accept init x)) hwf trivial
      refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
      simpa [Gate.eval] using hpg.2.2.2 (fun i => r.getD i false)
  | not q =>
      simp only [compileToGates, WordProg.eval]
      have h1 := compileToGates_spec q x numIn off len hinv gs hwf
      rcases hp1 : compileToGates q x numIn off len gs with ⟨gs1, w1⟩
      rw [hp1] at h1; dsimp only at h1 ⊢
      have h2 := pushGate_spec (g := .not w1) h1.2.1 h1.2.2.1
      rcases h1.1 with ⟨e1, he1⟩
      rcases h2.1 with ⟨e2, he2⟩
      refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, h2.2.1, h2.2.2.1, fun r hr => ?_⟩
      rw [h2.2.2.2, Gate.eval, h1.2.2.2 r hr]
  | and q₁ q₂ =>
      simp only [compileToGates, WordProg.eval]
      have h1 := compileToGates_spec q₁ x numIn off len hinv gs hwf
      rcases hp1 : compileToGates q₁ x numIn off len gs with ⟨gs1, w1⟩
      rw [hp1] at h1; dsimp only at h1 ⊢
      have h2 := compileToGates_spec q₂ x numIn off len hinv gs1 h1.2.1
      rcases hp2 : compileToGates q₂ x numIn off len gs1 with ⟨gs2, w2⟩
      rw [hp2] at h2; dsimp only at h2 ⊢
      rcases h1.1 with ⟨e1, he1⟩
      rcases h2.1 with ⟨e2, he2⟩
      have hw1 : w1 < numIn + gs2.length := by
        rw [he2, List.length_append]; have := h1.2.2.1; omega
      have h3 := pushGate_spec (g := .and w1 w2) h2.2.1 ⟨hw1, h2.2.2.1⟩
      rcases h3.1 with ⟨e3, he3⟩
      refine ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp only [List.append_assoc]⟩,
        h3.2.1, h3.2.2.1, fun r hr => ?_⟩
      rw [h3.2.2.2, Gate.eval, he2, evalGatesEnv_extends _ h1.2.2.1, ← he2,
        h1.2.2.2 r hr, h2.2.2.2 r hr]
  | or q₁ q₂ =>
      simp only [compileToGates, WordProg.eval]
      have h1 := compileToGates_spec q₁ x numIn off len hinv gs hwf
      rcases hp1 : compileToGates q₁ x numIn off len gs with ⟨gs1, w1⟩
      rw [hp1] at h1; dsimp only at h1 ⊢
      have h2 := compileToGates_spec q₂ x numIn off len hinv gs1 h1.2.1
      rcases hp2 : compileToGates q₂ x numIn off len gs1 with ⟨gs2, w2⟩
      rw [hp2] at h2; dsimp only at h2 ⊢
      rcases h1.1 with ⟨e1, he1⟩
      rcases h2.1 with ⟨e2, he2⟩
      have hw1 : w1 < numIn + gs2.length := by
        rw [he2, List.length_append]; have := h1.2.2.1; omega
      have h3 := pushGate_spec (g := .or w1 w2) h2.2.1 ⟨hw1, h2.2.2.1⟩
      rcases h3.1 with ⟨e3, he3⟩
      refine ⟨⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp only [List.append_assoc]⟩,
        h3.2.1, h3.2.2.1, fun r hr => ?_⟩
      rw [h3.2.2.2, Gate.eval, he2, evalGatesEnv_extends _ h1.2.2.1, ← he2,
        h1.2.2.2 r hr, h2.2.2.2 r hr]
  | ite c t e =>
      simp only [compileToGates, WordProg.eval]
      have hc := compileToGates_spec c x numIn off len hinv gs hwf
      rcases hpc : compileToGates c x numIn off len gs with ⟨gsc, wc⟩
      rw [hpc] at hc; dsimp only at hc ⊢
      have ht := compileToGates_spec t x numIn off len hinv gsc hc.2.1
      rcases hpt : compileToGates t x numIn off len gsc with ⟨gst, wt⟩
      rw [hpt] at ht; dsimp only at ht ⊢
      have he := compileToGates_spec e x numIn off len hinv gst ht.2.1
      rcases hpe : compileToGates e x numIn off len gst with ⟨gse, we⟩
      rw [hpe] at he; dsimp only at he ⊢
      rcases hc.1 with ⟨ec, hec⟩
      rcases ht.1 with ⟨et, het⟩
      rcases he.1 with ⟨ee, hee⟩
      have hwc_pe : wc < numIn + gse.length := by
        rw [hee, het, List.length_append, List.length_append]; have := hc.2.2.1; omega
      have hwt_pe : wt < numIn + gse.length := by
        rw [hee, List.length_append]; have := ht.2.2.1; omega
      have h4 := pushGate_spec (g := .not wc) he.2.1 hwc_pe
      rcases hp4 : pushGate numIn gse (.not wc) with ⟨gs4, w4⟩
      rw [hp4] at h4; dsimp only at h4 ⊢
      rcases h4.1 with ⟨e4, he4⟩
      have hwc_p4 : wc < numIn + gs4.length := by rw [he4, List.length_append]; omega
      have hwt_p4 : wt < numIn + gs4.length := by rw [he4, List.length_append]; omega
      have hwe_p4 : we < numIn + gs4.length := by
        rw [he4, List.length_append]; have := he.2.2.1; omega
      have h5 := pushGate_spec (g := .and wc wt) h4.2.1 ⟨hwc_p4, hwt_p4⟩
      rcases hp5 : pushGate numIn gs4 (.and wc wt) with ⟨gs5, w5⟩
      rw [hp5] at h5; dsimp only at h5 ⊢
      rcases h5.1 with ⟨e5, he5⟩
      have hw4_p5 : w4 < numIn + gs5.length := by
        rw [he5, List.length_append]; have := h4.2.2.1; omega
      have hwe_p5 : we < numIn + gs5.length := by rw [he5, List.length_append]; omega
      have h6 := pushGate_spec (g := .and w4 we) h5.2.1 ⟨hw4_p5, hwe_p5⟩
      rcases hp6 : pushGate numIn gs5 (.and w4 we) with ⟨gs6, w6⟩
      rw [hp6] at h6; dsimp only at h6 ⊢
      rcases h6.1 with ⟨e6, he6⟩
      have hw5_p6 : w5 < numIn + gs6.length := by
        rw [he6, List.length_append]; have := h5.2.2.1; omega
      have h7 := pushGate_spec (g := .or w5 w6) h6.2.1 ⟨hw5_p6, h6.2.2.1⟩
      rcases h7.1 with ⟨e7, he7⟩
      refine ⟨⟨ec ++ et ++ ee ++ e4 ++ e5 ++ e6 ++ e7, by
        rw [he7, he6, he5, he4, hee, het, hec]; simp only [List.append_assoc]⟩,
        h7.2.1, h7.2.2.1, fun r hr => ?_⟩
      rw [h7.2.2.2, Gate.eval, he6, evalGatesEnv_extends _ h5.2.2.1, ← he6,
        h6.2.2.2, Gate.eval, h5.2.2.2, Gate.eval,
        he5, evalGatesEnv_extends _ h4.2.2.1, evalGatesEnv_extends _ hwe_p4,
        h4.2.2.2, Gate.eval, he4, evalGatesEnv_extends _ hwc_pe, evalGatesEnv_extends _ hwt_pe,
        evalGatesEnv_extends _ he.2.2.1,
        hee, evalGatesEnv_extends _ ht.2.2.1,
        evalGatesEnv_extends _ (by rw [het, List.length_append]; have := hc.2.2.1; omega),
        het, evalGatesEnv_extends _ hc.2.2.1, ← het, ← hee,
        hc.2.2.2 r hr, ht.2.2.2 r hr, he.2.2.2 r hr]
      cases c.eval x ((r.drop off).take len) <;> simp
  | shiftCoinsPoly offPoly q =>
      simp only [compileToGates, WordProg.eval]
      set d := offPoly.eval x.length
      have hinv' : len - d = 0 ∨ (off + d) + (len - d) ≤ numIn := by
        rcases hinv with rfl | hle
        · left; omega
        · by_cases hd : d ≤ len
          · right; omega
          · left; omega
      have hq := compileToGates_spec q x numIn (off + d) (len - d) hinv' gs hwf
      refine ⟨hq.1, hq.2.1, hq.2.2.1, fun r hr => ?_⟩
      rw [hq.2.2.2 r hr]
      have hslice : ((r.drop off).take len).drop d = (r.drop (off + d)).take (len - d) := by
        rw [List.drop_take, List.drop_drop, Nat.add_comm]
      rw [hslice]
  | takeCoinsPoly kPoly q =>
      simp only [compileToGates, WordProg.eval]
      set k := kPoly.eval x.length
      have hinv' : min k len = 0 ∨ off + min k len ≤ numIn := by
        rcases hinv with rfl | hle
        · left; simp
        · right; omega
      have hq := compileToGates_spec q x numIn off (min k len) hinv' gs hwf
      refine ⟨hq.1, hq.2.1, hq.2.2.1, fun r hr => ?_⟩
      rw [hq.2.2.2 r hr, List.take_take]
  | coinAllFalse start lenPoly =>
      simpa [compileToGates, WordProg.eval] using
        buildAllFalseCirc_spec hinv start (lenPoly.eval x.length) hwf
  | cnfEval =>
      simp only [compileToGates, WordProg.eval]
      cases hdec : decodeCNF x with
      | none =>
          have hpg := pushGate_spec (g := .const false) hwf trivial
          refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
          simpa [Gate.eval] using hpg.2.2.2 (fun i => r.getD i false)
      | some φ =>
          by_cases hle : φ.numVars ≤ len
          · simp only [hle, ↓reduceIte]
            have hcl := buildClausesCirc_spec hinv φ.clauses hwf
            refine ⟨hcl.1, hcl.2.1, hcl.2.2.1, fun r hr => ?_⟩
            have hlen_s : ((r.drop off).take len).length = len := by
              rcases hinv with rfl | hbound
              · simp
              · rw [List.length_take, List.length_drop, hr]; omega
            rw [hcl.2.2.2 r hr, hlen_s]; simp [hle]; rfl
          · simp only [hle, ↓reduceIte]
            have hpg := pushGate_spec (g := .const false) hwf trivial
            refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r hr => ?_⟩
            have hlen_s : ((r.drop off).take len).length = len := by
              rcases hinv with rfl | hbound
              · simp
              · rw [List.length_take, List.length_drop, hr]; omega
            rw [hpg.2.2.2, Gate.eval, hlen_s]; simp [hle]
  | thresholdEval =>
      simp only [compileToGates, WordProg.eval]
      cases hdec : decodeThreshold x with
      | none =>
          have hpg := pushGate_spec (g := .const false) hwf trivial
          refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r _ => ?_⟩
          simpa [Gate.eval] using hpg.2.2.2 (fun i => r.getD i false)
      | some p =>
          rcases p with ⟨φ, k⟩
          obtain ⟨hwfφ, _⟩ := decodeThreshold_sound hdec
          by_cases hcond : φ.numVars + 1 ≤ len ∧ k < 2 ^ φ.numVars
          · simp only [hcond, and_self, ↓reduceIte]
            have hbound : off + len ≤ numIn := by
              rcases hinv with rfl | hle
              · omega
              · exact hle
            have hoff_lt : off < numIn := by omega
            have hlen_pos : 0 < len := by omega
            have h1 := pushGate_spec (g := .input off) hwf ⟨hoff_lt, by omega⟩
            have hif1 : (if 0 < len ∧ off < numIn then pushGate numIn gs (.input off)
                else pushGate numIn gs (.const false)) = pushGate numIn gs (.input off) := by
              simp [hlen_pos, hoff_lt]
            rw [hif1]
            rcases hp1 : pushGate numIn gs (.input off) with ⟨gs1, wb⟩
            rw [hp1] at h1; dsimp only at h1 ⊢
            have h2 := buildLtCirc_spec (off := off + 1) (w := φ.numVars) (by omega)
              (2 ^ φ.numVars - k) h1.2.1
            rcases hp2 : buildLtCirc numIn (off + 1) φ.numVars (2 ^ φ.numVars - k) gs1 with ⟨gs2, wlt⟩
            rw [hp2] at h2; dsimp only at h2 ⊢
            have h3 := buildClausesCirc_spec (off := off + 1) (len := len - 1)
              (Or.inr (by omega)) φ.clauses h2.2.1
            rcases hp3 : buildClausesCirc numIn (off + 1) (len - 1) φ.clauses gs2 with ⟨gs3, wcnf⟩
            rw [hp3] at h3; dsimp only at h3 ⊢
            rcases h1.1 with ⟨e1, he1⟩
            rcases h2.1 with ⟨e2, he2⟩
            rcases h3.1 with ⟨e3, he3⟩
            have hw1_p3 : wb < numIn + gs3.length := by
              rw [he3, he2, List.length_append, List.length_append]; have := h1.2.2.1; omega
            have hw2_p3 : wlt < numIn + gs3.length := by
              rw [he3, List.length_append]; have := h2.2.2.1; omega
            have h4 := pushGate_spec (g := .not wb) h3.2.1 hw1_p3
            rcases hp4 : pushGate numIn gs3 (.not wb) with ⟨gs4, wnb⟩
            rw [hp4] at h4; dsimp only at h4 ⊢
            rcases h4.1 with ⟨e4, he4⟩
            have hw1_p4 : wb < numIn + gs4.length := by rw [he4, List.length_append]; omega
            have hw2_p4 : wlt < numIn + gs4.length := by rw [he4, List.length_append]; omega
            have hw3_p4 : wcnf < numIn + gs4.length := by
              rw [he4, List.length_append]; have := h3.2.2.1; omega
            have h5 := pushGate_spec (g := .and wb wlt) h4.2.1 ⟨hw1_p4, hw2_p4⟩
            rcases hp5 : pushGate numIn gs4 (.and wb wlt) with ⟨gs5, wt⟩
            rw [hp5] at h5; dsimp only at h5 ⊢
            rcases h5.1 with ⟨e5, he5⟩
            have hw4_p5 : wnb < numIn + gs5.length := by
              rw [he5, List.length_append]; have := h4.2.2.1; omega
            have hw3_p5 : wcnf < numIn + gs5.length := by rw [he5, List.length_append]; omega
            have h6 := pushGate_spec (g := .and wnb wcnf) h5.2.1 ⟨hw4_p5, hw3_p5⟩
            rcases hp6 : pushGate numIn gs5 (.and wnb wcnf) with ⟨gs6, wf⟩
            rw [hp6] at h6; dsimp only at h6 ⊢
            rcases h6.1 with ⟨e6, he6⟩
            have hw5_p6 : wt < numIn + gs6.length := by
              rw [he6, List.length_append]; have := h5.2.2.1; omega
            have h7 := pushGate_spec (g := .or wt wf) h6.2.1 ⟨hw5_p6, h6.2.2.1⟩
            rcases h7.1 with ⟨e7, he7⟩
            refine ⟨⟨e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7, by
              rw [he7, he6, he5, he4, he3, he2, he1]; simp only [List.append_assoc]⟩,
              h7.2.1, h7.2.2.1, fun r hr => ?_⟩
            rw [h7.2.2.2, Gate.eval, he6, evalGatesEnv_extends _ h5.2.2.1, ← he6,
              h6.2.2.2, Gate.eval, h5.2.2.2, Gate.eval,
              he5, evalGatesEnv_extends _ h4.2.2.1, evalGatesEnv_extends _ hw3_p4,
              h4.2.2.2, Gate.eval, he4, evalGatesEnv_extends _ hw1_p3, evalGatesEnv_extends _ hw2_p3,
              evalGatesEnv_extends _ h3.2.2.1,
              he3, evalGatesEnv_extends _ h2.2.2.1,
              evalGatesEnv_extends _ (by rw [he2, List.length_append]; have := h1.2.2.1; omega),
              he2, evalGatesEnv_extends _ h1.2.2.1, ← he2, ← he3,
              h1.2.2.2, Gate.eval, evalGatesEnv_lt _ gs numIn off hoff_lt,
              h2.2.2.2 r hr, h3.2.2.2 r hr]
            have hlen_s : ((r.drop off).take len).length = len := by
              rw [List.length_take, List.length_drop, hr]; omega
            simp only [hlen_s, hcond, and_self, ↓reduceIte]
            have hbit0 : ((r.drop off).take len).getD 0 false = r.getD off false := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_take_of_lt hlen_pos, List.getElem?_drop, Nat.add_zero]
            have hdrop1 : (((r.drop off).take len).drop 1).take φ.numVars =
                (r.drop (off + 1)).take φ.numVars := by
              rw [List.drop_take, List.drop_drop, Nat.add_comm, List.take_take,
                Nat.min_eq_left (by omega)]
            have hcnf_eq : φ.clauses.all
                (Clause.eval fun i => ((r.drop (off + 1)).take (len - 1)).getD i false) =
                φ.eval (fun i => ((r.drop off).take len).getD (1 + i) false) := by
              change φ.eval (fun i => ((r.drop (off + 1)).take (len - 1)).getD i false) = _
              apply CNFFormula.eval_congr hwfφ
              intro i hi
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
                List.getElem?_drop, List.getElem?_drop, Nat.add_assoc]
            rw [hbit0, hdrop1, hcnf_eq]
            cases r.getD off false <;> simp
          · simp only [hcond, ↓reduceIte]
            have hpg := pushGate_spec (g := .const false) hwf trivial
            refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, fun r hr => ?_⟩
            have hlen_s : ((r.drop off).take len).length = len := by
              rcases hinv with rfl | hbound
              · simp
              · rw [List.length_take, List.length_drop, hr]; omega
            rw [hpg.2.2.2, Gate.eval, hlen_s]; simp only [hcond, ↓reduceIte]
  | orRepeat tPoly rPoly q =>
      simp only [compileToGates, WordProg.eval]
      set t := tPoly.eval x.length
      set b := rPoly.eval x.length
      have h0 := pushGate_spec (g := .const false) hwf trivial
      rcases hp0 : pushGate numIn gs (.const false) with ⟨gs0, acc0⟩
      rw [hp0] at h0; dsimp only at h0 ⊢
      let step : List Gate × Nat → Nat → List Gate × Nat := fun a i =>
        let (gsCur, wCur) := a
        let (gs1, wi) := compileToGates q x numIn (off + i * b) (min b (len - i * b)) gsCur
        pushGate numIn gs1 (.or wCur wi)
      have hfold : ∀ (ls : List Nat) (cur : List Gate × Nat),
          (∃ ext, cur.1 = gs ++ ext) →
          GatesWF numIn cur.1 →
          cur.2 < numIn + cur.1.length →
          ∀ (prevVal : Word → Bool),
          (∀ r : Word, r.length = numIn →
            evalGatesEnv (fun i => r.getD i false) cur.1 numIn cur.2 = prevVal r) →
          let fin := ls.foldl step cur
          (∃ ext, fin.1 = gs ++ ext) ∧
          GatesWF numIn fin.1 ∧
          fin.2 < numIn + fin.1.length ∧
          (∀ r : Word, r.length = numIn →
            evalGatesEnv (fun i => r.getD i false) fin.1 numIn fin.2 =
              (prevVal r || ls.any (fun i =>
                q.eval x ((((r.drop off).take len).drop (i * b)).take b)))) := by
        intro ls
        induction ls with
        | nil =>
            intro cur hext hwfC hcur prevVal hprev
            refine ⟨hext, hwfC, hcur, fun r hr => by simpa using hprev r hr⟩
        | cons i rest ih =>
            intro cur hext hwfC hcur prevVal hprev
            rcases cur with ⟨gsCur, wCur⟩
            dsimp only at hext hwfC hcur hprev
            have hinv_i : min b (len - i * b) = 0 ∨ off + i * b + min b (len - i * b) ≤ numIn := by
              rcases hinv with rfl | hle
              · left; omega
              · by_cases hi : i * b < len
                · right; omega
                · left; omega
            have hq := compileToGates_spec q x numIn (off + i * b) (min b (len - i * b))
              hinv_i gsCur hwfC
            rcases hp1 : compileToGates q x numIn (off + i * b) (min b (len - i * b)) gsCur with
              ⟨gs1, wi⟩
            rw [hp1] at hq; dsimp only at hq
            rcases hext with ⟨eC, heC⟩
            rcases hq.1 with ⟨e1, he1⟩
            have hcur_p1 : wCur < numIn + gs1.length := by rw [he1, List.length_append]; omega
            have hor := pushGate_spec (g := .or wCur wi) hq.2.1 ⟨hcur_p1, hq.2.2.1⟩
            set nxt := pushGate numIn gs1 (.or wCur wi)
            have hstep_eq : step (gsCur, wCur) i = nxt := by dsimp only [step]; rw [hp1]
            rcases hor.1 with ⟨e2, he2⟩
            have hres := ih nxt
              ⟨eC ++ e1 ++ e2, by rw [he2, he1, heC]; simp only [List.append_assoc]⟩
              hor.2.1 hor.2.2.1
              (fun r => prevVal r || q.eval x ((((r.drop off).take len).drop (i * b)).take b))
              (fun r hr => by
                rw [hor.2.2.2, Gate.eval, he1, evalGatesEnv_extends _ hcur, ← he1,
                  hprev r hr, hq.2.2.2 r hr]
                have hslice : (((r.drop off).take len).drop (i * b)).take b =
                    (r.drop (off + i * b)).take (min b (len - i * b)) := by
                  rw [List.drop_take, List.drop_drop, Nat.add_comm, List.take_take]
                rw [hslice])
            dsimp only
            rw [List.foldl_cons, hstep_eq]
            refine ⟨hres.1, hres.2.1, hres.2.2.1, fun r hr => ?_⟩
            rw [hres.2.2.2 r hr]; simp [Bool.or_assoc]
      have hfin := hfold (List.range t) (gs0, acc0) h0.1 h0.2.1 h0.2.2.1 (fun _ => false)
        (fun r _ => by simpa [Gate.eval] using h0.2.2.2 (fun i => r.getD i false))
      refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, fun r hr => ?_⟩
      simpa using hfin.2.2.2 r hr
  | andRepeat tPoly rPoly q =>
      simp only [compileToGates, WordProg.eval]
      set t := tPoly.eval x.length
      set b := rPoly.eval x.length
      have h0 := pushGate_spec (g := .const true) hwf trivial
      rcases hp0 : pushGate numIn gs (.const true) with ⟨gs0, acc0⟩
      rw [hp0] at h0; dsimp only at h0 ⊢
      let step : List Gate × Nat → Nat → List Gate × Nat := fun a i =>
        let (gsCur, wCur) := a
        let (gs1, wi) := compileToGates q x numIn (off + i * b) (min b (len - i * b)) gsCur
        pushGate numIn gs1 (.and wCur wi)
      have hfold : ∀ (ls : List Nat) (cur : List Gate × Nat),
          (∃ ext, cur.1 = gs ++ ext) →
          GatesWF numIn cur.1 →
          cur.2 < numIn + cur.1.length →
          ∀ (prevVal : Word → Bool),
          (∀ r : Word, r.length = numIn →
            evalGatesEnv (fun i => r.getD i false) cur.1 numIn cur.2 = prevVal r) →
          let fin := ls.foldl step cur
          (∃ ext, fin.1 = gs ++ ext) ∧
          GatesWF numIn fin.1 ∧
          fin.2 < numIn + fin.1.length ∧
          (∀ r : Word, r.length = numIn →
            evalGatesEnv (fun i => r.getD i false) fin.1 numIn fin.2 =
              (prevVal r && ls.all (fun i =>
                q.eval x ((((r.drop off).take len).drop (i * b)).take b)))) := by
        intro ls
        induction ls with
        | nil =>
            intro cur hext hwfC hcur prevVal hprev
            refine ⟨hext, hwfC, hcur, fun r hr => by simpa using hprev r hr⟩
        | cons i rest ih =>
            intro cur hext hwfC hcur prevVal hprev
            rcases cur with ⟨gsCur, wCur⟩
            dsimp only at hext hwfC hcur hprev
            have hinv_i : min b (len - i * b) = 0 ∨ off + i * b + min b (len - i * b) ≤ numIn := by
              rcases hinv with rfl | hle
              · left; omega
              · by_cases hi : i * b < len
                · right; omega
                · left; omega
            have hq := compileToGates_spec q x numIn (off + i * b) (min b (len - i * b))
              hinv_i gsCur hwfC
            rcases hp1 : compileToGates q x numIn (off + i * b) (min b (len - i * b)) gsCur with
              ⟨gs1, wi⟩
            rw [hp1] at hq; dsimp only at hq
            rcases hext with ⟨eC, heC⟩
            rcases hq.1 with ⟨e1, he1⟩
            have hcur_p1 : wCur < numIn + gs1.length := by rw [he1, List.length_append]; omega
            have hand := pushGate_spec (g := .and wCur wi) hq.2.1 ⟨hcur_p1, hq.2.2.1⟩
            set nxt := pushGate numIn gs1 (.and wCur wi)
            have hstep_eq : step (gsCur, wCur) i = nxt := by dsimp only [step]; rw [hp1]
            rcases hand.1 with ⟨e2, he2⟩
            have hres := ih nxt
              ⟨eC ++ e1 ++ e2, by rw [he2, he1, heC]; simp only [List.append_assoc]⟩
              hand.2.1 hand.2.2.1
              (fun r => prevVal r && q.eval x ((((r.drop off).take len).drop (i * b)).take b))
              (fun r hr => by
                rw [hand.2.2.2, Gate.eval, he1, evalGatesEnv_extends _ hcur, ← he1,
                  hprev r hr, hq.2.2.2 r hr]
                have hslice : (((r.drop off).take len).drop (i * b)).take b =
                    (r.drop (off + i * b)).take (min b (len - i * b)) := by
                  rw [List.drop_take, List.drop_drop, Nat.add_comm, List.take_take]
                rw [hslice])
            dsimp only
            rw [List.foldl_cons, hstep_eq]
            refine ⟨hres.1, hres.2.1, hres.2.2.1, fun r hr => ?_⟩
            rw [hres.2.2.2 r hr]; simp [Bool.and_assoc]
      have hfin := hfold (List.range t) (gs0, acc0) h0.1 h0.2.1 h0.2.2.1 (fun _ => true)
        (fun r _ => by simpa [Gate.eval] using h0.2.2.2 (fun i => r.getD i false))
      refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, fun r hr => ?_⟩
      simpa using hfin.2.2.2 r hr
  | majRepeat kHalf rPoly q =>
      simp only [compileToGates, WordProg.eval]
      set k := kHalf.eval x.length
      set b := rPoly.eval x.length
      let step : List Gate × List Nat → Nat → List Gate × List Nat := fun a i =>
        let (gsCur, ws) := a
        let (gs1, wi) := compileToGates q x numIn (off + i * b) (min b (len - i * b)) gsCur
        (gs1, wi :: ws)
      -- Fold over `List.range (2 * k + 1)` collecting each trial's output wire.
      have hfold : ∀ (ls : List Nat) (cur : List Gate × List Nat),
          (∃ ext, cur.1 = gs ++ ext) →
          GatesWF numIn cur.1 →
          (∀ w ∈ cur.2, w < numIn + cur.1.length) →
          ∀ (prevLs : List Nat),
          (∀ r : Word, r.length = numIn →
            cur.2.reverse.map (fun w => evalGatesEnv (fun i => r.getD i false) cur.1 numIn w) =
              prevLs.map (fun i => q.eval x ((((r.drop off).take len).drop (i * b)).take b))) →
          let fin := ls.foldl step cur
          (∃ ext, fin.1 = gs ++ ext) ∧
          GatesWF numIn fin.1 ∧
          (∀ w ∈ fin.2, w < numIn + fin.1.length) ∧
          (∀ r : Word, r.length = numIn →
            fin.2.reverse.map (fun w => evalGatesEnv (fun i => r.getD i false) fin.1 numIn w) =
              (prevLs ++ ls).map (fun i =>
                q.eval x ((((r.drop off).take len).drop (i * b)).take b))) := by
        intro ls
        induction ls with
        | nil =>
            intro cur hext hwfC hws prevLs hmap
            refine ⟨hext, hwfC, hws, fun r hr => by simpa using hmap r hr⟩
        | cons i rest ih =>
            intro cur hext hwfC hws prevLs hmap
            rcases cur with ⟨gsCur, wsCur⟩
            dsimp only at hext hwfC hws hmap
            have hinv_i : min b (len - i * b) = 0 ∨ off + i * b + min b (len - i * b) ≤ numIn := by
              rcases hinv with rfl | hle
              · left; omega
              · by_cases hi : i * b < len
                · right; omega
                · left; omega
            have hq := compileToGates_spec q x numIn (off + i * b) (min b (len - i * b))
              hinv_i gsCur hwfC
            rcases hp1 : compileToGates q x numIn (off + i * b) (min b (len - i * b)) gsCur with
              ⟨gs1, wi⟩
            rw [hp1] at hq; dsimp only at hq
            have hstep_eq : step (gsCur, wsCur) i = (gs1, wi :: wsCur) := by
              dsimp only [step]; rw [hp1]
            rcases hext with ⟨eC, heC⟩
            rcases hq.1 with ⟨e1, he1⟩
            have hws_nxt : ∀ w ∈ wi :: wsCur, w < numIn + gs1.length := by
              intro w hw
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hq.2.2.1
              · rw [he1, List.length_append]; have := hws w hw'; omega
            have hres := ih (gs1, wi :: wsCur)
              ⟨eC ++ e1, by rw [he1, heC, List.append_assoc]⟩
              hq.2.1 hws_nxt (prevLs ++ [i])
              (fun r hr => by
                simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
                congr 1
                · rw [← hmap r hr]
                  refine List.map_congr_left fun w hw => ?_
                  rw [he1, evalGatesEnv_extends _ (hws w (List.mem_reverse.mp hw))]
                · congr 1
                  rw [hq.2.2.2 r hr]
                  have hslice : (((r.drop off).take len).drop (i * b)).take b =
                      (r.drop (off + i * b)).take (min b (len - i * b)) := by
                    rw [List.drop_take, List.drop_drop, Nat.add_comm, List.take_take]
                  rw [hslice])
            dsimp only
            rw [List.foldl_cons, hstep_eq]
            refine ⟨hres.1, hres.2.1, hres.2.2.1, fun r hr => ?_⟩
            have hr' := hres.2.2.2 r hr
            simpa only [List.append_assoc, List.singleton_append] using hr'
      have hcoll := hfold (List.range (2 * k + 1)) (gs, []) ⟨[], by simp⟩ hwf
        (by simp) [] (by simp)
      rcases hall_d : (List.range (2 * k + 1)).foldl step (gs, []) with ⟨gsAll, wiresRev⟩
      rw [hall_d] at hcoll; dsimp only at hcoll ⊢
      have hws_rev : ∀ w ∈ wiresRev.reverse, w < numIn + gsAll.length :=
        fun w hw => hcoll.2.2.1 w (List.mem_reverse.mp hw)
      have hat := buildAtLeastCirc_spec numIn (k + 1) wiresRev.reverse hcoll.2.1 hws_rev
      rcases hcoll.1 with ⟨e1, he1⟩
      rcases hat.1 with ⟨e2, he2⟩
      refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩, hat.2.1, hat.2.2.1, fun r hr => ?_⟩
      rw [hat.2.2.2]
      have hlen_eq :
          (wiresRev.reverse.filter (fun w =>
            evalGatesEnv (fun i => r.getD i false) gsAll numIn w)).length =
          ((List.range (2 * k + 1)).filter (fun i =>
            q.eval x ((((r.drop off).take len).drop (i * b)).take b))).length := by
        have hcnt_map : ∀ {α : Type} (ls : List α) (f : α → Bool),
            (ls.filter f).length = ((ls.map f).filter id).length := by
          intro _ ls f
          induction ls with
          | nil => simp
          | cons a as ih => cases hf : f a <;> simp [hf, ih]
        rw [hcnt_map wiresRev.reverse, hcnt_map (List.range (2 * k + 1))]
        have hm := hcoll.2.2.2 r hr
        simp only [List.nil_append] at hm
        rw [hm]
      rw [hlen_eq]
  | precomp f q =>
      simpa only [compileToGates, WordProg.eval] using
        compileToGates_spec q (f.eval x) numIn off len hinv gs hwf
termination_by sizeOf p

/-- `compileToCircuit p x m` is always well-formed and evaluates identically to `p.eval x` on
every `m`-bit coin string `bitsOfFin m r`. -/
theorem compileToCircuit_spec (p : WordProg) (x : Word) (m : Nat) :
    (compileToCircuit p x m).WellFormed ∧
    (∀ r : Fin (2 ^ m),
      (compileToCircuit p x m).eval (fun i => r.val.testBit i) =
        p.eval x (bitsOfFin m r)) := by
  have h := compileToGates_spec p x m 0 m (Or.inr (by omega)) [] (by intro i hi; simp at hi)
  refine ⟨⟨h.2.1, h.2.2.1⟩, fun r => ?_⟩
  have hev := h.2.2.2 (bitsOfFin m r) (bitsOfFin_length m r)
  simp only [List.drop_zero, List.take_of_length_le (le_of_eq (bitsOfFin_length m r))] at hev
  rw [← hev]
  unfold BoolCirc.eval BoolCirc.wireEnv compileToCircuit
  have hfn : (fun i => r.val.testBit i) = (fun i => (bitsOfFin m r).getD i false) := by
    funext i
    by_cases hi : i < m
    · exact (bitsOfFin_getD_of_lt m r i hi).symm
    · have hgt : r.val < 2 ^ i := lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hgt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [bitsOfFin_length]; omega)]
      rfl
  rw [hfn]

/-- Exact accepting-path count preservation: `(compileToCircuit p x m).accCount = M.accCount x`. -/
theorem compileToCircuit_accCount (p : WordProg) (rPoly : PolyBound) (x : Word) :
    (compileToCircuit p x (rPoly.eval x.length)).accCount =
      (ProbProg.mk p rPoly).accCount x := by
  unfold BoolCirc.accCount ProbProg.accCount ProbProg.coins
  refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
  rw [(compileToCircuit_spec p x (rPoly.eval x.length)).2 r]

/-- Single-gate Tseitin clauses hold under assignment `α` iff `α w = g.eval α`. -/
theorem tseitinGateClauses_iff (w : Nat) (g : Gate) (α : Nat → Bool) :
    (tseitinGateClauses w g).all (Clause.eval α) = true ↔ α w = g.eval α := by
  cases g with
  | input idx =>
      simp only [tseitinGateClauses, Gate.eval, List.all_cons, List.all_nil, Bool.and_true,
        Clause.eval, Lit.eval, Lit.pos, Lit.negLit, List.any_cons, List.any_nil, Bool.or_false]
      cases α w <;> cases α idx <;> decide
  | const b =>
      cases b <;>
        (simp only [tseitinGateClauses, Gate.eval, List.all_cons, List.all_nil, Bool.and_true,
          Clause.eval, Lit.eval, Lit.pos, Lit.negLit, List.any_cons, List.any_nil, Bool.or_false];
         cases α w <;> decide)
  | not a =>
      simp only [tseitinGateClauses, Gate.eval, List.all_cons, List.all_nil, Bool.and_true,
        Clause.eval, Lit.eval, Lit.pos, Lit.negLit, List.any_cons, List.any_nil, Bool.or_false]
      cases α w <;> cases α a <;> decide
  | and a b =>
      simp only [tseitinGateClauses, Gate.eval, List.all_cons, List.all_nil, Bool.and_true,
        Clause.eval, Lit.eval, Lit.pos, Lit.negLit, List.any_cons, List.any_nil, Bool.or_false]
      cases α w <;> cases α a <;> cases α b <;> decide
  | or a b =>
      simp only [tseitinGateClauses, Gate.eval, List.all_cons, List.all_nil, Bool.and_true,
        Clause.eval, Lit.eval, Lit.pos, Lit.negLit, List.any_cons, List.any_nil, Bool.or_false]
      cases α w <;> cases α a <;> cases α b <;> decide

/-- Well-formedness of `tseitinGateClauses w g`. -/
private theorem tseitinGateClauses_wf {numIn bound V : Nat} {g : Gate}
    (hg : g.WellFormed numIn bound) (hb : bound < V) :
    ∀ c ∈ tseitinGateClauses bound g, ∀ l ∈ c, l.var < V := by
  cases g with
  | input idx =>
      intro c hc l hl
      simp only [tseitinGateClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl <;>
        (simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl;
         rcases hl with rfl | rfl <;> simp [Lit.pos, Lit.negLit] <;> have := hg.2 <;> omega)
  | const b =>
      intro c hc l hl
      cases b with
      | true =>
          simp only [tseitinGateClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
          subst hc
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          subst hl; simp [Lit.pos]; omega
      | false =>
          simp only [tseitinGateClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
          subst hc
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          subst hl; simp [Lit.negLit]; omega
  | not a =>
      intro c hc l hl
      simp only [tseitinGateClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl <;>
        (simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl;
         rcases hl with rfl | rfl <;> simp [Lit.pos, Lit.negLit] <;>
           simp only [Gate.WellFormed] at hg <;> omega)
  | and a b =>
      intro c hc l hl
      simp only [tseitinGateClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
      simp only [Gate.WellFormed] at hg
      rcases hc with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl;
         rcases hl with rfl | rfl | rfl <;> simp [Lit.pos, Lit.negLit] <;> omega)
  | or a b =>
      intro c hc l hl
      simp only [tseitinGateClauses, List.mem_cons, List.mem_nil_iff, or_false] at hc
      simp only [Gate.WellFormed] at hg
      rcases hc with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl;
         rcases hl with rfl | rfl | rfl <;> simp [Lit.pos, Lit.negLit] <;> omega)

/-- Well-formedness of `tseitinCNF C` whenever `C.WellFormed`. -/
theorem tseitinCNF_wellFormed {C : BoolCirc} (hwf : C.WellFormed) :
    (tseitinCNF C).WellFormed := by
  intro c hc l hl
  simp only [tseitinCNF, List.mem_cons] at hc
  rcases hc with rfl | hmem
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    subst hl; exact hwf.2
  · have haux : ∀ (gs : List Gate) (idx : Nat),
        (∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).WellFormed C.numInputs (idx + i)) →
        idx + gs.length ≤ C.numInputs + C.gates.length →
        ∀ c' ∈ tseitinGatesClauses gs idx, ∀ l' ∈ c', l'.var < C.numInputs + C.gates.length := by
      intro gs
      induction gs with
      | nil => intro _ _ _ c' hc'; simp [tseitinGatesClauses] at hc'
      | cons g rest ih =>
          intro idx hgw hle c' hc' l' hl'
          simp only [tseitinGatesClauses, List.mem_append] at hc'
          rcases hc' with h1 | h2
          · exact tseitinGateClauses_wf (hgw 0 (by simp)) (by simp at hle; omega) c' h1 l' hl'
          · exact ih (idx + 1)
              (fun i hi => by
                have := hgw (i + 1) (by simp; omega)
                simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
              (by simp at hle; omega) c' h2 l' hl'
    exact haux C.gates C.numInputs hwf.1 (le_refl _) c hmem l hl

/-- Helper: `tseitinGatesClauses` holds on assignment `α` iff `α` agrees with `evalGatesEnv` on
every gate wire `idx .. idx + gs.length - 1`. -/
private theorem tseitinGatesClauses_iff_unique (numIn : Nat) (gs : List Gate) (idx : Nat)
    (hgw : ∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).WellFormed numIn (idx + i))
    (α : Nat → Bool) :
    (tseitinGatesClauses gs idx).all (Clause.eval α) = true ↔
      ∀ j < gs.length, α (idx + j) = evalGatesEnv α gs idx (idx + j) := by
  induction gs generalizing idx α with
  | nil => simp [tseitinGatesClauses]
  | cons g rest ih =>
      simp only [tseitinGatesClauses, List.all_append, Bool.and_eq_true, tseitinGateClauses_iff]
      have hrest_wf : ∀ (i : Nat) (hi : i < rest.length),
          (rest[i]'hi).WellFormed numIn ((idx + 1) + i) := fun i hi => by
        have := hgw (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      rw [ih (idx + 1) hrest_wf α]
      constructor
      · rintro ⟨h0, hrest⟩ j hj
        cases j with
        | zero =>
            simp only [Nat.add_zero, evalGatesEnv, evalGatesEnv_lt _ rest (idx + 1) idx (by omega)]
            simpa using h0
        | succ k =>
            have hk : k < rest.length := by simp at hj; omega
            have hstep : evalGatesEnv (fun w => if w = idx then g.eval α else α w) rest (idx + 1)
                (idx + (k + 1)) = evalGatesEnv α rest (idx + 1) (idx + (k + 1)) := by
              have hfun : (fun w => if w = idx then g.eval α else α w) = α := by
                funext w; split_ifs with hw
                · subst hw; exact h0.symm
                · rfl
              rw [hfun]
            simp only [evalGatesEnv, hstep]
            have := hrest k hk
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      · intro hall
        have h0 : α idx = g.eval α := by
          have := hall 0 (by simp)
          simp only [Nat.add_zero, evalGatesEnv,
            evalGatesEnv_lt _ rest (idx + 1) idx (by omega), ↓reduceIte] at this
          exact this
        refine ⟨h0, fun k hk => ?_⟩
        have hfun : (fun w => if w = idx then g.eval α else α w) = α := by
          funext w; split_ifs with hw
          · subst hw; exact h0.symm
          · rfl
        have := hall (k + 1) (by simp; omega)
        simp only [evalGatesEnv, hfun] at this
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- **Parsimonious Tseitin Unique-Extension Theorem:**
For any well-formed `BoolCirc`, every accepting primary input `r : Fin (2 ^ C.numInputs)` extends
to a UNIQUE satisfying assignment of `tseitinCNF C`, so `(tseitinCNF C).satCount = C.accCount`. -/
theorem tseitinCNF_satCount_eq {C : BoolCirc} (hwf : C.WellFormed) :
    satCount (tseitinCNF C) = C.accCount := by
  set n := C.numInputs
  set g := C.gates.length
  set V := n + g
  unfold satCount BoolCirc.accCount
  change (Finset.univ.filter fun a : Fin (2 ^ V) =>
      (tseitinCNF C).eval (fun i => a.val.testBit i) = true).card =
    (Finset.univ.filter fun r : Fin (2 ^ n) =>
      C.eval (fun i => r.val.testBit i) = true).card
  -- Use `splitCoinEquiv n g` to view `a : Fin (2 ^ (n + g))` as `(r : Fin (2^n), aux : Fin (2^g))`.
  have hbij := card_filter_equiv (splitCoinEquiv n g)
    (fun a => (tseitinCNF C).eval (fun i => a.val.testBit i) = true)
    (fun p => (tseitinCNF C).eval
      (fun i => if i < n then p.1.val.testBit i else p.2.val.testBit (i - n)) = true)
    (fun a => by
      have ha : a = (splitCoinEquiv n g).symm (splitCoinEquiv n g a) := by simp
      conv_lhs => rw [ha]
      have hcongr : (tseitinCNF C).eval
          (fun i => ((splitCoinEquiv n g).symm (splitCoinEquiv n g a)).val.testBit i) =
        (tseitinCNF C).eval (fun i =>
          if i < n then (splitCoinEquiv n g a).1.val.testBit i
          else (splitCoinEquiv n g a).2.val.testBit (i - n)) := by
        apply CNFFormula.eval_congr (tseitinCNF_wellFormed hwf)
        intro i hi
        change i < n + g at hi
        have hb := bitsOfFin_splitCoinEquiv_symm n g (splitCoinEquiv n g a).1 (splitCoinEquiv n g a).2
        have hget : ((bitsOfFin (n + g) ((splitCoinEquiv n g).symm (splitCoinEquiv n g a))).getD i
            false) = (bitsOfFin n (splitCoinEquiv n g a).1 ++
              bitsOfFin g (splitCoinEquiv n g a).2).getD i false := by rw [hb]
        rw [bitsOfFin_getD_of_lt (n + g) _ i hi] at hget
        rw [hget]
        by_cases hin : i < n
        · simp only [hin, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [bitsOfFin_length]; exact hin),
            ← List.getD_eq_getElem?_getD, bitsOfFin_getD_of_lt n _ i hin]
        · simp only [hin, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [bitsOfFin_length]; omega),
            bitsOfFin_length, ← List.getD_eq_getElem?_getD,
            bitsOfFin_getD_of_lt g _ (i - n) (by omega)]
      rw [hcongr])
  rw [hbij]
  -- For each `r : Fin (2 ^ n)`, let `uniqueAux r : Fin (2 ^ g)` encode the exact gate wire values.
  set uniqueAux : Fin (2 ^ n) → Fin (2 ^ g) := fun r =>
    let w := (List.range g).map (fun j => C.wireEnv (fun i => r.val.testBit i) (n + j))
    ⟨natOfBits w, by
      have hlen : w.length = g := by simp [w]
      exact hlen ▸ natOfBits_lt_two_pow w⟩
  have hunique_bit : ∀ (r : Fin (2 ^ n)) (j : Nat), j < g →
      (uniqueAux r).val.testBit j = C.wireEnv (fun i => r.val.testBit i) (n + j) := by
    intro r j hj
    set w := (List.range g).map (fun k => C.wireEnv (fun i => r.val.testBit i) (n + k))
    have hlen : w.length = g := by simp [w]
    have hbw : bitsOfFin g (uniqueAux r) = w := bitsOfFin_mk_natOfBits w hlen
    have hget := bitsOfFin_getD_of_lt g (uniqueAux r) j hj
    rw [hbw] at hget
    rw [← hget, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [w, hj]), Option.getD_some]
    simp [w]
  -- Show `(r, aux)` satisfies `tseitinCNF C` iff `C.eval r = true ∧ aux = uniqueAux r`.
  have hchar : ∀ (r : Fin (2 ^ n)) (aux : Fin (2 ^ g)),
      (tseitinCNF C).eval
        (fun i => if i < n then r.val.testBit i else aux.val.testBit (i - n)) = true ↔
      (C.eval (fun i => r.val.testBit i) = true ∧ aux = uniqueAux r) := by
    intro r aux
    set α : Nat → Bool := fun i => if i < n then r.val.testBit i else aux.val.testBit (i - n)
    have hα_in : ∀ i < n, α i = r.val.testBit i := fun i hi => by simp [α, hi]
    have hwire_eq : ∀ u < V, evalGatesEnv α C.gates n u = C.wireEnv (fun i => r.val.testBit i) u := by
      -- Two input maps agreeing on `< n` produce identical `evalGatesEnv` on all `< n + g`.
      have haux : ∀ (gs : List Gate) (idx : Nat) (e₁ e₂ : Nat → Bool),
          (∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).WellFormed n (idx + i)) →
          (∀ u < idx, e₁ u = e₂ u) →
          ∀ u < idx + gs.length, evalGatesEnv e₁ gs idx u = evalGatesEnv e₂ gs idx u := by
        intro gs
        induction gs with
        | nil => intro idx e₁ e₂ _ he u hu; exact he u (by simpa using hu)
        | cons gt rest ih =>
            intro idx e₁ e₂ hgw he u hu
            simp only [evalGatesEnv]
            have hgt := Gate.eval_congr (by simpa using hgw 0 (by simp)) he
            apply ih (idx + 1) _ _
              (fun i hi => by
                have := hgw (i + 1) (by simp; omega)
                simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
              (fun v hv => by
                split_ifs with hvx
                · exact hgt
                · exact he v (by omega))
              u (by simp at hu; omega)
      exact haux C.gates n α (fun i => r.val.testBit i) hwf.1 hα_in
    simp only [CNFFormula.eval, tseitinCNF, List.all_cons, Bool.and_eq_true, Clause.eval,
      Lit.eval, Lit.pos, List.any_cons, List.any_nil, Bool.or_false]
    change (α C.outWire = true ∧ (tseitinGatesClauses C.gates n).all (Clause.eval α) = true) ↔ _
    rw [tseitinGatesClauses_iff_unique n C.gates n hwf.1 α]
    constructor
    · rintro ⟨hout, hall⟩
      have haux_eq : aux = uniqueAux r := by
        apply bitsOfFin_injective g
        apply List.ext_getElem (by simp [bitsOfFin_length])
        intro j hj1 hj2
        rw [bitsOfFin_length] at hj1
        have hb1 := bitsOfFin_getD_of_lt g aux j hj1
        have hb2 := bitsOfFin_getD_of_lt g (uniqueAux r) j hj1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [bitsOfFin_length]; exact hj1),
          Option.getD_some] at hb1 hb2
        rw [hb1, hb2, hunique_bit r j hj1]
        have hj_eq := hall j hj1
        rw [hwire_eq (n + j) (by omega)] at hj_eq
        simpa [α, show ¬(n + j < n) by omega] using hj_eq
      refine ⟨?_, haux_eq⟩
      unfold BoolCirc.eval
      by_cases ho : C.outWire < n
      · rw [BoolCirc.wireEnv, evalGatesEnv_lt _ C.gates n C.outWire ho]
        simpa [α, ho] using hout
      · have hj_lt : C.outWire - n < g := by have := hwf.2; omega
        have hj_eq := hall (C.outWire - n) hj_lt
        rw [Nat.add_sub_cancel' (by omega), hwire_eq C.outWire hwf.2] at hj_eq
        rw [← hj_eq]; exact hout
    · rintro ⟨heval, rfl⟩
      have hall : ∀ j < g, α (n + j) = evalGatesEnv α C.gates n (n + j) := by
        intro j hj
        rw [hwire_eq (n + j) (by omega)]
        simpa [α, show ¬(n + j < n) by omega] using hunique_bit r j hj
      refine ⟨?_, hall⟩
      by_cases ho : C.outWire < n
      · unfold BoolCirc.eval BoolCirc.wireEnv at heval
        rw [evalGatesEnv_lt _ C.gates n C.outWire ho] at heval
        simpa [α, ho] using heval
      · have hj_lt : C.outWire - n < g := by have := hwf.2; omega
        have hj_eq := hall (C.outWire - n) hj_lt
        rw [Nat.add_sub_cancel' (by omega), hwire_eq C.outWire hwf.2] at hj_eq
        rw [hj_eq]; exact heval
  -- Bijection `(r, uniqueAux r) ↔ r`.
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro ⟨r, aux⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ((hchar r aux).mp hp).1
  · intro ⟨r₁, a₁⟩ h1 ⟨r₂, a₂⟩ h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    dsimp only at heq; subst heq
    have ha1 := ((hchar r₁ a₁).mp h1).2
    have ha2 := ((hchar r₁ a₂).mp h2).2
    exact Prod.ext rfl (ha1.trans ha2.symm)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨(r, uniqueAux r), by simp [(hchar r (uniqueAux r)).mpr ⟨hr, rfl⟩], rfl⟩

/-- Well-formedness of `padMajCNF φ₀ m` whenever `φ₀.WellFormed` and `1 ≤ m ≤ φ₀.numVars`. -/
theorem padMajCNF_wellFormed {φ₀ : CNFFormula} {m : Nat} (hwf : φ₀.WellFormed)
    (hm1 : 1 ≤ m) (hmn : m ≤ φ₀.numVars) : (padMajCNF φ₀ m).WellFormed := by
  intro c hc l hl
  change l.var < φ₀.numVars + 1
  simp only [padMajCNF, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨c₀, hc₀, rfl⟩ | rfl
  · simp only [List.mem_cons] at hl
    rcases hl with rfl | hl'
    · simp [Lit.pos]
    · have := hwf c₀ hc₀ l hl'; omega
  · simp only [List.mem_cons, List.mem_map, List.mem_range] at hl
    rcases hl with rfl | ⟨j, hj, rfl⟩
    · simp [Lit.negLit]
    · simp only [Lit.pos]; omega

/-- **Exact Single-Selector Majority Padding Identity:**
For well-formed `φ₀` with `1 ≤ m ≤ φ₀.numVars`,
`(padMajCNF φ₀ m).satCount = φ₀.satCount + 2 ^ φ₀.numVars - 2 ^ (m - 1)`. -/
theorem padMajCNF_satCount {φ₀ : CNFFormula} {m : Nat} (hwf : φ₀.WellFormed)
    (hm1 : 1 ≤ m) (hmn : m ≤ φ₀.numVars) :
    satCount (padMajCNF φ₀ m) = satCount φ₀ + (2 ^ φ₀.numVars - 2 ^ (m - 1)) := by
  set V := φ₀.numVars
  unfold satCount
  change (Finset.univ.filter fun a : Fin (2 ^ (V + 1)) =>
      (padMajCNF φ₀ m).eval (fun i => a.val.testBit i) = true).card = _
  have hbij := card_filter_equiv (splitCoinEquiv V 1)
    (fun a => (padMajCNF φ₀ m).eval (fun i => a.val.testBit i) = true)
    (fun p => (padMajCNF φ₀ m).eval
      (fun i => if i < V then p.1.val.testBit i else p.2.val.testBit (i - V)) = true)
    (fun a => by
      have ha : a = (splitCoinEquiv V 1).symm (splitCoinEquiv V 1 a) := by simp
      conv_lhs => rw [ha]
      have hcongr : (padMajCNF φ₀ m).eval
          (fun i => ((splitCoinEquiv V 1).symm (splitCoinEquiv V 1 a)).val.testBit i) =
        (padMajCNF φ₀ m).eval (fun i =>
          if i < V then (splitCoinEquiv V 1 a).1.val.testBit i
          else (splitCoinEquiv V 1 a).2.val.testBit (i - V)) := by
        apply CNFFormula.eval_congr (padMajCNF_wellFormed hwf hm1 hmn)
        intro i hi
        change i < V + 1 at hi
        have hb := bitsOfFin_splitCoinEquiv_symm V 1 (splitCoinEquiv V 1 a).1 (splitCoinEquiv V 1 a).2
        have hget : ((bitsOfFin (V + 1) ((splitCoinEquiv V 1).symm (splitCoinEquiv V 1 a))).getD i
            false) = (bitsOfFin V (splitCoinEquiv V 1 a).1 ++
              bitsOfFin 1 (splitCoinEquiv V 1 a).2).getD i false := by rw [hb]
        rw [bitsOfFin_getD_of_lt (V + 1) _ i hi] at hget
        rw [hget]
        by_cases hiv : i < V
        · simp only [hiv, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [bitsOfFin_length]; exact hiv),
            ← List.getD_eq_getElem?_getD, bitsOfFin_getD_of_lt V _ i hiv]
        · simp only [hiv, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [bitsOfFin_length]; omega),
            bitsOfFin_length, ← List.getD_eq_getElem?_getD,
            bitsOfFin_getD_of_lt 1 _ (i - V) (by omega)]
      rw [hcongr])
  rw [hbij]
  -- Partition by selector bit `s = p.2` (`0` = false ⇒ `φ₀` must hold; `1` = true ⇒ padding clause).
  set S0 := Finset.univ.filter fun r : Fin (2 ^ V) => φ₀.eval (fun i => r.val.testBit i) = true
  set S1 := Finset.univ.filter fun r : Fin (2 ^ V) =>
    ∃ j < V - (m - 1), r.val.testBit (m - 1 + j) = true
  have hpart :
      (Finset.univ.filter fun p : Fin (2 ^ V) × Fin (2 ^ 1) =>
        (padMajCNF φ₀ m).eval
          (fun i => if i < V then p.1.val.testBit i else p.2.val.testBit (i - V)) = true) =
      (S0 ×ˢ {(⟨0, by decide⟩ : Fin (2 ^ 1))}) ∪
      (S1 ×ˢ {(⟨1, by decide⟩ : Fin (2 ^ 1))}) := by
    ext ⟨r, s⟩
    rcases s with ⟨sv, hsv⟩
    rcases sv with _ | _ | sv
    · -- `s = 0` (`false`): `Lit.negLit V` is `true` so padding clause holds; `Lit.pos V` is `false`.
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, Finset.mem_singleton, Fin.mk.injEq, show (0 : Nat) ≠ 1 by decide,
        and_false, or_false, and_true]
      simp only [CNFFormula.eval, padMajCNF, List.all_append, List.all_map, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true]
      have hpad : Clause.eval (fun i => if i < V then r.val.testBit i else (0 : Nat).testBit (i - V))
          (Lit.negLit V :: (List.range (V - (m - 1))).map fun j => Lit.pos (m - 1 + j)) = true := by
        simp [Clause.eval, Lit.eval, Lit.negLit]
      have hguard : φ₀.clauses.all
          (Clause.eval (fun i => if i < V then r.val.testBit i else (0 : Nat).testBit (i - V)) ∘
            fun c => Lit.pos V :: c) = φ₀.eval (fun i => r.val.testBit i) := by
        have hceq : ∀ c ∈ φ₀.clauses,
            Clause.eval (fun i => if i < V then r.val.testBit i else (0 : Nat).testBit (i - V))
              (Lit.pos V :: c) = Clause.eval (fun i => r.val.testBit i) c := by
          intro c hc
          have h1 : Clause.eval
              (fun i => if i < V then r.val.testBit i else (0 : Nat).testBit (i - V))
              (Lit.pos V :: c) =
            Clause.eval
              (fun i => if i < V then r.val.testBit i else (0 : Nat).testBit (i - V)) c := by
            simp [Clause.eval, Lit.eval, Lit.pos]
          rw [h1]
          unfold Clause.eval
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          constructor <;> rintro ⟨l, hl, hlv⟩ <;> refine ⟨l, hl, ?_⟩
          · have hlt : l.var < V := hwf c hc l hl
            simp only [Lit.eval, hlt, ↓reduceIte] at hlv ⊢; exact hlv
          · have hlt : l.var < V := hwf c hc l hl
            simp only [Lit.eval, hlt, ↓reduceIte] at hlv ⊢; exact hlv
        unfold CNFFormula.eval
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, Function.comp_apply]
        constructor <;> intro h c hc
        · rw [← hceq c hc]; exact h c hc
        · rw [hceq c hc]; exact h c hc
      rw [hpad, hguard]
      simp [S0, CNFFormula.eval]
    · -- `s = 1` (`true`): `Lit.pos V` is `true` so all guarded clauses hold; padding clause needs a bit!
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, Finset.mem_singleton, Fin.mk.injEq, Nat.zero_add,
        show (1 : Nat) ≠ 0 by decide, and_false, false_or, and_true]
      simp only [CNFFormula.eval, padMajCNF, List.all_append, List.all_map, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true]
      have hguard : φ₀.clauses.all
          (Clause.eval (fun i => if i < V then r.val.testBit i else (1 : Nat).testBit (i - V)) ∘
            fun c => Lit.pos V :: c) = true := by
        rw [List.all_eq_true]
        intro c _
        simp [Clause.eval, Lit.eval, Lit.pos]
      rw [hguard]
      dsimp only [S1, V]
      simp only [true_and, Clause.eval, List.any_cons, Lit.eval, Lit.negLit, lt_irrefl, ↓reduceIte,
        Nat.sub_self, show (1 : Nat).testBit 0 = true by decide, Bool.not_true,
        Bool.false_or, List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply,
        Lit.pos, Bool.false_eq_true, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨j, hj, hb⟩
        exact ⟨j, hj, by simpa [show m - 1 + j < φ₀.numVars by omega] using hb⟩
      · rintro ⟨j, hj, hb⟩
        exact ⟨j, hj, by simpa [show m - 1 + j < φ₀.numVars by omega] using hb⟩
    · omega
  have hdisj : Disjoint (S0 ×ˢ {(⟨0, by decide⟩ : Fin (2 ^ 1))})
      (S1 ×ˢ {(⟨1, by decide⟩ : Fin (2 ^ 1))}) := by
    rw [Finset.disjoint_left]
    intro ⟨r, s⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    rw [h1.2] at h2; cases h2.2
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_singleton, Finset.card_singleton, Nat.mul_one, Nat.mul_one]
  congr 1
  -- Compute `S1.card = 2 ^ V - 2 ^ (m - 1)` via `splitCoinEquiv (m - 1) (V - (m - 1))`.
  set d := V - (m - 1)
  have hsum : (m - 1) + d = V := by omega
  have hcast :
      S1.card =
      (Finset.univ.filter fun r : Fin (2 ^ ((m - 1) + d)) =>
        ∃ j < d, r.val.testBit (m - 1 + j) = true).card := by
    dsimp only [S1]
    revert hsum; generalize V = vv; intro hs; subst hs
    simp
  rw [hcast]
  have hbij2 := card_filter_equiv (splitCoinEquiv (m - 1) d)
    (fun r => ∃ j < d, r.val.testBit (m - 1 + j) = true)
    (fun p => p.2 ≠ ⟨0, Nat.two_pow_pos d⟩)
    (fun r => by
      have hr : r = (splitCoinEquiv (m - 1) d).symm (splitCoinEquiv (m - 1) d r) := by simp
      set p := splitCoinEquiv (m - 1) d r
      have hbit : ∀ j < d, r.val.testBit (m - 1 + j) = p.2.val.testBit j := by
        intro j hj
        have h1 : bitsOfFin ((m - 1) + d) r = bitsOfFin (m - 1) p.1 ++ bitsOfFin d p.2 := by
          conv_lhs => rw [hr]
          exact bitsOfFin_splitCoinEquiv_symm (m - 1) d p.1 p.2
        have hget := congrArg (fun l => l.getD (m - 1 + j) false) h1
        rw [bitsOfFin_getD_of_lt ((m - 1) + d) r (m - 1 + j) (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [bitsOfFin_length]; omega), bitsOfFin_length,
          Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, bitsOfFin_getD_of_lt d p.2 j hj] at hget
        exact hget
      constructor
      · rintro ⟨j, hj, hb⟩ heq
        rw [hbit j hj, heq] at hb; simp at hb
      · intro hne
        by_contra hall; push Not at hall
        apply hne
        apply bitsOfFin_injective d
        apply List.ext_getElem (by simp [bitsOfFin_length])
        intro j hj1 _
        rw [bitsOfFin_length] at hj1
        have hget1 := bitsOfFin_getD_of_lt d p.2 j hj1
        have hget2 := bitsOfFin_getD_of_lt d ⟨0, Nat.two_pow_pos d⟩ j hj1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [bitsOfFin_length]; exact hj1),
          Option.getD_some] at hget1 hget2
        rw [hget1, hget2]
        have hf := hall j hj1
        rw [hbit j hj1] at hf
        cases hv : p.2.val.testBit j
        · simp
        · exact absurd hv hf)
  rw [hbij2]
  have hprod :
      (Finset.univ.filter fun p : Fin (2 ^ (m - 1)) × Fin (2 ^ d) =>
        p.2 ≠ ⟨0, Nat.two_pow_pos d⟩) =
      (Finset.univ : Finset (Fin (2 ^ (m - 1)))) ×ˢ
        (Finset.univ \ {(⟨0, Nat.two_pow_pos d⟩ : Fin (2 ^ d))}) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_sdiff, Finset.mem_singleton]
  rw [hprod, Finset.card_product, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Finset.card_singleton,
    Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, hsum]

/-- **Parsimonious `PP ≤_m^p MAJ_SAT` Reduction:**
Every language in `PP` reduces to `MAJ_SAT` via the concrete polynomial-time compiler
`WordTrans.compileProbToMajSAT`. -/
theorem pp_reduces_to_majsat {L : Word → Bool} (hPP : InPP L) :
    PolyManyOneRed L MAJ_SAT := by
  rcases hPP with ⟨M, hM⟩
  -- Pad 1 unused coin so `1 ≤ M1.coins x.length` holds unconditionally for all `x`.
  set m1Bound : PolyBound := M.coinBound.add (PolyBound.const 1)
  set M1 : ProbProg := ⟨.takeCoinsPoly M.coinBound M.prog, m1Bound⟩
  refine ⟨.compileProbToMajSAT M1.prog M1.coinBound, fun x => ?_⟩
  rw [eval_compileProbToMajSAT]
  set m := M1.coinBound.eval x.length
  have hm1 : 1 ≤ m := by
    have h := PolyBound.eval_add_ge M.coinBound (PolyBound.const 1) x.length
    rw [PolyBound.eval_const] at h
    exact le_trans (Nat.le_add_left 1 _) h
  have hmax : max 1 m = m := Nat.max_eq_right hm1
  set C := compileToCircuit M1.prog x m
  have hCwf : C.WellFormed := (compileToCircuit_spec M1.prog x m).1
  have hTwf : (tseitinCNF C).WellFormed := tseitinCNF_wellFormed hCwf
  have hV_ge : m ≤ (tseitinCNF C).numVars := by simp [tseitinCNF, C, compileToCircuit]
  have hPwf : (compilePPToMajCNF M1.prog M1.coinBound x).WellFormed := by
    unfold compilePPToMajCNF
    rw [hmax]
    exact padMajCNF_wellFormed hTwf hm1 hV_ge
  unfold MAJ_SAT
  rw [decodeCNF_encodeCNF hPwf]
  have hsat : satCount (compilePPToMajCNF M1.prog M1.coinBound x) =
      M1.accCount x + (2 ^ (tseitinCNF C).numVars - 2 ^ (m - 1)) := by
    unfold compilePPToMajCNF
    change satCount (padMajCNF (tseitinCNF (compileToCircuit M1.prog x (max 1 m))) (max 1 m)) = _
    rw [hmax, padMajCNF_satCount hTwf hm1 hV_ge, tseitinCNF_satCount_eq hCwf,
      compileToCircuit_accCount M1.prog M1.coinBound x]
  have hnv : (compilePPToMajCNF M1.prog M1.coinBound x).numVars = (tseitinCNF C).numVars + 1 := by
    unfold compilePPToMajCNF
    change (padMajCNF (tseitinCNF (compileToCircuit M1.prog x (max 1 m))) (max 1 m)).numVars = _
    rw [hmax]; rfl
  have hM1prob : M1.accProb x = M.accProb x := accProb_pad_tail_coins M (PolyBound.const 1) x
  have hiff : L x = true ↔ 2 ^ m < 2 * M1.accCount x := by
    rw [hM x, ← hM1prob, ProbProg.half_lt_accProb_iff]; rfl
  have hpow2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hle_pow : 2 ^ (m - 1) ≤ 2 ^ (tseitinCNF C).numVars :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hmaj_iff : 2 ^ (compilePPToMajCNF M1.prog M1.coinBound x).numVars <
      2 * satCount (compilePPToMajCNF M1.prog M1.coinBound x) ↔ 2 ^ m < 2 * M1.accCount x := by
    rw [hnv, hsat, Nat.pow_succ]
    omega
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, hmaj_iff]
  exact hiff

/-- **Gill (1977) Flagship Theorem (`MAJ_SAT` is `PP`-complete):**
`MAJ_SAT ∈ PP` and every `PP` language reduces to `MAJ_SAT` via a concrete polynomial-time
`WordTrans`. -/
theorem gill77_majsat_pp_complete : PPComplete MAJ_SAT :=
  ⟨majsat_in_pp, fun _ hPP => pp_reduces_to_majsat hPP⟩

/-- Polynomial-time many-one reduction `MAJ_SAT ≤_m^p THRESHOLD_SAT` via `WordTrans.majToThreshold`. -/
theorem majsat_reduces_to_threshold_sat : PolyManyOneRed MAJ_SAT THRESHOLD_SAT := by
  refine ⟨.majToThreshold, fun x => ?_⟩
  unfold MAJ_SAT THRESHOLD_SAT
  simp only [WordTrans.eval]
  cases hdec : decodeCNF x with
  | none =>
      have hwf0 : (CNFFormula.mk 1 [[Lit.pos 0], [Lit.negLit 0]]).WellFormed := by
        intro c hc l hl
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl <;>
          (simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl; subst hl;
           simp [Lit.pos, Lit.negLit])
      rw [decodeThreshold_encodeThreshold hwf0 0]
      have h0 : satCount (CNFFormula.mk 1 [[Lit.pos 0], [Lit.negLit 0]]) = 0 := by decide
      simp [h0]
  | some φ =>
      obtain ⟨hwf, _⟩ := decodeCNF_sound hdec
      set k := if φ.numVars = 0 then 0 else 2 ^ (φ.numVars - 1)
      rw [decodeThreshold_encodeThreshold hwf k]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      by_cases hn : φ.numVars = 0
      · simp only [k, hn, ↓reduceIte, Nat.pow_zero]; omega
      · simp only [k, hn, ↓reduceIte]
        have hpow : 2 ^ φ.numVars = 2 * 2 ^ (φ.numVars - 1) := by
          conv_lhs => rw [show φ.numVars = (φ.numVars - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega

/-- Reflexivity of `PolyManyOneRed`. -/
theorem PolyManyOneRed.refl (A : Word → Bool) : PolyManyOneRed A A :=
  ⟨.id, fun _ => by simp [WordTrans.eval]⟩

/-- Transitivity of `PolyManyOneRed`. -/
theorem PolyManyOneRed.trans {A B C : Word → Bool}
    (h1 : PolyManyOneRed A B) (h2 : PolyManyOneRed B C) : PolyManyOneRed A C := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  exact ⟨.comp f g, fun x => by simp [WordTrans.eval, hf x, hg (f.eval x)]⟩

/-- **Gill (1977) Flagship Theorem (`THRESHOLD_SAT` is `PP`-complete):**
`THRESHOLD_SAT ∈ PP` and every `PP` language reduces to `THRESHOLD_SAT` via `≤_m^p`. -/
theorem gill77_threshold_sat_pp_complete : PPComplete THRESHOLD_SAT :=
  ⟨threshold_sat_in_pp, fun _ hPP =>
    (pp_reduces_to_majsat hPP).trans majsat_reduces_to_threshold_sat⟩

/-! ## Section 4: `≤_m^p` Closures, Boolean Closures, and `P^{PP[1]} = PP` -/

/-- Exact acceptance-probability invariance under `WordProg.precomp f (.takeCoinsPoly M.coinBound M.prog)`:
for any polynomial bound `cOut` dominating `M.coinBound.eval (f.eval x).length`, pulling back `M`
along `f` preserves `accProb` identically. -/
theorem accProb_precomp_take (M : ProbProg) (f : WordTrans) (cOut : PolyBound) (x : Word)
    (hle : M.coinBound.eval (f.eval x).length ≤ cOut.eval x.length) :
    (ProbProg.mk (.precomp f (.takeCoinsPoly M.coinBound M.prog)) cOut).accProb x =
      M.accProb (f.eval x) := by
  set m := M.coinBound.eval (f.eval x).length
  set mBig := cOut.eval x.length
  set d := mBig - m
  have hsum : m + d = mBig := by omega
  set M' : ProbProg := ⟨.precomp f (.takeCoinsPoly M.coinBound M.prog), cOut⟩
  have hcnt : M'.accCount x = M.accCount (f.eval x) * 2 ^ d := by
    unfold ProbProg.accCount ProbProg.coins
    simp only [M', WordProg.eval]
    change (Finset.univ.filter fun r : Fin (2 ^ mBig) =>
        M.prog.eval (f.eval x) ((bitsOfFin mBig r).take m) = true).card = _
    have hcast :
        (Finset.univ.filter fun r : Fin (2 ^ mBig) =>
          M.prog.eval (f.eval x) ((bitsOfFin mBig r).take m) = true).card =
        (Finset.univ.filter fun r : Fin (2 ^ (m + d)) =>
          M.prog.eval (f.eval x) ((bitsOfFin (m + d) r).take m) = true).card := by
      revert hsum; generalize mBig = mb; intro hs; subst hs; rfl
    rw [hcast]
    simpa [ProbProg.accCount, ProbProg.coins, m] using
      card_filter_take_prefix m d (fun w => M.prog.eval (f.eval x) w = true)
  unfold ProbProg.accProb
  rw [hcnt]
  change ((M.accCount (f.eval x) * 2 ^ d : Nat) : ℚ) / (2 ^ mBig : ℚ) =
    (M.accCount (f.eval x) : ℚ) / (2 ^ m : ℚ)
  rw [← hsum, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hdpos : (2 ^ d : ℚ) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ hdpos]

/-- Helper constructing a `PolyBound` dominating `b.eval (f.eval x).length` for any `WordTrans` `f`. -/
private theorem exists_pullback_coinBound (b : PolyBound) (f : WordTrans) :
    ∃ cOut : PolyBound, ∀ x : Word, b.eval (f.eval x).length ≤ cOut.eval x.length := by
  obtain ⟨c, k, hfb⟩ := f.poly_bound
  refine ⟨b.comp ⟨c, k⟩, fun x => ?_⟩
  have hlen : (f.eval x).length ≤ (PolyBound.mk c k).eval x.length := (hfb x).2
  have hmono : b.eval (f.eval x).length ≤ b.eval ((PolyBound.mk c k).eval x.length) :=
    PolyBound.eval_mono b hlen
  exact le_trans hmono (PolyBound.eval_comp_ge b ⟨c, k⟩ x.length)

/-- `P` is closed under `≤_m^p`. -/
theorem gill77_p_closed_under_many_one {A B : Word → Bool}
    (hred : PolyManyOneRed A B) (hB : InP B) : InP A := by
  rcases hred with ⟨f, hf⟩
  rcases hB with ⟨p, hp⟩
  exact ⟨.precomp f p, fun x => by simp [WordProg.eval, hf x, hp (f.eval x)]⟩

/-- `PP` is closed under `≤_m^p` (`gill77_pp_closed_under_many_one`). -/
theorem gill77_pp_closed_under_many_one {A B : Word → Bool}
    (hred : PolyManyOneRed A B) (hB : InPP B) : InPP A := by
  rcases hred with ⟨f, hf⟩
  rcases hB with ⟨M, hM⟩
  obtain ⟨cOut, hcOut⟩ := exists_pullback_coinBound M.coinBound f
  refine ⟨⟨.precomp f (.takeCoinsPoly M.coinBound M.prog), cOut⟩, fun x => ?_⟩
  rw [accProb_precomp_take M f cOut x (hcOut x), hf x]
  exact hM (f.eval x)

/-- **Collapse Equivalence:** `PP = P` iff `MAJ_SAT ∈ P`. -/
theorem p_eq_pp_iff_majsat_in_p :
    (∀ L : Word → Bool, InPP L → InP L) ↔ InP MAJ_SAT := by
  constructor
  · intro h; exact h MAJ_SAT majsat_in_pp
  · intro hP L hPP
    exact gill77_p_closed_under_many_one (pp_reduces_to_majsat hPP) hP

/-- `RP` is closed under `≤_m^p`. -/
theorem gill77_rp_closed_under_many_one {A B : Word → Bool}
    (hred : PolyManyOneRed A B) (hB : InRP B) : InRP A := by
  rcases hred with ⟨f, hf⟩
  rcases hB with ⟨M, hM⟩
  obtain ⟨cOut, hcOut⟩ := exists_pullback_coinBound M.coinBound f
  refine ⟨⟨.precomp f (.takeCoinsPoly M.coinBound M.prog), cOut⟩, fun x => ?_⟩
  rw [accProb_precomp_take M f cOut x (hcOut x), hf x]
  exact hM (f.eval x)

/-- `co-RP` is closed under `≤_m^p`. -/
theorem gill77_corp_closed_under_many_one {A B : Word → Bool}
    (hred : PolyManyOneRed A B) (hB : InCoRP B) : InCoRP A := by
  rcases hred with ⟨f, hf⟩
  exact gill77_rp_closed_under_many_one ⟨f, fun x => by simp [complLang, hf x]⟩ hB

/-- `ZPP` is closed under `≤_m^p`. -/
theorem gill77_zpp_closed_under_many_one {A B : Word → Bool}
    (hred : PolyManyOneRed A B) (hB : InZPP B) : InZPP A := by
  obtain ⟨hRP, hCoRP⟩ := (gill77_zpp_eq_rp_inter_corp B).mp hB
  exact (gill77_zpp_eq_rp_inter_corp A).mpr
    ⟨gill77_rp_closed_under_many_one hred hRP, gill77_corp_closed_under_many_one hred hCoRP⟩

/-- `BPP` is closed under `≤_m^p`. -/
theorem gill77_bpp_closed_under_many_one {A B : Word → Bool}
    (hred : PolyManyOneRed A B) (hB : InBPP B) : InBPP A := by
  rcases hred with ⟨f, hf⟩
  rcases hB with ⟨M, hM⟩
  obtain ⟨cOut, hcOut⟩ := exists_pullback_coinBound M.coinBound f
  refine ⟨⟨.precomp f (.takeCoinsPoly M.coinBound M.prog), cOut⟩, fun x => ?_⟩
  rw [accProb_precomp_take M f cOut x (hcOut x), hf x]
  exact hM (f.eval x)

/-- `NP` is closed under `≤_m^p`. -/
theorem gill77_np_closed_under_many_one {A B : Word → Bool}
    (hred : PolyManyOneRed A B) (hB : InNP B) : InNP A := by
  rcases hred with ⟨f, hf⟩
  rcases hB with ⟨V, wBound, hV⟩
  obtain ⟨cOut, hcOut⟩ := exists_pullback_coinBound wBound f
  refine ⟨.precomp f (.takeCoinsPoly wBound V), cOut, fun x => ?_⟩
  rw [hf x, hV (f.eval x)]
  set m := wBound.eval (f.eval x).length
  set mBig := cOut.eval x.length
  have hle : m ≤ mBig := hcOut x
  constructor
  · rintro ⟨w, hwlen, hacc⟩
    refine ⟨w ++ List.replicate (mBig - m) false, by simp [hwlen]; omega, ?_⟩
    simp only [WordProg.eval]
    rw [List.take_left' hwlen]; exact hacc
  · rintro ⟨w, hwlen, hacc⟩
    simp only [WordProg.eval] at hacc
    exact ⟨w.take m, by rw [List.length_take, hwlen]; omega, hacc⟩

/-- Helper: exact acceptance probability of combining two independent `ProbProg`s with `and` on
disjoint coin blocks (`m1 + m2` inside `cTot = c1.add c2`). -/
theorem accProb_indep_and (M₁ M₂ : ProbProg) (x : Word) :
    let cTot := M₁.coinBound.add M₂.coinBound
    let M : ProbProg :=
      ⟨.and (.takeCoinsPoly M₁.coinBound M₁.prog)
            (.shiftCoinsPoly M₁.coinBound (.takeCoinsPoly M₂.coinBound M₂.prog)),
       cTot⟩
    M.accProb x = M₁.accProb x * M₂.accProb x := by
  intro cTot M
  set m₁ := M₁.coinBound.eval x.length
  set m₂ := M₂.coinBound.eval x.length
  set mTot := cTot.eval x.length
  have hm12 : m₁ + m₂ ≤ mTot := PolyBound.eval_add_ge M₁.coinBound M₂.coinBound x.length
  set d := mTot - (m₁ + m₂)
  have hsum : (m₁ + m₂) + d = mTot := by omega
  have hcnt : M.accCount x = (M₁.accCount x * M₂.accCount x) * 2 ^ d := by
    unfold ProbProg.accCount ProbProg.coins
    simp only [M, WordProg.eval, Bool.and_eq_true]
    change (Finset.univ.filter fun r : Fin (2 ^ mTot) =>
        M₁.prog.eval x ((bitsOfFin mTot r).take m₁) = true ∧
        M₂.prog.eval x (((bitsOfFin mTot r).drop m₁).take m₂) = true).card = _
    have hcast :
        (Finset.univ.filter fun r : Fin (2 ^ mTot) =>
          M₁.prog.eval x ((bitsOfFin mTot r).take m₁) = true ∧
          M₂.prog.eval x (((bitsOfFin mTot r).drop m₁).take m₂) = true).card =
        (Finset.univ.filter fun r : Fin (2 ^ ((m₁ + m₂) + d)) =>
          M₁.prog.eval x ((bitsOfFin ((m₁ + m₂) + d) r).take m₁) = true ∧
          M₂.prog.eval x (((bitsOfFin ((m₁ + m₂) + d) r).drop m₁).take m₂) = true).card := by
      revert hsum; generalize mTot = mt; intro hs; subst hs; rfl
    rw [hcast]
    have htake : ∀ r : Fin (2 ^ ((m₁ + m₂) + d)),
        (M₁.prog.eval x ((bitsOfFin ((m₁ + m₂) + d) r).take m₁) = true ∧
          M₂.prog.eval x (((bitsOfFin ((m₁ + m₂) + d) r).drop m₁).take m₂) = true) ↔
        (M₁.prog.eval x (((bitsOfFin ((m₁ + m₂) + d) r).take (m₁ + m₂)).take m₁) = true ∧
          M₂.prog.eval x ((((bitsOfFin ((m₁ + m₂) + d) r).take (m₁ + m₂)).drop m₁).take m₂) =
            true) := fun r => by
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right m₁ m₂),
        List.drop_take, Nat.add_sub_cancel_left, List.take_take, Nat.min_self]
    rw [congrArg Finset.card (Finset.filter_congr fun r _ => htake r),
      card_filter_take_prefix (m₁ + m₂) d
        (fun w => M₁.prog.eval x (w.take m₁) = true ∧ M₂.prog.eval x ((w.drop m₁).take m₂) = true)]
    congr 1
    have hbij := card_filter_equiv (splitCoinEquiv m₁ m₂)
      (fun w => M₁.prog.eval x ((bitsOfFin (m₁ + m₂) w).take m₁) = true ∧
        M₂.prog.eval x (((bitsOfFin (m₁ + m₂) w).drop m₁).take m₂) = true)
      (fun p => M₁.prog.eval x (bitsOfFin m₁ p.1) = true ∧
        M₂.prog.eval x (bitsOfFin m₂ p.2) = true)
      (fun w => by
        have hw : w = (splitCoinEquiv m₁ m₂).symm (splitCoinEquiv m₁ m₂ w) := by simp
        conv_lhs => rw [hw, bitsOfFin_splitCoinEquiv_symm,
          List.take_left' (bitsOfFin_length m₁ _),
          List.drop_left' (bitsOfFin_length m₁ _),
          List.take_of_length_le (le_of_eq (bitsOfFin_length m₂ _))])
    rw [hbij]
    have hprod :
        (Finset.univ.filter fun p : Fin (2 ^ m₁) × Fin (2 ^ m₂) =>
          M₁.prog.eval x (bitsOfFin m₁ p.1) = true ∧ M₂.prog.eval x (bitsOfFin m₂ p.2) = true) =
        (Finset.univ.filter fun r₁ : Fin (2 ^ m₁) => M₁.prog.eval x (bitsOfFin m₁ r₁) = true) ×ˢ
        (Finset.univ.filter fun r₂ : Fin (2 ^ m₂) => M₂.prog.eval x (bitsOfFin m₂ r₂) = true) := by
      ext p; simp
    rw [hprod, Finset.card_product]
  unfold ProbProg.accProb
  rw [hcnt]
  change (((M₁.accCount x * M₂.accCount x) * 2 ^ d : Nat) : ℚ) / (2 ^ mTot : ℚ) =
    (M₁.accCount x : ℚ) / (2 ^ m₁ : ℚ) * ((M₂.accCount x : ℚ) / (2 ^ m₂ : ℚ))
  rw [← hsum, pow_add, pow_add]
  push_cast
  have h1 : (2 ^ m₁ : ℚ) ≠ 0 := by positivity
  have h2 : (2 ^ m₂ : ℚ) ≠ 0 := by positivity
  have h3 : (2 ^ d : ℚ) ≠ 0 := by positivity
  field_simp

/-- Helper: exact acceptance probability of combining two independent `ProbProg`s with `or` on
disjoint coin blocks (`1 - (1 - p₁) * (1 - p₂)`). -/
theorem accProb_indep_or (M₁ M₂ : ProbProg) (x : Word) :
    let cTot := M₁.coinBound.add M₂.coinBound
    let M : ProbProg :=
      ⟨.or (.takeCoinsPoly M₁.coinBound M₁.prog)
           (.shiftCoinsPoly M₁.coinBound (.takeCoinsPoly M₂.coinBound M₂.prog)),
       cTot⟩
    M.accProb x = M₁.accProb x + M₂.accProb x - M₁.accProb x * M₂.accProb x := by
  intro cTot M
  set N₁ : ProbProg := ⟨.not M₁.prog, M₁.coinBound⟩
  set N₂ : ProbProg := ⟨.not M₂.prog, M₂.coinBound⟩
  have hand := accProb_indep_and N₁ N₂ x
  have hdeMorgan : 1 - M.accProb x =
      (ProbProg.mk (.and (.takeCoinsPoly N₁.coinBound N₁.prog)
        (.shiftCoinsPoly N₁.coinBound (.takeCoinsPoly N₂.coinBound N₂.prog))) cTot).accProb x := by
    rw [← ProbProg.accProb_not]
    unfold ProbProg.accProb ProbProg.accCount ProbProg.coins
    refine congrArg (fun n : Nat => (n : ℚ) / (2 ^ cTot.eval x.length : ℚ)) ?_
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
    simp [M, N₁, N₂, WordProg.eval, Bool.not_or]
  dsimp only at hand
  rw [hand, ProbProg.accProb_not, ProbProg.accProb_not] at hdeMorgan
  linarith

/-- `RP` is closed under union (`fun x => A x || B x`). -/
theorem gill77_rp_closed_under_union {A B : Word → Bool}
    (hA : InRP A) (hB : InRP B) : InRP (fun x => A x || B x) := by
  rcases hA with ⟨M₁, hM₁⟩
  rcases hB with ⟨M₂, hM₂⟩
  set cTot := M₁.coinBound.add M₂.coinBound
  set M : ProbProg :=
    ⟨.or (.takeCoinsPoly M₁.coinBound M₁.prog)
         (.shiftCoinsPoly M₁.coinBound (.takeCoinsPoly M₂.coinBound M₂.prog)),
     cTot⟩
  refine ⟨M, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [accProb_indep_or]
    have h1 := M₁.accProb_nonneg x; have h2 := M₂.accProb_nonneg x
    have h1' := M₁.accProb_le_one x; have h2' := M₂.accProb_le_one x
    rw [Bool.or_eq_true] at h
    rcases h with hAx | hBx
    · have := (hM₁ x).1 hAx; nlinarith
    · have := (hM₂ x).1 hBx; nlinarith
  · rw [accProb_indep_or]
    rw [Bool.or_eq_false_iff] at h
    rw [(hM₁ x).2 h.1, (hM₂ x).2 h.2]; norm_num

/-- `RP` is closed under intersection (`fun x => A x && B x`). -/
theorem gill77_rp_closed_under_inter {A B : Word → Bool}
    (hA : InRP A) (hB : InRP B) : InRP (fun x => A x && B x) := by
  obtain ⟨M₁, hM₁⟩ := rp_error_amplification (by norm_num) (by norm_num) hA (PolyBound.const 2)
  obtain ⟨M₂, hM₂⟩ := rp_error_amplification (by norm_num) (by norm_num) hB (PolyBound.const 2)
  set cTot := M₁.coinBound.add M₂.coinBound
  set M : ProbProg :=
    ⟨.and (.takeCoinsPoly M₁.coinBound M₁.prog)
          (.shiftCoinsPoly M₁.coinBound (.takeCoinsPoly M₂.coinBound M₂.prog)),
     cTot⟩
  refine ⟨M, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [accProb_indep_and]
    rw [Bool.and_eq_true] at h
    have h1 := (hM₁ x).1 h.1; have h2 := (hM₂ x).1 h.2
    simp only [PolyBound.eval_const] at h1 h2
    norm_num at h1 h2
    nlinarith
  · rw [accProb_indep_and]
    rw [Bool.and_eq_false_iff] at h
    rcases h with hAf | hBf
    · rw [(hM₁ x).2 hAf, zero_mul]
    · rw [(hM₂ x).2 hBf, mul_zero]

/-- `co-RP` is closed under union (`fun x => A x || B x`). -/
theorem gill77_corp_closed_under_union {A B : Word → Bool}
    (hA : InCoRP A) (hB : InCoRP B) : InCoRP (fun x => A x || B x) := by
  have h := gill77_rp_closed_under_inter hA hB
  have heq : (fun x => complLang A x && complLang B x) = complLang (fun x => A x || B x) := by
    funext x; simp [complLang, Bool.not_or]
  change InRP (complLang (fun x => A x || B x))
  rwa [← heq]

/-- `co-RP` is closed under intersection (`fun x => A x && B x`). -/
theorem gill77_corp_closed_under_inter {A B : Word → Bool}
    (hA : InCoRP A) (hB : InCoRP B) : InCoRP (fun x => A x && B x) := by
  have h := gill77_rp_closed_under_union hA hB
  have heq : (fun x => complLang A x || complLang B x) = complLang (fun x => A x && B x) := by
    funext x; simp [complLang, Bool.not_and]
  change InRP (complLang (fun x => A x && B x))
  rwa [← heq]

/-- `ZPP` is closed under complementation. -/
theorem gill77_zpp_closed_under_compl {L : Word → Bool} (hZ : InZPP L) :
    InZPP (complLang L) := by
  obtain ⟨hRP, hCoRP⟩ := (gill77_zpp_eq_rp_inter_corp L).mp hZ
  have hcc : complLang (complLang L) = L := by funext x; simp [complLang]
  refine (gill77_zpp_eq_rp_inter_corp (complLang L)).mpr ⟨hCoRP, ?_⟩
  change InRP (complLang (complLang L))
  rwa [hcc]

/-- `ZPP` is closed under union (`fun x => A x || B x`). -/
theorem gill77_zpp_closed_under_union {A B : Word → Bool}
    (hA : InZPP A) (hB : InZPP B) : InZPP (fun x => A x || B x) := by
  obtain ⟨hAr, hAc⟩ := (gill77_zpp_eq_rp_inter_corp A).mp hA
  obtain ⟨hBr, hBc⟩ := (gill77_zpp_eq_rp_inter_corp B).mp hB
  exact (gill77_zpp_eq_rp_inter_corp _).mpr
    ⟨gill77_rp_closed_under_union hAr hBr, gill77_corp_closed_under_union hAc hBc⟩

/-- `ZPP` is closed under intersection (`fun x => A x && B x`). -/
theorem gill77_zpp_closed_under_inter {A B : Word → Bool}
    (hA : InZPP A) (hB : InZPP B) : InZPP (fun x => A x && B x) := by
  obtain ⟨hAr, hAc⟩ := (gill77_zpp_eq_rp_inter_corp A).mp hA
  obtain ⟨hBr, hBc⟩ := (gill77_zpp_eq_rp_inter_corp B).mp hB
  exact (gill77_zpp_eq_rp_inter_corp _).mpr
    ⟨gill77_rp_closed_under_inter hAr hBr, gill77_corp_closed_under_inter hAc hBc⟩

/-- `BPP` is closed under complementation. -/
theorem gill77_bpp_closed_under_compl {L : Word → Bool} (hB : InBPP L) :
    InBPP (complLang L) := by
  rcases hB with ⟨M, hM⟩
  refine ⟨⟨.not M.prog, M.coinBound⟩, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [ProbProg.accProb_not]
    simp only [complLang, Bool.not_eq_true'] at h
    linarith [(hM x).2 h]
  · rw [ProbProg.accProb_not]
    simp only [complLang, Bool.not_eq_false'] at h
    linarith [(hM x).1 h]

/-- `BPP` is closed under intersection (`fun x => A x && B x`). -/
theorem gill77_bpp_closed_under_inter {A B : Word → Bool}
    (hA : InBPP A) (hB : InBPP B) : InBPP (fun x => A x && B x) := by
  obtain ⟨M₁, hM₁⟩ := bpp_error_amplification (by norm_num) (by norm_num) hA (PolyBound.const 3)
  obtain ⟨M₂, hM₂⟩ := bpp_error_amplification (by norm_num) (by norm_num) hB (PolyBound.const 3)
  set cTot := M₁.coinBound.add M₂.coinBound
  set M : ProbProg :=
    ⟨.and (.takeCoinsPoly M₁.coinBound M₁.prog)
          (.shiftCoinsPoly M₁.coinBound (.takeCoinsPoly M₂.coinBound M₂.prog)),
     cTot⟩
  refine ⟨M, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [accProb_indep_and]
    rw [Bool.and_eq_true] at h
    have h1 := (hM₁ x).1 h.1; have h2 := (hM₂ x).1 h.2
    simp only [PolyBound.eval_const] at h1 h2
    norm_num at h1 h2
    nlinarith
  · rw [accProb_indep_and]
    rw [Bool.and_eq_false_iff] at h
    have h10 := M₁.accProb_nonneg x; have h20 := M₂.accProb_nonneg x
    have h11 := M₁.accProb_le_one x; have h21 := M₂.accProb_le_one x
    rcases h with hAf | hBf
    · have h1 := (hM₁ x).2 hAf; simp only [PolyBound.eval_const] at h1; norm_num at h1; nlinarith
    · have h2 := (hM₂ x).2 hBf; simp only [PolyBound.eval_const] at h2; norm_num at h2; nlinarith

/-- `BPP` is closed under union (`fun x => A x || B x`). -/
theorem gill77_bpp_closed_under_union {A B : Word → Bool}
    (hA : InBPP A) (hB : InBPP B) : InBPP (fun x => A x || B x) := by
  have h := gill77_bpp_closed_under_compl
    (gill77_bpp_closed_under_inter (gill77_bpp_closed_under_compl hA)
      (gill77_bpp_closed_under_compl hB))
  have heq : complLang (fun x => complLang A x && complLang B x) = (fun x => A x || B x) := by
    funext x; simp [complLang]
  rwa [heq] at h

/-- Single-query `P^{PP[1]}` oracle class: a polynomial-time base machine computes a single query
`qTrans.eval x` to a `PP` oracle `A`, and post-processes the oracle answer bit via polynomial-time
branches `(pTrue, pFalse)`. -/
def InPPP1 (L : Word → Bool) : Prop :=
  ∃ (A : Word → Bool) (qTrans : WordTrans) (pTrue pFalse : WordProg),
    InPP A ∧
    ∀ x : Word, L x = (if A (qTrans.eval x) then pTrue.eval x [] else pFalse.eval x [])

/-- **`P^{PP[1]} = PP`:**
Because `PP` is closed under complement (`PP = co-PP`) and `≤_m^p`, one truth-table query to a
`PP` oracle adds zero power beyond `PP`. -/
theorem gill77_p_pp1_eq_pp (L : Word → Bool) : InPPP1 L ↔ InPP L := by
  constructor
  · rintro ⟨A, qTrans, pTrue, pFalse, hA, hL⟩
    have hAq : InPP (fun x => A (qTrans.eval x)) :=
      gill77_pp_closed_under_many_one ⟨qTrans, fun _ => rfl⟩ hA
    have hAqN : InPP (complLang (fun x => A (qTrans.eval x))) :=
      gill77_pp_closed_under_complement hAq
    rcases hAq with ⟨M1, hM1⟩
    rcases hAqN with ⟨M0, hM0⟩
    set cTot := M1.coinBound.add M0.coinBound
    set M1p : ProbProg := ⟨.takeCoinsPoly M1.coinBound M1.prog, cTot⟩
    set M0p : ProbProg := ⟨.takeCoinsPoly M0.coinBound M0.prog, cTot⟩
    set pT0 : WordProg := .takeCoinsPoly (PolyBound.const 0) pTrue
    set pF0 : WordProg := .takeCoinsPoly (PolyBound.const 0) pFalse
    set M : ProbProg :=
      ⟨.ite pT0
          (.ite pF0 (.const true) M1p.prog)
          (.ite pF0 M0p.prog (.const false)),
       cTot⟩
    refine ⟨M, fun x => ?_⟩
    have hM1p : M1p.accProb x = M1.accProb x := accProb_pad_tail_coins M1 M0.coinBound x
    have hM0p : M0p.accProb x = M0.accProb x := by
      have hpad := accProb_precomp_take M0 .id cTot x
        (by
          simp only [WordTrans.eval]
          exact le_trans (Nat.le_add_left _ _) (PolyBound.eval_add_ge M1.coinBound M0.coinBound x.length))
      have heq : (ProbProg.mk (.precomp .id (.takeCoinsPoly M0.coinBound M0.prog)) cTot).accProb x =
          M0p.accProb x := by
        unfold ProbProg.accProb ProbProg.accCount ProbProg.coins
        refine congrArg (fun n : Nat => (n : ℚ) / (2 ^ cTot.eval x.length : ℚ)) ?_
        refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
        simp [M0p, WordProg.eval, WordTrans.eval]
      simpa [heq, WordTrans.eval] using hpad
    rw [hL x]
    cases hpt : pTrue.eval x [] <;> cases hpf : pFalse.eval x []
    · -- `false, false`: `L x = false`, `M` always outputs `false`, `accProb = 0`.
      have h0 : M.accProb x = 0 := by
        unfold ProbProg.accProb ProbProg.accCount ProbProg.coins
        have he : (Finset.univ.filter fun r : Fin (2 ^ cTot.eval x.length) =>
            M.prog.eval x (bitsOfFin (cTot.eval x.length) r) = true) = ∅ := by
          ext r
          simp [M, pT0, pF0, WordProg.eval, PolyBound.eval_const, List.take_zero, hpt, hpf]
        rw [he]; simp
      rw [h0]; cases A (qTrans.eval x) <;> norm_num
    · -- `false, true`: `L x = !A(qTrans x)`, `M` agrees with `M0p`!
      have heq : M.accProb x = M0p.accProb x := by
        unfold ProbProg.accProb ProbProg.accCount ProbProg.coins
        refine congrArg (fun n : Nat => (n : ℚ) / (2 ^ cTot.eval x.length : ℚ)) ?_
        refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
        simp [M, M0p, pT0, pF0, WordProg.eval, PolyBound.eval_const, List.take_zero, hpt, hpf]
      rw [heq, hM0p, ← hM0 x]
      cases hAq : A (qTrans.eval x) <;> simp [hAq, complLang]
    · -- `true, false`: `L x = A(qTrans x)`, `M` agrees with `M1p`!
      have heq : M.accProb x = M1p.accProb x := by
        unfold ProbProg.accProb ProbProg.accCount ProbProg.coins
        refine congrArg (fun n : Nat => (n : ℚ) / (2 ^ cTot.eval x.length : ℚ)) ?_
        refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
        simp [M, M1p, pT0, pF0, WordProg.eval, PolyBound.eval_const, List.take_zero, hpt, hpf]
      rw [heq, hM1p, ← hM1 x]
      cases hAq : A (qTrans.eval x) <;> simp [hAq]
    · -- `true, true`: `L x = true`, `M` always outputs `true`, `accProb = 1`.
      have h1 : M.accProb x = 1 := by
        unfold ProbProg.accProb ProbProg.accCount ProbProg.coins
        have hu : (Finset.univ.filter fun r : Fin (2 ^ cTot.eval x.length) =>
            M.prog.eval x (bitsOfFin (cTot.eval x.length) r) = true) = Finset.univ := by
          ext r
          simp [M, pT0, pF0, WordProg.eval, PolyBound.eval_const, List.take_zero, hpt, hpf]
        rw [hu, Finset.card_univ, Fintype.card_fin]
        have hpos : (2 ^ cTot.eval x.length : ℚ) ≠ 0 := by positivity
        rw [Nat.cast_pow, Nat.cast_ofNat, div_self hpos]
      rw [h1]; cases A (qTrans.eval x) <;> norm_num
  · intro hPP
    exact ⟨L, .id, .const true, .const false, hPP, fun x => by
      cases h : L x <;> simp [h, WordProg.eval, WordTrans.eval]⟩

end PNP.Gill77PPCompletenessAndClosuresCore
