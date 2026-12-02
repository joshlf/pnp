/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OgiwaraWatanabeTreePruningCore

/-!
# Ogiwara–Watanabe (1991) `P = NP` Collapse from Sparse `btt`-Reducible `SAT`

This module compiles the Ogiwara–Watanabe tree-pruning algorithm from
`PNP.OgiwaraWatanabeTreePruningCore` into an explicit clocked `CorePolyTimeFn` /
`BinaryMachine` polynomial-time solver for `SATCertificate.satWord`, proving:

1. **Polynomial-Time Word-List and Iteration Combinators:**
   Provides `CorePolyTimeFn`-certified combinators over `encodeWordList`-packed lists,
   unary counts (`List.replicate n true`), and bounded `Nat.repeat` loops.
2. **Word-Level Compilation of `restrictSpec` and `owPruneToBound`:**
   Compiles `QuerySpec` variable restriction, `pruneZero`, `greedyDisjoint`, and
   recursive `owPruneToBound` for any fixed constant query count `k : Nat`, matching
   the combinatorial specification verbatim.
3. **Ogiwara–Watanabe Bisection Solver (`owSatSolver`):**
   Runs `m = (leadingTrues x).length` binary interval-splitting and pruning rounds
   in `CorePolyTimeFn`, proving `owSatSolver_eq_satWord` and deriving
   `ogiwara_watanabe_ktt_sparse_implies_inP_satWord` (`InP satWord`).
4. **Main Collapse Theorems, Corollaries, and Scope Bounds:**
   Derives `ogiwara_watanabe_ktt_sparse_implies_p_eq_np`, arbitrary `NP`-hard transfer,
   Mahaney (1982), Fortune (1979), bounded disjunctive/conjunctive (`k-dtt`/`k-ctt`)
   collapses, contrapositive `P ≠ NP` non-reducibility, and quantitative `owBound k s`
   polynomial vs. factorial-exponential query-count bounds (`owBound_le_poly`,
   `owBound_ge_factorial_exp`; see `PNP.BoundedTruthTableSparseOW91Atlas` for the full
   `InPPoly` Karp–Lipton sparse-oracle contrast).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.OgiwaraWatanabePeqNPTheorem

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.OptimalProofSystems
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList length_le_encodeWordList)
open PNP.HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton (InPPoly ComputesSlice evalPure wordsOfLen mem_wordsOfLen_iff
  wordsOfLen_nodup inP_implies_inPPoly)
open PNP.SecondOrderPHHierarchy
open PNP.ProofSystemsWithAdvice hiding Word
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.YapThirdLevelCollapseCore (wordToNat wordToNat_testBit evalFormulaWord
  core_evalFormulaWord evalFormulaWord_encodeFormula evalFormulaWord_of_satWord_false
  core_headD_false core_isPairWord)
open PNP.ImpagliazzoFiveWorldsCore (InP InNP satInP_iff_inP inP_satWord_implies_all_inNP_inP)
open PNP.OgiwaraWatanabeLeftSetCore
open PNP.OgiwaraWatanabeTreePruningCore

/-! ## Section 1: Word-List Codecs and `CorePolyTimeFn` Iteration Combinators -/

/-- Canonical unary encoding of `n` as `n` `true` bits. -/
def unaryWord (n : Nat) : Word := List.replicate n true

/-- `unaryWord n` has exact bit length `n`. -/
@[simp] theorem unaryWord_length (n : Nat) : (unaryWord n).length = n := by
  simp [unaryWord]

/-- `unaryWord` is injective. -/
theorem unaryWord_inj {a b : Nat} (h : unaryWord a = unaryWord b) : a = b := by
  have := congrArg List.length h
  simpa [unaryWord] using this

private theorem isPairWord_elim {z : Word} (h : isPairWord z = true) :
    z = pairWord (fstWord z) (sndWord z) := by
  simp only [isPairWord, beq_iff_eq] at h
  exact h.symm

private theorem isPairWord_nil : isPairWord [] = false := by
  simp only [isPairWord, beq_eq_false_iff_ne]
  intro h
  have hl := congrArg List.length h
  rw [pairWord_length] at hl
  simp at hl

private theorem sndWord_lt_of_isPairWord {z : Word} (h : isPairWord z = true) :
    (sndWord z).length < z.length := by
  have heq := isPairWord_elim h
  conv_rhs => rw [heq]
  rw [pairWord_length]
  omega

/-- Inverse of `encodeWordList`: unpacks `pairWord`-encoded word lists into `List Word`. -/
def decodeWordList (z : Word) : List Word :=
  if h : isPairWord z = true then
    have : (sndWord z).length < z.length := sndWord_lt_of_isPairWord h
    fstWord z :: decodeWordList (sndWord z)
  else []
termination_by z.length

/-- `decodeWordList [] = []`. -/
@[simp] theorem decodeWordList_nil : decodeWordList [] = [] := by
  rw [decodeWordList]
  simp [isPairWord_nil]

/-- `decodeWordList (pairWord w rest) = w :: decodeWordList rest`. -/
@[simp] theorem decodeWordList_pairWord (w rest : Word) :
    decodeWordList (pairWord w rest) = w :: decodeWordList rest := by
  rw [decodeWordList]
  have h : isPairWord (pairWord w rest) = true := isPairWord_pairWord w rest
  simp [h, fstWord_pairWord, sndWord_pairWord]

/-- `decodeWordList` left-inverts `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList :
    ∀ ws : List Word, decodeWordList (encodeWordList ws) = ws
  | [] => decodeWordList_nil
  | w :: ws => by
      rw [encodeWordList, decodeWordList_pairWord, decodeWordList_encodeWordList ws]

private theorem length_decodeWordList_aux :
    ∀ (n : Nat) (z : Word), z.length ≤ n → (decodeWordList z).length ≤ z.length
  | 0, z, hz => by
      have hz0 : z = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hz)
      subst hz0; simp
  | n + 1, z, hz => by
      rw [decodeWordList]
      by_cases hp : isPairWord z = true
      · simp only [hp, ↓reduceDIte, List.length_cons]
        have hlt := sndWord_lt_of_isPairWord hp
        have ih := length_decodeWordList_aux n (sndWord z) (by omega)
        omega
      · have hpf : isPairWord z = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceDIte, List.length_nil]
        exact Nat.zero_le _

/-- Length of `decodeWordList z` never exceeds `z.length`. -/
theorem length_decodeWordList_le (z : Word) : (decodeWordList z).length ≤ z.length :=
  length_decodeWordList_aux z.length z (Nat.le_refl _)

/-- Bit length of `encodeWordList (l₁ ++ l₂)` equals the sum of bit lengths. -/
theorem encodeWordList_append_length : ∀ l₁ l₂ : List Word,
    (encodeWordList (l₁ ++ l₂)).length =
      (encodeWordList l₁).length + (encodeWordList l₂).length
  | [], l₂ => by simp [encodeWordList]
  | w :: l₁, l₂ => by
      simp only [List.cons_append, encodeWordList, pairWord_length,
        encodeWordList_append_length l₁ l₂]
      omega

/-- Bit length of `encodeWordList l.reverse` equals `(encodeWordList l).length`. -/
theorem encodeWordList_reverse_length : ∀ l : List Word,
    (encodeWordList l.reverse).length = (encodeWordList l).length
  | [] => rfl
  | w :: l => by
      simp only [List.reverse_cons, encodeWordList_append_length]
      simp [encodeWordList, pairWord_length, encodeWordList_reverse_length l]
      omega

private theorem encodeWordList_decodeWordList_length_aux :
    ∀ (n : Nat) (z : Word), z.length ≤ n → (encodeWordList (decodeWordList z)).length ≤ z.length
  | 0, z, hz => by
      have hz0 : z = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hz)
      subst hz0; simp [encodeWordList]
  | n + 1, z, hz => by
      rw [decodeWordList]
      by_cases hp : isPairWord z = true
      · simp only [hp, ↓reduceDIte, encodeWordList, pairWord_length]
        have heq := isPairWord_elim hp
        have hlt := sndWord_lt_of_isPairWord hp
        have ih := encodeWordList_decodeWordList_length_aux n (sndWord z) (by omega)
        conv_rhs => rw [heq, pairWord_length]
        omega
      · have hpf : isPairWord z = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceDIte, encodeWordList, List.length_nil]
        exact Nat.zero_le _

/-- Re-encoding `decodeWordList z` never increases bit length above `z.length`. -/
theorem encodeWordList_decodeWordList_length_le (z : Word) :
    (encodeWordList (decodeWordList z)).length ≤ z.length :=
  encodeWordList_decodeWordList_length_aux z.length z (Nat.le_refl _)

/-- Length monotonicity for `encodeWordList` under `List.Sublist`. -/
theorem encodeWordList_sublist_length_le :
    ∀ {l₁ l₂ : List Word}, l₁.Sublist l₂ →
      (encodeWordList l₁).length ≤ (encodeWordList l₂).length
  | [], [], _ => Nat.le_refl 0
  | _, _ :: l₂, .cons _ hsub => by
      have ih := encodeWordList_sublist_length_le hsub
      simp only [encodeWordList, pairWord_length]
      omega
  | _ :: l₁, _ :: l₂, .cons_cons _ hsub => by
      have ih := encodeWordList_sublist_length_le hsub
      simp only [encodeWordList, pairWord_length]
      omega

private theorem getElem_cons_pos {α : Type} (x : α) (rest L : List α)
    (hL : L = x :: rest) :
    ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < L.length),
      L[k] = rest[k - 1]'(by subst hL; simp only [List.length_cons] at hk2; omega)
  | 0, hk1, _ => absurd hk1 (by omega)
  | _ + 1, _, _ => by subst hL; rfl

/-- A `Pairwise (<)` index list `< xs.length` maps to a `Sublist` of `xs`. -/
theorem map_pairwise_sublist {α : Type} [Inhabited α] :
    ∀ {xs : List α} {idxs : List Nat},
      idxs.Pairwise (· < ·) → (∀ i ∈ idxs, i < xs.length) →
      (idxs.map fun i => xs[i]!).Sublist xs := by
  intro xs; induction xs with
  | nil =>
      intro idxs _ hbd
      cases idxs with
      | nil => exact .slnil
      | cons i _ => have h := hbd i (by simp); simp at h
  | cons x rest ih =>
      intro idxs hp hbd; cases idxs with
      | nil => simp
      | cons i restIdx =>
          have hpc := List.pairwise_cons.mp hp; let L := x :: rest
          have shift_aux : ∀ (S : List Nat), S.Pairwise (· < ·) → (∀ j ∈ S, 1 ≤ j) → (∀ j ∈ S, j < L.length) →
              (S.map fun j => L[j]!) = ((S.map (· - 1)).map fun j => rest[j]!) ∧
              (S.map (· - 1)).Pairwise (· < ·) ∧ (∀ j ∈ S.map (· - 1), j < rest.length) := fun S hSp hS1 hSbd => by
            refine ⟨?_, ?_, ?_⟩
            · apply List.ext_getElem (by simp); intro u hu1 _
              have hu : u < S.length := by simpa using hu1
              have hpos := hS1 S[u] (List.getElem_mem _); have hlt := hSbd S[u] (List.getElem_mem _)
              have hrest_bd : S[u] - 1 < rest.length := by simp only [L, List.length_cons] at hlt; omega
              simp only [List.getElem_map]
              rw [getElem!_pos L S[u] hlt, getElem!_pos rest (S[u] - 1) hrest_bd]
              exact getElem_cons_pos x rest L rfl S[u] hpos hlt
            · rw [List.pairwise_map]; refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hSp
              have := hS1 a ha; have := hS1 b hb; omega
            · intro j hj; rcases List.mem_map.mp hj with ⟨u, hu, rfl⟩
              have := hS1 u hu; have hlt := hSbd u hu; simp only [L, List.length_cons] at hlt; omega
          cases i with
          | zero =>
              obtain ⟨hm, hpw', hbd'⟩ := shift_aux restIdx hpc.2 (fun j hj => by have := hpc.1 j hj; omega)
                (fun j hj => hbd j (by simp [hj]))
              simp only [List.map_cons]
              change L[0]! :: restIdx.map (fun j => L[j]!) |>.Sublist (x :: rest)
              rw [getElem!_pos L 0 (by simp [L]), hm]
              exact List.Sublist.cons_cons x (ih hpw' hbd')
          | succ i' =>
              let S := (i' + 1) :: restIdx
              have hS1 : ∀ j ∈ S, 1 ≤ j := fun j hj => by
                rcases List.mem_cons.mp hj with rfl | hj'
                · omega
                · have := hpc.1 j hj'; omega
              obtain ⟨hm, hpw', hbd'⟩ := shift_aux S hp hS1 hbd
              change (S.map fun j => L[j]!).Sublist (x :: rest)
              rw [hm]; exact List.Sublist.cons x (ih hpw' hbd')

private def foldWordListStepW (stepFn : Word → Word → Word → Word) (_b : Bool) (st u : Word) : Word :=
  let rem := fstWord st; let acc := sndWord st
  if isPairWord rem then pairWord (sndWord rem) (stepFn (fstWord rem) acc u) else st

private theorem foldl_foldWordListStepW (stepFn : Word → Word → Word → Word) (u : Word) :
    ∀ (ks rem acc : Word), (decodeWordList rem).length ≤ ks.length →
      sndWord (ks.foldl (fun a b => foldWordListStepW stepFn b a u) (pairWord rem acc)) =
        (decodeWordList rem).foldl (fun a w => stepFn w a u) acc
  | [], rem, acc, hlen => by
      have h0 : decodeWordList rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      simp [h0]
  | k :: ks, rem, acc, hlen => by
      by_cases hp : isPairWord rem = true
      · have hdec : decodeWordList rem = fstWord rem :: decodeWordList (sndWord rem) := by
          rw [decodeWordList]; simp [hp]
        have hlen' : (decodeWordList (sndWord rem)).length ≤ ks.length := by
          rw [hdec, List.length_cons] at hlen; simp only [List.length_cons] at hlen ⊢; omega
        have hstep : foldWordListStepW stepFn k (pairWord rem acc) u =
            pairWord (sndWord rem) (stepFn (fstWord rem) acc u) := by simp [foldWordListStepW, hp]
        rw [List.foldl_cons, hstep, hdec, List.foldl_cons]
        exact foldl_foldWordListStepW stepFn u ks (sndWord rem) (stepFn (fstWord rem) acc u) hlen'
      · have hpf : isPairWord rem = false := Bool.eq_false_iff.mpr hp
        have hdec : decodeWordList rem = [] := by rw [decodeWordList]; simp [hpf]
        have hstep : foldWordListStepW stepFn k (pairWord rem acc) u = pairWord rem acc := by
          simp [foldWordListStepW, hpf]
        rw [List.foldl_cons, hstep, hdec]
        simpa [hdec] using foldl_foldWordListStepW stepFn u ks rem acc (by simp [hdec])

/-- General bounded fold over `decodeWordList (xsFn u)` in `CorePolyTimeFn`. -/
theorem core_foldWordList {xsFn initFn : Word → Word} {stepFn : Word → Word → Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (Q : Word → Word → Word → Prop) (cB kB : Nat) (hQ0 : ∀ u, Q u (xsFn u) (initFn u))
    (hQstep : ∀ u rem acc, rem.length ≤ (xsFn u).length → isPairWord rem = true →
      Q u rem acc → acc.length ≤ cB * (u.length + 1) ^ kB ∧ Q u (sndWord rem) (stepFn (fstWord rem) acc u))
    (hQend : ∀ u rem acc, rem.length ≤ (xsFn u).length → isPairWord rem = false →
      Q u rem acc → acc.length ≤ cB * (u.length + 1) ^ kB) :
    CorePolyTimeFn (fun u => (decodeWordList (xsFn u)).foldl (fun a w => stepFn w a u) (initFn u)) := by
  rcases hxs with ⟨wxs⟩
  have hst : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hst; have hacc := core_snd_of hst
  have harg := core_pair (core_fst_of hrem) (core_pair hacc (core_snd_of core_snd))
  have hstepW : CorePolyTimeFn (fun p =>
      foldWordListStepW stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isPairWord hrem) (core_pair (core_snd_of hrem) (core_comp hstep harg)) hst).of_eq fun p => by
      dsimp only [foldWordListStepW]; cases h : isPairWord (fstWord (fstWord (sndWord p)))
      · simp [h]
      · simp [h, fstWord_pairWord, sndWord_pairWord]
  let C := 2 * wxs.coeff + cB + 1; let D := max wxs.deg kB
  have hloop := core_loopBits_bounded ⟨wxs⟩ (core_pair ⟨wxs⟩ hinit) hstepW
    (fun u st => ∃ rem acc, st = pairWord rem acc ∧ rem.length ≤ (xsFn u).length ∧ Q u rem acc) C D
    (fun u => ⟨xsFn u, initFn u, rfl, Nat.le_refl _, hQ0 u⟩)
    (fun u _ _ ⟨rem, acc, hst_eq, hrem_le, hQ⟩ => by
      subst hst_eq; have hn : 1 ≤ u.length + 1 := Nat.succ_pos _; have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
      have hrem_bd : rem.length ≤ wxs.coeff * (u.length + 1) ^ D :=
        Nat.le_trans hrem_le (Nat.le_trans (wxs.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))))
      by_cases hp : isPairWord rem = true
      · obtain ⟨hacc_bd, hQ'⟩ := hQstep u rem acc hrem_le hp hQ
        have hacc_bd' : acc.length ≤ cB * (u.length + 1) ^ D :=
          Nat.le_trans hacc_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
        refine ⟨by rw [pairWord_length]; dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
        exact ⟨sndWord rem, stepFn (fstWord rem) acc u, by simp [foldWordListStepW, hp],
          Nat.le_trans (sndWord_length_le rem) hrem_le, hQ'⟩
      · have hpf : isPairWord rem = false := Bool.eq_false_iff.mpr hp
        have hacc_bd' : acc.length ≤ cB * (u.length + 1) ^ D :=
          Nat.le_trans (hQend u rem acc hrem_le hpf hQ)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
        refine ⟨by rw [pairWord_length]; dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
        exact ⟨rem, acc, by simp [foldWordListStepW, hpf], hrem_le, hQ⟩)
  exact (core_snd_of hloop).of_eq fun u =>
    foldl_foldWordListStepW stepFn u (xsFn u) (xsFn u) (initFn u) (length_decodeWordList_le _)

/-- Additive-growth fold over `decodeWordList (xsFn u)` in `CorePolyTimeFn`. -/
theorem core_foldWordList_add {xsFn initFn : Word → Word} {stepFn : Word → Word → Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (cM kM : Nat) (hgrow : ∀ u w acc, w.length ≤ (xsFn u).length →
      (stepFn w acc u).length ≤ acc.length + cM * (u.length + 1) ^ kM) :
    CorePolyTimeFn (fun u => (decodeWordList (xsFn u)).foldl (fun a w => stepFn w a u) (initFn u)) := by
  rcases hxs with ⟨wxs⟩; rcases hinit with ⟨winit⟩
  let D := max winit.deg (wxs.deg + kM); let C := winit.coeff + wxs.coeff * cM
  have hsum_bd : ∀ u, (initFn u).length + (xsFn u).length * (cM * (u.length + 1) ^ kM) ≤
      C * (u.length + 1) ^ D := fun u => by
    have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
    have h1 : (initFn u).length ≤ winit.coeff * (u.length + 1) ^ D :=
      Nat.le_trans (winit.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
    have h2 : (xsFn u).length * (cM * (u.length + 1) ^ kM) ≤ (wxs.coeff * cM) * (u.length + 1) ^ D := by
      calc (xsFn u).length * (cM * (u.length + 1) ^ kM)
          ≤ (wxs.coeff * (u.length + 1) ^ wxs.deg) * (cM * (u.length + 1) ^ kM) :=
              Nat.mul_le_mul_right _ (wxs.len_le u)
        _ = (wxs.coeff * cM) * ((u.length + 1) ^ wxs.deg * (u.length + 1) ^ kM) := by ring
        _ = (wxs.coeff * cM) * (u.length + 1) ^ (wxs.deg + kM) := by rw [Nat.pow_add]
        _ ≤ (wxs.coeff * cM) * (u.length + 1) ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))
    dsimp only [C]; rw [Nat.add_mul]; omega
  refine core_foldWordList ⟨wxs⟩ ⟨winit⟩ hstep
    (fun u rem acc => acc.length + rem.length * (cM * (u.length + 1) ^ kM) ≤
      (initFn u).length + (xsFn u).length * (cM * (u.length + 1) ^ kM)) C D (fun _ => Nat.le_refl _)
    (fun u rem acc hrem_le hp hQ => by
      have hbd : acc.length ≤ C * (u.length + 1) ^ D := by have := hsum_bd u; omega
      have hg := hgrow u (fstWord rem) acc (Nat.le_trans (fstWord_length_le rem) hrem_le)
      have hmul_drop : (sndWord rem).length * (cM * (u.length + 1) ^ kM) + cM * (u.length + 1) ^ kM ≤
          rem.length * (cM * (u.length + 1) ^ kM) := by
        calc (sndWord rem).length * (cM * (u.length + 1) ^ kM) + cM * (u.length + 1) ^ kM
            = ((sndWord rem).length + 1) * (cM * (u.length + 1) ^ kM) := by ring
          _ ≤ rem.length * (cM * (u.length + 1) ^ kM) :=
              Nat.mul_le_mul_right _ (sndWord_lt_of_isPairWord hp)
      exact ⟨hbd, by omega⟩)
    (fun u _ acc _ _ hQ => by have := hsum_bd u; omega)

private theorem repeat_succ_apply {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = f (Nat.repeat f n x) :=
  fun _ _ => rfl

private theorem repeat_succ_inner {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => by
      change f (Nat.repeat f (n + 1) x) = f (Nat.repeat f n (f x))
      rw [repeat_succ_inner f n x]

private theorem foldl_const_eq_repeat {α : Type} (f : α → α) (init : α) :
    ∀ xs : Word, xs.foldl (fun a _ => f a) init = Nat.repeat f xs.length init
  | [] => rfl
  | _ :: xs => by
      simp only [List.foldl_cons, List.length_cons]
      rw [foldl_const_eq_repeat f (f init) xs, repeat_succ_inner]

/-- Bounded `Nat.repeat` iteration over `(boundFn u).length` in `CorePolyTimeFn`. -/
theorem core_loopN_bounded {boundFn initFn : Word → Word} {stepFn : Word → Word → Word}
    (hbd : CorePolyTimeFn boundFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun p => stepFn (fstWord (sndWord p)) (sndWord (sndWord p))))
    (P : Word → Word → Prop) (cB kB : Nat) (hP0 : ∀ u, P u (initFn u))
    (hPstep : ∀ u acc, P u acc → acc.length ≤ cB * (u.length + 1) ^ kB ∧ P u (stepFn acc u)) :
    CorePolyTimeFn (fun u => Nat.repeat (fun acc => stepFn acc u) (boundFn u).length (initFn u)) :=
  (core_loopBits_bounded hbd hinit hstep P cB kB hP0 (fun u _ acc h => hPstep u acc h)).of_eq
    fun u => foldl_const_eq_repeat (fun acc => stepFn acc u) (initFn u) (boundFn u)

/-- Reverse an `encodeWordList`-packed list. -/
def revWordListW (z : Word) : Word :=
  (decodeWordList z).foldl (fun acc w => pairWord w acc) []

private theorem foldl_revWordListW (acc0 : List Word) (ws : List Word) :
    ws.foldl (fun acc w => pairWord w acc) (encodeWordList acc0) =
      encodeWordList (ws.reverse ++ acc0) := by
  induction ws generalizing acc0 with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (w :: acc0)

/-- `revWordListW z = encodeWordList (decodeWordList z).reverse`. -/
theorem revWordListW_eq (z : Word) :
    revWordListW z = encodeWordList (decodeWordList z).reverse := by
  simpa [revWordListW, encodeWordList] using foldl_revWordListW [] (decodeWordList z)

/-- `revWordListW (encodeWordList ws) = encodeWordList ws.reverse`. -/
@[simp] theorem revWordListW_encodeWordList (ws : List Word) :
    revWordListW (encodeWordList ws) = encodeWordList ws.reverse := by
  simp [revWordListW_eq]

/-- `(revWordListW z).length ≤ z.length`. -/
theorem revWordListW_length_le (z : Word) : (revWordListW z).length ≤ z.length := by
  rw [revWordListW_eq, encodeWordList_reverse_length]
  exact encodeWordList_decodeWordList_length_le z

/-- `revWordListW` is computable in `CorePolyTimeFn`. -/
theorem core_revWordListW {xsFn : Word → Word} (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => revWordListW (xsFn u)) := by
  rcases hxs with ⟨wxs⟩
  exact core_foldWordList_add ⟨wxs⟩ (core_const [])
    (core_pair core_fst (core_fst_of core_snd))
    (2 * wxs.coeff + 1) wxs.deg
    (fun u w acc hw => by
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ wxs.deg := Nat.pow_pos hn
      have hx := wxs.len_le u
      rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]
      omega)

/-- Append two `encodeWordList`-packed word lists. -/
def appendWordListW (xs ys : Word) : Word :=
  (decodeWordList (revWordListW xs)).foldl (fun acc w => pairWord w acc) ys

/-- `appendWordListW (encodeWordList xs) (encodeWordList ys) = encodeWordList (xs ++ ys)`. -/
@[simp] theorem appendWordListW_encodeWordList (xs ys : List Word) :
    appendWordListW (encodeWordList xs) (encodeWordList ys) = encodeWordList (xs ++ ys) := by
  simp only [appendWordListW, revWordListW_encodeWordList, decodeWordList_encodeWordList]
  simpa [List.reverse_reverse] using foldl_revWordListW ys xs.reverse

private theorem appendWordListW_foldl_length (ys : Word) :
    ∀ ws : List Word,
      (ws.foldl (fun acc w => pairWord w acc) ys).length ≤
        (encodeWordList ws).length + ys.length
  | [] => by simp [encodeWordList]
  | w :: ws => by
      simp only [List.foldl_cons, encodeWordList, pairWord_length]
      have ih := appendWordListW_foldl_length (pairWord w ys) ws
      rw [pairWord_length] at ih
      omega

/-- `(appendWordListW xs ys).length ≤ xs.length + ys.length`. -/
theorem appendWordListW_length_le (xs ys : Word) :
    (appendWordListW xs ys).length ≤ xs.length + ys.length := by
  dsimp only [appendWordListW]
  have h1 := appendWordListW_foldl_length ys (decodeWordList (revWordListW xs))
  have h2 := encodeWordList_decodeWordList_length_le (revWordListW xs)
  have h3 := revWordListW_length_le xs
  exact Nat.le_trans h1 (by omega)

/-- `appendWordListW` is computable in `CorePolyTimeFn`. -/
theorem core_appendWordListW {xsFn ysFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hys : CorePolyTimeFn ysFn) :
    CorePolyTimeFn (fun u => appendWordListW (xsFn u) (ysFn u)) := by
  have hrev := core_revWordListW hxs
  rcases hrev with ⟨wr⟩
  exact core_foldWordList_add ⟨wr⟩ hys
    (core_pair core_fst (core_fst_of core_snd))
    (2 * wr.coeff + 1) wr.deg
    (fun u w acc hw => by
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ wr.deg := Nat.pow_pos hn
      have hx := wr.len_le u
      rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]
      omega)

/-- Map `f · ctx` over an `encodeWordList`-packed list. -/
def mapWordListW (f : Word → Word → Word) (xs ctx : Word) : Word :=
  revWordListW ((decodeWordList xs).foldl (fun acc w => pairWord (f w ctx) acc) [])

private theorem foldl_mapWordListW (f : Word → Word → Word) (ctx : Word) :
    ∀ (ws acc : List Word),
      ws.foldl (fun a w => pairWord (f w ctx) a) (encodeWordList acc) =
        encodeWordList ((ws.map (fun w => f w ctx)).reverse ++ acc)
  | [], _ => rfl
  | w :: ws, acc => by
      simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact foldl_mapWordListW f ctx ws (f w ctx :: acc)

/-- `mapWordListW f (encodeWordList ws) ctx = encodeWordList (ws.map (f · ctx))`. -/
@[simp] theorem mapWordListW_encodeWordList (f : Word → Word → Word) (ws : List Word) (ctx : Word) :
    mapWordListW f (encodeWordList ws) ctx = encodeWordList (ws.map (fun w => f w ctx)) := by
  unfold mapWordListW
  rw [decodeWordList_encodeWordList]
  have h := foldl_mapWordListW f ctx ws []
  simp only [encodeWordList, List.append_nil] at h
  rw [h, revWordListW_encodeWordList, List.reverse_reverse]

/-- `mapWordListW` is computable in `CorePolyTimeFn` when element images are polynomially bounded. -/
theorem core_mapWordListW {f : Word → Word → Word} {xsFn ctxFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hctx : CorePolyTimeFn ctxFn)
    (hf : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p)))
    (cE kE : Nat)
    (hfLen : ∀ u w, w.length ≤ (xsFn u).length →
      (f w (ctxFn u)).length ≤ cE * (u.length + 1) ^ kE) :
    CorePolyTimeFn (fun u => mapWordListW f (xsFn u) (ctxFn u)) := by
  have hfw : CorePolyTimeFn (fun p => f (fstWord p) (ctxFn (sndWord (sndWord p)))) :=
    (core_comp hf (core_pair core_fst (core_comp hctx (core_snd_of core_snd)))).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun p =>
      pairWord (f (fstWord p) (ctxFn (sndWord (sndWord p)))) (fstWord (sndWord p))) :=
    core_pair hfw (core_fst_of core_snd)
  exact core_revWordListW (core_foldWordList_add hxs (core_const []) hstep (2 * cE + 1) kE
    (fun u w acc hw => by
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ kE := Nat.pow_pos hn
      have hfw_le := hfLen u w hw
      rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]
      omega))

/-- Filter an `encodeWordList`-packed list by `p · ctx`. -/
def filterWordListW (p : Word → Word → Bool) (xs ctx : Word) : Word :=
  revWordListW ((decodeWordList xs).foldl
    (fun acc w => if p w ctx then pairWord w acc else acc) [])

private theorem foldl_filterWordListW (p : Word → Word → Bool) (ctx : Word) :
    ∀ (ws acc : List Word),
      ws.foldl (fun a w => if p w ctx then pairWord w a else a) (encodeWordList acc) =
        encodeWordList ((ws.filter (fun w => p w ctx)).reverse ++ acc)
  | [], _ => rfl
  | w :: ws, acc => by
      simp only [List.foldl_cons, List.filter_cons]
      cases hp : p w ctx
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact foldl_filterWordListW p ctx ws acc
      · simp only [↓reduceIte, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact foldl_filterWordListW p ctx ws (w :: acc)

/-- `filterWordListW p (encodeWordList ws) ctx = encodeWordList (ws.filter (p · ctx))`. -/
@[simp] theorem filterWordListW_encodeWordList (p : Word → Word → Bool) (ws : List Word)
    (ctx : Word) :
    filterWordListW p (encodeWordList ws) ctx = encodeWordList (ws.filter (fun w => p w ctx)) := by
  unfold filterWordListW
  rw [decodeWordList_encodeWordList]
  have h := foldl_filterWordListW p ctx ws []
  simp only [encodeWordList, List.append_nil] at h
  rw [h, revWordListW_encodeWordList, List.reverse_reverse]

/-- `filterWordListW` is computable in `CorePolyTimeFn`. -/
theorem core_filterWordListW {p : Word → Word → Bool} {xsFn ctxFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hctx : CorePolyTimeFn ctxFn)
    (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun u => filterWordListW p (xsFn u) (ctxFn u)) := by
  rcases hxs with ⟨wxs⟩
  have hcond : CorePolyTimeFn (fun q => [p (fstWord q) (ctxFn (sndWord (sndWord q)))]) :=
    (core_comp hp (core_pair core_fst (core_comp hctx (core_snd_of core_snd)))).of_eq fun q => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep := core_iteBool hcond (core_pair core_fst (core_fst_of core_snd)) (core_fst_of core_snd)
  exact core_revWordListW (core_foldWordList_add ⟨wxs⟩ (core_const []) hstep
    (2 * wxs.coeff + 1) wxs.deg
    (fun u w acc hw => by
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ wxs.deg := Nat.pow_pos hn
      have hx := wxs.len_le u
      by_cases hpw : p w (ctxFn u) = true
      · simp only [hpw, ↓reduceIte, pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
      · simp only [hpw, Bool.false_eq_true, ↓reduceIte]; omega))

/-- FlatMap over an `encodeWordList`-packed list where `f w ctx` returns an `encodeWordList`. -/
def flatMapWordListW (f : Word → Word → Word) (xs ctx : Word) : Word :=
  (decodeWordList (revWordListW xs)).foldl (fun acc w => appendWordListW (f w ctx) acc) []

private theorem foldl_flatMapWordListW (f : Word → Word → Word) (ctx : Word) :
    ∀ (ws : List Word) (acc : List Word),
      ws.foldl (fun a w => appendWordListW (f w ctx) a) (encodeWordList acc) =
        encodeWordList ((ws.reverse.flatMap fun w => decodeWordList (f w ctx)) ++ acc)
  | [], _ => rfl
  | w :: ws, acc => by
      simp only [List.foldl_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc]
      have happ : appendWordListW (f w ctx) (encodeWordList acc) =
          encodeWordList (decodeWordList (f w ctx) ++ acc) := by
        simp only [appendWordListW, revWordListW_eq]
        have h := foldl_revWordListW acc (decodeWordList (f w ctx)).reverse
        simpa [List.reverse_reverse] using h
      rw [happ]
      exact foldl_flatMapWordListW f ctx ws (decodeWordList (f w ctx) ++ acc)

/-- `flatMapWordListW f (encodeWordList ws) ctx = encodeWordList (ws.flatMap (decodeWordList ∘ f · ctx))`. -/
theorem flatMapWordListW_encodeWordList (f : Word → Word → Word) (ws : List Word) (ctx : Word) :
    flatMapWordListW f (encodeWordList ws) ctx =
      encodeWordList (ws.flatMap fun w => decodeWordList (f w ctx)) := by
  unfold flatMapWordListW
  rw [revWordListW_encodeWordList, decodeWordList_encodeWordList]
  simpa [encodeWordList, List.reverse_reverse] using
    foldl_flatMapWordListW f ctx ws.reverse []

/-- `flatMapWordListW` is computable in `CorePolyTimeFn` under polynomial chunk bounds. -/
theorem core_flatMapWordListW {f : Word → Word → Word} {xsFn ctxFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hctx : CorePolyTimeFn ctxFn)
    (hf : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p)))
    (cE kE : Nat)
    (hfLen : ∀ u w, w.length ≤ (xsFn u).length →
      (f w (ctxFn u)).length ≤ cE * (u.length + 1) ^ kE) :
    CorePolyTimeFn (fun u => flatMapWordListW f (xsFn u) (ctxFn u)) := by
  have hrev := core_revWordListW hxs
  have hfw : CorePolyTimeFn (fun p => f (fstWord p) (ctxFn (sndWord (sndWord p)))) :=
    (core_comp hf (core_pair core_fst (core_comp hctx (core_snd_of core_snd)))).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep := core_appendWordListW hfw (core_fst_of core_snd)
  exact core_foldWordList_add hrev (core_const []) hstep cE kE
    (fun u w acc hw => by
      have hlen : w.length ≤ (xsFn u).length := Nat.le_trans hw (revWordListW_length_le _)
      have h1 := appendWordListW_length_le (f w (ctxFn u)) acc
      have h2 := hfLen u w hlen
      omega)

/-- Existential predicate test `(decodeWordList xs).any (p · ctx)`. -/
def anyWordListW (p : Word → Word → Bool) (xs ctx : Word) : Bool :=
  ((decodeWordList xs).foldl (fun acc w => if acc == [true] then [true] else [p w ctx]) [false] == [true])

/-- `anyWordListW p (encodeWordList ws) ctx = ws.any (fun w => p w ctx)`. -/
theorem anyWordListW_encodeWordList (p : Word → Word → Bool) (ws : List Word) (ctx : Word) :
    anyWordListW p (encodeWordList ws) ctx = ws.any (fun w => p w ctx) := by
  unfold anyWordListW
  rw [decodeWordList_encodeWordList]
  suffices ∀ b : Bool,
      ((ws.foldl (fun acc w => if acc == [true] then [true] else [p w ctx]) [b]) == [true]) =
        (b || ws.any (fun w => p w ctx)) by
    simpa using this false
  induction ws with
  | nil => intro b; cases b <;> rfl
  | cons w ws ih =>
      intro b
      cases b with
      | true =>
          simp only [List.foldl_cons, beq_self_eq_true, ↓reduceIte, Bool.true_or]
          simpa using ih true
      | false =>
          simp only [List.foldl_cons, show ([false] == [true]) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          exact ih (p w ctx)

/-- `anyWordListW` is computable in `CorePolyTimeFn`. -/
theorem core_anyWordListW {p : Word → Word → Bool} {xsFn ctxFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hctx : CorePolyTimeFn ctxFn)
    (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun u => [anyWordListW p (xsFn u) (ctxFn u)]) := by
  have hp_u : CorePolyTimeFn (fun q => [p (fstWord q) (ctxFn (sndWord (sndWord q)))]) :=
    (core_comp hp (core_pair core_fst (core_comp hctx (core_snd_of core_snd)))).of_eq fun q => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep := core_iteBool (core_eq (core_fst_of core_snd) (core_const [true]))
    (core_const [true]) hp_u
  have hfold := @core_foldWordList xsFn (fun _ => [false])
    (fun w acc u => if acc == [true] then [true] else [p w (ctxFn u)])
    hxs (core_const [false]) hstep
    (fun _ _ acc => acc.length ≤ 1) 1 0
    (fun _ => by simp)
    (fun _ _ acc _ _ hacc => ⟨by simpa using hacc, by
      by_cases h : (acc == [true]) = true
      · simp only [h, ↓reduceIte, List.length_singleton, Nat.le_refl]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_singleton, Nat.le_refl]⟩)
    (fun _ _ acc _ _ hacc => by simpa using hacc)
  exact (core_eq hfold (core_const [true])).of_eq fun u => by simp [anyWordListW]

/-- Membership test `(decodeWordList xs).contains target`. -/
def containsWordListW (xs target : Word) : Bool :=
  anyWordListW (fun w t => w == t) xs target

/-- `containsWordListW (encodeWordList ws) q = ws.contains q`. -/
@[simp] theorem containsWordListW_encodeWordList (ws : List Word) (q : Word) :
    containsWordListW (encodeWordList ws) q = ws.contains q := by
  rw [containsWordListW, anyWordListW_encodeWordList]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.any_cons, List.contains_cons, ih]
      congr 1
      by_cases h : w = q
      · simp [h]
      · simp [h, Ne.symm h]

/-- `containsWordListW` is computable in `CorePolyTimeFn`. -/
theorem core_containsWordListW {xsFn tFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (ht : CorePolyTimeFn tFn) :
    CorePolyTimeFn (fun u => [containsWordListW (xsFn u) (tFn u)]) :=
  core_anyWordListW hxs ht (core_eq core_fst core_snd)

/-- Unary length of an `encodeWordList`-packed list (`unaryWord (decodeWordList xs).length`). -/
def countWordListW (xs : Word) : Word :=
  (decodeWordList xs).foldl (fun acc _ => true :: acc) []

/-- `countWordListW z = unaryWord (decodeWordList z).length`. -/
theorem countWordListW_eq (z : Word) :
    countWordListW z = unaryWord (decodeWordList z).length := by
  unfold countWordListW unaryWord
  suffices ∀ acc : Word,
      (decodeWordList z).foldl (fun a _ => true :: a) acc =
        List.replicate (decodeWordList z).length true ++ acc by
    have h := this []
    rw [List.append_nil] at h
    exact h
  intro acc
  induction decodeWordList z generalizing acc with
  | nil => rfl
  | cons _ ws ih =>
      simp only [List.foldl_cons, ih, List.length_cons, List.replicate_succ', List.append_assoc,
        List.singleton_append]

/-- `countWordListW` is computable in `CorePolyTimeFn`. -/
theorem core_countWordListW {xsFn : Word → Word} (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => countWordListW (xsFn u)) :=
  core_foldWordList_add hxs (core_const []) (core_consBit_of (core_fst_of core_snd) true) 1 0
    (fun _ _ acc _ => by simp)

/-- Take the first `nU.length` words of `encodeWordList xs`. -/
def takeWordListW (nU xs : Word) : Word :=
  revWordListW (sndWord ((decodeWordList xs).foldl
    (fun st w =>
      let rem := fstWord st
      let rev := sndWord st
      if rem.isEmpty then st else pairWord rem.tail (pairWord w rev))
    (pairWord nU [])))

private theorem foldl_takeWordListW : ∀ (ws : List Word) (rem : Word) (rev : List Word),
    (ws.foldl (fun st w =>
      let r := fstWord st
      let out := sndWord st
      if r.isEmpty then st else pairWord r.tail (pairWord w out))
      (pairWord rem (encodeWordList rev))) =
      pairWord (rem.drop ws.length) (encodeWordList ((ws.take rem.length).reverse ++ rev))
  | [], rem, rev => by simp
  | w :: ws, [], rev => by
      simp only [List.foldl_cons, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte,
        List.drop_nil, List.length_nil, List.take_zero, List.reverse_nil, List.nil_append]
      simpa using foldl_takeWordListW ws [] rev
  | w :: ws, b :: rem, rev => by
      simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons, List.drop_succ_cons,
        List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact foldl_takeWordListW ws rem (w :: rev)

/-- `takeWordListW (unaryWord n) (encodeWordList ws) = encodeWordList (ws.take n)`. -/
@[simp] theorem takeWordListW_encodeWordList (n : Nat) (ws : List Word) :
    takeWordListW (unaryWord n) (encodeWordList ws) = encodeWordList (ws.take n) := by
  unfold takeWordListW
  rw [decodeWordList_encodeWordList]
  have h := foldl_takeWordListW ws (unaryWord n) []
  simp only [encodeWordList, List.append_nil, unaryWord_length] at h
  rw [h, sndWord_pairWord, revWordListW_encodeWordList, List.reverse_reverse]

/-- `takeWordListW` is computable in `CorePolyTimeFn`. -/
theorem core_takeWordListW {nFn xsFn : Word → Word}
    (hn : CorePolyTimeFn nFn) (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => takeWordListW (nFn u) (xsFn u)) := by
  rcases hxs with ⟨wxs⟩
  rcases hn with ⟨wn⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hrev := core_snd_of hst
  have hstep := core_iteBool (core_isNil_of hrem) hst
    (core_pair (core_tailW_of hrem) (core_pair core_fst hrev))
  let C := 2 * wn.coeff + wxs.coeff + 1
  let D := max wn.deg wxs.deg
  have hfold := @core_foldWordList xsFn (fun u => pairWord (nFn u) [])
    (fun w st _ =>
      let rem := fstWord st
      let rev := sndWord st
      if rem.isEmpty then st else pairWord rem.tail (pairWord w rev))
    ⟨wxs⟩ (core_pair ⟨wn⟩ (core_const [])) hstep
    (fun u rem acc => ∃ remCnt revW : Word, acc = pairWord remCnt revW ∧
      remCnt.length ≤ (nFn u).length ∧ revW.length + rem.length ≤ (xsFn u).length)
    C D
    (fun u => ⟨nFn u, [], rfl, Nat.le_refl _, by simp⟩)
    (fun u rem acc hrem_le hp ⟨remCnt, revW, hacc_eq, hcnt_le, hsum_le⟩ => by
      subst hacc_eq
      have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn1
      have hwn : (nFn u).length ≤ wn.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wn.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
      have hwxs : (xsFn u).length ≤ wxs.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wxs.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
      have hacc_bd : (pairWord remCnt revW).length ≤ C * (u.length + 1) ^ D := by
        rw [pairWord_length]
        dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨hacc_bd, ?_⟩
      cases remCnt with
      | nil =>
          have hsnd := sndWord_length_le rem
          exact ⟨[], revW, by simp, hcnt_le, by omega⟩
      | cons _ rs =>
          have heq_rem := isPairWord_elim hp
          have hlen_rem : rem.length = 2 * (fstWord rem).length + (sndWord rem).length + 1 := by
            conv_lhs => rw [heq_rem, pairWord_length]
          refine ⟨rs, pairWord (fstWord rem) revW, by simp,
            by simp only [List.length_cons] at hcnt_le; omega, ?_⟩
          rw [pairWord_length]
          omega)
    (fun u _ acc _ _ ⟨remCnt, revW, hacc_eq, hcnt_le, hsum_le⟩ => by
      subst hacc_eq
      have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn1
      have hwn : (nFn u).length ≤ wn.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wn.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
      have hwxs : (xsFn u).length ≤ wxs.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wxs.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
      rw [pairWord_length]
      dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega)
  exact core_revWordListW (core_snd_of hfold)

/-- Find the first word in `decodeWordList xs` satisfying `p · ctx`, returning
`pairWord [true] w` or `pairWord [false] []`. -/
def findWordListW (p : Word → Word → Bool) (xs ctx : Word) : Word :=
  (decodeWordList xs).foldl
    (fun st w => if (fstWord st).headD false then st else if p w ctx then pairWord [true] w else st)
    (pairWord [false] [])

private theorem foldl_findWordListW_true (p : Word → Word → Bool) (ctx : Word) (val : Word) :
    ∀ ws : List Word,
      ws.foldl (fun st w =>
        if (fstWord st).headD false then st else if p w ctx then pairWord [true] w else st)
        (pairWord [true] val) = pairWord [true] val
  | [] => rfl
  | w :: ws => by
      simp only [List.foldl_cons, fstWord_pairWord, List.headD_cons, ↓reduceIte]
      exact foldl_findWordListW_true p ctx val ws

/-- Exact correspondence between `findWordListW` and `List.find?`. -/
theorem findWordListW_encodeWordList (p : Word → Word → Bool) (ctx : Word) :
    ∀ ws : List Word,
      findWordListW p (encodeWordList ws) ctx =
        match ws.find? (fun w => p w ctx) with
        | none => pairWord [false] []
        | some w => pairWord [true] w := by
  intro ws
  unfold findWordListW
  rw [decodeWordList_encodeWordList]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.foldl_cons, fstWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
        List.find?_cons]
      cases hp : p w ctx
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [↓reduceIte]
        exact foldl_findWordListW_true p ctx w ws

/-- `findWordListW` is computable in `CorePolyTimeFn`. -/
theorem core_findWordListW {p : Word → Word → Bool} {xsFn ctxFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hctx : CorePolyTimeFn ctxFn)
    (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun u => findWordListW p (xsFn u) (ctxFn u)) := by
  rcases hxs with ⟨wxs⟩
  have hst := core_fst_of core_snd
  have hfound := core_headD_false (core_fst_of hst)
  have hp_u : CorePolyTimeFn (fun q => [p (fstWord q) (ctxFn (sndWord (sndWord q)))]) :=
    (core_comp hp (core_pair core_fst (core_comp hctx (core_snd_of core_snd)))).of_eq fun q => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep := core_iteBool hfound hst
    (core_iteBool hp_u (core_pair (core_const [true]) core_fst) hst)
  exact core_foldWordList ⟨wxs⟩ (core_pair (core_const [false]) (core_const [])) hstep
    (fun u _ acc => acc.length ≤ (xsFn u).length + 4)
    (wxs.coeff + 4) wxs.deg
    (fun _ => by simp [pairWord_length])
    (fun u rem acc hrem _ hacc => by
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ wxs.deg := Nat.pow_pos hn
      have hx := wxs.len_le u
      have hw := fstWord_length_le rem
      refine ⟨by rw [Nat.add_mul]; omega, ?_⟩
      by_cases hf : (fstWord acc).headD false = true
      · simp only [hf, ↓reduceIte]; exact hacc
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        by_cases hpw : p (fstWord rem) (ctxFn u) = true
        · simp only [hpw, ↓reduceIte, pairWord_length, List.length_singleton]; omega
        · simp only [hpw, Bool.false_eq_true, ↓reduceIte]; exact hacc)
    (fun u _ acc _ _ hacc => by
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ wxs.deg := Nat.pow_pos hn
      have hx := wxs.len_le u
      rw [Nat.add_mul]; omega)

/-- `O(1)` tail of an `encodeWordList`-packed list (`ws.tail`). -/
def tailWordListW (xs : Word) : Word :=
  if isPairWord xs then sndWord xs else []

/-- `tailWordListW (encodeWordList ws) = encodeWordList ws.tail`. -/
@[simp] theorem tailWordListW_encodeWordList :
    ∀ ws : List Word, tailWordListW (encodeWordList ws) = encodeWordList ws.tail
  | [] => by simp [tailWordListW, encodeWordList, isPairWord_nil]
  | _ :: _ => by simp [tailWordListW, encodeWordList, isPairWord_pairWord, sndWord_pairWord]

/-- `(tailWordListW xs).length ≤ xs.length`. -/
theorem tailWordListW_length_le (xs : Word) : (tailWordListW xs).length ≤ xs.length := by
  dsimp only [tailWordListW]
  split
  · exact sndWord_length_le xs
  · exact Nat.zero_le _

/-- `tailWordListW` is computable in `CorePolyTimeFn`. -/
theorem core_tailWordListW {xsFn : Word → Word} (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => tailWordListW (xsFn u)) :=
  core_iteBool (core_isPairWord hxs) (core_snd_of hxs) (core_const [])

private def rangeUnaryStep (st : Word) : Word :=
  let rem := fstWord st
  if rem.isEmpty then st
  else
    let cur := fstWord (sndWord st)
    let rev := sndWord (sndWord st)
    pairWord rem.tail (pairWord (true :: cur) (pairWord cur rev))

/-- Generate `encodeWordList ((List.range nU.length).map unaryWord)`. -/
def rangeUnaryW (nU : Word) : Word :=
  revWordListW (sndWord (sndWord (Nat.repeat rangeUnaryStep nU.length (pairWord nU (pairWord [] [])))))

private theorem repeat_rangeUnaryStep (nU : Word) :
    ∀ k : Nat, k ≤ nU.length →
      Nat.repeat rangeUnaryStep k (pairWord nU (pairWord [] [])) =
        pairWord (nU.drop k)
          (pairWord (unaryWord k) (encodeWordList ((List.range k).map unaryWord).reverse))
  | 0, _ => rfl
  | k + 1, hk => by
      have ih := repeat_rangeUnaryStep nU k (by omega)
      rw [repeat_succ_apply, ih]
      have hcons : nU.drop k = nU[k] :: nU.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
      rw [hcons]
      simp only [rangeUnaryStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.range_succ, List.map_append,
        List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rfl

/-- `rangeUnaryW (unaryWord n) = encodeWordList ((List.range n).map unaryWord)`. -/
@[simp] theorem rangeUnaryW_eq (nU : Word) :
    rangeUnaryW nU = encodeWordList ((List.range nU.length).map unaryWord) := by
  unfold rangeUnaryW
  rw [repeat_rangeUnaryStep nU nU.length (Nat.le_refl _), sndWord_pairWord, sndWord_pairWord,
    revWordListW_encodeWordList, List.reverse_reverse]

/-- `rangeUnaryW` is computable in `CorePolyTimeFn`. -/
theorem core_rangeUnaryW {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => rangeUnaryW (nFn u)) := by
  rcases hn with ⟨wn⟩
  have hst := core_fst_of core_snd; have hrem := core_fst_of hst
  have hcur := core_fst_of (core_snd_of hst); have hacc := core_snd_of (core_snd_of hst)
  have hstep : CorePolyTimeFn (fun p => rangeUnaryStep (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of hcur true) (core_pair hcur hacc)))).of_eq
      fun _ => rfl
  have hlen_enc : ∀ m : Nat, (encodeWordList ((List.range m).map unaryWord).reverse).length ≤ m * (2 * m + 1) := by
    intro m; rw [encodeWordList_reverse_length]; induction m with
    | zero => simp [encodeWordList]
    | succ m ihm =>
        rw [List.range_succ, List.map_append, List.map_singleton, encodeWordList_append_length]
        have hsing : (encodeWordList [unaryWord m]).length = 2 * m + 1 := by simp [encodeWordList, pairWord_length]
        rw [hsing]; nlinarith
  have hloop := @core_loopN_bounded nFn (fun u => pairWord (nFn u) (pairWord [] []))
    (fun st _ => rangeUnaryStep st) ⟨wn⟩ (core_pair ⟨wn⟩ (core_pair (core_const []) (core_const []))) hstep
    (fun u st => ∃ k, k ≤ (nFn u).length ∧ st = pairWord ((nFn u).drop k)
      (pairWord (unaryWord k) (encodeWordList ((List.range k).map unaryWord).reverse)))
    (10 * (wn.coeff + 1) * (wn.coeff + 1)) (2 * wn.deg) (fun _ => ⟨0, Nat.zero_le _, rfl⟩)
    (fun u _ ⟨k, hk, hst_eq⟩ => by
      subst hst_eq; let M := (wn.coeff + 1) * (u.length + 1) ^ wn.deg
      have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _; have h1 : 1 ≤ (u.length + 1) ^ wn.deg := Nat.pow_pos hn1
      have hwn := wn.len_le u
      have hM_pos : 1 ≤ M := by dsimp only [M]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hk_M : k ≤ M := by dsimp only [M]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hn_M : (nFn u).length ≤ M := by dsimp only [M]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hsq : M * M = (wn.coeff + 1) * (wn.coeff + 1) * (u.length + 1) ^ (2 * wn.deg) := by
        dsimp only [M]
        calc ((wn.coeff + 1) * (u.length + 1) ^ wn.deg) * ((wn.coeff + 1) * (u.length + 1) ^ wn.deg)
            = (wn.coeff + 1) * (wn.coeff + 1) * ((u.length + 1) ^ wn.deg * (u.length + 1) ^ wn.deg) := by ring
          _ = (wn.coeff + 1) * (wn.coeff + 1) * (u.length + 1) ^ (wn.deg + wn.deg) := by rw [Nat.pow_add]
          _ = _ := by rw [show wn.deg + wn.deg = 2 * wn.deg by omega]
      have hdrop_le : ((nFn u).drop k).length ≤ M := by rw [List.length_drop]; omega
      have h_enc_M : (encodeWordList ((List.range k).map unaryWord).reverse).length ≤ 2 * (M * M) + M := by
        have := hlen_enc k; nlinarith
      have hM2 : M ≤ M * M := Nat.le_mul_self M
      have h1_M2 : 1 ≤ M * M := Nat.le_trans hM_pos hM2
      have hst_len : (pairWord ((nFn u).drop k)
          (pairWord (unaryWord k) (encodeWordList ((List.range k).map unaryWord).reverse))).length ≤ 10 * (M * M) := by
        rw [pairWord_length, pairWord_length, unaryWord_length]; omega
      have hbd : (pairWord ((nFn u).drop k)
          (pairWord (unaryWord k) (encodeWordList ((List.range k).map unaryWord).reverse))).length ≤
          10 * (wn.coeff + 1) * (wn.coeff + 1) * (u.length + 1) ^ (2 * wn.deg) := by
        simpa [hsq, Nat.mul_assoc] using hst_len
      refine ⟨hbd, ?_⟩
      let wN := nFn u
      by_cases hlt : k < wN.length
      · have hcons : wN.drop k = wN[k] :: wN.drop (k + 1) := List.drop_eq_getElem_cons hlt
        refine ⟨k + 1, hlt, ?_⟩
        change rangeUnaryStep (pairWord (wN.drop k) _) = _
        rw [hcons]; simp only [rangeUnaryStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.range_succ, List.map_append,
          List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append]; rfl
      · have hnil : wN.drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
        exact ⟨k, hk, by rw [hnil]; simp [rangeUnaryStep]⟩)
  exact (core_revWordListW (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

/-- Index `idxU.length` into an `encodeWordList`-packed list `xs`, returning `[]` if out of bounds. -/
def getElemUnaryW (xs idxU : Word) : Word :=
  let rem := Nat.repeat tailWordListW idxU.length xs
  if isPairWord rem then fstWord rem else []

private theorem repeat_tailWordListW_encodeWordList : ∀ (n : Nat) (ws : List Word),
    Nat.repeat tailWordListW n (encodeWordList ws) = encodeWordList (ws.drop n)
  | 0, _ => rfl
  | n + 1, ws => by
      rw [repeat_succ_inner, tailWordListW_encodeWordList, repeat_tailWordListW_encodeWordList n]
      simp [List.drop_drop, Nat.add_comm]

/-- `getElemUnaryW (encodeWordList ws) (unaryWord i) = ws[i]!`. -/
theorem getElemUnaryW_encodeWordList (ws : List Word) (i : Nat) :
    getElemUnaryW (encodeWordList ws) (unaryWord i) = ws[i]! := by
  unfold getElemUnaryW
  rw [unaryWord_length, repeat_tailWordListW_encodeWordList]
  cases hd : ws.drop i with
  | nil =>
      have hge : ws.length ≤ i := List.drop_eq_nil_iff.mp hd
      have hnone : ws[i]? = none := List.getElem?_eq_none hge
      have hpf : isPairWord (encodeWordList []) = false := isPairWord_nil
      simp only [encodeWordList, isPairWord_nil, Bool.false_eq_true, ↓reduceIte, getElem!_def,
        hnone, Option.getD_none]
      rfl
  | cons w _ =>
      have hlt : i < ws.length := by
        by_contra hge
        have : ws.drop i = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)
        rw [this] at hd; simp at hd
      have heq : w = ws[i] := by
        have := List.drop_eq_getElem_cons hlt
        rw [hd] at this
        exact (List.cons.inj this).1
      dsimp only
      rw [encodeWordList, isPairWord_pairWord]
      simp only [↓reduceIte, fstWord_pairWord, getElem!_pos ws i hlt, heq]

/-- `(getElemUnaryW xs idxU).length ≤ xs.length`. -/
theorem getElemUnaryW_length_le (xs idxU : Word) : (getElemUnaryW xs idxU).length ≤ xs.length := by
  have hrep : ∀ n w, (Nat.repeat tailWordListW n w).length ≤ w.length := by
    intro n w
    induction n generalizing w with
    | zero => exact Nat.le_refl _
    | succ n ih =>
        rw [repeat_succ_inner]
        exact Nat.le_trans (ih _) (tailWordListW_length_le w)
  dsimp only [getElemUnaryW]
  split
  · exact Nat.le_trans (fstWord_length_le _) (hrep _ _)
  · exact Nat.zero_le _

/-- `getElemUnaryW` is computable in `CorePolyTimeFn`. -/
theorem core_getElemUnaryW {xsFn idxFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hidx : CorePolyTimeFn idxFn) :
    CorePolyTimeFn (fun u => getElemUnaryW (xsFn u) (idxFn u)) := by
  rcases hxs with ⟨wxs⟩
  have hloop := core_loopN_bounded hidx ⟨wxs⟩
    (core_tailWordListW (core_fst_of core_snd))
    (fun u rem => rem.length ≤ (xsFn u).length) wxs.coeff wxs.deg
    (fun _ => Nat.le_refl _)
    (fun u acc h => ⟨Nat.le_trans h (wxs.len_le u), Nat.le_trans (tailWordListW_length_le acc) h⟩)
  exact core_iteBool (core_isPairWord hloop) (core_fst_of hloop) (core_const [])

/-- Select elements of `xsW` at unary indices `idxsW`. -/
def selectByIdxsW (idxsW xsW : Word) : Word :=
  mapWordListW (fun idxU xs => getElemUnaryW xs idxU) idxsW xsW

/-- `selectByIdxsW` matches `idxs.map (ws[·]!)`. -/
@[simp] theorem selectByIdxsW_encodeWordList (idxs : List Nat) (ws : List Word) :
    selectByIdxsW (encodeWordList (idxs.map unaryWord)) (encodeWordList ws) =
      encodeWordList (idxs.map fun i => ws[i]!) := by
  simp [selectByIdxsW, List.map_map, Function.comp_def, getElemUnaryW_encodeWordList]

/-- `selectByIdxsW` is computable in `CorePolyTimeFn`. -/
theorem core_selectByIdxsW {idxsFn xsFn : Word → Word}
    (hidxs : CorePolyTimeFn idxsFn) (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => selectByIdxsW (idxsFn u) (xsFn u)) := by
  rcases hxs with ⟨wxs⟩
  exact core_mapWordListW hidxs ⟨wxs⟩
    (core_getElemUnaryW core_snd core_fst)
    wxs.coeff wxs.deg
    (fun u w _ => Nat.le_trans (getElemUnaryW_length_le _ _) (wxs.len_le u))

/-- Select elements `ws[t - 1]!` for `t ∈ idxs.tail`. -/
def selectPrevByIdxsW (idxsW xsW : Word) : Word :=
  selectByIdxsW (mapWordListW (fun tU _ => tU.tail) (tailWordListW idxsW) []) xsW

/-- `selectPrevByIdxsW` matches `idxs.tail.map (fun t => ws[t - 1]!)`. -/
@[simp] theorem selectPrevByIdxsW_encodeWordList (idxs : List Nat) (ws : List Word) :
    selectPrevByIdxsW (encodeWordList (idxs.map unaryWord)) (encodeWordList ws) =
      encodeWordList (idxs.tail.map fun t => ws[t - 1]!) := by
  dsimp only [selectPrevByIdxsW]
  rw [tailWordListW_encodeWordList,
    show (List.map unaryWord idxs).tail = idxs.tail.map unaryWord by cases idxs <;> rfl,
    mapWordListW_encodeWordList,
    show (idxs.tail.map unaryWord).map (fun tU => tU.tail) =
      (idxs.tail.map fun t => t - 1).map unaryWord by
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro t _
        cases t <;> rfl,
    selectByIdxsW_encodeWordList]
  simp only [List.map_map, Function.comp_def]

/-- `selectPrevByIdxsW` is computable in `CorePolyTimeFn`. -/
theorem core_selectPrevByIdxsW {idxsFn xsFn : Word → Word}
    (hidxs : CorePolyTimeFn idxsFn) (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => selectPrevByIdxsW (idxsFn u) (xsFn u)) := by
  rcases hidxs with ⟨wi⟩
  let fShift : Word → Word → Word := fun tU _ => tU.tail
  have htail : CorePolyTimeFn (fun p => fShift (fstWord p) (sndWord p)) :=
    core_tailW_of core_fst
  have hshift := @core_mapWordListW fShift (fun u => tailWordListW (idxsFn u)) (fun _ => [])
    (core_tailWordListW ⟨wi⟩) (core_const []) htail wi.coeff wi.deg
    (fun u w hw => by
      have hle1 : (fShift w []).length ≤ w.length := by cases w <;> simp [fShift]
      exact Nat.le_trans hle1 (Nat.le_trans hw
        (Nat.le_trans (tailWordListW_length_le _) (wi.len_le u))))
  exact core_selectByIdxsW hshift hxs

/-- Enumerate `encodeWordList ws` as `encodeWordList [pairWord (unaryWord j) ws[j]]`. -/
def enumWordListW (xs : Word) : Word :=
  revWordListW (sndWord ((decodeWordList xs).foldl
    (fun st w => pairWord (true :: fstWord st) (pairWord (pairWord (fstWord st) w) (sndWord st)))
    (pairWord [] [])))

private theorem foldl_enumWordListW : ∀ (ws : List Word) (k : Nat) (acc : List Word),
    ws.foldl (fun st w =>
      pairWord (true :: fstWord st) (pairWord (pairWord (fstWord st) w) (sndWord st)))
      (pairWord (unaryWord k) (encodeWordList acc)) =
      pairWord (unaryWord (k + ws.length))
        (encodeWordList (((List.range ws.length).map fun i =>
          pairWord (unaryWord (k + i)) ws[i]!).reverse ++ acc))
  | [], k, acc => by simp
  | w :: ws, k, acc => by
      simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
      have hnext := foldl_enumWordListW ws (k + 1) (pairWord (unaryWord k) w :: acc)
      have hsuck : true :: unaryWord k = unaryWord (k + 1) := by
        simp [unaryWord, List.replicate_succ]
      simp only [encodeWordList] at hnext
      rw [hsuck, hnext]
      let L := w :: ws
      have hrange : (List.range L.length).map (fun i =>
          pairWord (unaryWord (k + i)) L[i]!) =
          pairWord (unaryWord k) w ::
            (List.range ws.length).map (fun i => pairWord (unaryWord (k + 1 + i)) ws[i]!) := by
        apply List.ext_getElem
        · simp [L]
        · intro u hu1 _
          cases u with
          | zero => simp [L]
          | succ u' =>
              simp only [List.getElem_map, List.getElem_cons_succ, List.getElem_range]
              have hu_lt : u' < ws.length := by simpa [L] using hu1
              rw [getElem!_pos L (u' + 1) (by simp [L, hu_lt]),
                getElem!_pos ws u' hu_lt,
                show k + (u' + 1) = k + 1 + u' by omega]
              rfl
      congr 1
      · congr 1
        simp only [List.length_cons]
        omega
      · congr 1
        rw [hrange, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- `enumWordListW (encodeWordList ws)` pairs each index `unaryWord j` with `ws[j]!`. -/
@[simp] theorem enumWordListW_encodeWordList (ws : List Word) :
    enumWordListW (encodeWordList ws) =
      encodeWordList ((List.range ws.length).map fun j => pairWord (unaryWord j) ws[j]!) := by
  unfold enumWordListW
  rw [decodeWordList_encodeWordList]
  have h := foldl_enumWordListW ws 0 []
  simp only [show unaryWord 0 = [] from rfl, show encodeWordList [] = [] from rfl,
    Nat.zero_add, List.append_nil] at h
  rw [h, sndWord_pairWord, revWordListW_encodeWordList, List.reverse_reverse]

/-- `enumWordListW` is computable in `CorePolyTimeFn`. -/
theorem core_enumWordListW {xsFn : Word → Word} (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => enumWordListW (xsFn u)) := by
  rcases hxs with ⟨wxs⟩
  have hst := core_fst_of core_snd; have hcur := core_fst_of hst; have hacc := core_snd_of hst
  have hstep := core_pair (core_consBit_of hcur true) (core_pair (core_pair hcur core_fst) hacc)
  have hx2_bd : ∀ u, (xsFn u).length * (xsFn u).length ≤
      wxs.coeff * wxs.coeff * (u.length + 1) ^ (2 * wxs.deg + 1) := fun u => by
    have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
    have hsq : (u.length + 1) ^ wxs.deg * (u.length + 1) ^ wxs.deg ≤ (u.length + 1) ^ (2 * wxs.deg + 1) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hn1 (by omega)
    calc (xsFn u).length * (xsFn u).length
        ≤ (wxs.coeff * (u.length + 1) ^ wxs.deg) * (wxs.coeff * (u.length + 1) ^ wxs.deg) :=
            Nat.mul_le_mul (wxs.len_le u) (wxs.len_le u)
      _ = wxs.coeff * wxs.coeff * ((u.length + 1) ^ wxs.deg * (u.length + 1) ^ wxs.deg) := by ring
      _ ≤ wxs.coeff * wxs.coeff * (u.length + 1) ^ (2 * wxs.deg + 1) := Nat.mul_le_mul_left _ hsq
  have hfold := @core_foldWordList xsFn (fun _ => pairWord [] [])
    (fun w st _ => pairWord (true :: fstWord st) (pairWord (pairWord (fstWord st) w) (sndWord st)))
    ⟨wxs⟩ (core_pair (core_const []) (core_const [])) hstep
    (fun u rem acc => ∃ (k : Nat) (revW : Word),
      k + (decodeWordList rem).length = (decodeWordList (xsFn u)).length ∧
      revW.length + (decodeWordList rem).length * (6 * (xsFn u).length + 3) ≤
        (decodeWordList (xsFn u)).length * (6 * (xsFn u).length + 3) ∧
      acc = pairWord (unaryWord k) revW)
    (6 * (wxs.coeff + 1) * (wxs.coeff + 1)) (2 * wxs.deg + 1)
    (fun u => ⟨0, [], by simp, by simp, by simp [unaryWord]⟩)
    (fun u rem acc hrem hp ⟨k, revW, hk_sum, hlen_acc, hacc_eq⟩ => by
      subst hacc_eq
      have hdec : decodeWordList rem = fstWord rem :: decodeWordList (sndWord rem) := by
        rw [decodeWordList]; simp [hp]
      have hk_le : k ≤ (xsFn u).length := by have := length_decodeWordList_le (xsFn u); omega
      have h1 : 1 ≤ (u.length + 1) ^ (2 * wxs.deg + 1) := Nat.pow_pos (Nat.succ_pos _)
      have hx := Nat.le_trans (wxs.len_le u)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : wxs.deg ≤ 2 * wxs.deg + 1)))
      have hsnd_le : revW.length ≤ (xsFn u).length * (6 * (xsFn u).length + 3) := by
        have := Nat.mul_le_mul_right (6 * (xsFn u).length + 3) (length_decodeWordList_le (xsFn u)); omega
      have hx2 := hx2_bd u
      have hacc_len : (pairWord (unaryWord k) revW).length ≤
          6 * (wxs.coeff + 1) * (wxs.coeff + 1) * (u.length + 1) ^ (2 * wxs.deg + 1) := by
        rw [pairWord_length, unaryWord_length]; nlinarith
      refine ⟨hacc_len, k + 1, pairWord (pairWord (unaryWord k) (fstWord rem)) revW, ?_, ?_, ?_⟩
      · rw [hdec, List.length_cons] at hk_sum; omega
      · have hw_le : (fstWord rem).length ≤ (xsFn u).length := Nat.le_trans (fstWord_length_le rem) hrem
        have hstep_len : (pairWord (pairWord (unaryWord k) (fstWord rem)) revW).length ≤
            revW.length + (6 * (xsFn u).length + 3) := by
          rw [pairWord_length, pairWord_length, unaryWord_length]; omega
        rw [hdec, List.length_cons] at hlen_acc; nlinarith
      · simp [unaryWord, List.replicate_succ])
    (fun u _ acc _ _ ⟨k, revW, hk_sum, hlen_acc, hacc_eq⟩ => by
      subst hacc_eq
      have hk_le : k ≤ (xsFn u).length := by have := length_decodeWordList_le (xsFn u); omega
      have h1 : 1 ≤ (u.length + 1) ^ (2 * wxs.deg + 1) := Nat.pow_pos (Nat.succ_pos _)
      have hx := Nat.le_trans (wxs.len_le u)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : wxs.deg ≤ 2 * wxs.deg + 1)))
      have hsnd_le : revW.length ≤ (xsFn u).length * (6 * (xsFn u).length + 3) := by
        have := Nat.mul_le_mul_right (6 * (xsFn u).length + 3) (length_decodeWordList_le (xsFn u)); omega
      have hx2 := hx2_bd u; rw [pairWord_length, unaryWord_length]; nlinarith)
  exact core_revWordListW (core_snd_of hfold)

/-- Unary halving `unaryWord (w.length / 2)`. -/
def halfUnaryW (w : Word) : Word := unaryWord (w.length / 2)

private def halfUnaryStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  if rem.isEmpty then acc
  else
    let par := fstWord (sndWord acc)
    let out := sndWord (sndWord acc)
    if par == [true] then pairWord rem.tail (pairWord [] (true :: out))
    else pairWord rem.tail (pairWord [true] out)

private theorem foldl_halfUnaryStep (ks : Word) (u : Word) :
    ∀ (rem out : Word) (par : Bool), rem.length ≤ ks.length →
      sndWord (sndWord (ks.foldl (fun a b => halfUnaryStep b a u)
        (pairWord rem (pairWord (if par then [true] else []) out)))) =
        List.replicate ((rem.length + (if par then 1 else 0)) / 2) true ++ out := by
  induction ks with
  | nil =>
      intro rem out par hle
      obtain rfl : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
      cases par <;> simp
  | cons k ks ih =>
      intro rem out par hle
      cases rem with
      | nil =>
          have hno : halfUnaryStep k (pairWord [] (pairWord (if par then [true] else []) out)) u =
              pairWord [] (pairWord (if par then [true] else []) out) := by
            simp [halfUnaryStep]
          rw [List.foldl_cons, hno]
          exact ih [] out par (Nat.zero_le _)
      | cons b rs =>
          simp only [List.length_cons] at hle
          cases par
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hst : halfUnaryStep k (pairWord (b :: rs) (pairWord [] out)) u =
                pairWord rs (pairWord [true] out) := by
              simp [halfUnaryStep]
            rw [List.foldl_cons, hst]
            have hih := ih rs out true (by omega)
            simp only [↓reduceIte] at hih
            rw [hih]
            simp only [List.length_cons, Nat.add_zero]
          · simp only [↓reduceIte]
            have hst : halfUnaryStep k (pairWord (b :: rs) (pairWord [true] out)) u =
                pairWord rs (pairWord [] (true :: out)) := by
              simp [halfUnaryStep]
            rw [List.foldl_cons, hst]
            have hih := ih rs (true :: out) false (by omega)
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hih
            rw [hih]
            rw [show true :: out = [true] ++ out from rfl, ← List.append_assoc,
              ← List.replicate_succ']
            simp only [List.length_cons]
            congr 2; omega

/-- `halfUnaryW` is computable in `CorePolyTimeFn`. -/
theorem core_halfUnaryW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => halfUnaryW (f u)) := by
  rcases hf with ⟨wf⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hpar := core_fst_of (core_snd_of hst)
  have hout := core_snd_of (core_snd_of hst)
  have hstep : CorePolyTimeFn (fun p =>
      halfUnaryStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_iteBool (core_eq hpar (core_const [true]))
        (core_pair (core_tailW_of hrem) (core_pair (core_const []) (core_consBit_of hout true)))
        (core_pair (core_tailW_of hrem) (core_pair (core_const [true]) hout)))).of_eq
      fun _ => rfl
  have hloop := core_loopBits_bounded ⟨wf⟩
    (core_pair ⟨wf⟩ (core_pair (core_const []) (core_const []))) hstep
    (fun u acc => ∃ rem par out, acc = pairWord rem (pairWord (if par then [true] else []) out) ∧
      rem.length + out.length ≤ (f u).length)
    (2 * wf.coeff + 5) wf.deg
    (fun u => ⟨f u, false, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, par, out, hacc_eq, hlen⟩ => by
      subst hacc_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.pow_pos hn
      have hwf := wf.len_le u
      have hplen : (if par then [true] else ([] : Word)).length ≤ 1 := by
        cases par <;> simp
      refine ⟨by
        rw [pairWord_length, pairWord_length, Nat.add_mul, Nat.mul_assoc]
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], par, out, by simp [halfUnaryStep], hlen⟩
      | cons _ rs =>
          cases par
          · exact ⟨rs, true, out, by simp [halfUnaryStep], by simp only [List.length_cons] at hlen; omega⟩
          · exact ⟨rs, false, true :: out, by simp [halfUnaryStep],
              by simp only [List.length_cons] at hlen ⊢; omega⟩)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
    have hfin := foldl_halfUnaryStep (f u) u (f u) [] false (Nat.le_refl _)
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.append_nil] at hfin
    simp only [halfUnaryW, unaryWord, hfin]

/-- Multiply a unary `Word` length by a constant `c : Nat`. -/
def unaryMulNat (c : Nat) (w : Word) : Word := unaryWord (c * w.length)

/-- `unaryMulNat c` is computable in `CorePolyTimeFn`. -/
theorem core_unaryMulNat : ∀ (c : Nat) {f : Word → Word} (_ : CorePolyTimeFn f),
    CorePolyTimeFn (fun u => unaryMulNat c (f u))
  | 0, _, _ => (core_const []).of_eq fun _ => by simp [unaryMulNat, unaryWord]
  | c + 1, f, hf =>
      (core_append (core_toUnary hf) (core_unaryMulNat c hf)).of_eq fun u => by
        simp only [unaryMulNat, unaryWord, List.length_replicate]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, List.replicate_add]

/-- Raise a unary `Word` length to a constant power `d : Nat`. -/
def unaryPowNat (d : Nat) (w : Word) : Word := unaryWord (w.length ^ d)

/-- `unaryPowNat d` is computable in `CorePolyTimeFn`. -/
theorem core_unaryPowNat : ∀ (d : Nat) {f : Word → Word} (_ : CorePolyTimeFn f),
    CorePolyTimeFn (fun u => unaryPowNat d (f u))
  | 0, _, _ => (core_const [true]).of_eq fun _ => by simp [unaryPowNat, unaryWord]
  | d + 1, f, hf =>
      (core_unaryLenMul (core_unaryPowNat d hf) (core_toUnary hf)).of_eq fun u => by
        simp [unaryPowNat, unaryWord, Nat.pow_succ]

/-! ## Section 2: Word-Level Compilation of `restrictSpec` and `owPruneToBound` -/

/-- Drop `nU.length` bits from `w`. -/
def dropUnaryW (nU w : Word) : Word := Nat.repeat List.tail nU.length w

/-- `dropUnaryW nU w = w.drop nU.length`. -/
@[simp] theorem dropUnaryW_eq (nU w : Word) : dropUnaryW nU w = w.drop nU.length := by
  unfold dropUnaryW
  induction nU.length generalizing w with
  | zero => rfl
  | succ n ih =>
      rw [repeat_succ_inner, ih]
      cases w <;> simp

/-- `(dropUnaryW nU w).length ≤ w.length`. -/
theorem dropUnaryW_length_le (nU w : Word) : (dropUnaryW nU w).length ≤ w.length := by
  rw [dropUnaryW_eq, List.length_drop]; omega

/-- `dropUnaryW` is computable in `CorePolyTimeFn`. -/
theorem core_dropUnaryW {nFn wFn : Word → Word}
    (hn : CorePolyTimeFn nFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => dropUnaryW (nFn u) (wFn u)) := by
  rcases hw with ⟨ww⟩
  exact core_loopN_bounded hn ⟨ww⟩ (core_tailW_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (wFn u).length) ww.coeff ww.deg
    (fun _ => Nat.le_refl _)
    (fun u acc h => by
      have ht : acc.tail.length ≤ acc.length := by cases acc <;> simp
      exact ⟨Nat.le_trans h (ww.len_le u), Nat.le_trans ht h⟩)

private def takeUnaryStep (st : Word) : Word :=
  let rem := fstWord st
  let rev := sndWord st
  if rem.isEmpty then st else pairWord rem.tail (rem.headD false :: rev)

/-- Take `nU.length` bits from `xs`. -/
def takeUnaryW (nU xs : Word) : Word :=
  (sndWord (Nat.repeat takeUnaryStep nU.length (pairWord xs []))).reverse

private theorem repeat_takeUnaryStep : ∀ (n : Nat) (xs rev : Word),
    Nat.repeat takeUnaryStep n (pairWord xs rev) =
      pairWord (xs.drop n) ((xs.take n).reverse ++ rev)
  | 0, _, _ => rfl
  | n + 1, [], rev => by
      rw [repeat_succ_inner]
      have hstep : takeUnaryStep (pairWord [] rev) = pairWord [] rev := by
        simp [takeUnaryStep]
      rw [hstep]
      simpa using repeat_takeUnaryStep n [] rev
  | n + 1, b :: xs, rev => by
      rw [repeat_succ_inner]
      have hstep : takeUnaryStep (pairWord (b :: xs) rev) = pairWord xs (b :: rev) := by
        simp [takeUnaryStep]
      rw [hstep, repeat_takeUnaryStep n xs (b :: rev)]
      simp [List.reverse_cons, List.append_assoc]

/-- `takeUnaryW nU xs = xs.take nU.length`. -/
@[simp] theorem takeUnaryW_eq (nU xs : Word) : takeUnaryW nU xs = xs.take nU.length := by
  unfold takeUnaryW
  rw [repeat_takeUnaryStep nU.length xs [], sndWord_pairWord, List.append_nil,
    List.reverse_reverse]

/-- `(takeUnaryW nU xs).length ≤ xs.length`. -/
theorem takeUnaryW_length_le (nU xs : Word) : (takeUnaryW nU xs).length ≤ xs.length := by
  rw [takeUnaryW_eq, List.length_take]; exact Nat.min_le_right _ _

/-- `takeUnaryW` is computable in `CorePolyTimeFn`. -/
theorem core_takeUnaryW {nFn xsFn : Word → Word}
    (hn : CorePolyTimeFn nFn) (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => takeUnaryW (nFn u) (xsFn u)) := by
  rcases hxs with ⟨wxs⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hrev := core_snd_of hst
  have hbit := core_headD_false hrem
  have hstep : CorePolyTimeFn (fun p => takeUnaryStep (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem)
        (core_iteBool hbit (core_consBit_of hrev true) (core_consBit_of hrev false)))).of_eq
      fun p => by
        dsimp only [takeUnaryStep]
        cases h1 : fstWord (fstWord (sndWord p)) with
        | nil => simp [h1]
        | cons b _ => cases b <;> simp [h1]
  have hloop := @core_loopN_bounded nFn (fun u => pairWord (xsFn u) [])
    (fun st _ => takeUnaryStep st) hn (core_pair ⟨wxs⟩ (core_const [])) hstep
    (fun u acc => ∃ rem rev : Word, acc = pairWord rem rev ∧
      rem.length + rev.length ≤ (xsFn u).length)
    (2 * wxs.coeff + 1) wxs.deg
    (fun u => ⟨xsFn u, [], rfl, by simp⟩)
    (fun u _ ⟨rem, rev, hacc_eq, hlen⟩ => by
      subst hacc_eq
      have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ wxs.deg := Nat.pow_pos hn1
      have hxs_le := wxs.len_le u
      have hbd : (pairWord rem rev).length ≤ (2 * wxs.coeff + 1) * (u.length + 1) ^ wxs.deg := by
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], rev, by simp [takeUnaryStep], hlen⟩
      | cons b rs =>
          exact ⟨rs, b :: rev, by simp [takeUnaryStep],
            by simp only [List.length_cons] at hlen ⊢; omega⟩)
  exact (core_comp PNP.SecondOrderBoundedArith.core_rev (core_snd_of hloop)).of_eq fun _ => rfl

/-- Unary length comparison `decide (a.length ≤ b.length)`. -/
def unaryLeW (a b : Word) : Bool := (dropUnaryW b a).isEmpty

/-- `unaryLeW a b = decide (a.length ≤ b.length)`. -/
@[simp] theorem unaryLeW_eq (a b : Word) : unaryLeW a b = decide (a.length ≤ b.length) := by
  simp only [unaryLeW, dropUnaryW_eq]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.isEmpty_iff, List.drop_eq_nil_iff]

/-- `unaryLeW` is computable in `CorePolyTimeFn`. -/
theorem core_unaryLeW {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => [unaryLeW (aFn u) (bFn u)]) :=
  core_isNil_of (core_dropUnaryW hb ha)

/-- Self-delimiting pairing encoding of a `QuerySpec`. -/
def encodeSpec (sp : QuerySpec) : Word :=
  pairWord (encodeWordList sp.qs) sp.tt

/-- Decoder inverting `encodeSpec`. -/
def decodeSpec (w : Word) : QuerySpec :=
  ⟨decodeWordList (fstWord w), sndWord w⟩

/-- `decodeSpec (encodeSpec sp) = sp`. -/
@[simp] theorem decodeSpec_encodeSpec (sp : QuerySpec) : decodeSpec (encodeSpec sp) = sp := by
  simp [decodeSpec, encodeSpec]

/-- Polynomial length bound for `encodeWordList qs` when `qs.length ≤ k` and `∀ q ∈ qs, |q| ≤ M`. -/
theorem encodeWordList_length_le_of_bound (k qLenMax : Nat) :
    ∀ qs : List Word, qs.length ≤ k → (∀ q ∈ qs, q.length ≤ qLenMax) →
      (encodeWordList qs).length ≤ k * (2 * qLenMax + 1)
  | [], _, _ => by simp [encodeWordList]
  | q :: qs, hk, hq => by
      simp only [List.length_cons] at hk
      have h1 : q.length ≤ qLenMax := hq q (by simp)
      have ih1 : (encodeWordList qs).length ≤ (k - 1) * (2 * qLenMax + 1) :=
        encodeWordList_length_le_of_bound (k - 1) qLenMax qs (by omega)
          (fun x hx => hq x (by simp [hx]))
      simp only [encodeWordList, pairWord_length]
      have hmul : (k - 1) * (2 * qLenMax + 1) + (2 * qLenMax + 1) = k * (2 * qLenMax + 1) := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.succ_mul]
      omega

/-- Bit-length bound for `encodeSpec sp` under `sp.valid ∧ sp.qs.length ≤ k ∧ ∀ q ∈ sp.qs, |q| ≤ M`. -/
theorem encodeSpec_length_le_of_wf {sp : QuerySpec} {k qLenMax : Nat}
    (hvalid : sp.valid) (hk : sp.qs.length ≤ k) (hq : ∀ q ∈ sp.qs, q.length ≤ qLenMax) :
    (encodeSpec sp).length ≤ 2 * k * (2 * qLenMax + 1) + 2 ^ k + 1 := by
  have h1 := encodeWordList_length_le_of_bound k qLenMax sp.qs hk hq
  have h2 : sp.tt.length ≤ 2 ^ k := by
    rw [hvalid]
    exact Nat.pow_le_pow_right (by decide) hk
  simp only [encodeSpec, pairWord_length, Nat.mul_assoc]
  omega

/-- Bit-length bound on `filterWordListW` for arbitrary raw inputs. -/
theorem filterWordListW_length_le (p : Word → Word → Bool) (xs ctx : Word) :
    (filterWordListW p xs ctx).length ≤ xs.length := by
  unfold filterWordListW
  have h := foldl_filterWordListW p ctx (decodeWordList xs) []
  simp only [encodeWordList, List.append_nil] at h
  rw [h, revWordListW_encodeWordList, List.reverse_reverse]
  exact Nat.le_trans (encodeWordList_sublist_length_le List.filter_sublist)
    (encodeWordList_decodeWordList_length_le xs)

/-- One recursion layer of depth-bounded `restrictTT` on `(qStar, qsW, tt)`. -/
def restrictTTDepthOne (b : Bool) (subFn : Word → Word) (args : Word) : Word :=
  let qStar := fstWord args
  let qsW := fstWord (sndWord args)
  let tt := sndWord (sndWord args)
  if isPairWord qsW then
    let q := fstWord qsW
    let qsRest := sndWord qsW
    let halfU := halfUnaryW tt
    if q == qStar then
      subFn (pairWord qStar (pairWord qsRest (if b then dropUnaryW halfU tt else takeUnaryW halfU tt)))
    else
      subFn (pairWord qStar (pairWord qsRest (takeUnaryW halfU tt))) ++
      subFn (pairWord qStar (pairWord qsRest (dropUnaryW halfU tt)))
  else tt

/-- `restrictTTDepthOne` preserves `CorePolyTimeFn` with `O(1)` combinator overhead. -/
theorem core_restrictTTDepthOne (b : Bool) {subFn : Word → Word} (hsub : CorePolyTimeFn subFn) :
    CorePolyTimeFn (restrictTTDepthOne b subFn) := by
  have hqStar := core_fst
  have hqsW := core_fst_of core_snd
  have htt := core_snd_of core_snd
  have hq := core_fst_of hqsW
  have hqsRest := core_snd_of hqsW
  have hhalf := core_halfUnaryW htt
  have htake := core_takeUnaryW hhalf htt
  have hdrop := core_dropUnaryW hhalf htt
  have hsubTake := core_comp hsub (core_pair hqStar (core_pair hqsRest htake))
  have hsubDrop := core_comp hsub (core_pair hqStar (core_pair hqsRest hdrop))
  cases b
  · exact (core_iteBool (core_isPairWord hqsW)
      (core_iteBool (core_eq hq hqStar) hsubTake (core_append hsubTake hsubDrop))
      htt).of_eq fun _ => rfl
  · exact (core_iteBool (core_isPairWord hqsW)
      (core_iteBool (core_eq hq hqStar) hsubDrop (core_append hsubTake hsubDrop))
      htt).of_eq fun _ => rfl

/-- Packed `(qStar, (qsW, tt))` evaluator unrolled `k` levels for `restrictTT`. -/
def restrictTTDepthArgs (b : Bool) : Nat → Word → Word
  | 0, args => sndWord (sndWord args)
  | k + 1, args => restrictTTDepthOne b (restrictTTDepthArgs b k) args

/-- `restrictTTDepthArgs b k` is computable in `CorePolyTimeFn` for every fixed `k`. -/
theorem core_restrictTTDepthArgs (b : Bool) :
    ∀ k : Nat, CorePolyTimeFn (restrictTTDepthArgs b k)
  | 0 => core_snd_of core_snd
  | k + 1 => core_restrictTTDepthOne b (core_restrictTTDepthArgs b k)

/-- Word-level `restrictTT` for specs of query depth `≤ k`. -/
def restrictTTDepthW (k : Nat) (qStar : Word) (b : Bool) (qsW tt : Word) : Word :=
  restrictTTDepthArgs b k (pairWord qStar (pairWord qsW tt))

/-- `restrictTTDepthW` is computable in `CorePolyTimeFn`. -/
theorem core_restrictTTDepthW (k : Nat) (b : Bool) {qFn qsFn ttFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hqs : CorePolyTimeFn qsFn) (htt : CorePolyTimeFn ttFn) :
    CorePolyTimeFn (fun u => restrictTTDepthW k (qFn u) b (qsFn u) (ttFn u)) :=
  core_comp (core_restrictTTDepthArgs b k) (core_pair hq (core_pair hqs htt))

/-- `restrictTTDepthW` never increases `tt.length`. -/
theorem restrictTTDepthW_length_le :
    ∀ (k : Nat) (qStar : Word) (b : Bool) (qsW tt : Word),
      (restrictTTDepthW k qStar b qsW tt).length ≤ tt.length
  | 0, _, _, _, tt => by simp [restrictTTDepthW, restrictTTDepthArgs]
  | k + 1, qStar, b, qsW, tt => by
      dsimp only [restrictTTDepthW, restrictTTDepthArgs, restrictTTDepthOne]
      simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hp : isPairWord qsW = true
      · simp only [hp, ↓reduceIte]
        by_cases heq : (fstWord qsW == qStar) = true
        · simp only [heq, ↓reduceIte]
          cases b
          · exact Nat.le_trans
              (restrictTTDepthW_length_le k qStar false (sndWord qsW) _)
              (takeUnaryW_length_le _ tt)
          · exact Nat.le_trans
              (restrictTTDepthW_length_le k qStar true (sndWord qsW) _)
              (dropUnaryW_length_le _ tt)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.length_append]
          have h1 := restrictTTDepthW_length_le k qStar b (sndWord qsW)
            (takeUnaryW (halfUnaryW tt) tt)
          have h2 := restrictTTDepthW_length_le k qStar b (sndWord qsW)
            (dropUnaryW (halfUnaryW tt) tt)
          dsimp only [restrictTTDepthW] at h1 h2
          have hsplit : (takeUnaryW (halfUnaryW tt) tt).length +
              (dropUnaryW (halfUnaryW tt) tt).length = tt.length := by
            simp only [takeUnaryW_eq, dropUnaryW_eq, List.length_take, List.length_drop]
            omega
          omega
      · have hpf : isPairWord qsW = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]

/-- Exact equivalence between `restrictTTDepthW` and `restrictTT` when `qs.length ≤ k` and
`tt.length = 2 ^ qs.length`. -/
theorem restrictTTDepthW_eq_restrictTT :
    ∀ (k : Nat) (qStar : Word) (b : Bool) (qs : List Word) (tt : Word),
      qs.length ≤ k → tt.length = 2 ^ qs.length →
      restrictTTDepthW k qStar b (encodeWordList qs) tt = restrictTT qStar b qs tt
  | 0, _, _, [], tt, _, _ => by simp [restrictTTDepthW, restrictTTDepthArgs, restrictTT]
  | 0, _, _, _ :: _, _, hle, _ => by simp at hle
  | k + 1, qStar, b, [], tt, _, _ => by
      simp [restrictTTDepthW, restrictTTDepthArgs, restrictTTDepthOne, encodeWordList,
        isPairWord_nil, restrictTT]
  | k + 1, qStar, b, q :: qs, tt, hle, hlen => by
      simp only [List.length_cons] at hle hlen
      have hhalf_eq : (halfUnaryW tt).length = 2 ^ qs.length := by
        rw [halfUnaryW, unaryWord_length, hlen, Nat.pow_succ, Nat.mul_div_left _ (by decide)]
      have hhalf_le : 2 ^ qs.length ≤ tt.length := by rw [hlen, Nat.pow_succ]; omega
      have htake_len : (tt.take (2 ^ qs.length)).length = 2 ^ qs.length := by
        rw [List.length_take, Nat.min_eq_left hhalf_le]
      have hdrop_len : (tt.drop (2 ^ qs.length)).length = 2 ^ qs.length := by
        rw [List.length_drop, hlen, Nat.pow_succ]; omega
      dsimp only [restrictTTDepthW, restrictTTDepthArgs, restrictTTDepthOne]
      simp only [fstWord_pairWord, sndWord_pairWord, encodeWordList, isPairWord_pairWord, ↓reduceIte,
        takeUnaryW_eq, dropUnaryW_eq, hhalf_eq, restrictTT]
      by_cases hq : q = qStar
      · subst hq
        simp only [beq_self_eq_true, ↓reduceIte]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact restrictTTDepthW_eq_restrictTT k q false qs _ (by omega) htake_len
        · simp only [↓reduceIte]
          exact restrictTTDepthW_eq_restrictTT k q true qs _ (by omega) hdrop_len
      · have hne : (q == qStar) = false := beq_false_of_ne hq
        simp only [hne, Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff.mpr fun h => absurd h hq]
        change restrictTTDepthW k qStar b (encodeWordList qs) (tt.take (2 ^ qs.length)) ++
            restrictTTDepthW k qStar b (encodeWordList qs) (tt.drop (2 ^ qs.length)) = _
        rw [restrictTTDepthW_eq_restrictTT k qStar b qs _ (by omega) htake_len,
          restrictTTDepthW_eq_restrictTT k qStar b qs _ (by omega) hdrop_len]

/-- Word-level compilation of `restrictSpec qStar b sp`. -/
def restrictSpecW (k : Nat) (qStar : Word) (b : Bool) (spW : Word) : Word :=
  pairWord (filterWordListW (fun q qs => !(q == qs)) (fstWord spW) qStar)
    (restrictTTDepthW k qStar b (fstWord spW) (sndWord spW))

/-- `restrictSpecW` matches `encodeSpec (restrictSpec qStar b sp)` on valid specs of depth `≤ k`. -/
theorem restrictSpecW_encodeSpec {k : Nat} {sp : QuerySpec} (qStar : Word) (b : Bool)
    (hvalid : sp.valid) (hle : sp.qs.length ≤ k) :
    restrictSpecW k qStar b (encodeSpec sp) = encodeSpec (restrictSpec qStar b sp) := by
  simp only [restrictSpecW, encodeSpec, fstWord_pairWord, sndWord_pairWord,
    filterWordListW_encodeWordList, restrictTTDepthW_eq_restrictTT k qStar b sp.qs sp.tt hle hvalid]
  refine congrArg (fun x => pairWord (encodeWordList x) _) ?_
  apply List.filter_congr
  intro q _
  by_cases hq : q = qStar <;> simp [hq]

/-- Bit-length bound on `restrictSpecW`: `(restrictSpecW k qStar b spW).length ≤ 3 * spW.length + 1`. -/
theorem restrictSpecW_length_le (k : Nat) (qStar : Word) (b : Bool) (spW : Word) :
    (restrictSpecW k qStar b spW).length ≤ 3 * spW.length + 1 := by
  have h1 := filterWordListW_length_le (fun q qs => !(q == qs)) (fstWord spW) qStar
  have h2 := restrictTTDepthW_length_le k qStar b (fstWord spW) (sndWord spW)
  have hf := fstWord_length_le spW
  have hs := sndWord_length_le spW
  rw [restrictSpecW, pairWord_length]
  omega

/-- `restrictSpecW` is computable in `CorePolyTimeFn`. -/
theorem core_restrictSpecW (k : Nat) (b : Bool) {qFn spFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hsp : CorePolyTimeFn spFn) :
    CorePolyTimeFn (fun u => restrictSpecW k (qFn u) b (spFn u)) :=
  core_pair
    (core_filterWordListW (core_fst_of hsp) hq (core_notBool (core_eq core_fst core_snd)))
    (core_restrictTTDepthW k b hq (core_fst_of hsp) (core_snd_of hsp))

/-- Unary computation of `owBound k sU.length`. -/
def owBoundUnaryW : Nat → Word → Word
  | 0, _ => [true]
  | k + 1, sU => unaryWord (4 * (k + 1) * (sU.length + 1) * (owBoundUnaryW k sU).length)

/-- `(owBoundUnaryW k sU).length = owBound k sU.length`. -/
@[simp] theorem owBoundUnaryW_length :
    ∀ (k : Nat) (sU : Word), (owBoundUnaryW k sU).length = owBound k sU.length
  | 0, _ => rfl
  | k + 1, sU => by
      simp only [owBoundUnaryW, unaryWord_length, owBound, owBoundUnaryW_length k sU]

/-- `owBoundUnaryW k` is computable in `CorePolyTimeFn`. -/
theorem core_owBoundUnaryW : ∀ (k : Nat) {sFn : Word → Word}, CorePolyTimeFn sFn →
    CorePolyTimeFn (fun u => owBoundUnaryW k (sFn u))
  | 0, _, _ => core_const [true]
  | k + 1, sFn, hs => by
      have hrec := core_owBoundUnaryW k hs
      have hs1 := core_consBit_of hs true
      have hmul := core_unaryMulNat (4 * (k + 1)) (core_unaryLenMul hs1 hrec)
      exact hmul.of_eq fun u => by
        simp only [owBoundUnaryW, unaryMulNat, unaryWord, List.length_replicate, List.length_cons,
          Nat.mul_assoc]

private def pruneZeroStep (st spW : Word) : Word :=
  let cur := fstWord st
  let ans := sndWord st
  pairWord (true :: cur) (if (sndWord spW).headD false then true :: cur else ans)

/-- Word-level `pruneZero`, scanning `decodeWordList specsW` in one pass. -/
def pruneZeroW (specsW : Word) : Word :=
  pairWord (sndWord ((decodeWordList specsW).foldl pruneZeroStep (pairWord [] []))) []

private theorem foldl_pruneZeroW (specs : List QuerySpec) :
    ∀ (k ans : Nat),
      (specs.map encodeSpec).foldl pruneZeroStep (pairWord (unaryWord k) (unaryWord ans)) =
        pairWord (unaryWord (k + specs.length))
          (unaryWord (match ((List.range specs.length).filter fun j =>
            (specs[j]!).tt.headD false).getLast? with
          | none => ans | some j => k + j + 1)) := by
  induction specs with
  | nil => intro k ans; simp
  | cons sp rest ih =>
      intro k ans; let L := sp :: rest
      simp only [List.map_cons, List.foldl_cons, pruneZeroStep, encodeSpec, fstWord_pairWord,
        sndWord_pairWord, List.length_cons]
      have hsuck : true :: unaryWord k = unaryWord (k + 1) := by simp [unaryWord, List.replicate_succ]
      have hrange : List.range (rest.length + 1) = 0 :: (List.range rest.length).map (· + 1) := by
        apply List.ext_getElem (by simp); intro u _ _; cases u <;> simp
      have hfilt : ((List.range rest.length).map (· + 1)).filter (fun j => (L[j]!).tt.headD false) =
          ((List.range rest.length).filter fun j => (rest[j]!).tt.headD false).map (· + 1) := by
        rw [List.filter_map]; rfl
      cases hhd : sp.tt.headD false
      · simp only [Bool.false_eq_true, ↓reduceIte, hsuck]; rw [ih (k + 1) ans]
        change pairWord (unaryWord (k + 1 + rest.length)) _ = _
        have heqL : sp :: rest = L := rfl
        have h0f : L[0]!.tt.headD false = false := hhd
        rw [heqL, hrange, List.filter_cons]; simp only [h0f, Bool.false_eq_true, ↓reduceIte, hfilt]
        have hgl : (((List.range rest.length).filter fun j => (rest[j]!).tt.headD false).map
            (· + 1)).getLast? =
            ((List.range rest.length).filter fun j => (rest[j]!).tt.headD false).getLast?.map (· + 1) := by
          cases (List.range rest.length).filter (fun j => (rest[j]!).tt.headD false) <;> simp [List.getLast?_cons]
        rw [hgl, show k + 1 + rest.length = k + (rest.length + 1) by omega]
        cases hres : ((List.range rest.length).filter fun j => (rest[j]!).tt.headD false).getLast?
        · simp
        · simp only [Option.map_some]; congr 2; omega
      · simp only [↓reduceIte, hsuck]; rw [ih (k + 1) (k + 1)]
        change pairWord (unaryWord (k + 1 + rest.length)) _ = _
        have heqL : sp :: rest = L := rfl
        have h0t : L[0]!.tt.headD false = true := hhd
        rw [heqL, hrange, List.filter_cons]; simp only [h0t, ↓reduceIte, hfilt]
        rw [show k + 1 + rest.length = k + (rest.length + 1) by omega]
        cases hres : ((List.range rest.length).filter fun j => (rest[j]!).tt.headD false).getLast?
        · rw [List.getLast?_eq_none_iff.mp hres]; rfl
        · obtain ⟨xs, hxs⟩ := List.getLast?_eq_some_iff.mp hres
          rw [hxs]; simp [List.map_append, List.getLast?_cons]; congr 2; omega

/-- `pruneZeroW` matches `encodeWordList ((pruneZero specs).map unaryWord)` verbatim. -/
@[simp] theorem pruneZeroW_encodeSpec (specs : List QuerySpec) :
    pruneZeroW (encodeWordList (specs.map encodeSpec)) = encodeWordList ((pruneZero specs).map unaryWord) := by
  unfold pruneZeroW pruneZero; dsimp only; rw [decodeWordList_encodeWordList]
  have h := foldl_pruneZeroW specs 0 0; simp only [show unaryWord 0 = [] from rfl, Nat.zero_add] at h
  rw [h, sndWord_pairWord]
  cases hgl : ((List.range specs.length).filter fun j => (specs[j]!).tt.headD false).getLast? <;>
    simp [hgl, encodeWordList]

/-- `pruneZeroW` is computable in `CorePolyTimeFn`. -/
theorem core_pruneZeroW {specsFn : Word → Word} (hspecs : CorePolyTimeFn specsFn) :
    CorePolyTimeFn (fun u => pruneZeroW (specsFn u)) := by
  rcases hspecs with ⟨ws⟩
  have hst := core_fst_of core_snd; have hcur := core_fst_of hst; have hans := core_snd_of hst
  have hstep := core_pair (core_consBit_of hcur true)
    (core_iteBool (core_headD_false (core_snd_of core_fst)) (core_consBit_of hcur true) hans)
  have hfold := @core_foldWordList specsFn (fun _ => pairWord [] []) (fun spW st _ => pruneZeroStep st spW)
    ⟨ws⟩ (core_pair (core_const []) (core_const [])) hstep
    (fun u rem acc => (fstWord acc).length + (decodeWordList rem).length ≤ (specsFn u).length ∧
      (sndWord acc).length + (decodeWordList rem).length ≤ (specsFn u).length ∧
      acc = pairWord (fstWord acc) (sndWord acc))
    (3 * ws.coeff + 1) ws.deg
    (fun u => ⟨by simp [length_decodeWordList_le], by simp [length_decodeWordList_le], rfl⟩)
    (fun u rem acc _ hp ⟨h1, h2, heq⟩ => by
      have hpow : 1 ≤ (u.length + 1) ^ ws.deg := Nat.pow_pos (Nat.succ_pos _)
      have hws := ws.len_le u
      have hdec : decodeWordList rem = fstWord rem :: decodeWordList (sndWord rem) := by
        rw [decodeWordList]; simp [hp]
      have hbd : acc.length ≤ (3 * ws.coeff + 1) * (u.length + 1) ^ ws.deg := by
        conv_lhs => rw [heq, pairWord_length]
        rw [Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨hbd, ?_, ?_, by simp [pruneZeroStep]⟩
      · simp only [pruneZeroStep, fstWord_pairWord, List.length_cons]; rw [hdec, List.length_cons] at h1; omega
      · simp only [pruneZeroStep, sndWord_pairWord]; rw [hdec, List.length_cons] at h1 h2
        cases (sndWord (fstWord rem)).headD false <;> simp only [Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega)
    (fun u _ acc _ _ ⟨h1, h2, heq⟩ => by
      have hpow : 1 ≤ (u.length + 1) ^ ws.deg := Nat.pow_pos (Nat.succ_pos _)
      have hws := ws.len_le u
      conv_lhs => rw [heq, pairWord_length]
      rw [Nat.add_mul, Nat.mul_assoc]; omega)
  exact core_pair (core_snd_of hfold) (core_const [])

private def greedyDisjointStep (st jU specsW : Word) : Word :=
  let revD := fstWord st
  let seenQ := sndWord st
  let qsW := fstWord (getElemUnaryW specsW jU)
  if anyWordListW (fun q seen => containsWordListW seen q) qsW seenQ then st
  else pairWord (pairWord jU revD) (appendWordListW seenQ qsW)

/-- Word-level `greedyDisjoint specs U`, returning `pairWord dW seenQW`. -/
def greedyDisjointW (specsW uW : Word) : Word :=
  let res := (decodeWordList uW).foldl (fun st jU => greedyDisjointStep st jU specsW)
    (pairWord [] [])
  pairWord (revWordListW (fstWord res)) (sndWord res)

private theorem foldl_greedyDisjointW (specs : List QuerySpec) :
    ∀ (U accD : List Nat) (seenQ : List Word),
      (U.map unaryWord).foldl
        (fun st jU => greedyDisjointStep st jU (encodeWordList (specs.map encodeSpec)))
        (pairWord (encodeWordList (accD.reverse.map unaryWord)) (encodeWordList seenQ)) =
        let res := U.foldl (fun st j =>
          let qs := (specs[j]!).qs
          if qs.any (fun q => st.2.contains q) then st else (st.1 ++ [j], st.2 ++ qs))
          (accD, seenQ)
        pairWord (encodeWordList (res.1.reverse.map unaryWord)) (encodeWordList res.2)
  | [], _, _ => by simp
  | j :: U, accD, seenQ => by
      simp only [List.map_cons, List.foldl_cons]
      let spE := specs.map encodeSpec
      have hget : fstWord (getElemUnaryW (encodeWordList spE) (unaryWord j)) =
          encodeWordList (specs[j]!).qs := by
        rw [getElemUnaryW_encodeWordList]
        by_cases hj : j < specs.length
        · rw [getElem!_pos spE j (by simpa [spE]), List.getElem_map,
            getElem!_pos specs j hj, encodeSpec, fstWord_pairWord]
        · have hge : spE.length ≤ j := by simpa [spE] using Nat.le_of_not_lt hj
          have h1 : spE[j]! = [] := by
            simp [getElem!_def, List.getElem?_eq_none hge]; rfl
          have h2 : (specs[j]!).qs = [] := by
            simp [getElem!_def, List.getElem?_eq_none (Nat.le_of_not_lt hj)]; rfl
          rw [h1, h2]; rfl
      have hany : anyWordListW (fun q seen => containsWordListW seen q)
          (encodeWordList (specs[j]!).qs) (encodeWordList seenQ) =
          (specs[j]!).qs.any (fun q => seenQ.contains q) := by
        rw [anyWordListW_encodeWordList]
        congr 1; funext q
        exact containsWordListW_encodeWordList seenQ q
      have hstep : greedyDisjointStep
          (pairWord (encodeWordList (accD.reverse.map unaryWord)) (encodeWordList seenQ))
          (unaryWord j) (encodeWordList spE) =
          if (specs[j]!).qs.any (fun q => seenQ.contains q) then
            pairWord (encodeWordList (accD.reverse.map unaryWord)) (encodeWordList seenQ)
          else
            pairWord (encodeWordList ((accD ++ [j]).reverse.map unaryWord))
              (encodeWordList (seenQ ++ (specs[j]!).qs)) := by
        dsimp only [greedyDisjointStep]
        rw [fstWord_pairWord, sndWord_pairWord, hget, hany]
        cases (specs[j]!).qs.any (fun q => seenQ.contains q)
        · simp [encodeWordList, List.reverse_append]
        · simp
      rw [hstep]
      cases (specs[j]!).qs.any (fun q => seenQ.contains q)
      · exact foldl_greedyDisjointW specs U (accD ++ [j]) (seenQ ++ (specs[j]!).qs)
      · exact foldl_greedyDisjointW specs U accD seenQ

/-- `greedyDisjointW` matches `greedyDisjoint` on encoded inputs. -/
theorem greedyDisjointW_encode (specs : List QuerySpec) (U : List Nat) :
    greedyDisjointW (encodeWordList (specs.map encodeSpec)) (encodeWordList (U.map unaryWord)) =
      let res := greedyDisjoint specs U
      pairWord (encodeWordList (res.1.map unaryWord)) (encodeWordList res.2) := by
  dsimp only [greedyDisjointW, greedyDisjoint]
  rw [decodeWordList_encodeWordList]
  have h := foldl_greedyDisjointW specs U [] []
  simp only [List.reverse_nil, List.map_nil, encodeWordList] at h
  rw [h, fstWord_pairWord, sndWord_pairWord, revWordListW_encodeWordList, ← List.map_reverse,
    List.reverse_reverse]

/-- `greedyDisjointW` is computable in `CorePolyTimeFn`. -/
theorem core_greedyDisjointW {specsFn uFn : Word → Word}
    (hspecs : CorePolyTimeFn specsFn) (hu : CorePolyTimeFn uFn) :
    CorePolyTimeFn (fun v => greedyDisjointW (specsFn v) (uFn v)) := by
  rcases hspecs with ⟨wsp⟩; rcases hu with ⟨wu⟩
  have hjU := core_fst; have hst := core_fst_of core_snd
  have hspV := core_comp ⟨wsp⟩ (core_snd_of core_snd)
  have hrevD := core_fst_of hst; have hseenQ := core_snd_of hst
  have hqsW := core_fst_of (core_getElemUnaryW hspV hjU)
  have hany := @core_anyWordListW (fun q seen => containsWordListW seen q) _ _ hqsW hseenQ
    (core_containsWordListW core_snd core_fst)
  have hstep : CorePolyTimeFn (fun p =>
      greedyDisjointStep (fstWord (sndWord p)) (fstWord p) (specsFn (sndWord (sndWord p)))) :=
    core_iteBool hany hst (core_pair (core_pair hjU hrevD) (core_appendWordListW hseenQ hqsW))
  let D := max wu.deg wsp.deg; let cM := 4 * wu.coeff + wsp.coeff + 2
  have hprod_bd : ∀ v, (uFn v).length * (cM * (v.length + 1) ^ D) ≤
      (wu.coeff * cM) * (v.length + 1) ^ (wu.deg + D) := fun v => by
    calc (uFn v).length * (cM * (v.length + 1) ^ D)
        ≤ (wu.coeff * (v.length + 1) ^ wu.deg) * (cM * (v.length + 1) ^ D) :=
            Nat.mul_le_mul_right _ (wu.len_le v)
      _ = (wu.coeff * cM) * ((v.length + 1) ^ wu.deg * (v.length + 1) ^ D) := by ring
      _ = (wu.coeff * cM) * (v.length + 1) ^ (wu.deg + D) := by rw [Nat.pow_add]
  have hfold := @core_foldWordList uFn (fun _ => pairWord [] [])
    (fun jU st v => greedyDisjointStep st jU (specsFn v)) ⟨wu⟩ (core_pair (core_const []) (core_const [])) hstep
    (fun v rem acc => isPairWord acc = true ∧
      acc.length + rem.length * (cM * (v.length + 1) ^ D) ≤ 1 + (uFn v).length * (cM * (v.length + 1) ^ D))
    (1 + wu.coeff * cM) (wu.deg + D) (fun _ => ⟨isPairWord_pairWord [] [], Nat.le_refl _⟩)
    (fun v rem acc hrem hp ⟨hpa, hlen⟩ => by
      have hn1 : 1 ≤ v.length + 1 := Nat.succ_pos _
      have h1_tot : 1 ≤ (v.length + 1) ^ (wu.deg + D) := Nat.pow_pos hn1
      have h1_D : 1 ≤ (v.length + 1) ^ D := Nat.pow_pos hn1
      have hwu := Nat.le_trans (wu.len_le v)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left wu.deg wsp.deg)))
      have hwsp := Nat.le_trans (wsp.len_le v)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right wu.deg wsp.deg)))
      have hprod := hprod_bd v
      have hbd : acc.length ≤ (1 + wu.coeff * cM) * (v.length + 1) ^ (wu.deg + D) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      refine ⟨hbd, ?_⟩
      have hjU : (fstWord rem).length ≤ (uFn v).length := Nat.le_trans (fstWord_length_le rem) hrem
      have hqs_le : (fstWord (getElemUnaryW (specsFn v) (fstWord rem))).length ≤ (specsFn v).length :=
        Nat.le_trans (fstWord_length_le _) (getElemUnaryW_length_le _ _)
      have hlt_rem := sndWord_lt_of_isPairWord hp
      have hmul_drop : (sndWord rem).length * (cM * (v.length + 1) ^ D) + cM * (v.length + 1) ^ D ≤
          rem.length * (cM * (v.length + 1) ^ D) := by
        calc (sndWord rem).length * (cM * (v.length + 1) ^ D) + cM * (v.length + 1) ^ D
            = ((sndWord rem).length + 1) * (cM * (v.length + 1) ^ D) := by ring
          _ ≤ rem.length * (cM * (v.length + 1) ^ D) := Nat.mul_le_mul_right _ hlt_rem
      dsimp only [greedyDisjointStep]; split
      · exact ⟨hpa, by omega⟩
      · have happ := appendWordListW_length_le (sndWord acc) (fstWord (getElemUnaryW (specsFn v) (fstWord rem)))
        have hacc_eq : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
          conv_lhs => rw [isPairWord_elim hpa, pairWord_length]
        have hstep_len : (pairWord (pairWord (fstWord rem) (fstWord acc))
            (appendWordListW (sndWord acc) (fstWord (getElemUnaryW (specsFn v) (fstWord rem))))).length ≤
            acc.length + cM * (v.length + 1) ^ D := by
          rw [pairWord_length, pairWord_length]; dsimp only [cM, D]
          have h1_m : 1 ≤ (v.length + 1) ^ max wu.deg wsp.deg := h1_D
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
        exact ⟨isPairWord_pairWord _ _, by omega⟩)
    (fun v _ acc _ _ ⟨_, hlen⟩ => by
      have h1_tot : 1 ≤ (v.length + 1) ^ (wu.deg + D) := Nat.pow_pos (Nat.succ_pos _)
      have hprod := hprod_bd v; rw [Nat.add_mul, Nat.one_mul]; omega)
  exact core_pair (core_revWordListW (core_fst_of hfold)) (core_snd_of hfold)

private def findHeavyQueryW (specsW uW seenQW thrU : Word) : Word :=
  findWordListW
    (fun q ctx =>
      let thr := fstWord ctx
      let spW := fstWord (sndWord ctx)
      let u := sndWord (sndWord ctx)
      unaryLeW thr (countWordListW
        (filterWordListW
          (fun jU ctx' => containsWordListW (fstWord (getElemUnaryW (fstWord ctx') jU)) (sndWord ctx'))
          u (pairWord spW q))))
    seenQW (pairWord thrU (pairWord specsW uW))

private theorem core_findHeavyQueryW {specsFn uFn seenFn thrFn : Word → Word}
    (hspecs : CorePolyTimeFn specsFn) (hu : CorePolyTimeFn uFn)
    (hseen : CorePolyTimeFn seenFn) (hthr : CorePolyTimeFn thrFn) :
    CorePolyTimeFn (fun v => findHeavyQueryW (specsFn v) (uFn v) (seenFn v) (thrFn v)) := by
  have hp_in : CorePolyTimeFn (fun p =>
      [containsWordListW (fstWord (getElemUnaryW (fstWord (sndWord p)) (fstWord p)))
        (sndWord (sndWord p))]) :=
    core_containsWordListW
      (core_fst_of (core_getElemUnaryW (core_fst_of core_snd) core_fst))
      (core_snd_of core_snd)
  have hcnt := core_countWordListW
    (@core_filterWordListW
      (fun jU ctx' => containsWordListW (fstWord (getElemUnaryW (fstWord ctx') jU)) (sndWord ctx'))
      _ _
      (core_snd_of (core_snd_of core_snd))
      (core_pair (core_fst_of (core_snd_of core_snd)) core_fst)
      hp_in)
  have hp_out := (core_unaryLeW (core_fst_of core_snd) hcnt).of_eq fun _ => rfl
  exact core_findWordListW hseen (core_pair hthr (core_pair hspecs hu)) hp_out

private theorem findHeavyQueryW_encode (specs : List QuerySpec) (U : List Nat)
    (seenQ : List Word) (thr : Nat) :
    findHeavyQueryW (encodeWordList (specs.map encodeSpec)) (encodeWordList (U.map unaryWord))
      (encodeWordList seenQ) (unaryWord thr) =
      match seenQ.find? fun q =>
          decide (thr ≤ (U.filter fun j => (specs[j]!).qs.contains q).length) with
      | none => pairWord [false] []
      | some qStar => pairWord [true] qStar := by
  unfold findHeavyQueryW
  rw [findWordListW_encodeWordList]
  congr 2; funext q
  simp only [fstWord_pairWord, sndWord_pairWord, filterWordListW_encodeWordList,
    countWordListW_eq, decodeWordList_encodeWordList, List.length_map, unaryLeW_eq, unaryWord_length]
  congr 1
  have hfilt : (U.map unaryWord).filter (fun jU =>
      containsWordListW (fstWord (getElemUnaryW (encodeWordList (specs.map encodeSpec)) jU)) q) =
      (U.filter fun j => (specs[j]!).qs.contains q).map unaryWord := by
    let spE := specs.map encodeSpec
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro j _
    simp only [Function.comp_def, getElemUnaryW_encodeWordList]
    by_cases hj : j < specs.length
    · rw [getElem!_pos spE j (by simpa [spE]), List.getElem_map,
        getElem!_pos specs j hj, encodeSpec, fstWord_pairWord, containsWordListW_encodeWordList]
    · have hge : spE.length ≤ j := by simpa [spE] using Nat.le_of_not_lt hj
      have h1 : spE[j]! = [] := by
        simp [getElem!_def, List.getElem?_eq_none hge]; rfl
      have h2 : (specs[j]!).qs = [] := by
        simp [getElem!_def, List.getElem?_eq_none (Nat.le_of_not_lt hj)]; rfl
      rw [h1, h2]
      rw [show fstWord [] = [] from rfl, show ([] : Word) = encodeWordList [] from rfl,
        containsWordListW_encodeWordList]
  rw [hfilt, List.length_map]

private def macroOfW (bW tU : Word) : Word :=
  countWordListW (filterWordListW (fun jU t => !unaryLeW t jU) bW tU)

private theorem macroOfW_encode (B : List Nat) (t : Nat) :
    macroOfW (encodeWordList (B.map unaryWord)) (unaryWord t) = unaryWord (macroOf B t) := by
  unfold macroOfW macroOf
  rw [filterWordListW_encodeWordList, countWordListW_eq, decodeWordList_encodeWordList,
    List.filter_map, List.length_map]
  congr 2
  apply List.filter_congr
  intro j _
  simp only [Function.comp_def, unaryLeW_eq, unaryWord_length]
  by_cases h : j + 1 ≤ t
  · have hnt : ¬(t ≤ j) := by omega
    simp [h, hnt]
  · have ht : t ≤ j := by omega
    simp [h, ht]

private theorem core_macroOfW {bFn tFn : Word → Word}
    (hb : CorePolyTimeFn bFn) (ht : CorePolyTimeFn tFn) :
    CorePolyTimeFn (fun u => macroOfW (bFn u) (tFn u)) :=
  core_countWordListW (core_filterWordListW hb ht (core_notBool (core_unaryLeW core_snd core_fst)))

private def filterMacroSurvW (mU survMW bW : Word) : Word :=
  filterWordListW (fun tU ctx => containsWordListW (fstWord ctx) (macroOfW (sndWord ctx) tU))
    (rangeUnaryW (true :: mU)) (pairWord survMW bW)

private theorem filterMacroSurvW_encode (m : Nat) (survM B : List Nat) :
    filterMacroSurvW (unaryWord m) (encodeWordList (survM.map unaryWord))
      (encodeWordList (B.map unaryWord)) =
      encodeWordList (((List.range (m + 1)).filter fun t =>
        survM.contains (macroOf B t)).map unaryWord) := by
  unfold filterMacroSurvW
  have h1 : true :: unaryWord m = unaryWord (m + 1) := by
    simp [unaryWord, List.replicate_succ]
  rw [h1, rangeUnaryW_eq, unaryWord_length, filterWordListW_encodeWordList, List.filter_map]
  congr 2
  apply List.filter_congr
  intro t _
  simp only [Function.comp_def, fstWord_pairWord, sndWord_pairWord, macroOfW_encode,
    containsWordListW_encodeWordList]
  have hcont : ∀ (L : List Nat) (x : Nat),
      (L.map unaryWord).contains (unaryWord x) = L.contains x := by
    intro L x
    induction L with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons, List.contains_cons, ih]
        congr 1
        by_cases h : x = a
        · simp [h]
        · have hne : unaryWord x ≠ unaryWord a := fun hu => h (unaryWord_inj hu)
          simp [beq_false_of_ne hne, beq_false_of_ne h]
  exact hcont survM (macroOf B t)

private theorem core_filterMacroSurvW {mFn survFn bFn : Word → Word}
    (hm : CorePolyTimeFn mFn) (hsurv : CorePolyTimeFn survFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => filterMacroSurvW (mFn u) (survFn u) (bFn u)) :=
  core_filterWordListW (core_rangeUnaryW (core_consBit_of hm true))
    (core_pair hsurv hb)
    (core_containsWordListW (core_fst_of core_snd) (core_macroOfW (core_snd_of core_snd) core_fst))

/-- Word-level compilation of `owPruneOneBody`. -/
def owPruneOneBodyW (k : Nat) (recFn : Word → Word → Word)
    (sU specsW uW : Word) (headVal : Bool) : Word :=
  let mU := countWordListW specsW
  let gd := greedyDisjointW specsW uW
  let dW := fstWord gd
  let seenQW := sndWord gd
  if unaryLeW (true :: sU) (countWordListW dW) then
    if headVal then
      filterWordListW (fun tU dH => !unaryLeW tU dH) (rangeUnaryW (true :: mU)) (fstWord dW)
    else
      filterWordListW (fun tU dL => unaryLeW tU dL) (rangeUnaryW (true :: mU))
        (fstWord (revWordListW dW))
  else
    let thrU := unaryMulNat 2 (owBoundUnaryW k sU)
    let qRes := findHeavyQueryW specsW uW seenQW thrU
    if (fstWord qRes).headD false then
      let qStar := sndWord qRes
      let uQ := filterWordListW
        (fun jU ctx => containsWordListW (fstWord (getElemUnaryW (fstWord ctx) jU)) (sndWord ctx))
        uW (pairWord specsW qStar)
      let bW := takeWordListW thrU uQ
      let specsF := mapWordListW
        (fun jU ctx => restrictSpecW (k + 1) (fstWord ctx) false (getElemUnaryW (sndWord ctx) jU))
        bW (pairWord qStar specsW)
      let specsT := mapWordListW
        (fun jU ctx => restrictSpecW (k + 1) (fstWord ctx) true (getElemUnaryW (sndWord ctx) jU))
        bW (pairWord qStar specsW)
      let survM := appendWordListW (recFn sU specsF) (recFn sU specsT)
      filterMacroSurvW mU survM bW
    else
      rangeUnaryW (true :: mU)

/-- Word-level compilation of `owPruneOne`. -/
def owPruneOneW (k : Nat) (recFn : Word → Word → Word) (sU specsW : Word) : Word :=
  let mU := countWordListW specsW
  let enumW := enumWordListW specsW
  let eRes := findWordListW (fun e _ => (fstWord (sndWord e)).isEmpty) enumW []
  if (fstWord eRes).headD false then
    let jU := fstWord (sndWord eRes)
    let spW := sndWord (sndWord eRes)
    if (sndWord spW).headD false then
      filterWordListW (fun tU j => !unaryLeW tU j) (rangeUnaryW (true :: mU)) jU
    else
      filterWordListW (fun tU j => unaryLeW tU j) (rangeUnaryW (true :: mU)) jU
  else
    let u1P := filterWordListW (fun e _ => (sndWord (sndWord e)).headD false) enumW []
    let u0P := filterWordListW (fun e _ => !((sndWord (sndWord e)).headD false)) enumW []
    let headVal := unaryLeW (countWordListW u0P) (countWordListW u1P)
    let uW := mapWordListW (fun e _ => fstWord e) (if headVal then u1P else u0P) []
    owPruneOneBodyW k recFn sU specsW uW headVal

private theorem core_owPruneOneBodyW {k : Nat} {recFn : Word → Word → Word}
    (hrec : ∀ {sFn spFn : Word → Word}, CorePolyTimeFn sFn → CorePolyTimeFn spFn →
      CorePolyTimeFn (fun u => recFn (sFn u) (spFn u)))
    {sFn specsFn uFn : Word → Word} {headFn : Word → Bool}
    (hs : CorePolyTimeFn sFn) (hspecs : CorePolyTimeFn specsFn) (hu : CorePolyTimeFn uFn)
    (hhead : CorePolyTimeFn (fun v => [headFn v])) :
    CorePolyTimeFn (fun v => owPruneOneBodyW k recFn (sFn v) (specsFn v) (uFn v) (headFn v)) := by
  have hm := core_countWordListW hspecs
  have hrange := core_rangeUnaryW (core_consBit_of hm true)
  have hgd := core_greedyDisjointW hspecs hu
  have hdW := core_fst_of hgd
  have hseenQ := core_snd_of hgd
  have hbig := core_unaryLeW (core_consBit_of hs true) (core_countWordListW hdW)
  have hbranchTrue := core_iteBool hhead
    (@core_filterWordListW (fun tU dH => !unaryLeW tU dH) _ _ hrange (core_fst_of hdW)
      (core_notBool (core_unaryLeW core_fst core_snd)))
    (core_filterWordListW hrange (core_fst_of (core_revWordListW hdW))
      (core_unaryLeW core_fst core_snd))
  have hthr := core_unaryMulNat 2 (core_owBoundUnaryW k hs)
  have hqRes := core_findHeavyQueryW hspecs hu hseenQ hthr
  have hqStar := core_snd_of hqRes
  have huQ := @core_filterWordListW
    (fun jU ctx => containsWordListW (fstWord (getElemUnaryW (fstWord ctx) jU)) (sndWord ctx))
    _ _ hu (core_pair hspecs hqStar)
    (core_containsWordListW (core_fst_of (core_getElemUnaryW (core_fst_of core_snd) core_fst))
      (core_snd_of core_snd))
  have hbW := core_takeWordListW hthr huQ
  rcases hspecs with ⟨wsp⟩
  have hmapBranch : ∀ b : Bool, CorePolyTimeFn (fun v =>
      mapWordListW (fun jU ctx => restrictSpecW (k + 1) (fstWord ctx) b
        (getElemUnaryW (sndWord ctx) jU))
        (takeWordListW (unaryMulNat 2 (owBoundUnaryW k (sFn v)))
          (filterWordListW
            (fun jU ctx => containsWordListW (fstWord (getElemUnaryW (fstWord ctx) jU))
              (sndWord ctx))
            (uFn v) (pairWord (specsFn v) (sndWord (findHeavyQueryW (specsFn v) (uFn v)
              (sndWord (greedyDisjointW (specsFn v) (uFn v)))
              (unaryMulNat 2 (owBoundUnaryW k (sFn v))))))))
        (pairWord (sndWord (findHeavyQueryW (specsFn v) (uFn v)
          (sndWord (greedyDisjointW (specsFn v) (uFn v)))
          (unaryMulNat 2 (owBoundUnaryW k (sFn v))))) (specsFn v))) := fun b =>
    core_mapWordListW hbW (core_pair hqStar ⟨wsp⟩)
      (core_restrictSpecW (k + 1) b (core_fst_of core_snd)
        (core_getElemUnaryW (core_snd_of core_snd) core_fst))
      (3 * wsp.coeff + 1) wsp.deg
      (fun v w _ => by
        have hn1 : 1 ≤ v.length + 1 := Nat.succ_pos _
        have h1 : 1 ≤ (v.length + 1) ^ wsp.deg := Nat.pow_pos hn1
        have hle := wsp.len_le v
        have h1_le := restrictSpecW_length_le (k + 1) (sndWord (findHeavyQueryW (specsFn v)
          (uFn v) (sndWord (greedyDisjointW (specsFn v) (uFn v)))
          (unaryMulNat 2 (owBoundUnaryW k (sFn v))))) b (getElemUnaryW (specsFn v) w)
        have h2_le := getElemUnaryW_length_le (specsFn v) w
        simp only [fstWord_pairWord, sndWord_pairWord]
        rw [Nat.add_mul, Nat.mul_assoc]; omega)
  have hsurvM := core_appendWordListW (hrec hs (hmapBranch false)) (hrec hs (hmapBranch true))
  have helse := core_iteBool (core_headD_false (core_fst_of hqRes))
    (core_filterMacroSurvW hm hsurvM hbW) hrange
  exact (core_iteBool hbig hbranchTrue helse).of_eq fun _ => rfl

/-- `owPruneOneW` is computable in `CorePolyTimeFn` whenever `recFn` is. -/
theorem core_owPruneOneW {k : Nat} {recFn : Word → Word → Word}
    (hrec : ∀ {sFn spFn : Word → Word}, CorePolyTimeFn sFn → CorePolyTimeFn spFn →
      CorePolyTimeFn (fun u => recFn (sFn u) (spFn u)))
    {sFn specsFn : Word → Word}
    (hs : CorePolyTimeFn sFn) (hspecs : CorePolyTimeFn specsFn) :
    CorePolyTimeFn (fun v => owPruneOneW k recFn (sFn v) (specsFn v)) := by
  have hm := core_countWordListW hspecs
  have hrange := core_rangeUnaryW (core_consBit_of hm true)
  have henum := core_enumWordListW hspecs
  have heRes := @core_findWordListW (fun e _ => (fstWord (sndWord e)).isEmpty) _ _
    henum (core_const []) (core_isNil_of (core_fst_of (core_snd_of core_fst)))
  have hjU := core_fst_of (core_snd_of heRes)
  have hspW := core_snd_of (core_snd_of heRes)
  have hcaseFound := core_iteBool (core_headD_false (core_snd_of hspW))
    (@core_filterWordListW (fun tU j => !unaryLeW tU j) _ _ hrange hjU
      (core_notBool (core_unaryLeW core_fst core_snd)))
    (@core_filterWordListW (fun tU j => unaryLeW tU j) _ _ hrange hjU
      (core_unaryLeW core_fst core_snd))
  have hu1P := @core_filterWordListW (fun e _ => (sndWord (sndWord e)).headD false) _ _
    henum (core_const []) (core_headD_false (core_snd_of (core_snd_of core_fst)))
  have hu0P := @core_filterWordListW (fun e _ => !((sndWord (sndWord e)).headD false)) _ _
    henum (core_const [])
    (core_notBool (core_headD_false (core_snd_of (core_snd_of core_fst))))
  have hheadVal := core_unaryLeW (core_countWordListW hu0P) (core_countWordListW hu1P)
  have huPairs := core_iteBool hheadVal hu1P hu0P
  rcases hspecs with ⟨wsp⟩
  have henum_bd : ∀ v, (enumWordListW (specsFn v)).length ≤
      6 * (wsp.coeff + 1) * (wsp.coeff + 1) * (v.length + 1) ^ (2 * wsp.deg + 2) := by
    intro v; have hsp := wsp.len_le v; have hdec_le := length_decodeWordList_le (specsFn v)
    have hmap_len : ∀ (ws : List Word) (j : Nat),
        (encodeWordList ((List.range ws.length).map fun i => pairWord (unaryWord (j + i)) ws[i]!)).length ≤
          ws.length * (2 * (encodeWordList ws).length + 4 * (j + ws.length) + 3) := by
      intro ws; induction ws with
      | nil => intro j; simp [encodeWordList]
      | cons a as ih =>
          intro j; let L := a :: as
          have hrange_step : (List.range L.length).map (fun i => pairWord (unaryWord (j + i)) L[i]!) =
              pairWord (unaryWord j) a ::
                (List.range as.length).map (fun i => pairWord (unaryWord (j + 1 + i)) as[i]!) := by
            apply List.ext_getElem (by simp [L])
            intro u hu1 _; cases u with
            | zero => simp [L]
            | succ u' =>
                simp only [List.getElem_map, List.getElem_cons_succ, List.getElem_range]
                have hu' : u' < as.length := by simpa [L] using hu1
                rw [getElem!_pos L (u' + 1) (by simp [L, hu']), getElem!_pos as u' hu',
                  show j + (u' + 1) = j + 1 + u' by omega]; rfl
          rw [hrange_step, encodeWordList, pairWord_length, pairWord_length, unaryWord_length]
          have hih := ih (j + 1)
          simp only [encodeWordList, pairWord_length, List.length_cons] at hih ⊢
          have hmul_le : as.length * (2 * (encodeWordList as).length + 4 * (j + 1 + as.length) + 3) ≤
              as.length * (2 * (2 * a.length + (encodeWordList as).length + 1) + 4 * (j + (as.length + 1)) + 3) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [Nat.add_mul, Nat.one_mul]; omega
    let ds := decodeWordList (specsFn v)
    have he_eq : enumWordListW (specsFn v) =
        encodeWordList ((List.range ds.length).map fun j => pairWord (unaryWord j) ds[j]!) := by
      unfold enumWordListW; have hf := foldl_enumWordListW ds 0 []
      simp only [show unaryWord 0 = [] from rfl, show encodeWordList [] = [] from rfl,
        Nat.zero_add, List.append_nil] at hf
      rw [hf, sndWord_pairWord, revWordListW_encodeWordList, List.reverse_reverse]
    rw [he_eq]; have hm1 := hmap_len ds 0; have hre := encodeWordList_decodeWordList_length_le (specsFn v)
    simp only [Nat.zero_add] at hm1
    have hn1 : 1 ≤ v.length + 1 := Nat.succ_pos _; have h1 : 1 ≤ (v.length + 1) ^ wsp.deg := Nat.pow_pos hn1
    have hpow : (v.length + 1) ^ wsp.deg * (v.length + 1) ^ wsp.deg ≤ (v.length + 1) ^ (2 * wsp.deg + 2) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hn1 (by omega)
    have hle2 : (specsFn v).length * (specsFn v).length ≤
        wsp.coeff * wsp.coeff * (v.length + 1) ^ (2 * wsp.deg + 2) := by
      calc (specsFn v).length * (specsFn v).length
          ≤ (wsp.coeff * (v.length + 1) ^ wsp.deg) * (wsp.coeff * (v.length + 1) ^ wsp.deg) :=
              Nat.mul_le_mul hsp hsp
        _ = wsp.coeff * wsp.coeff * ((v.length + 1) ^ wsp.deg * (v.length + 1) ^ wsp.deg) := by ring
        _ ≤ wsp.coeff * wsp.coeff * (v.length + 1) ^ (2 * wsp.deg + 2) := Nat.mul_le_mul_left _ hpow
    have h1pow : 1 ≤ (v.length + 1) ^ (2 * wsp.deg + 2) := Nat.pow_pos hn1
    nlinarith
  have huW := @core_mapWordListW (fun e _ => fstWord e) _ _ huPairs (core_const []) (core_fst_of core_fst)
    (6 * (wsp.coeff + 1) * (wsp.coeff + 1)) (2 * wsp.deg + 2) fun v w hw => by
      have hw1 : (fstWord w).length ≤ w.length := fstWord_length_le w
      have hsub1 : (filterWordListW (fun e _ => (sndWord (sndWord e)).headD false)
          (enumWordListW (specsFn v)) []).length ≤ (enumWordListW (specsFn v)).length :=
        filterWordListW_length_le _ _ _
      have hsub0 : (filterWordListW (fun e _ => !((sndWord (sndWord e)).headD false))
          (enumWordListW (specsFn v)) []).length ≤ (enumWordListW (specsFn v)).length :=
        filterWordListW_length_le _ _ _
      have hb := henum_bd v
      by_cases hv : unaryLeW (countWordListW (filterWordListW
          (fun e _ => !((sndWord (sndWord e)).headD false)) (enumWordListW (specsFn v)) []))
          (countWordListW (filterWordListW
            (fun e _ => (sndWord (sndWord e)).headD false) (enumWordListW (specsFn v)) [])) = true
      · simp only [hv, ↓reduceIte] at hw; exact Nat.le_trans hw1 (Nat.le_trans hw (Nat.le_trans hsub1 hb))
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hw
        exact Nat.le_trans hw1 (Nat.le_trans hw (Nat.le_trans hsub0 hb))
  have hbody := core_owPruneOneBodyW (k := k) hrec hs ⟨wsp⟩ huW hheadVal
  exact (core_iteBool (core_headD_false (core_fst_of heRes)) hcaseFound hbody).of_eq fun _ => rfl

private theorem enumFilter_fst_encode (specs : List QuerySpec) (b : Bool) :
    List.map fstWord (((List.range specs.length).map (fun j => pairWord (unaryWord j) (encodeSpec specs[j]!))).filter
      (fun e => if b then (sndWord (sndWord e)).headD false else !((sndWord (sndWord e)).headD false))) =
      ((List.range specs.length).filter fun j =>
        if b then (specs[j]!).tt.headD false else !((specs[j]!).tt.headD false)).map unaryWord := by
  rw [List.filter_map, List.map_map]
  have hfe : (fun e => if b then (sndWord (sndWord e)).headD false else !((sndWord (sndWord e)).headD false)) ∘
      (fun j => pairWord (unaryWord j) (encodeSpec specs[j]!)) =
      fun j => if b then (specs[j]!).tt.headD false else !((specs[j]!).tt.headD false) := by
    funext j; simp [Function.comp_def, encodeSpec]
  rw [hfe]; simp [Function.comp_def, fstWord_pairWord]

private theorem owPruneOneBodyW_encode {k s qLenMax : Nat}
    {recFn : Word → Word → Word} {recToBound : List QuerySpec → List Nat}
    (hrec : ∀ specs' : List QuerySpec, SpecsWF specs' k qLenMax →
      recFn (unaryWord s) (encodeWordList (specs'.map encodeSpec)) = encodeWordList ((recToBound specs').map unaryWord))
    {specs : List QuerySpec} (hwf : SpecsWF specs (k + 1) qLenMax)
    {U : List Nat} (hU_mem : ∀ j ∈ U, j < specs.length) (headVal : Bool) :
    owPruneOneBodyW k recFn (unaryWord s) (encodeWordList (specs.map encodeSpec))
      (encodeWordList (U.map unaryWord)) headVal =
      encodeWordList ((owPruneOneBody k s recToBound specs U headVal).map unaryWord) := by
  unfold owPruneOneBodyW owPruneOneBody; dsimp only
  rw [greedyDisjointW_encode, fstWord_pairWord, sndWord_pairWord]
  simp only [countWordListW_eq, decodeWordList_encodeWordList, List.length_map]
  have hsu : (true :: unaryWord s).length = s + 1 := by simp [unaryWord]
  have hmu : true :: unaryWord specs.length = unaryWord (specs.length + 1) := by simp [unaryWord, List.replicate_succ]
  rw [unaryLeW_eq, hsu, unaryWord_length]
  set res := greedyDisjoint specs U; set D := res.1; set seenQ := res.2
  by_cases hbig : s + 1 ≤ D.length
  · have hD_ne : D ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [decide_eq_true hbig]; simp only [↓reduceIte, hbig]; cases headVal
    · simp only [Bool.false_eq_true, ↓reduceIte, revWordListW_encodeWordList, ← List.map_reverse]
      obtain ⟨ds, dLast, hD⟩ := List.eq_nil_or_concat D |>.resolve_left hD_ne
      rw [List.concat_eq_append] at hD
      have hfst : fstWord (encodeWordList ((D.reverse).map unaryWord)) = unaryWord D.getLast! := by
        rw [hD, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
          encodeWordList, fstWord_pairWord]; simp
      rw [hfst, hmu, rangeUnaryW_eq, unaryWord_length, filterWordListW_encodeWordList, List.filter_map]
      congr 2; apply List.filter_congr; intro t _; simp [Function.comp_def, unaryLeW_eq, unaryWord_length]
    · simp only [↓reduceIte]; cases hD : D with
      | nil => exact absurd hD hD_ne
      | cons d0 ds =>
          simp only [List.map_cons, encodeWordList, fstWord_pairWord, List.head!_cons]
          rw [hmu, rangeUnaryW_eq, unaryWord_length, filterWordListW_encodeWordList, List.filter_map]
          congr 2; apply List.filter_congr; intro t _
          simp only [Function.comp_def, unaryLeW_eq, unaryWord_length]
          by_cases h : d0 + 1 ≤ t
          · have hnt : ¬(t ≤ d0) := by omega
            simp [h, hnt]
          · have ht : t ≤ d0 := by omega
            simp [h, ht]
  · rw [decide_eq_false hbig]; simp only [Bool.false_eq_true, ↓reduceIte, hbig]
    have hthr : unaryMulNat 2 (owBoundUnaryW k (unaryWord s)) = unaryWord (2 * owBound k s) := by
      simp [unaryMulNat, owBoundUnaryW_length]
    rw [hthr, findHeavyQueryW_encode]
    cases hf : seenQ.find? (fun q =>
        decide (2 * owBound k s ≤ (U.filter fun j => (specs[j]!).qs.contains q).length)) with
    | none =>
        simp only [fstWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
          hmu, rangeUnaryW_eq, unaryWord_length]
    | some qStar =>
        simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte]
        have huQ_eq : filterWordListW (fun jU ctx =>
            containsWordListW (fstWord (getElemUnaryW (fstWord ctx) jU)) (sndWord ctx))
            (encodeWordList (U.map unaryWord)) (pairWord (encodeWordList (specs.map encodeSpec)) qStar) =
            encodeWordList ((U.filter fun j => (specs[j]!).qs.contains qStar).map unaryWord) := by
          rw [filterWordListW_encodeWordList, List.filter_map]; congr 2; apply List.filter_congr; intro j hj
          simp only [Function.comp_def, fstWord_pairWord, sndWord_pairWord, getElemUnaryW_encodeWordList]
          rw [getElem!_pos (specs.map encodeSpec) j (by simpa using hU_mem j hj), List.getElem_map,
            getElem!_pos specs j (hU_mem j hj), encodeSpec, fstWord_pairWord, containsWordListW_encodeWordList]
        set Uq := U.filter fun j => (specs[j]!).qs.contains qStar
        set B := Uq.take (2 * owBound k s)
        have hbW_eq : takeWordListW (unaryWord (2 * owBound k s))
            (encodeWordList (Uq.map unaryWord)) = encodeWordList (B.map unaryWord) := by
          rw [takeWordListW_encodeWordList, ← List.map_take]
        have hB_mem : ∀ j ∈ B, j < specs.length ∧ qStar ∈ (specs[j]!).qs := fun j hj => by
          have hfi := List.mem_filter.mp (List.mem_of_mem_take hj); exact ⟨hU_mem j hfi.1, by simpa using hfi.2⟩
        have hmapSpec : ∀ b : Bool,
            mapWordListW (fun jU ctx => restrictSpecW (k + 1) (fstWord ctx) b (getElemUnaryW (sndWord ctx) jU))
              (encodeWordList (B.map unaryWord)) (pairWord qStar (encodeWordList (specs.map encodeSpec))) =
              encodeWordList ((B.map fun j => restrictSpec qStar b (specs[j]!)).map encodeSpec) := by
          intro b; rw [mapWordListW_encodeWordList, List.map_map, List.map_map]; congr 1
          apply List.map_congr_left; intro j hj
          have hj_info := hB_mem j hj; have hjlt := hj_info.1
          have hsp_wf := hwf specs[j] (List.getElem_mem _); rw [← getElem!_pos specs j hjlt] at hsp_wf
          let spE := specs.map encodeSpec
          have he : spE[j]! = encodeSpec specs[j]! := by
            rw [getElem!_pos spE j (by simpa [spE] using hjlt), List.getElem_map, getElem!_pos specs j hjlt]
          dsimp only [spE] at he
          simp only [Function.comp_def, fstWord_pairWord, sndWord_pairWord, getElemUnaryW_encodeWordList, he]
          exact restrictSpecW_encodeSpec qStar b hsp_wf.1 hsp_wf.2.1
        have hwfB : ∀ b : Bool, SpecsWF (B.map fun j => restrictSpec qStar b (specs[j]!)) k qLenMax := by
          intro b sp hsp; rcases List.mem_map.mp hsp with ⟨j, hjB, rfl⟩
          have hj_info := hB_mem j hjB; have hjlt := hj_info.1
          have hsp_wf := hwf specs[j] (List.getElem_mem _); rw [← getElem!_pos specs j hjlt] at hsp_wf
          have hlt_q := restrictQS_length_lt_of_mem hj_info.2
          refine ⟨restrictSpec_valid qStar b hsp_wf.1, ?_, fun q hq => hsp_wf.2.2 q (restrictQS_mem hq)⟩
          change (restrictQS qStar (specs[j]!).qs).length ≤ k; have := hsp_wf.2.1; omega
        rw [huQ_eq, hbW_eq, hmapSpec false, hmapSpec true]
        rw [hrec _ (hwfB false), hrec _ (hwfB true), appendWordListW_encodeWordList,
          ← List.map_append, filterMacroSurvW_encode]

/-- Exact equivalence between `owPruneOneW` and `owPruneOne`. -/
theorem owPruneOneW_encode {k s qLenMax : Nat}
    {recFn : Word → Word → Word} {recToBound : List QuerySpec → List Nat}
    (hrec : ∀ specs' : List QuerySpec, SpecsWF specs' k qLenMax →
      recFn (unaryWord s) (encodeWordList (specs'.map encodeSpec)) = encodeWordList ((recToBound specs').map unaryWord))
    {specs : List QuerySpec} (hwf : SpecsWF specs (k + 1) qLenMax) :
    owPruneOneW k recFn (unaryWord s) (encodeWordList (specs.map encodeSpec)) =
      encodeWordList ((owPruneOne k s recToBound specs).map unaryWord) := by
  unfold owPruneOneW owPruneOne; dsimp only
  rw [countWordListW_eq, decodeWordList_encodeWordList, List.length_map, enumWordListW_encodeWordList]
  set spE := specs.map encodeSpec; rw [findWordListW_encodeWordList]
  have hmu : true :: unaryWord specs.length = unaryWord (specs.length + 1) := by simp [unaryWord, List.replicate_succ]
  have hfind_eq :
      ((List.range spE.length).map fun j => pairWord (unaryWord j) spE[j]!).find?
        (fun e => (fstWord (sndWord e)).isEmpty) =
      ((List.range specs.length).find? fun j => (specs[j]!).qs.isEmpty).map
        fun j => pairWord (unaryWord j) (encodeSpec specs[j]!) := by
    rw [List.length_map, List.find?_map]
    have hcomp : ((fun e => (fstWord (sndWord e)).isEmpty) ∘ fun j => pairWord (unaryWord j) spE[j]!) =
        fun j => (specs[j]!).qs.isEmpty := by
      funext j; simp only [Function.comp_def, sndWord_pairWord]
      by_cases hj : j < specs.length
      · rw [getElem!_pos spE j (by simpa [spE]), List.getElem_map,
          getElem!_pos specs j hj, encodeSpec, fstWord_pairWord]
        cases (specs[j]).qs with
        | nil => simp [encodeWordList]
        | cons hd tl =>
            simp only [encodeWordList]; cases hp : pairWord hd (encodeWordList tl) with
            | nil => have := pairWord_length hd (encodeWordList tl); simp [hp] at this
            | cons _ _ => rfl
      · have h1 : spE[j]! = [] := by
          rw [getElem!_def, List.getElem?_eq_none (by simpa [spE] using Nat.le_of_not_lt hj)]; rfl
        have h2 : (specs[j]!).qs = [] := by rw [getElem!_def, List.getElem?_eq_none (Nat.le_of_not_lt hj)]; rfl
        rw [h1, h2]; rfl
    rw [hcomp]; cases hfd : (List.range specs.length).find? (fun j => (specs[j]!).qs.isEmpty) with
    | none => rfl
    | some j =>
        have hj := List.mem_range.mp (List.mem_of_find?_eq_some hfd)
        have hget : spE[j]! = encodeSpec specs[j]! := by
          rw [getElem!_pos spE j (by simpa [spE]), List.getElem_map, getElem!_pos specs j hj]
        simp only [Option.map_some]; rw [hget]
  rw [hfind_eq]; cases hf : (List.range specs.length).find? (fun j => (specs[j]!).qs.isEmpty) with
  | some j =>
      simp only [Option.map_some, fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte, encodeSpec]
      cases (specs[j]!).tt.headD false
      · simp only [Bool.false_eq_true, ↓reduceIte, hmu, rangeUnaryW_eq, unaryWord_length,
          filterWordListW_encodeWordList, List.filter_map]
        congr 2; apply List.filter_congr; intro t _; simp [Function.comp_def, unaryLeW_eq, unaryWord_length]
      · simp only [↓reduceIte, hmu, rangeUnaryW_eq, unaryWord_length, filterWordListW_encodeWordList, List.filter_map]
        congr 2; apply List.filter_congr; intro t _; simp only [Function.comp_def, unaryLeW_eq, unaryWord_length]
        by_cases h : j + 1 ≤ t
        · have hnt : ¬(t ≤ j) := by omega
          simp [h, hnt]
        · have ht : t ≤ j := by omega
          simp [h, ht]
  | none =>
      simp only [Option.map_none, fstWord_pairWord, List.headD_nil, Bool.false_eq_true, ↓reduceIte]
      have hsplen : spE.length = specs.length := List.length_map _
      have henum_eq : ((List.range spE.length).map fun j => pairWord (unaryWord j) spE[j]!) =
          (List.range specs.length).map fun j => pairWord (unaryWord j) (encodeSpec specs[j]!) := by
        rw [hsplen]; apply List.map_congr_left; intro j hj; have hjlt := List.mem_range.mp hj
        rw [getElem!_pos spE j (by simpa [spE]), List.getElem_map, getElem!_pos specs j hjlt]
      rw [henum_eq, filterWordListW_encodeWordList, filterWordListW_encodeWordList,
        countWordListW_eq, countWordListW_eq, decodeWordList_encodeWordList, decodeWordList_encodeWordList]
      have hlen1 : (((List.range specs.length).map fun j => pairWord (unaryWord j) (encodeSpec specs[j]!)).filter
          fun e => (sndWord (sndWord e)).headD false).length =
          ((List.range specs.length).filter fun j => (specs[j]!).tt.headD false).length := by
        simpa using congrArg List.length (enumFilter_fst_encode specs true)
      have hlen0 : (((List.range specs.length).map fun j => pairWord (unaryWord j) (encodeSpec specs[j]!)).filter
          fun e => !((sndWord (sndWord e)).headD false)).length =
          ((List.range specs.length).filter fun j => !((specs[j]!).tt.headD false)).length := by
        simpa using congrArg List.length (enumFilter_fst_encode specs false)
      rw [hlen1, hlen0, unaryLeW_eq, unaryWord_length, unaryWord_length]
      let U1 := (List.range specs.length).filter fun j => (specs[j]!).tt.headD false
      let U0 := (List.range specs.length).filter fun j => !((specs[j]!).tt.headD false)
      let headVal := decide (U0.length ≤ U1.length); let U := if headVal then U1 else U0
      have huW_eq : mapWordListW (fun e _ => fstWord e) (if headVal then
          encodeWordList (((List.range specs.length).map fun j =>
              pairWord (unaryWord j) (encodeSpec specs[j]!)).filter
            fun e => (sndWord (sndWord e)).headD false)
          else encodeWordList (((List.range specs.length).map fun j =>
              pairWord (unaryWord j) (encodeSpec specs[j]!)).filter
            fun e => !((sndWord (sndWord e)).headD false))) [] = encodeWordList (U.map unaryWord) := by
        cases hv : headVal <;> simp only [Bool.false_eq_true, ↓reduceIte, mapWordListW_encodeWordList, U, hv]
        · exact congrArg encodeWordList (enumFilter_fst_encode specs false)
        · exact congrArg encodeWordList (enumFilter_fst_encode specs true)
      have hU_mem : ∀ j ∈ U, j < specs.length := fun j hj => by
        dsimp only [U] at hj; split at hj <;> exact List.mem_range.mp (List.mem_filter.mp hj).1
      rw [huW_eq]; exact owPruneOneBodyW_encode hrec hwf hU_mem headVal

private def owPruneLoopFwdStepW (k : Nat) (recFn : Word → Word → Word)
    (sU st : Word) : Word :=
  let curSpecs := fstWord st
  let curIdxs := sndWord st
  let curCnt := countWordListW curSpecs
  let boundU := owBoundUnaryW (k + 1) sU
  if unaryLeW (true :: curCnt) boundU then st
  else
    let survW := owPruneOneW k recFn sU curSpecs
    if !isPairWord survW then pairWord [] []
    else
      let newSpecs := selectPrevByIdxsW survW curSpecs
      let newIdxs := selectByIdxsW survW curIdxs
      let newCnt := countWordListW newSpecs
      if !unaryLeW (true :: newCnt) curCnt || !unaryLeW newSpecs curSpecs ||
          !unaryLeW newIdxs curIdxs then st
      else pairWord newSpecs newIdxs

private theorem core_owPruneLoopFwdStepW {k : Nat} {recFn : Word → Word → Word}
    (hrec : ∀ {sFn spFn : Word → Word}, CorePolyTimeFn sFn → CorePolyTimeFn spFn →
      CorePolyTimeFn (fun u => recFn (sFn u) (spFn u)))
    {sFn : Word → Word} (hs : CorePolyTimeFn sFn) :
    CorePolyTimeFn (fun p =>
      owPruneLoopFwdStepW k recFn (sFn (sndWord (sndWord p))) (fstWord (sndWord p))) := by
  have hst := core_fst_of core_snd
  have hsU := core_comp hs (core_snd_of core_snd)
  have hcurS := core_fst_of hst
  have hcurI := core_snd_of hst
  have hcurC := core_countWordListW hcurS
  have hbound := core_owBoundUnaryW (k + 1) hsU
  have hdone := core_unaryLeW (core_consBit_of hcurC true) hbound
  have hsurv := @core_owPruneOneW k recFn hrec _ _ hsU hcurS
  have hnewS := core_selectPrevByIdxsW hsurv hcurS
  have hnewI := core_selectByIdxsW hsurv hcurI
  have hnewC := core_countWordListW hnewS
  have hbad := core_orBool (core_orBool
    (core_notBool (core_unaryLeW (core_consBit_of hnewC true) hcurC))
    (core_notBool (core_unaryLeW hnewS hcurS)))
    (core_notBool (core_unaryLeW hnewI hcurI))
  have hinner := core_iteBool (core_notBool (core_isPairWord hsurv))
    (core_pair (core_const []) (core_const []))
    (core_iteBool hbad hst (core_pair hnewS hnewI))
  exact (core_iteBool hdone hst hinner).of_eq fun _ => rfl

/-- Recursive Word-level Ogiwara–Watanabe tree-pruning engine `owPruneToBoundW`. -/
def owPruneToBoundW : Nat → Word → Word → Word
  | 0, _, specsW => pruneZeroW specsW
  | k + 1, sU, specsW =>
      let idxs0 := rangeUnaryW (true :: countWordListW specsW)
      sndWord (Nat.repeat (owPruneLoopFwdStepW k (owPruneToBoundW k) sU)
        specsW.length (pairWord specsW idxs0))

/-- `owPruneToBoundW` is computable in `CorePolyTimeFn` for every fixed `k`. -/
theorem core_owPruneToBoundW : ∀ (k : Nat) {sFn specsFn : Word → Word},
    CorePolyTimeFn sFn → CorePolyTimeFn specsFn →
    CorePolyTimeFn (fun u => owPruneToBoundW k (sFn u) (specsFn u))
  | 0, _, _, _, hspecs => core_pruneZeroW hspecs
  | k + 1, sFn, specsFn, hs, hspecs => by
      have hrec : ∀ {aFn bFn : Word → Word}, CorePolyTimeFn aFn → CorePolyTimeFn bFn →
          CorePolyTimeFn (fun u => owPruneToBoundW k (aFn u) (bFn u)) :=
        fun ha hb => core_owPruneToBoundW k ha hb
      have hstep := core_owPruneLoopFwdStepW (k := k) hrec hs
      have hidxs0 := core_rangeUnaryW (core_consBit_of (core_countWordListW hspecs) true)
      rcases hspecs with ⟨wsp⟩
      rcases hidxs0 with ⟨wi⟩
      let D := max wsp.deg wi.deg
      let C := 2 * wsp.coeff + wi.coeff + 1
      have hloop := @core_loopN_bounded specsFn
        (fun u => pairWord (specsFn u) (rangeUnaryW (true :: countWordListW (specsFn u))))
        (fun st u => owPruneLoopFwdStepW k (owPruneToBoundW k) (sFn u) st)
        ⟨wsp⟩ (core_pair ⟨wsp⟩ ⟨wi⟩) hstep
        (fun u st => ∃ cS cI : Word, st = pairWord cS cI ∧
          cS.length ≤ (specsFn u).length ∧
          cI.length ≤ (rangeUnaryW (true :: countWordListW (specsFn u))).length)
        C D
        (fun u => ⟨specsFn u, _, rfl, Nat.le_refl _, Nat.le_refl _⟩)
        (fun u st ⟨cS, cI, hst_eq, hcS, hcI⟩ => by
          subst hst_eq
          have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
          have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn1
          have hwsp : (specsFn u).length ≤ wsp.coeff * (u.length + 1) ^ D :=
            Nat.le_trans (wsp.len_le u)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left wsp.deg wi.deg)))
          have hwi : (rangeUnaryW (true :: countWordListW (specsFn u))).length ≤
              wi.coeff * (u.length + 1) ^ D :=
            Nat.le_trans (wi.len_le u)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right wsp.deg wi.deg)))
          have hbd : (pairWord cS cI).length ≤ C * (u.length + 1) ^ D := by
            rw [pairWord_length]; dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
          refine ⟨hbd, ?_⟩
          dsimp only [owPruneLoopFwdStepW]
          simp only [fstWord_pairWord, sndWord_pairWord]
          split
          · exact ⟨cS, cI, rfl, hcS, hcI⟩
          · split
            · exact ⟨[], [], rfl, Nat.zero_le _, Nat.zero_le _⟩
            · split
              · exact ⟨cS, cI, rfl, hcS, hcI⟩
              · rename_i hbad
                by_cases h2 : selectPrevByIdxsW (owPruneOneW k (owPruneToBoundW k) (sFn u) cS) cS
                    |> fun ns => ns.length ≤ cS.length
                · by_cases h3 : (selectByIdxsW (owPruneOneW k (owPruneToBoundW k) (sFn u) cS)
                      cI).length ≤ cI.length
                  · exact ⟨_, _, rfl, Nat.le_trans h2 hcS, Nat.le_trans h3 hcI⟩
                  · exfalso; apply hbad
                    simp [unaryLeW_eq, decide_eq_false h3]
                · exfalso; apply hbad
                  simp [unaryLeW_eq, decide_eq_false h2])
      exact core_snd_of hloop

private theorem repeat_fixed_point {α : Type} {f : α → α} {x : α} (hx : f x = x) :
    ∀ n : Nat, Nat.repeat f n x = x
  | 0 => rfl
  | n + 1 => by rw [repeat_succ_inner, hx, repeat_fixed_point hx n]

private theorem owPruneLoopFwdStepW_repeat_spec
    {k s qLenMax : Nat} {S : Word → Bool} {cs ks : Nat}
    (hS : SparseWitness S cs ks) (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    {recFn : Word → Word → Word} {recToBound : List QuerySpec → List Nat}
    (hrec : ∀ specs' : List QuerySpec, SpecsWF specs' k qLenMax →
      recFn (unaryWord s) (encodeWordList (specs'.map encodeSpec)) =
        encodeWordList ((recToBound specs').map unaryWord))
    (hrec_spec : ∀ specs' : List QuerySpec, SpecsWF specs' k qLenMax →
      let surv' := recToBound specs'
      surv'.Pairwise (· < ·) ∧ (∀ t ∈ surv', t ≤ specs'.length) ∧ surv'.length ≤ owBound k s ∧
      (∀ {pts' : List Nat} {kMax : Nat}, OracleAligned pts' specs' kMax S → bucketOf pts' kMax ∈ surv')) :
    ∀ (n : Nat) (curSpecs : List QuerySpec) (curIdxs : List Nat),
      SpecsWF curSpecs (k + 1) qLenMax → curSpecs.length ≤ n → curIdxs.length = curSpecs.length + 1 →
      ∃ subSurv : List Nat,
        sndWord (Nat.repeat (owPruneLoopFwdStepW k recFn (unaryWord s)) n
          (pairWord (encodeWordList (curSpecs.map encodeSpec))
            (encodeWordList (curIdxs.map unaryWord)))) =
          encodeWordList ((subSurv.map fun idx => curIdxs[idx]!).map unaryWord) ∧
        subSurv.Pairwise (· < ·) ∧ (∀ t ∈ subSurv, t ≤ curSpecs.length) ∧
        subSurv.length ≤ owBound (k + 1) s ∧
        (∀ {pts : List Nat} {kMax : Nat}, OracleAligned pts curSpecs kMax S → bucketOf pts kMax ∈ subSurv)
  | 0, curSpecs, curIdxs, _, hlen, hclen => by
      obtain rfl : curSpecs = [] := List.length_eq_zero_iff.mp (by omega)
      cases curIdxs with
      | nil => simp at hclen
      | cons i0 rest =>
          obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by simpa using hclen)
          refine ⟨[0], rfl, List.pairwise_singleton _ _, fun t ht => by simp at ht; omega,
            by simpa using owBound_pos (k + 1) s, fun {pts kMax} halign => by
              have := bucketOf_le pts kMax; have := halign.1; simp; omega⟩
  | n + 1, curSpecs, curIdxs, hwf, hlen, hclen => by
      let step := owPruneLoopFwdStepW k recFn (unaryWord s)
      let st0 := pairWord (encodeWordList (curSpecs.map encodeSpec))
        (encodeWordList (curIdxs.map unaryWord))
      by_cases hlt : curSpecs.length < owBound (k + 1) s
      · have hfix : step st0 = st0 := by
          dsimp only [step, owPruneLoopFwdStepW, st0]
          simp only [fstWord_pairWord, sndWord_pairWord, countWordListW_eq,
            decodeWordList_encodeWordList, List.length_map, unaryLeW_eq, List.length_cons,
            unaryWord_length, owBoundUnaryW_length]
          have hlt' : curSpecs.length + 1 ≤ owBound (k + 1) s := hlt
          rw [decide_eq_true hlt']; rfl
        have hr_pw : (List.range (curSpecs.length + 1)).Pairwise (· < ·) :=
          List.pairwise_iff_getElem.mpr fun _ _ _ _ hij => by simp only [List.getElem_range]; exact hij
        refine ⟨List.range (curSpecs.length + 1), ?_, hr_pw,
          fun t ht => by have := List.mem_range.mp ht; omega,
          by simp [List.length_range]; omega, fun {pts kMax} halign => by
            have := bucketOf_le pts kMax; have := halign.1; simp [List.mem_range]; omega⟩
        change sndWord (Nat.repeat step (n + 1) st0) = _
        rw [repeat_succ_inner, hfix, repeat_fixed_point hfix n]
        simp only [sndWord_pairWord, st0]; congr 1; congr 1
        apply List.ext_getElem (by simp [hclen])
        intro i hi _; have hi' : i < curIdxs.length := by simpa [hclen] using hi
        simp only [List.getElem_map, List.getElem_range]; rw [getElem!_pos curIdxs i hi']
      · have hbig : owBound (k + 1) s ≤ curSpecs.length := Nat.le_of_not_lt hlt
        obtain ⟨hsurv_pw, hsurv_bd, hsurv_lt, hsurv_hit⟩ := owPruneOne_spec hS hs hrec_spec hwf hbig
        let surv := owPruneOne k s recToBound curSpecs
        have hsurvW := owPruneOneW_encode hrec hwf
        have hdec_f : decide (curSpecs.length + 1 ≤ owBound (k + 1) s) = false :=
          decide_eq_false (by omega)
        cases hs_eq : surv with
        | nil =>
            have hfix_nil : step (pairWord [] []) = pairWord [] [] := by
              dsimp only [step, owPruneLoopFwdStepW]
              have hc0 : countWordListW [] = [] := by
                rw [countWordListW_eq, show ([] : Word) = encodeWordList [] from rfl,
                  decodeWordList_encodeWordList]; rfl
              simp only [fstWord_pairWord, sndWord_pairWord, hc0, unaryLeW_eq, List.length_cons,
                List.length_nil, unaryWord_length, Nat.zero_add, owBoundUnaryW_length,
                decide_eq_true (owBound_pos (k + 1) s), ↓reduceIte]
            have hstep_nil : step st0 = pairWord [] [] := by
              dsimp only [step, owPruneLoopFwdStepW, st0]
              simp only [fstWord_pairWord, sndWord_pairWord, countWordListW_eq,
                decodeWordList_encodeWordList, List.length_map, unaryLeW_eq, List.length_cons,
                unaryWord_length, owBoundUnaryW_length, hdec_f, Bool.false_eq_true, ↓reduceIte]
              rw [hsurvW, show owPruneOne k s recToBound curSpecs = [] from hs_eq]
              simp [encodeWordList, isPairWord_nil]
            refine ⟨[], ?_, List.Pairwise.nil, fun t ht => by simp at ht, by simp, fun halign => by
              have hm := hsurv_hit halign
              rw [show owPruneOne k s recToBound curSpecs = [] from hs_eq] at hm; simp at hm⟩
            change sndWord (Nat.repeat step (n + 1) st0) = _
            rw [repeat_succ_inner, hstep_nil, repeat_fixed_point hfix_nil n]; rfl
        | cons s0 srest =>
            let newSpecs := surv.tail.map fun t => curSpecs[t - 1]!
            let newIdxs := surv.map fun idx => curIdxs[idx]!
            let spE := curSpecs.map encodeSpec; let idE := curIdxs.map unaryWord
            have hsurv_pw' : surv.Pairwise (· < ·) := hsurv_pw
            have hsurv_bd' : ∀ t ∈ surv, t ≤ curSpecs.length := hsurv_bd
            have htail_bd : ∀ t ∈ surv.tail, 1 ≤ t ∧ t ≤ curSpecs.length := fun t ht => by
              have hpw := hsurv_pw'; have hbd := hsurv_bd'
              rw [hs_eq] at hpw hbd; rw [hs_eq, List.tail_cons] at ht
              exact ⟨by have := (List.pairwise_cons.mp hpw).1 t ht; omega, hbd t (by simp [ht])⟩
            have htail_shift_pw : (surv.tail.map (· - 1)).Pairwise (· < ·) := by
              have hpw := hsurv_pw'; rw [hs_eq] at hpw
              rw [hs_eq, List.tail_cons, List.pairwise_map]
              refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) (List.pairwise_cons.mp hpw).2
              have ha1 := htail_bd a (by rw [hs_eq, List.tail_cons]; exact ha)
              have hb1 := htail_bd b (by rw [hs_eq, List.tail_cons]; exact hb); omega
            have hsub_specs : (newSpecs.map encodeSpec).Sublist spE := by
              have hm : newSpecs.map encodeSpec = (surv.tail.map (· - 1)).map fun i => spE[i]! := by
                rw [List.map_map, List.map_map]; apply List.map_congr_left; intro t ht
                have := htail_bd t ht; simp only [Function.comp_def, spE]
                rw [getElem!_pos curSpecs (t - 1) (by omega),
                  getElem!_pos spE (t - 1) (by simp [spE]; omega), List.getElem_map]
              rw [hm]; exact map_pairwise_sublist htail_shift_pw fun i hi => by
                rcases List.mem_map.mp hi with ⟨t, ht, rfl⟩; have := htail_bd t ht; simp [spE]; omega
            have hsub_idxs : (newIdxs.map unaryWord).Sublist idE := by
              have hm : newIdxs.map unaryWord = surv.map fun idx => idE[idx]! := by
                rw [List.map_map]; apply List.map_congr_left; intro idx hidx
                have := hsurv_bd' idx hidx; simp only [Function.comp_def, idE]
                rw [getElem!_pos curIdxs idx (by omega),
                  getElem!_pos idE idx (by simp [idE]; omega), List.getElem_map]
              rw [hm]; exact map_pairwise_sublist hsurv_pw' fun idx hidx => by
                have := hsurv_bd' idx hidx; simp [idE]; omega
            have hcnt_lt : newSpecs.length + 1 ≤ curSpecs.length := by
              have hns : newSpecs.length = surv.length - 1 := by simp [newSpecs]
              have hs1 : 1 ≤ surv.length := by rw [hs_eq]; simp
              have hsl : surv.length < curSpecs.length + 1 := hsurv_lt
              omega
            have hstep_ok : step st0 = pairWord (encodeWordList (newSpecs.map encodeSpec))
                (encodeWordList (newIdxs.map unaryWord)) := by
              dsimp only [step, owPruneLoopFwdStepW, st0]
              simp only [fstWord_pairWord, sndWord_pairWord, countWordListW_eq,
                decodeWordList_encodeWordList, List.length_map, unaryLeW_eq, List.length_cons,
                unaryWord_length, owBoundUnaryW_length, hdec_f, Bool.false_eq_true, ↓reduceIte]
              rw [hsurvW, show owPruneOne k s recToBound curSpecs = surv from rfl]
              have hspW : isPairWord (encodeWordList (surv.map unaryWord)) = true := by
                rw [hs_eq, List.map_cons, encodeWordList, isPairWord_pairWord]
              have hselS : selectPrevByIdxsW (encodeWordList (surv.map unaryWord))
                  (encodeWordList (curSpecs.map encodeSpec)) = encodeWordList (newSpecs.map encodeSpec) := by
                rw [selectPrevByIdxsW_encodeWordList, List.map_map]; congr 1; apply List.map_congr_left
                intro t ht; have := htail_bd t ht; simp only [Function.comp_def, newSpecs]
                rw [getElem!_pos (curSpecs.map encodeSpec) (t - 1) (by simp; omega),
                  getElem!_pos curSpecs (t - 1) (by omega), List.getElem_map]
              have hselI : selectByIdxsW (encodeWordList (surv.map unaryWord))
                  (encodeWordList (curIdxs.map unaryWord)) = encodeWordList (newIdxs.map unaryWord) := by
                rw [selectByIdxsW_encodeWordList, List.map_map]; congr 1; apply List.map_congr_left
                intro idx hidx; have := hsurv_bd' idx hidx; simp only [Function.comp_def, newIdxs]
                rw [getElem!_pos (curIdxs.map unaryWord) idx (by simp; omega),
                  getElem!_pos curIdxs idx (by omega), List.getElem_map]
              have hsub_s : (newSpecs.map encodeSpec).Sublist (curSpecs.map encodeSpec) := hsub_specs
              have hsub_i : (newIdxs.map unaryWord).Sublist (curIdxs.map unaryWord) := hsub_idxs
              simp only [hspW, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hselS, hselI,
                countWordListW_eq, decodeWordList_encodeWordList, List.length_map, unaryLeW_eq,
                List.length_cons, unaryWord_length, decide_eq_true hcnt_lt,
                decide_eq_true (encodeWordList_sublist_length_le hsub_s),
                decide_eq_true (encodeWordList_sublist_length_le hsub_i),
                Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            have hwf_new : SpecsWF newSpecs (k + 1) qLenMax := fun sp hsp => by
              rcases List.mem_map.mp hsp with ⟨t, ht, rfl⟩
              have := htail_bd t ht; rw [getElem!_pos curSpecs (t - 1) (by omega)]
              exact hwf curSpecs[t - 1] (List.getElem_mem _)
            have hclen_new : newIdxs.length = newSpecs.length + 1 := by
              have : 1 ≤ surv.length := by rw [hs_eq]; simp
              simp only [newIdxs, newSpecs, List.length_map, List.length_tail]; omega
            have hnew_le : newSpecs.length ≤ n := by
              have : newSpecs.length = surv.length - 1 := by simp [newSpecs]
              omega
            obtain ⟨subSurv', hrep', hsub_pw, hsub_bd, hsub_len, hsub_hit⟩ :=
              owPruneLoopFwdStepW_repeat_spec hS hs hrec hrec_spec n newSpecs newIdxs
                hwf_new hnew_le hclen_new
            let res := subSurv'.map fun idx => surv[idx]!
            have hidx_lt : ∀ idx ∈ subSurv', idx < surv.length := fun idx hidx => by
              have h1 := hsub_bd idx hidx
              have h2 : 1 ≤ surv.length := by rw [hs_eq]; simp
              simp only [newSpecs, List.length_map, List.length_tail] at h1; omega
            refine ⟨res, ?_, ?_, ?_, by simpa [res, List.length_map] using hsub_len, ?_⟩
            · change sndWord (Nat.repeat step (n + 1) st0) = _
              rw [repeat_succ_inner, hstep_ok, hrep']
              dsimp only [res]; rw [List.map_map, List.map_map, List.map_map]
              congr 1; apply List.map_congr_left; intro j hj
              have hj_lt := hidx_lt j hj; simp only [Function.comp_def, newIdxs]
              rw [getElem!_pos (surv.map fun idx => curIdxs[idx]!) j (by simpa), List.getElem_map,
                getElem!_pos surv j hj_lt]
            · rw [List.pairwise_map]
              refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hsub_pw
              have ha_lt := hidx_lt a ha; have hb_lt := hidx_lt b hb
              rw [getElem!_pos surv a ha_lt, getElem!_pos surv b hb_lt]
              exact List.pairwise_iff_getElem.mp hsurv_pw' a b ha_lt hb_lt hab
            · intro t ht; rcases List.mem_map.mp ht with ⟨idx, hidx, rfl⟩
              have hi := hidx_lt idx hidx; rw [getElem!_pos surv idx hi]
              exact hsurv_bd' surv[idx] (List.getElem_mem _)
            · intro pts kMax halign
              have hb_in : bucketOf pts kMax ∈ surv := hsurv_hit halign
              rcases List.mem_iff_getElem.mp hb_in with ⟨pos, hpos, heq_pos⟩
              let subPts := surv.tail.map fun t => pts[t - 1]!
              have hsurv_pts_bd : ∀ t ∈ surv, t ≤ pts.length := fun t ht => by
                have := hsurv_bd' t ht; have := halign.1; omega
              have hsubAlign : OracleAligned subPts newSpecs kMax S := by
                refine ⟨by simp [subPts, newSpecs], subPts_pairwise_lt halign.2.1 hsurv_pw' hsurv_pts_bd,
                  fun j hj => ?_⟩
                have hj_lt : j < surv.tail.length := by simpa [newSpecs] using hj
                let t := surv.tail[j]; have ht_bd := htail_bd t (List.getElem_mem _)
                have := halign.1; have hsp_eq : newSpecs[j] = curSpecs[t - 1]! := by simp [newSpecs, t]
                have hpt_eq : subPts[j]! = pts[t - 1]! := by
                  rw [getElem!_pos subPts j (by simpa [subPts] using hj_lt)]; simp [subPts, t]
                rw [hsp_eq, hpt_eq, getElem!_pos curSpecs (t - 1) (by omega), getElem!_pos pts (t - 1) (by omega)]
                simpa [getElem!_pos pts (t - 1) (by omega)] using halign.2.2 (t - 1) (by omega)
              rw [← bucketOf_subPts halign.2.1 hsurv_pw' hsurv_pts_bd hpos heq_pos]
              exact List.mem_map.mpr ⟨bucketOf subPts kMax, hsub_hit hsubAlign, rfl⟩

/-- Main Word-level tree-pruning theorem: returns a strictly increasing surviving index list
`surv` encoded as `encodeWordList (surv.map unaryWord)` with `surv.length ≤ owBound k s`
preserving `bucketOf pts kMax` under any `OracleAligned pts specs kMax S`. -/
theorem owPruneToBoundW_spec :
    ∀ (k : Nat) {s qLenMax : Nat} {S : Word → Bool} {cs ks : Nat},
      SparseWitness S cs ks → cs * (qLenMax + 1) ^ ks ≤ s →
      ∀ {specs : List QuerySpec}, SpecsWF specs k qLenMax →
        ∃ surv : List Nat,
          owPruneToBoundW k (unaryWord s) (encodeWordList (specs.map encodeSpec)) =
            encodeWordList (surv.map unaryWord) ∧
          surv.Pairwise (· < ·) ∧ (∀ t ∈ surv, t ≤ specs.length) ∧ surv.length ≤ owBound k s ∧
          (∀ {pts : List Nat} {kMax : Nat}, OracleAligned pts specs kMax S → bucketOf pts kMax ∈ surv)
  | 0, s, _, _, _, _, _, _, specs, hwf => by
      rcases pruneZero_spec s hwf with ⟨h1, h2, h3, h4⟩
      exact ⟨pruneZero specs, pruneZeroW_encodeSpec specs, h1, h2, h3, fun h => h4 h⟩
  | k + 1, s, qLenMax, S, cs, ks, hS, hs, specs, hwf => by
      let recToBound : List QuerySpec → List Nat := fun specs' =>
        (decodeWordList (owPruneToBoundW k (unaryWord s) (encodeWordList (specs'.map encodeSpec)))).map
          List.length
      have hrec : ∀ specs' : List QuerySpec, SpecsWF specs' k qLenMax →
          owPruneToBoundW k (unaryWord s) (encodeWordList (specs'.map encodeSpec)) =
            encodeWordList ((recToBound specs').map unaryWord) := fun specs' hwf' => by
        obtain ⟨surv', hW, _⟩ := owPruneToBoundW_spec k hS hs hwf'
        dsimp only [recToBound]; rw [hW]
        simp [decodeWordList_encodeWordList, List.map_map, Function.comp_def, unaryWord_length]
      have hrec_spec : ∀ specs' : List QuerySpec, SpecsWF specs' k qLenMax →
          let surv' := recToBound specs'
          surv'.Pairwise (· < ·) ∧ (∀ t ∈ surv', t ≤ specs'.length) ∧ surv'.length ≤ owBound k s ∧
          (∀ {pts' : List Nat} {kMax : Nat},
            OracleAligned pts' specs' kMax S → bucketOf pts' kMax ∈ surv') := fun specs' hwf' => by
        obtain ⟨surv', hW, h1, h2, h3, h4⟩ := owPruneToBoundW_spec k hS hs hwf'
        have hrt : recToBound specs' = surv' := by
          dsimp only [recToBound]; rw [hW]
          simp [decodeWordList_encodeWordList, List.map_map, Function.comp_def, unaryWord_length]
        rw [hrt]; exact ⟨h1, h2, h3, fun h => h4 h⟩
      have hlen_le : specs.length ≤ (encodeWordList (specs.map encodeSpec)).length := by
        simpa [List.length_map] using length_le_encodeWordList (specs.map encodeSpec)
      have hmu : true :: countWordListW (encodeWordList (specs.map encodeSpec)) = unaryWord (specs.length + 1) := by
        rw [countWordListW_eq, decodeWordList_encodeWordList, List.length_map]
        simp [unaryWord, List.replicate_succ]
      obtain ⟨subSurv, hrep, hpw, hbd, hlen, hhit⟩ := owPruneLoopFwdStepW_repeat_spec hS hs hrec hrec_spec
        (encodeWordList (specs.map encodeSpec)).length specs (List.range (specs.length + 1))
        hwf hlen_le List.length_range
      refine ⟨subSurv, ?_, hpw, hbd, hlen, fun h => hhit h⟩
      unfold owPruneToBoundW; rw [hmu, rangeUnaryW_eq, unaryWord_length, hrep]
      congr 1; conv_rhs => rw [← List.map_id subSurv]
      congr 1; apply List.map_congr_left; intro idx hidx
      have hi : idx < (List.range (specs.length + 1)).length := by
        simpa [List.length_range] using Nat.lt_succ_of_le (hbd idx hidx)
      rw [getElem!_pos (List.range (specs.length + 1)) idx hi, List.getElem_range]; rfl

/-! ## Section 3: Interval-Splitting Polynomial-Time `SAT` Solver (`owSatSolver`) -/

private theorem bvSucc_replicate_true : ∀ m : Nat, bvSucc (List.replicate m true) = List.replicate m false
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, bvSucc, bvSucc_replicate_true m]

private theorem natToWordLsb_zero : ∀ m : Nat, natToWordLsb m 0 = List.replicate m false
  | 0 => rfl
  | m + 1 => by simp [natToWordLsb, List.replicate_succ, natToWordLsb_zero m]

private theorem wordToNat_replicate_true : ∀ m : Nat, wordToNat (List.replicate m true) + 1 = 2 ^ m
  | 0 => rfl
  | m + 1 => by have ih := wordToNat_replicate_true m; simp only [List.replicate_succ, wordToNat, ↓reduceIte,
      Nat.pow_succ]; omega

private theorem leadingTrues_eq_unaryWord : ∀ x : Word, leadingTrues x = unaryWord (leadingTrues x).length
  | [] => rfl
  | false :: _ => rfl
  | true :: xs => by
      simp only [leadingTrues, List.length_cons, unaryWord, List.replicate_succ]
      exact congrArg (true :: ·) (leadingTrues_eq_unaryWord xs)

private theorem leadingTrues_length_le : ∀ x : Word, (leadingTrues x).length ≤ x.length
  | [] => Nat.le_refl 0
  | false :: _ => Nat.zero_le _
  | true :: xs => Nat.succ_le_succ (leadingTrues_length_le xs)

/-- Word-level interval splitting for an encoded `(lo, hi)` pair of equal-length LSB words. -/
def splitIntervalW (iv : Word) : Word :=
  let lo := fstWord iv; let hi := sndWord iv
  let hiPad := if hi.length == lo.length then hi else lo
  if !bvLe lo hiPad then []
  else if lo == hiPad then encodeWordList [iv]
  else encodeWordList [pairWord lo (bvMid lo hiPad), pairWord (bvSucc (bvMid lo hiPad)) hiPad]

private theorem splitIntervalW_length_le (iv : Word) : (splitIntervalW iv).length ≤ 12 * iv.length + 6 := by
  have hlo := fstWord_length_le iv; have hhi := sndWord_length_le iv
  let lo := fstWord iv; let hi := sndWord iv
  let hiPad := if hi.length == lo.length then hi else lo
  have hpad : hiPad.length ≤ iv.length := by dsimp only [hiPad]; split <;> assumption
  have heq : lo.length = hiPad.length := by
    dsimp only [hiPad]; split
    · rename_i h; exact (beq_iff_eq.mp h).symm
    · rfl
  have hmid : (bvMid lo hiPad).length = lo.length := bvMid_length heq
  have hsucc : (bvSucc (bvMid lo hiPad)).length = lo.length := by rw [bvSucc_length, hmid]
  change (if !bvLe lo hiPad then [] else if lo == hiPad then encodeWordList [iv]
    else encodeWordList [pairWord lo (bvMid lo hiPad), pairWord (bvSucc (bvMid lo hiPad)) hiPad]).length ≤
      12 * iv.length + 6
  split
  · simp
  · split <;> simp only [encodeWordList, pairWord_length, List.length_nil] <;> omega

private theorem core_splitIntervalW : CorePolyTimeFn splitIntervalW := by
  have hlo := core_fst; have hhi := core_snd
  have hhiP := core_iteBool (core_lenEq hhi hlo) hhi hlo
  have heqLen : ∀ iv, (fstWord iv).length =
      (if (sndWord iv).length == (fstWord iv).length then sndWord iv else fstWord iv).length := fun iv => by
    by_cases h : (sndWord iv).length = (fstWord iv).length <;> simp [h]
  have hmid := core_bvMid hlo hhiP heqLen
  have h1 := core_pair (core_pair hlo hmid) (core_pair (core_pair (core_bvSucc hmid) hhiP) (core_const []))
  exact (core_iteBool (core_notBool (core_bvLe hlo hhiP heqLen)) (core_const [])
    (core_iteBool (core_eq hlo hhiP) (core_pair core_id (core_const [])) h1)).of_eq fun _ => rfl

private theorem splitIntervalW_encode {m : Nat} {iv : Interval}
    (hle : iv.1 ≤ iv.2) (hhi : iv.2 < 2 ^ m) :
    splitIntervalW (pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2)) =
      encodeWordList ((splitInterval iv).map fun ab => pairWord (natToWordLsb m ab.1) (natToWordLsb m ab.2)) := by
  let lo := natToWordLsb m iv.1; let hi := natToWordLsb m iv.2
  have hwlo : wordToNat lo = iv.1 := wordToNat_natToWordLsb m iv.1 (Nat.lt_of_le_of_lt hle hhi)
  have hwhi : wordToNat hi = iv.2 := wordToNat_natToWordLsb m iv.2 hhi
  have hleq : lo.length = hi.length := by simp [lo, hi]
  have hble : bvLe lo hi = true := (bvLe_iff hleq).mpr (by rw [hwlo, hwhi]; exact hle)
  have hlen_beq : ((natToWordLsb m iv.2).length == (natToWordLsb m iv.1).length) = true := by simp
  have hble' : bvLe (natToWordLsb m iv.1) (natToWordLsb m iv.2) = true := hble
  dsimp only [splitIntervalW, splitInterval]
  simp only [fstWord_pairWord, sndWord_pairWord, hlen_beq, ↓reduceIte, hble',
    Bool.not_true, Bool.false_eq_true]
  by_cases hlt : iv.1 < iv.2
  · have hne : natToWordLsb m iv.1 ≠ natToWordLsb m iv.2 := fun h => by
      have : wordToNat lo = wordToNat hi := congrArg wordToNat h; omega
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hlt]
    let mid := bvMid lo hi
    have hmlen : mid.length = m := (bvMid_length hleq).trans (natToWordLsb_length m iv.1)
    have hmval : wordToNat mid = (iv.1 + iv.2) / 2 := by rw [wordToNat_bvMid hleq, hwlo, hwhi]
    have hm_enc : bvMid (natToWordLsb m iv.1) (natToWordLsb m iv.2) =
        natToWordLsb m ((iv.1 + iv.2) / 2) := by
      simpa only [mid, lo, hi, hmlen, hmval] using (natToWordLsb_wordToNat mid).symm
    have hsucc_lt : wordToNat mid + 1 < 2 ^ mid.length := by rw [hmval, hmlen]; omega
    have hsval : wordToNat (bvSucc mid) = (iv.1 + iv.2) / 2 + 1 := by rw [wordToNat_bvSucc hsucc_lt, hmval]
    have hslen : (bvSucc mid).length = m := by rw [bvSucc_length, hmlen]
    have hs_enc : bvSucc (bvMid (natToWordLsb m iv.1) (natToWordLsb m iv.2)) =
        natToWordLsb m ((iv.1 + iv.2) / 2 + 1) := by
      simpa only [mid, lo, hi, hslen, hsval] using (natToWordLsb_wordToNat (bvSucc mid)).symm
    rw [hs_enc, hm_enc]; rfl
  · have heq : iv.2 = iv.1 := by omega
    simp [hlt, heq]

/-- Split every encoded interval in `isW`. -/
def splitIntervalsW (isW : Word) : Word :=
  flatMapWordListW (fun iv _ => splitIntervalW iv) isW []

private theorem core_splitIntervalsW {isFn : Word → Word} (his : CorePolyTimeFn isFn) :
    CorePolyTimeFn (fun u => splitIntervalsW (isFn u)) := by
  rcases his with ⟨wi⟩
  exact core_flatMapWordListW ⟨wi⟩ (core_const []) (core_comp core_splitIntervalW core_fst)
    (12 * wi.coeff + 6) wi.deg fun u w hw => by
      have h1 : 1 ≤ (u.length + 1) ^ wi.deg := Nat.pow_pos (Nat.succ_pos _)
      have hbd := Nat.le_trans hw (wi.len_le u); have hsl := splitIntervalW_length_le w
      rw [Nat.add_mul, Nat.mul_assoc]; omega

private theorem splitIntervalsW_encode {m : Nat} {Is : List Interval}
    (hso : StrictlyOrdered Is) (hup : ∀ iv ∈ Is, iv.2 < 2 ^ m) :
    let encIv : Interval → Word := fun iv => pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2)
    splitIntervalsW (encodeWordList (Is.map encIv)) = encodeWordList ((splitIntervals Is).map encIv) := by
  intro encIv; unfold splitIntervalsW splitIntervals
  rw [flatMapWordListW_encodeWordList, List.flatMap_map, List.map_flatMap]
  congr 1; apply List.flatMap_congr; intro iv hiv
  rw [splitIntervalW_encode (hso.1 iv hiv) (hup iv hiv), decodeWordList_encodeWordList]

private def bisectMaxLenU (k : Nat) (sU mU : Word) : Word :=
  unaryWord ((owBoundUnaryW k sU).length * (6 * mU.length + 3))

private theorem core_bisectMaxLenU (k : Nat) {sFn mFn : Word → Word}
    (hs : CorePolyTimeFn sFn) (hm : CorePolyTimeFn mFn) :
    CorePolyTimeFn (fun u => bisectMaxLenU k (sFn u) (mFn u)) :=
  (core_unaryLenMul (core_owBoundUnaryW k hs)
    (core_consBit_of (core_consBit_of (core_consBit_of (core_unaryMulNat 6 hm) true) true) true)).of_eq
    fun u => by simp [bisectMaxLenU, unaryMulNat, unaryWord]

/-- One bisection-and-pruning round on an encoded `Interval` list `isW`. -/
def bisectStepW (k : Nat) (specFn : Word → Word) (sU x mU isW : Word) : Word :=
  let candW := splitIntervalsW isW
  let specsW := mapWordListW (fun iv _ => specFn (pairWord x (fstWord iv))) (tailWordListW candW) []
  let nextW := selectByIdxsW (owPruneToBoundW k sU specsW) candW
  if unaryLeW nextW (bisectMaxLenU k sU mU) then nextW else isW

private theorem core_bisectStepW {k : Nat} {specFn sFn xFn mFn isFn : Word → Word}
    (hspec : CorePolyTimeFn specFn) (hs : CorePolyTimeFn sFn) (hx : CorePolyTimeFn xFn)
    (hm : CorePolyTimeFn mFn) (his : CorePolyTimeFn isFn) :
    CorePolyTimeFn (fun u => bisectStepW k specFn (sFn u) (xFn u) (mFn u) (isFn u)) := by
  rcases hspec with ⟨wsp⟩; rcases hx with ⟨wx⟩; rcases core_splitIntervalsW his with ⟨wc⟩
  let D1 := max wx.deg wc.deg; let C1 := 2 * wx.coeff + wc.coeff + 2
  have hspecsW := @core_mapWordListW (fun iv ctx => specFn (pairWord ctx (fstWord iv))) _ _
    (core_tailWordListW ⟨wc⟩) ⟨wx⟩ (core_comp ⟨wsp⟩ (core_pair core_snd (core_fst_of core_fst)))
    (wsp.coeff * C1 ^ wsp.deg) (D1 * wsp.deg) fun u w hw => by
      have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _; have h1 : 1 ≤ (u.length + 1) ^ D1 := Nat.pow_pos hn1
      have hwx := Nat.le_trans (wx.len_le u)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left wx.deg wc.deg)))
      have hwc := Nat.le_trans (wc.len_le u)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right wx.deg wc.deg)))
      have hfst : (fstWord w).length ≤ (splitIntervalsW (isFn u)).length :=
        Nat.le_trans (fstWord_length_le w) (Nat.le_trans hw (tailWordListW_length_le _))
      have harg : (pairWord (xFn u) (fstWord w)).length + 1 ≤ C1 * (u.length + 1) ^ D1 := by
        rw [pairWord_length]; dsimp only [C1, D1]
        have h1m : 1 ≤ (u.length + 1) ^ max wx.deg wc.deg := h1
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
      have hp1 : ((pairWord (xFn u) (fstWord w)).length + 1) ^ wsp.deg ≤ (C1 * (u.length + 1) ^ D1) ^ wsp.deg :=
        Nat.pow_le_pow_left harg wsp.deg
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
      exact Nat.le_trans (wsp.len_le _) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp1)
  have hnextW := core_selectByIdxsW (core_owPruneToBoundW k hs hspecsW) ⟨wc⟩
  exact (core_iteBool (core_unaryLeW hnextW (core_bisectMaxLenU k hs hm)) hnextW his).of_eq fun _ => rfl

private theorem foldl_max_le_local (Is : List Interval) (acc M : Nat)
    (hacc : acc ≤ M) (hIs : ∀ iv ∈ Is, iv.2 - iv.1 ≤ M) :
    Is.foldl (fun a iv => max a (iv.2 - iv.1)) acc ≤ M := by
  induction Is generalizing acc with
  | nil => exact hacc
  | cons iv rest ih => exact ih _ (max_le hacc (hIs iv (by simp))) fun x hx => hIs x (by simp [hx])

private theorem bisectStepW_spec {k : Nat} {specFn : Word → Word} {S : Word → Bool}
    {cs ks qLenMax s m kMax : Nat} {x : Word} {Is : List Interval}
    (hS : SparseWitness S cs ks) (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    (hso : StrictlyOrdered Is) (hup : ∀ iv ∈ Is, iv.2 < 2 ^ m)
    (hspec_align : ∀ v : Nat, v < 2 ^ m → ∃ sp : QuerySpec,
      specFn (pairWord x (natToWordLsb m v)) = encodeSpec sp ∧
      sp.valid ∧ sp.qs.length ≤ k ∧ (∀ q ∈ sp.qs, q.length ≤ qLenMax) ∧ sp.eval S = decide (v ≤ kMax))
    (hin : InIntervals kMax Is) :
    let encIv : Interval → Word := fun iv => pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2)
    ∃ Is' : List Interval,
      bisectStepW k specFn (unaryWord s) x (unaryWord m) (encodeWordList (Is.map encIv)) =
        encodeWordList (Is'.map encIv) ∧
      StrictlyOrdered Is' ∧ (∀ iv ∈ Is', iv.2 < 2 ^ m) ∧ maxWidth Is' ≤ maxWidth Is / 2 ∧ InIntervals kMax Is' := by
  classical
  intro encIv; let cand := splitIntervals Is
  have hsoC := splitIntervals_strictlyOrdered hso; have hupC := splitIntervals_upper_lt hup
  have hinC := splitIntervals_inIntervals hin
  have hspW : splitIntervalsW (encodeWordList (Is.map encIv)) = encodeWordList (cand.map encIv) :=
    splitIntervalsW_encode hso hup
  let spOf : Nat → QuerySpec := fun v =>
    if hv : v < 2 ^ m then Classical.choose (hspec_align v hv) else ⟨[], [false]⟩
  have hspOf_spec : ∀ v (hv : v < 2 ^ m),
      specFn (pairWord x (natToWordLsb m v)) = encodeSpec (spOf v) ∧
      (spOf v).valid ∧ (spOf v).qs.length ≤ k ∧ (∀ q ∈ (spOf v).qs, q.length ≤ qLenMax) ∧
      (spOf v).eval S = decide (v ≤ kMax) := fun v hv => by
    simp only [spOf, hv, ↓reduceDIte]; exact Classical.choose_spec (hspec_align v hv)
  let specs := (cand.tail.map (·.1)).map spOf
  have hcand_tail_lt : ∀ iv ∈ cand.tail, iv.1 < 2 ^ m := fun iv hiv => by
    have hmem : iv ∈ cand := by
      cases hC : cand with | nil => simp [hC] at hiv | cons a _ => simp [hC] at hiv ⊢; exact Or.inr hiv
    exact Nat.lt_of_le_of_lt (hsoC.1 iv hmem) (hupC iv hmem)
  have hwf : SpecsWF specs k qLenMax := fun sp hsp => by
    rcases List.mem_map.mp hsp with ⟨v, hv, rfl⟩; rcases List.mem_map.mp hv with ⟨iv, hiv, rfl⟩
    have h := hspOf_spec iv.1 (hcand_tail_lt iv hiv); exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have htail_eq : tailWordListW (encodeWordList (cand.map encIv)) = encodeWordList (cand.tail.map encIv) := by
    rw [tailWordListW_encodeWordList]; cases hC : cand <;> rfl
  have hspecs_eq : mapWordListW (fun iv _ => specFn (pairWord x (fstWord iv)))
      (encodeWordList (cand.tail.map encIv)) [] = encodeWordList (specs.map encodeSpec) := by
    rw [mapWordListW_encodeWordList]; dsimp only [specs]; simp only [List.map_map, Function.comp_def]
    congr 1; apply List.map_congr_left; intro iv hiv
    simp only [encIv, fstWord_pairWord]; exact (hspOf_spec iv.1 (hcand_tail_lt iv hiv)).1
  obtain ⟨surv, hsurvW, hsurv_pw, hsurv_bd, hsurv_len, hsurv_hit⟩ := owPruneToBoundW_spec k hS hs hwf
  have hsurv_lt : ∀ idx ∈ surv, idx < cand.length := fun idx hidx => by
    have := hsurv_bd idx hidx; rcases hinC with ⟨iv0, hiv0, _⟩
    have hpos : 0 < cand.length := List.length_pos_of_mem hiv0
    simp only [specs, List.length_map, List.length_tail] at this; omega
  let Is' := surv.map fun idx => cand[idx]!
  have hsel_eq : selectByIdxsW (encodeWordList (surv.map unaryWord)) (encodeWordList (cand.map encIv)) =
      encodeWordList (Is'.map encIv) := by
    rw [selectByIdxsW_encodeWordList, List.map_map]; congr 1; apply List.map_congr_left; intro idx hidx
    have hi := hsurv_lt idx hidx; simp only [Function.comp_def, Is']
    rw [getElem!_pos (cand.map encIv) idx (by simpa), List.getElem_map, getElem!_pos cand idx hi]
  have hIs'_sub : Is'.Sublist cand := map_pairwise_sublist hsurv_pw hsurv_lt
  have hlen_max : (encodeWordList (Is'.map encIv)).length ≤ owBound k s * (6 * m + 3) := by
    have he := encodeWordList_length_le_of_bound (owBound k s) (3 * m + 1) (Is'.map encIv)
      (by simpa [Is'] using hsurv_len) fun w hw => by
        rcases List.mem_map.mp hw with ⟨iv, _, rfl⟩; simp [encIv, pairWord_length]; omega
    calc (encodeWordList (Is'.map encIv)).length ≤ owBound k s * (2 * (3 * m + 1) + 1) := he
      _ = owBound k s * (6 * m + 3) := by ring
  have hguard : unaryLeW (encodeWordList (Is'.map encIv)) (bisectMaxLenU k (unaryWord s) (unaryWord m)) = true := by
    rw [unaryLeW_eq, bisectMaxLenU, unaryWord_length, owBoundUnaryW_length, unaryWord_length, unaryWord_length]
    exact decide_eq_true hlen_max
  refine ⟨Is', ?_, strictlyOrdered_sublist hIs'_sub hsoC, fun iv hiv => hupC iv (hIs'_sub.mem hiv), ?_, ?_⟩
  · dsimp only [bisectStepW]; rw [hspW, htail_eq, hspecs_eq, hsurvW, hsel_eq, hguard]; rfl
  · exact Nat.le_trans (foldl_max_le_local Is' 0 (maxWidth cand) (Nat.zero_le _)
      fun iv hiv => width_le_maxWidth (hIs'_sub.mem hiv)) splitIntervals_maxWidth_le
  · let pts := cand.tail.map (·.1)
    have halign : OracleAligned pts specs kMax S := by
      refine ⟨by simp [pts, specs], tail_fst_pairwise_lt hsoC, fun j hj => ?_⟩
      have hj_t : j < cand.tail.length := by simpa [specs] using hj
      let iv := cand.tail[j]
      have hsp_eq : specs[j] = spOf iv.1 := by simp [specs, iv]
      have hpt_eq : pts[j]! = iv.1 := by
        rw [getElem!_pos pts j (by simpa [pts] using hj_t)]; simp [pts, iv]
      rw [hsp_eq, hpt_eq]; exact (hspOf_spec iv.1 (hcand_tail_lt iv (List.getElem_mem _))).2.2.2.2
    have hbt := bucketOf_tail_intervals hsoC hinC
    exact ⟨cand[bucketOf pts kMax]!, List.mem_map.mpr ⟨_, hsurv_hit halign, rfl⟩, hbt.2.1, hbt.2.2⟩

private theorem bisectStepW_repeat_spec {k : Nat} {specFn : Word → Word} {S : Word → Bool}
    {cs ks qLenMax s m kMax : Nat} {x : Word}
    (hS : SparseWitness S cs ks) (hs : cs * (qLenMax + 1) ^ ks ≤ s)
    (hspec_align : ∀ v : Nat, v < 2 ^ m → ∃ sp : QuerySpec,
      specFn (pairWord x (natToWordLsb m v)) = encodeSpec sp ∧
      sp.valid ∧ sp.qs.length ≤ k ∧ (∀ q ∈ sp.qs, q.length ≤ qLenMax) ∧ sp.eval S = decide (v ≤ kMax)) :
    ∀ (r : Nat) (Is : List Interval),
      StrictlyOrdered Is → (∀ iv ∈ Is, iv.2 < 2 ^ m) → InIntervals kMax Is →
      ∃ Is' : List Interval,
        Nat.repeat (fun acc => bisectStepW k specFn (unaryWord s) x (unaryWord m) acc) r
            (encodeWordList (Is.map fun iv => pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2))) =
          encodeWordList (Is'.map fun iv => pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2)) ∧
        StrictlyOrdered Is' ∧ (∀ iv ∈ Is', iv.2 < 2 ^ m) ∧
        maxWidth Is' ≤ maxWidth Is / 2 ^ r ∧ InIntervals kMax Is'
  | 0, Is, hso, hup, hin => ⟨Is, rfl, hso, hup, by simp, hin⟩
  | r + 1, Is, hso, hup, hin => by
      obtain ⟨Is1, h1, hso1, hup1, hmw1, hin1⟩ := bisectStepW_spec hS hs hso hup hspec_align hin
      obtain ⟨Is2, h2, hso2, hup2, hmw2, hin2⟩ := bisectStepW_repeat_spec hS hs hspec_align r Is1 hso1 hup1 hin1
      rw [repeat_succ_inner, h1, h2]
      refine ⟨Is2, rfl, hso2, hup2, ?_, hin2⟩
      exact Nat.le_trans hmw2 (by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right hmw1)

/-- Ogiwara–Watanabe polynomial-time `SAT` solver parameterized by a `k`-tt left-set
spec emitter `specFn` and unary census envelope `sFn`. -/
def owSatSolver (k : Nat) (specFn sFn : Word → Word) (x : Word) : Bool :=
  let mU := leadingTrues x
  let is0 := encodeWordList [pairWord (bvSucc mU) mU]
  let isFin := Nat.repeat (fun acc => bisectStepW k specFn (sFn x) x mU acc) mU.length is0
  anyWordListW (fun iv ctx => evalFormulaWord ctx (fstWord iv) == [true]) isFin x

/-- `owSatSolver k specFn sFn` is computable in `CorePolyTimeFn` for every fixed `k`. -/
theorem core_owSatSolver (k : Nat) {specFn sFn : Word → Word}
    (hspec : CorePolyTimeFn specFn) (hs : CorePolyTimeFn sFn) :
    CorePolyTimeFn (fun x => [owSatSolver k specFn sFn x]) := by
  have hmU : CorePolyTimeFn leadingTrues := core_leadingTrues core_id
  have his0 := core_pair (core_pair (core_bvSucc hmU) hmU) (core_const [])
  have hs2 := core_snd_of core_snd
  have hstep := core_bisectStepW (k := k) hspec (core_comp hs hs2) hs2 (core_leadingTrues hs2)
    (core_fst_of core_snd)
  rcases core_bisectMaxLenU k hs hmU with ⟨wm⟩
  have hloop := @core_loopN_bounded leadingTrues
    (fun x => encodeWordList [pairWord (bvSucc (leadingTrues x)) (leadingTrues x)])
    (fun acc x => bisectStepW k specFn (sFn x) x (leadingTrues x) acc)
    hmU his0 hstep (fun x acc => acc.length ≤ (bisectMaxLenU k (sFn x) (leadingTrues x)).length)
    wm.coeff wm.deg
    (fun x => by
      have hlen0 : (encodeWordList [pairWord (bvSucc (leadingTrues x)) (leadingTrues x)]).length =
          6 * (leadingTrues x).length + 3 := by
        simp only [encodeWordList, pairWord_length, List.length_nil, bvSucc_length]; omega
      rw [hlen0, bisectMaxLenU, unaryWord_length, owBoundUnaryW_length]
      exact Nat.le_mul_of_pos_left _ (owBound_pos k (sFn x).length))
    (fun x acc hacc => by
      refine ⟨Nat.le_trans hacc (wm.len_le x), ?_⟩
      dsimp only [bisectStepW]; split
      · rename_i hle; simp only [unaryLeW_eq, decide_eq_true_eq] at hle; exact hle
      · exact hacc)
  exact (@core_anyWordListW (fun iv ctx => evalFormulaWord ctx (fstWord iv) == [true]) _ _
    hloop core_id (core_eq (core_evalFormulaWord core_snd (core_fst_of core_fst)) (core_const [true]))).of_eq
    fun _ => rfl

private theorem exists_max_sat (p : Nat → Bool) :
    ∀ N : Nat, (∃ v < N, p v = true) → ∃ kMax < N, p kMax = true ∧ ∀ v < N, p v = true → v ≤ kMax
  | 0, ⟨_, hv, _⟩ => by simp at hv
  | N + 1, ⟨v0, hv0, hp0⟩ => by
      by_cases hN : p N = true
      · exact ⟨N, Nat.lt_succ_self N, hN, fun v hv _ => by omega⟩
      · have hv0' : v0 < N := by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv0) with h | rfl
          · exact h
          · exact False.elim (hN hp0)
        obtain ⟨kMax, hk, hp, hmax⟩ := exists_max_sat p N ⟨v0, hv0', hp0⟩
        exact ⟨kMax, Nat.lt_succ_of_lt hk, hp, fun v hv hpv => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with h | rfl
          · exact hmax v h hpv
          · exact False.elim (hN hpv)⟩

private theorem anyWordListW_eq_false_of_forall (p : Word → Word → Bool) (xs ctx : Word)
    (hfalse : ∀ w, p w ctx = false) : anyWordListW p xs ctx = false := by
  unfold anyWordListW
  suffices h : ∀ ws : List Word,
      ws.foldl (fun acc w => if acc == [true] then [true] else [p w ctx]) [false] = [false] by
    rw [h (decodeWordList xs)]; rfl
  intro ws; induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.foldl_cons, show ([false] == [true]) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hfalse w, ih]

/-- Correctness of `owSatSolver`: whenever `specFn` emits `QuerySpec` encodings of `leftSatWord`
under unary census `sFn`, `owSatSolver k specFn sFn x = satWord x` for all `x`. -/
theorem owSatSolver_eq_satWord {k : Nat} {specFn sFn : Word → Word} {S : Word → Bool}
    {cs ks : Nat} (hS : SparseWitness S cs ks)
    (hspec : ∀ x : Word, ∃ s qLenMax : Nat,
      sFn x = unaryWord s ∧ cs * (qLenMax + 1) ^ ks ≤ s ∧
      ∀ w : Word, w.length = (leadingTrues x).length →
        ∃ sp : QuerySpec, specFn (pairWord x w) = encodeSpec sp ∧
          sp.valid ∧ sp.qs.length ≤ k ∧ (∀ q ∈ sp.qs, q.length ≤ qLenMax) ∧
          sp.eval S = leftSatWord (pairWord x w)) :
    ∀ x : Word, owSatSolver k specFn sFn x = SATCertificate.satWord x := by
  intro x
  cases hsat : SATCertificate.satWord x with
  | false =>
      dsimp only [owSatSolver]
      exact anyWordListW_eq_false_of_forall _ _ x fun iv => by
        rw [evalFormulaWord_of_satWord_false hsat (fstWord iv)]; rfl
  | true =>
      cases hd : SATCertificate.decodeFormula x with
      | none => simp [SATCertificate.satWord, hd] at hsat
      | some mf =>
          rcases mf with ⟨m, f⟩
          obtain rfl := SATCertificate.decodeFormula_sound hd
          obtain ⟨s, qLenMax, hs_eq, hs_bd, hsp_of⟩ := hspec (encodeFormula f)
          let p : Nat → Bool := fun v => leftSatWord (pairWord (encodeFormula f) (natToWordLsb m v))
          have hp0 : p 0 = true := by
            dsimp only [p]; rw [natToWordLsb_zero m, leftSatWord_zero_iff_satWord f]; exact hsat
          obtain ⟨kMax, hkMax_lt, hkMax_true, hkMax_max⟩ := exists_max_sat p (2 ^ m) ⟨0, Nat.two_pow_pos m, hp0⟩
          have hp_eq : ∀ v < 2 ^ m, p v = decide (v ≤ kMax) := fun v hv => by
            apply Bool.eq_iff_iff.mpr; constructor
            · intro hpv; exact decide_eq_true (hkMax_max v hv hpv)
            · intro hle
              exact leftSatWord_antitone (encodeFormula f) (by simp)
                (by rw [wordToNat_natToWordLsb m v hv, wordToNat_natToWordLsb m kMax hkMax_lt]
                    exact decide_eq_true_iff.mp hle) hkMax_true
          have hkMax_sat : f.eval (fun i => (wordToNat (natToWordLsb m kMax)).testBit i.val) = true := by
            have hk := (leftSatWord_encodeFormula_iff f (natToWordLsb m kMax)).mp hkMax_true
            rcases hk with ⟨_, w', hw'len, hle, hev⟩
            have hv'_lt : wordToNat w' < 2 ^ m := by simpa [hw'len] using wordToNat_lt_two_pow w'
            have hkeq_w : natToWordLsb m (wordToNat w') = w' := by
              simpa only [hw'len] using natToWordLsb_wordToNat w'
            have hpv' : p (wordToNat w') = true := by
              dsimp only [p]; rw [hkeq_w]
              exact (leftSatWord_encodeFormula_iff f w').mpr ⟨hw'len, w', hw'len, Nat.le_refl _, hev⟩
            have hle1 : kMax ≤ wordToNat w' := by simpa [wordToNat_natToWordLsb m kMax hkMax_lt] using hle
            have hle2 : wordToNat w' ≤ kMax := hkMax_max _ hv'_lt hpv'
            have hkeq : natToWordLsb m kMax = w' := by
              rw [show kMax = wordToNat w' by omega, hkeq_w]
            rw [hkeq]; exact hev
          have hspec_align : ∀ v : Nat, v < 2 ^ m → ∃ sp : QuerySpec,
              specFn (pairWord (encodeFormula f) (natToWordLsb m v)) = encodeSpec sp ∧
              sp.valid ∧ sp.qs.length ≤ k ∧ (∀ q ∈ sp.qs, q.length ≤ qLenMax) ∧
              sp.eval S = decide (v ≤ kMax) := fun v hv => by
            obtain ⟨sp, h1, h2, h3, h4, h5⟩ := hsp_of (natToWordLsb m v) (by simp)
            exact ⟨sp, h1, h2, h3, h4, h5.trans (hp_eq v hv)⟩
          have hmU_eq : leadingTrues (encodeFormula f) = unaryWord m := by simp [unaryWord]
          have hlo0 : bvSucc (unaryWord m) = natToWordLsb m 0 := by
            rw [unaryWord, bvSucc_replicate_true, natToWordLsb_zero]
          have hhi0 : unaryWord m = natToWordLsb m (2 ^ m - 1) := by
            have hw := wordToNat_replicate_true m
            have h1 : wordToNat (unaryWord m) = 2 ^ m - 1 := by simp only [unaryWord]; omega
            have h2 : (unaryWord m).length = m := unaryWord_length m
            simpa only [h1, h2] using (natToWordLsb_wordToNat (unaryWord m)).symm
          obtain ⟨IsFin, hfin_eq, _, _, hmw, hinFin⟩ := bisectStepW_repeat_spec hS hs_bd hspec_align m
            [(0, 2 ^ m - 1)] (strictlyOrdered_singleton (Nat.zero_le _))
            (fun iv hiv => by simp only [List.mem_singleton] at hiv; subst hiv; have := Nat.two_pow_pos m; omega)
            ⟨(0, 2 ^ m - 1), List.mem_singleton.mpr rfl, Nat.zero_le _, by omega⟩
          rcases hinFin with ⟨iv, hiv_mem, hlo_iv, hhi_iv⟩
          have hmw0 : maxWidth IsFin = 0 := by
            have h0 : maxWidth [(0, 2 ^ m - 1)] = 2 ^ m - 1 := by simp [maxWidth]
            rw [h0] at hmw
            exact Nat.eq_zero_of_le_zero (Nat.le_trans hmw (by rw [Nat.div_eq_of_lt]; omega))
          have hw_iv := width_le_maxWidth hiv_mem
          have hiv_eq : iv.1 = kMax := by omega
          dsimp only [owSatSolver]
          rw [hmU_eq, hs_eq, unaryWord_length]
          have his0_eq : encodeWordList [pairWord (bvSucc (unaryWord m)) (unaryWord m)] =
              encodeWordList ([(0, 2 ^ m - 1)].map fun ab => pairWord (natToWordLsb m ab.1) (natToWordLsb m ab.2)) := by
            rw [hlo0, hhi0]; rfl
          rw [his0_eq, hfin_eq, anyWordListW_encodeWordList, List.any_eq_true]
          refine ⟨pairWord (natToWordLsb m iv.1) (natToWordLsb m iv.2),
            List.mem_map.mpr ⟨iv, hiv_mem, rfl⟩, ?_⟩
          rw [fstWord_pairWord, hiv_eq, evalFormulaWord_encodeFormula f _ _
            (fun i => (wordToNat_testBit _ i.val).symm), hkMax_sat]; rfl

/-! ## Section 4: Main Collapse Theorems, Corollaries, and Scope Bounds -/

/-- Canonical `QuerySpec` emitter compiled from a `KTTWitness k L S`. -/
def witnessSpecFn {k : Nat} {L S : Word → Bool} (W : KTTWitness k L S) (z : Word) : Word :=
  encodeSpec ⟨List.ofFn fun i : Fin k => W.query i z, vecTT k (W.eval z)⟩

private theorem core_witnessSpecFn {k : Nat} {L S : Word → Bool} (W : KTTWitness k L S) :
    CorePolyTimeFn (witnessSpecFn W) :=
  (core_pair (kttWitness_queries_corePoly W) (kttWitness_vecTT_corePoly W)).of_eq fun _ => rfl

/-- **Ogiwara–Watanabe SAT-Collapse Theorem (`ogiwara_watanabe_ktt_sparse_implies_inP_satWord`):**
if `SATCertificate.satWord` is `k`-truth-table reducible to a sparse language `S`, then
`SATCertificate.satWord ∈ InP` (constructively realized via `owSatSolver`). -/
theorem ogiwara_watanabe_ktt_sparse_implies_inP_satWord {k : Nat} {S : Word → Bool}
    (hS : IsSparse S) (hred : BTTReduces k SATCertificate.satWord S) :
    InP SATCertificate.satWord := by
  rcases hS with ⟨cs, ks, hS⟩
  rcases leftSatWord_bttReduces_of_satWord hred with ⟨W⟩
  obtain ⟨Cq, Dq, hCq⟩ := kttWitness_query_poly_bound W
  let sFn : Word → Word := fun x => unaryWord (cs * (Cq * (3 * x.length + 2) ^ Dq + 1) ^ ks)
  have hsFn : CorePolyTimeFn sFn :=
    (core_unaryMulNat cs (core_unaryPowNat ks (core_consBit_of (core_unaryMulNat Cq
      (core_unaryPowNat Dq (core_consBit_of (core_consBit_of (core_unaryMulNat 3 core_id)
        true) true))) true))).of_eq fun u => by
      simp only [sFn, unaryMulNat, unaryPowNat, unaryWord, List.length_cons, List.length_replicate,
        Nat.add_assoc]
  have hsEq : CorePolyTimeFn (fun x => [owSatSolver k (witnessSpecFn W) sFn x]) :=
    core_owSatSolver k (core_witnessSpecFn W) hsFn
  have heq : ∀ x : Word, owSatSolver k (witnessSpecFn W) sFn x = SATCertificate.satWord x :=
    owSatSolver_eq_satWord hS fun x => by
      refine ⟨cs * (Cq * (3 * x.length + 2) ^ Dq + 1) ^ ks, Cq * (3 * x.length + 2) ^ Dq, rfl,
        Nat.le_refl _, fun w hw => ?_⟩
      refine ⟨⟨List.ofFn fun i : Fin k => W.query i (pairWord x w),
          vecTT k (W.eval (pairWord x w))⟩, rfl, ?_, by simp, ?_, ?_⟩
      · simp [QuerySpec.valid]
      · intro q hq
        rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
        have hlt := leadingTrues_length_le x
        have hpair : (pairWord x w).length + 1 ≤ 3 * x.length + 2 := by rw [pairWord_length, hw]; omega
        exact Nat.le_trans (hCq i (pairWord x w)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair Dq))
      · simp [QuerySpec.eval, evalTT_vecTT, W.correct]
  have hsatP : CorePolyTimeFn (fun x => [SATCertificate.satWord x]) :=
    hsEq.of_eq fun x => by rw [heq x]
  exact ImpagliazzoFiveWorldsCore.bmPolyTimeBool_implies_inP
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hsatP)

/-- **Ogiwara–Watanabe Main Theorem (`k-tt` form):** if `SATCertificate.satWord ≤^p_{k-tt} S`
for a sparse set `S`, then `P = NP` (`∀ L, InNP L → InP L`). -/
theorem ogiwara_watanabe_ktt_sparse_implies_p_eq_np {k : Nat} {S : Word → Bool}
    (hS : IsSparse S) (hred : BTTReduces k SATCertificate.satWord S) :
    ∀ L : Word → Bool, InNP L → InP L :=
  inP_satWord_implies_all_inNP_inP (ogiwara_watanabe_ktt_sparse_implies_inP_satWord hS hred)

/-- **Ogiwara–Watanabe Main Theorem (`btt` form):** if `SATCertificate.satWord ≤^p_{btt} S`
for any sparse set `S`, then `P = NP`. -/
theorem ogiwara_watanabe_btt_sparse_implies_p_eq_np {S : Word → Bool}
    (hS : IsSparse S) (hred : BoundedTTReduces SATCertificate.satWord S) :
    ∀ L : Word → Bool, InNP L → InP L := by
  rcases hred with ⟨k, hk⟩
  exact ogiwara_watanabe_ktt_sparse_implies_p_eq_np hS hk

/-- **Arbitrary `NP`-Hard Set Form:** if any `NP`-hard language `H` reduces via `≤^p_{btt}` to a
sparse language `S`, then `P = NP`. -/
theorem ogiwara_watanabe_np_hard_btt_sparse_implies_p_eq_np {H S : Word → Bool}
    (hHard : ∀ L : Word → Bool, InNP L → ManyOneReduces L H)
    (hS : IsSparse S) (hred : BoundedTTReduces H S) :
    ∀ L : Word → Bool, InNP L → InP L := by
  rcases hred with ⟨k, hk⟩
  exact ogiwara_watanabe_ktt_sparse_implies_p_eq_np hS
    (manyOne_comp_ktt (hHard SATCertificate.satWord UniversalMachineNKt.inBM_NP_satWord) hk)

/-- **Mahaney's Theorem (1982):** if `SATCertificate.satWord ≤^p_m S` for a sparse set `S`,
then `P = NP`. -/
theorem mahaney_manyOne_sparse_implies_p_eq_np {S : Word → Bool}
    (hS : IsSparse S) (hred : ManyOneReduces SATCertificate.satWord S) :
    ∀ L : Word → Bool, InNP L → InP L :=
  ogiwara_watanabe_ktt_sparse_implies_p_eq_np hS (manyOne_implies_oneTT hred)

/-- **Fortune's Theorem (1979):** if `coSAT ≤^p_m S` for a sparse set `S`, then `P = NP`. -/
theorem fortune_coManyOne_sparse_implies_p_eq_np {S : Word → Bool}
    (hS : IsSparse S) (hred : ManyOneReduces (fun x => !SATCertificate.satWord x) S) :
    ∀ L : Word → Bool, InNP L → InP L :=
  ogiwara_watanabe_ktt_sparse_implies_p_eq_np hS (coManyOne_implies_oneTT hred)

/-- **Mahaney Tally Corollary (1982):** if `SATCertificate.satWord ≤^p_m T` for a tally set `T`,
then `P = NP`. -/
theorem mahaney_tally_implies_p_eq_np {T : Word → Bool}
    (hT : IsTally T) (hred : ManyOneReduces SATCertificate.satWord T) :
    ∀ L : Word → Bool, InNP L → InP L :=
  mahaney_manyOne_sparse_implies_p_eq_np (isTally_implies_isSparse hT) hred

/-- **Bounded Disjunctive Corollary (`≤^p_{k-dtt}`):** if `SATCertificate.satWord ≤^p_{k-dtt} S`
for a sparse set `S`, then `P = NP`. -/
theorem disjunctive_btt_sparse_implies_p_eq_np {k : Nat} {S : Word → Bool}
    (hS : IsSparse S) (hred : DisjunctiveBTTReduces k SATCertificate.satWord S) :
    ∀ L : Word → Bool, InNP L → InP L :=
  ogiwara_watanabe_ktt_sparse_implies_p_eq_np hS (disjunctiveBTT_implies_btt hred)

/-- **Bounded Conjunctive Corollary (`≤^p_{k-ctt}`):** if `SATCertificate.satWord ≤^p_{k-ctt} S`
for a sparse set `S`, then `P = NP`. -/
theorem conjunctive_btt_sparse_implies_p_eq_np {k : Nat} {S : Word → Bool}
    (hS : IsSparse S) (hred : ConjunctiveBTTReduces k SATCertificate.satWord S) :
    ∀ L : Word → Bool, InNP L → InP L :=
  ogiwara_watanabe_ktt_sparse_implies_p_eq_np hS (conjunctiveBTT_implies_btt hred)

/-- **Contrapositive Separation:** assuming `P ≠ NP` (`¬InP satWord`), no sparse language `S` can
receive a bounded truth-table reduction from `SATCertificate.satWord`. -/
theorem p_ne_np_implies_no_btt_sparse_for_sat (hSep : ¬InP SATCertificate.satWord) :
    ∀ S : Word → Bool, IsSparse S → ¬BoundedTTReduces SATCertificate.satWord S :=
  fun _ hS hred => hSep (ogiwara_watanabe_btt_sparse_implies_p_eq_np hS hred
    SATCertificate.satWord UniversalMachineNKt.inBM_NP_satWord)

/-- **Fixed-`k` Polynomiality of `owBound k s`:** for every `k, s : Nat`,
`owBound k s ≤ (4 * k + 1) ^ k * (s + 1) ^ k`, polynomial in `s` for fixed `k`. -/
theorem owBound_le_poly : ∀ k s : Nat, owBound k s ≤ (4 * k + 1) ^ k * (s + 1) ^ k
  | 0, _ => by simp [owBound]
  | k + 1, s => by
      have ih := owBound_le_poly k s
      have hbase : (4 * k + 1) ^ k ≤ (4 * (k + 1) + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      calc owBound (k + 1) s
          = 4 * (k + 1) * (s + 1) * owBound k s := rfl
        _ ≤ 4 * (k + 1) * (s + 1) * ((4 * k + 1) ^ k * (s + 1) ^ k) := Nat.mul_le_mul_left _ ih
        _ ≤ (4 * (k + 1) + 1) * (s + 1) * ((4 * (k + 1) + 1) ^ k * (s + 1) ^ k) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hbase)
        _ = (4 * (k + 1) + 1) ^ (k + 1) * (s + 1) ^ (k + 1) := by rw [Nat.pow_succ', Nat.pow_succ']; ring

/-- **Lower Bound Showing Exponential Dependence on `k`:**
`owBound k s ≥ 4 ^ k * Nat.factorial k * (s + 1) ^ k`, explaining why constant `k`
yields polynomial time whereas unbounded `k` (`k = ω(1)`) hits an exponential barrier. -/
theorem owBound_ge_factorial_exp : ∀ k s : Nat, 4 ^ k * Nat.factorial k * (s + 1) ^ k ≤ owBound k s
  | 0, _ => by simp [owBound]
  | k + 1, s => by
      have ih := owBound_ge_factorial_exp k s
      calc 4 ^ (k + 1) * Nat.factorial (k + 1) * (s + 1) ^ (k + 1)
          = 4 * (k + 1) * (s + 1) * (4 ^ k * Nat.factorial k * (s + 1) ^ k) := by
              rw [Nat.pow_succ', Nat.factorial_succ, Nat.pow_succ']; ring
        _ ≤ 4 * (k + 1) * (s + 1) * owBound k s := Nat.mul_le_mul_left _ ih

end PNP.OgiwaraWatanabePeqNPTheorem
