/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OgiwaraWatanabePeqNPTheorem
import PNP.ConstructiveKarpLipton
import PNP.NPInPPolyProvabilityAtlas
import PNP.UniformSATRefuter

/-!
# Atlas: Polynomial-Time Bounded Truth-Table Reducibility of `NP` Sets to Sparse Sets (Ogiwara–Watanabe 1991)

This capstone atlas unifies our four-module formalization of Mitsunori Ogiwara & Osamu Watanabe,
*"Polynomial-Time Bounded Truth-Table Reducibility of NP Sets to Sparse Sets"*,
*SIAM Journal on Computing* **20**(3):471–483 (1991), `doi:10.1137/0220030` (preliminary version
in *STOC* 1990, pp. 457–467, `doi:10.1145/100216.100276`), across:

- `PNP.OgiwaraWatanabeLeftSetCore`: sparse (`IsSparse`) and tally (`IsTally`) sets, polynomial-time
  `k`-truth-table (`BTTReduces k`) / bounded truth-table (`BoundedTTReduces`) / many-one
  (`ManyOneReduces`) / disjunctive (`DisjunctiveBTTReduces k`) / conjunctive
  (`ConjunctiveBTTReduces k`) reductions, canonical left-set `leftSatWord`, `inBM_NP_leftSatWord`,
  and Cook–Levin transfer `leftSatWord_bttReduces_of_satWord`,
- `PNP.OgiwaraWatanabeTreePruningCore`: `QuerySpec`, `StrictlyOrdered` / `InIntervals`,
  `owBound k s`, bucket-majority consistency pruning `owPruneOne`, and exact survival proofs
  `owPruneToBound_spec` / `owPruneIntervals_spec`,
- `PNP.OgiwaraWatanabePeqNPTheorem`: self-delimiting clocked binary-machine realization of the full
  Ogiwara–Watanabe bisection-and-pruning algorithm (`owSatSolver`), proving `core_owSatSolver`,
  `owSatSolver_eq_satWord`, `ogiwara_watanabe_ktt_sparse_implies_p_eq_np`,
  `ogiwara_watanabe_btt_sparse_implies_p_eq_np`, `ogiwara_watanabe_np_hard_btt_sparse_implies_p_eq_np`,
  classical Mahaney (1982) and Fortune (1979) corollaries, fixed-`k` polynomial vs. `k`-exponential
  bounds (`owBound_le_poly`, `owBound_ge_factorial_exp`), and
- `PNP.BoundedTruthTableSparseOW91Atlas`: explicit pure-circuit inclusion `isSparse_implies_inPPoly`
  and synthesis with `PNP.ConstructiveKarpLipton`, `PNP.NPInPPolyProvabilityAtlas`, and
  `PNP.UniformSATRefuter`.

## Scope & Modeling Notes

- Bounded truth-table reductions (`BoundedTTReduces`) quantify over arbitrary constant `k : Nat`,
  allowing arbitrary truth tables of arity `k` evaluated by a clocked `BinaryMachine`. As proved in
  `owBound_le_poly` and `owBound_ge_factorial_exp`, the pruning frontier bound `owBound k s` is
  polynomial in `s` for every fixed `k` while growing at least like `4^k · k! · (s + 1)^k` in `k`.
- Sparsity (`IsSparse`) is formalized via the explicit polynomial census bound `cs * (n + 1) ^ ks`
  up to length `n`, and `IsTally` implies `IsSparse` (`isTally_implies_isSparse`).
- Non-uniform circuit inclusion `isSparse_implies_inPPoly` builds pure oracle-free circuits
  (`OracleCircuit.Gate.input`, `.verum`, `.falsum`, `.neg`, `.conj`) evaluated at `emptyOracle`.
- All collapse theorems (`P = NP`, `NP ⊆ P/poly`) are conditional on a sparse `btt`-hard oracle;
  neither `P = NP` nor `P ≠ NP` is claimed unconditionally.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedTruthTableSparseOW91Atlas

open PNP.OgiwaraWatanabeLeftSetCore
open PNP.OgiwaraWatanabeTreePruningCore
open PNP.OgiwaraWatanabePeqNPTheorem
open PNP.ImpagliazzoFiveWorldsCore (InP InNP satInP_iff_inP)
open PNP.ConstructiveKarpLipton (emptyOracle InPPoly ComputesSlice HasCircuitOfBitSize evalPure
  wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup inP_implies_inPPoly
  constructive_karp_lipton_word_packet)
open PNP.NPInPPolyProvabilityAtlas (proof_systems_with_advice_and_hierarchy_atlas
  kpt_maximality_and_advice_collapse_atlas ph_collapses_unprovability_and_duality_atlas
  cook_krajicek_2007_grand_atlas)
open PNP.UniformSATRefuter (gst_self_reduction_refuter not_inP_satWord_iff_gst_refuter
  not_inP_iff_uniform_self_reduction_refuter)

/-! ## Section 1: Constructive Pure Boolean Circuits for Sparse and Tally Languages -/

private theorem length_flatMap_le_local {α β : Type} (f : α → List β) (K : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ K) → (xs.flatMap f).length ≤ xs.length * K
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
        Nat.add_comm (xs.length * K) K]
      exact Nat.add_le_add (h x (List.mem_cons_self ..))
        (length_flatMap_le_local f K xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem encode_pure_length_le {n : Nat} (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) :
    (OracleCircuit.encode C).length ≤ 8 * (n + C.gates.length + 1) ^ 2 := by
  set N := n + C.gates.length
  have hgate_bound : ∀ g ∈ C.gates, (OracleCircuit.encodeGate g).length ≤ 5 * (N + 1) := by
    intro g hg_mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg_mem
    have hval := hwf.2 ⟨i, hi⟩
    have hno := hpure C.gates[i] hg_mem
    cases hg : C.gates[i] with
    | falsum | verum =>
        simp only [OracleCircuit.encodeGate, List.length_cons, List.length_nil]; omega
    | input u | neg u | conj u v =>
        rw [hg] at hval; try rw [hvc] at hval
        simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hval
        simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
          List.length_nil, OracleCircuit.unary_length]
        clear * - hval hi; omega
    | oracle us => exact absurd hg (hno us)
  have henc_gs : (OracleCircuit.encodeGates C.gates).length ≤ C.gates.length * (5 * (N + 1)) :=
    length_flatMap_le_local OracleCircuit.encodeGate (5 * (N + 1)) C.gates hgate_bound
  have hgs_sq : C.gates.length * (5 * (N + 1)) ≤ 5 * (N + 1) ^ 2 := by
    simpa only [Nat.pow_two, Nat.mul_left_comm] using
      Nat.mul_le_mul_right (5 * (N + 1)) (Nat.le_succ_of_le (Nat.le_add_left C.gates.length n))
  have h1_sq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) (N + 1)
  have hout := hwf.1
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length, hvc]
  clear * - henc_gs hgs_sq h1_sq hout; omega

private theorem evalGates_length (A : Word → Bool) (z : Word) :
    ∀ (gs : List OracleCircuit.Gate) (vs : Word),
      (OracleCircuit.evalGates A z gs vs).length = vs.length + gs.length
  | [], _ => rfl
  | _ :: gs, vs => by
      rw [OracleCircuit.evalGates, evalGates_length A z gs]; simp; omega

private theorem lookup_evalGates_prefix (A : Word → Bool) (z : Word) :
    ∀ (gs : List OracleCircuit.Gate) (vs : Word) (i : Nat),
      i < vs.length → OracleCircuit.lookup (OracleCircuit.evalGates A z gs vs) i =
        OracleCircuit.lookup vs i
  | [], _, _, _ => rfl
  | g :: gs, vs, i, hi => by
      rw [OracleCircuit.evalGates,
        lookup_evalGates_prefix A z gs (vs ++ [g.eval A z vs]) i (by simp; omega)]
      simp only [OracleCircuit.lookup, List.getElem?_append_left hi]

private theorem all_congr_mem {α : Type} {p q : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, p x = q x) → xs.all p = xs.all q
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.all_cons, h x (List.mem_cons_self ..),
        all_congr_mem xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem evalGates_negPrefix (A : Word → Bool) (z : Word) :
    ∀ (m : Nat), m ≤ z.length →
      OracleCircuit.evalGates A z ((List.range m).map OracleCircuit.Gate.neg) (z ++ [true, false]) =
        z ++ [true, false] ++ (List.range m).map (fun i => !(OracleCircuit.lookup z i))
  | 0, _ => by simp [OracleCircuit.evalGates]
  | m + 1, hm => by
      have hm0 : m ≤ z.length := by omega
      have hlt : m < z.length := by omega
      rw [List.range_succ, List.map_append, List.map_singleton,
        OracleCircuit.evalGates_append, evalGates_negPrefix A z m hm0]
      simp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval]
      rw [List.append_assoc z [true, false]]
      simp only [OracleCircuit.lookup, List.getElem?_append_left hlt, List.map_append,
        List.map_singleton, List.append_assoc]

private def hdrGates (n : Nat) : List OracleCircuit.Gate :=
  (List.range n).map OracleCircuit.Gate.input ++
    [OracleCircuit.Gate.verum, OracleCircuit.Gate.falsum] ++
    (List.range n).map OracleCircuit.Gate.neg

@[simp] private theorem hdrGates_length (n : Nat) : (hdrGates n).length = 2 * n + 2 := by
  simp only [hdrGates, List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil]
  omega

private theorem hdrGates_pure (n : Nat) :
    ∀ g ∈ hdrGates n, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
  intro g hg us h
  simp only [hdrGates, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with (⟨_, _, rfl⟩ | (rfl | rfl)) | ⟨_, _, rfl⟩ <;> cases h

private theorem hdrGates_valid (n : Nat) :
    let gs := hdrGates n
    ∀ (i : Nat) (hi : i < gs.length), gs[i].valid n i = true := by
  intro gs i hi
  dsimp only [gs] at hi ⊢
  rw [hdrGates_length] at hi
  simp only [hdrGates, List.getElem_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  split_ifs with h12 h1
  · simp only [List.getElem_map, List.getElem_range, OracleCircuit.Gate.valid, decide_eq_true h1]
  · rcases (show i - n = 0 ∨ i - n = 1 by omega) with h | h <;>
      simp [h, OracleCircuit.Gate.valid]
  · simp only [List.getElem_map, List.getElem_range, OracleCircuit.Gate.valid, decide_eq_true_eq]
    omega

private def vsHdr (z : Word) : Word :=
  z ++ [true, false] ++ (List.range z.length).map (fun i => !(OracleCircuit.lookup z i))

@[simp] private theorem vsHdr_length (z : Word) : (vsHdr z).length = 2 * z.length + 2 := by
  simp only [vsHdr, List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range]
  omega

private theorem evalGates_hdrGates (n : Nat) (z : Word) (hz : z.length = n) :
    OracleCircuit.evalGates emptyOracle z (hdrGates n) [] = vsHdr z := by
  have hinp : OracleCircuit.evalGates emptyOracle z ((List.range n).map OracleCircuit.Gate.input) [] = z := by
    rw [OracleCircuit.evalGates_inputs, ← hz]; exact OracleCircuit.lookup_range z
  have hmid : OracleCircuit.evalGates emptyOracle z [.verum, .falsum] z = z ++ [true, false] := by
    simp [OracleCircuit.evalGates, OracleCircuit.Gate.eval]
  simp only [hdrGates, OracleCircuit.evalGates_append, hinp, hmid]
  simpa only [vsHdr, hz] using evalGates_negPrefix emptyOracle z n (Nat.le_of_eq hz.symm)

private theorem lookup_vsHdr_lt (z : Word) {i : Nat} (hi : i < z.length) :
    OracleCircuit.lookup (vsHdr z) i = z[i] := by
  have hi2 : i < (z ++ [true, false]).length := by simp; omega
  simp only [vsHdr, OracleCircuit.lookup, List.getElem?_append_left hi2,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem lookup_vsHdr_true (z : Word) :
    OracleCircuit.lookup (vsHdr z) z.length = true := by
  have hlt : z.length < (z ++ [true, false]).length := by simp
  simp only [vsHdr, OracleCircuit.lookup, List.getElem?_append_left hlt,
    List.getElem?_append_right (Nat.le_refl z.length), Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]

private theorem lookup_vsHdr_neg (z : Word) {i : Nat} (hi : i < z.length) :
    OracleCircuit.lookup (vsHdr z) (z.length + 2 + i) = !(z[i]) := by
  have hge : (z ++ [true, false]).length ≤ z.length + 2 + i := by simp
  have hsub : z.length + 2 + i - (z ++ [true, false]).length = i := by simp
  simp only [vsHdr, OracleCircuit.lookup, List.getElem?_append_right hge, hsub]
  rw [List.getElem?_eq_getElem (by simp [hi])]
  simp [hi]

private def wordLits (n : Nat) (w : Word) : List Nat :=
  (List.range n).map fun i => if w[i]! then i else n + 2 + i

@[simp] private theorem wordLits_length (n : Nat) (w : Word) : (wordLits n w).length = n := by
  simp [wordLits]

private theorem wordLits_lt (n : Nat) (w : Word) :
    ∀ l ∈ wordLits n w, l < 2 * n + 2 := by
  intro l hl
  rcases List.mem_map.mp hl with ⟨i, hi, rfl⟩
  have hin := List.mem_range.mp hi
  by_cases hwi : w[i]! <;> simp only [hwi, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem wordLits_all_eval {n : Nat} {z vs : Word} (hz : z.length = n)
    (hvs : ∀ k < 2 * n + 2, OracleCircuit.lookup vs k = OracleCircuit.lookup (vsHdr z) k) :
    ∀ (w : Word), w.length = n →
      (wordLits n w).all (OracleCircuit.lookup vs) = (w == z) := by
  intro w hw
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hall
    apply beq_iff_eq.mpr
    apply List.ext_getElem (by omega)
    intro i hiw hiz
    have hin : i < n := by omega
    let l := if w[i]! then i else n + 2 + i
    have hl_mem : l ∈ wordLits n w := List.mem_map.mpr ⟨i, List.mem_range.mpr hin, rfl⟩
    have hl_lt : l < 2 * n + 2 := wordLits_lt n w l hl_mem
    have hbit : OracleCircuit.lookup vs l = true := List.all_eq_true.mp hall l hl_mem
    rw [hvs l hl_lt] at hbit
    dsimp only [l] at hbit
    rw [getElem!_pos w i hiw] at hbit
    cases hwi : w[i]
    · simp only [hwi, Bool.false_eq_true, ↓reduceIte] at hbit
      rw [← hz] at hbit
      rw [lookup_vsHdr_neg z hiz, Bool.not_eq_true'] at hbit
      exact hbit.symm
    · simp only [hwi, ↓reduceIte] at hbit
      rw [lookup_vsHdr_lt z hiz] at hbit
      exact hbit.symm
  · intro heq
    obtain rfl := beq_iff_eq.mp heq
    apply List.all_eq_true.mpr
    intro l hl
    rcases List.mem_map.mp hl with ⟨i, hi, rfl⟩
    have hiw : i < w.length := by rw [hw]; exact List.mem_range.mp hi
    have hl_lt : (if w[i]! then i else n + 2 + i) < 2 * n + 2 := wordLits_lt n w _ hl
    rw [hvs _ hl_lt, getElem!_pos w i hiw]
    cases hwi : w[i]
    · simp only [hwi, Bool.false_eq_true, ↓reduceIte]
      rw [← hw, lookup_vsHdr_neg w hiw, hwi]; rfl
    · simp only [hwi, ↓reduceIte]
      rw [lookup_vsHdr_lt w hiw, hwi]

private def conjChain (base acc : Nat) : List Nat → List OracleCircuit.Gate × Nat
  | [] => ([], acc)
  | l :: rest =>
      let recRes := conjChain (base + 1) base rest
      (.conj acc l :: recRes.1, recRes.2)

@[simp] private theorem conjChain_length (base acc : Nat) (lits : List Nat) :
    (conjChain base acc lits).1.length = lits.length := by
  induction lits generalizing base acc with
  | nil => rfl
  | cons _ _ ih => simp [conjChain, ih]

private theorem conjChain_pure (base acc : Nat) (lits : List Nat) :
    ∀ g ∈ (conjChain base acc lits).1, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
  induction lits generalizing base acc with
  | nil => intro g hg; simp [conjChain] at hg
  | cons _ _ ih =>
      intro g hg us h
      simp only [conjChain, List.mem_cons] at hg
      rcases hg with rfl | hg
      · cases h
      · exact ih _ _ g hg us h

private theorem conjChain_wf (n : Nat) :
    ∀ (lits : List Nat) (base acc : Nat),
      acc < base → (∀ l ∈ lits, l < base) →
      (conjChain base acc lits).2 < base + lits.length ∧
      let cs := (conjChain base acc lits).1
      ∀ (j : Nat) (hj : j < lits.length),
        (cs[j]'(by rw [conjChain_length]; exact hj)).valid n (base + j) = true
  | [], base, acc, hacc, _ => ⟨hacc, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | l :: rest, base, acc, hacc, hlits => by
      have hl_lt : l < base := hlits l (List.mem_cons_self ..)
      have hrest_lt : ∀ r ∈ rest, r < base + 1 := fun r hr =>
        Nat.lt_succ_of_lt (hlits r (List.mem_cons_of_mem _ hr))
      obtain ⟨hout, hval⟩ := conjChain_wf n rest (base + 1) base (Nat.lt_succ_self base) hrest_lt
      have hout' : (conjChain (base + 1) base rest).2 < base + (rest.length + 1) := by
        simpa only [Nat.add_comm 1 rest.length, Nat.add_assoc] using hout
      refine ⟨hout', fun j hj => ?_⟩
      cases j with
      | zero =>
          simp only [conjChain, List.getElem_cons_zero, OracleCircuit.Gate.valid, Nat.add_zero,
            decide_eq_true_eq]
          exact ⟨hacc, hl_lt⟩
      | succ j' =>
          have hj' : j' < rest.length := by simpa using hj
          have hval' := hval j' hj'
          simpa only [conjChain, List.getElem_cons_succ, Nat.add_assoc,
            Nat.add_comm 1 j'] using hval'

private theorem conjChain_eval (A : Word → Bool) (z : Word) :
    ∀ (lits : List Nat) (base acc : Nat) (vs : Word),
      vs.length = base → (∀ l ∈ lits, l < base) →
      (OracleCircuit.evalGates A z (conjChain base acc lits).1 vs).length = base + lits.length ∧
      OracleCircuit.lookup (OracleCircuit.evalGates A z (conjChain base acc lits).1 vs)
        (conjChain base acc lits).2 =
        (OracleCircuit.lookup vs acc && lits.all (OracleCircuit.lookup vs))
  | [], base, acc, vs, hlen, _ => by simp [conjChain, OracleCircuit.evalGates, hlen]
  | l :: rest, base, acc, vs, hlen, hlits => by
      let vs1 := vs ++ [OracleCircuit.lookup vs acc && OracleCircuit.lookup vs l]
      have hlen1 : vs1.length = base + 1 := by simp [vs1, hlen]
      have hrest_lt : ∀ r ∈ rest, r < base + 1 := fun r hr =>
        Nat.lt_succ_of_lt (hlits r (List.mem_cons_of_mem _ hr))
      obtain ⟨hl_res, hev_res⟩ :=
        conjChain_eval A z rest (base + 1) base vs1 hlen1 hrest_lt
      have hlook_base : OracleCircuit.lookup vs1 base =
          (OracleCircuit.lookup vs acc && OracleCircuit.lookup vs l) := by
        simp [vs1, OracleCircuit.lookup, hlen]
      have hlook_rest : rest.all (OracleCircuit.lookup vs1) = rest.all (OracleCircuit.lookup vs) :=
        all_congr_mem rest fun r hr => by
          have hr_lt : r < vs.length := by rw [hlen]; exact hlits r (List.mem_cons_of_mem _ hr)
          simp only [vs1, OracleCircuit.lookup, List.getElem?_append_left hr_lt]
      refine ⟨?_, ?_⟩
      · simp only [conjChain, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
        simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hl_res
      · simp only [conjChain, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
        rw [hev_res, hlook_base, hlook_rest]
        simp [List.all_cons, Bool.and_assoc]

private def disjWordsGates (n base acc : Nat) : List Word → List OracleCircuit.Gate × Nat
  | [] => ([], acc)
  | w :: ws =>
      let mc := conjChain base n (wordLits n w)
      let b1 := base + mc.1.length
      let b2 := b1 + 1
      let rest := disjWordsGates n (b2 + 1) b2 ws
      (mc.1 ++ [OracleCircuit.Gate.neg mc.2, OracleCircuit.Gate.conj acc b1] ++ rest.1, rest.2)

private theorem disjWordsGates_length (n base acc : Nat) :
    ∀ ws : List Word, (disjWordsGates n base acc ws).1.length = ws.length * (n + 2)
  | [] => by simp [disjWordsGates]
  | _ :: ws => by
      simp only [disjWordsGates, List.length_append, List.length_cons, List.length_nil,
        conjChain_length, wordLits_length, disjWordsGates_length n _ _ ws]
      ring

private theorem disjWordsGates_pure (n base acc : Nat) :
    ∀ ws : List Word, ∀ g ∈ (disjWordsGates n base acc ws).1,
      ∀ us, g ≠ OracleCircuit.Gate.oracle us
  | [], g, hg => by simp [disjWordsGates] at hg
  | w :: ws, g, hg => fun us h => by
      simp only [disjWordsGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg1 | (rfl | rfl)) | hg2
      · exact conjChain_pure base n (wordLits n w) g hg1 us h
      · cases h
      · cases h
      · exact disjWordsGates_pure n _ _ ws g hg2 us h

private theorem disjWordsGates_wf (n : Nat) :
    ∀ (ws : List Word) (base acc : Nat),
      2 * n + 2 ≤ base → acc < base →
      (disjWordsGates n base acc ws).2 < base + ws.length * (n + 2) ∧
      let ds := (disjWordsGates n base acc ws).1
      ∀ (j : Nat) (hj : j < ds.length), ds[j].valid n (base + j) = true
  | [], base, acc, _, hacc =>
      ⟨by simpa [disjWordsGates] using hacc, fun j hj => by simp [disjWordsGates] at hj⟩
  | w :: ws, base, acc, hbase, hacc => by
      let mc := conjChain base n (wordLits n w)
      have hlits_lt : ∀ l ∈ wordLits n w, l < base := fun l hl =>
        Nat.lt_of_lt_of_le (wordLits_lt n w l hl) hbase
      have hn_lt : n < base := by omega
      obtain ⟨hmc_out, hmc_wf⟩ := conjChain_wf n (wordLits n w) base n hn_lt hlits_lt
      have hmc_len : mc.1.length = n := by simp [mc]
      have hmc_out' : mc.2 < base + n := by simpa only [wordLits_length] using hmc_out
      let b1 := base + mc.1.length
      let b2 := b1 + 1
      have hbase' : 2 * n + 2 ≤ b2 + 1 := by omega
      obtain ⟨hrest_out, hrest_wf⟩ :=
        disjWordsGates_wf n ws (b2 + 1) b2 hbase' (Nat.lt_succ_self b2)
      have hrest_out' : (disjWordsGates n (b2 + 1) b2 ws).2 < base + (w :: ws).length * (n + 2) := by
        have hstep : b2 + 1 + ws.length * (n + 2) = base + (w :: ws).length * (n + 2) := by
          simp only [b2, b1, hmc_len, List.length_cons, Nat.succ_mul]; omega
        omega
      refine ⟨hrest_out', fun j hj => ?_⟩
      dsimp only [disjWordsGates] at hj ⊢
      by_cases hj1 : j < n
      · have hja : j < (mc.1 ++ [OracleCircuit.Gate.neg mc.2, OracleCircuit.Gate.conj acc b1]).length := by
          simp [hmc_len]; omega
        have hjb : j < mc.1.length := by rw [hmc_len]; exact hj1
        rw [List.getElem_append_left hja, List.getElem_append_left hjb]
        exact hmc_wf j (by rw [wordLits_length]; exact hj1)
      · by_cases hj2 : j = n
        · have hja : j < (mc.1 ++ [OracleCircuit.Gate.neg mc.2, OracleCircuit.Gate.conj acc b1]).length := by
            simp [hmc_len]; omega
          rw [List.getElem_append_left hja, List.getElem_append_right (by omega)]
          simp only [hj2, hmc_len, Nat.sub_self, List.getElem_cons_zero, OracleCircuit.Gate.valid,
            decide_eq_true_eq]
          omega
        · by_cases hj3 : j = n + 1
          · have hja : j <
                (mc.1 ++ [OracleCircuit.Gate.neg mc.2, OracleCircuit.Gate.conj acc b1]).length := by
              simp [hmc_len]; omega
            rw [List.getElem_append_left hja, List.getElem_append_right (by omega)]
            simp only [hj3, hmc_len, show n + 1 - n = 1 by omega, List.getElem_cons_succ,
              List.getElem_cons_zero, OracleCircuit.Gate.valid, decide_eq_true_eq, b1]
            omega
          · have hsub_len :
                (mc.1 ++ [OracleCircuit.Gate.neg mc.2, OracleCircuit.Gate.conj acc b1]).length = n + 2 := by
              simp only [List.length_append, hmc_len, List.length_cons, List.length_nil]
            have hge : (mc.1 ++ [OracleCircuit.Gate.neg mc.2, OracleCircuit.Gate.conj acc b1]).length ≤ j := by
              rw [hsub_len]; omega
            rw [List.getElem_append_right hge]
            have hj_lt : j < n + 2 + ws.length * (n + 2) := by
              have hlen_all :
                  ((mc.1 ++ [OracleCircuit.Gate.neg mc.2, OracleCircuit.Gate.conj acc b1]) ++
                    (disjWordsGates n (b2 + 1) b2 ws).1).length = n + 2 + ws.length * (n + 2) := by
                rw [List.length_append, hsub_len, disjWordsGates_length]
              dsimp only [mc, b1, b2] at hlen_all
              exact hlen_all ▸ hj
            have hj_rest :
                j - (mc.1 ++ [OracleCircuit.Gate.neg mc.2, OracleCircuit.Gate.conj acc b1]).length <
                (disjWordsGates n (b2 + 1) b2 ws).1.length := by
              rw [hsub_len, disjWordsGates_length]; omega
            have hvalid := hrest_wf
              (j - (mc.1 ++ [OracleCircuit.Gate.neg mc.2, OracleCircuit.Gate.conj acc b1]).length) hj_rest
            have heq_idx :
                b2 + 1 + (j - (mc.1 ++ [OracleCircuit.Gate.neg mc.2, OracleCircuit.Gate.conj acc b1]).length) =
                  base + j := by
              rw [hsub_len]; dsimp only [b2, b1]; rw [hmc_len]; omega
            rw [heq_idx] at hvalid
            exact hvalid

private theorem disjWordsGates_eval (n : Nat) {z : Word} (hz : z.length = n) :
    ∀ (ws : List Word) (base acc : Nat) (vs : Word),
      2 * n + 2 ≤ base → acc < base → vs.length = base →
      (∀ k < 2 * n + 2, OracleCircuit.lookup vs k = OracleCircuit.lookup (vsHdr z) k) →
      (∀ w ∈ ws, w.length = n) →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (disjWordsGates n base acc ws).1 vs)
        (disjWordsGates n base acc ws).2 =
        (OracleCircuit.lookup vs acc && !(ws.any (fun w => w == z)))
  | [], _, _, _, _, _, _, _, _ => by simp [disjWordsGates, OracleCircuit.evalGates]
  | w :: ws, base, acc, vs, hbase, hacc, hlen, hhdr, hws => by
      let mc := conjChain base n (wordLits n w)
      have hlits_lt : ∀ l ∈ wordLits n w, l < base := fun l hl =>
        Nat.lt_of_lt_of_le (wordLits_lt n w l hl) hbase
      obtain ⟨hvs1_len, hev_mc⟩ :=
        conjChain_eval emptyOracle z (wordLits n w) base n vs hlen hlits_lt
      let vs1 := OracleCircuit.evalGates emptyOracle z mc.1 vs
      have hvs1_hdr : ∀ k < 2 * n + 2,
          OracleCircuit.lookup vs1 k = OracleCircuit.lookup (vsHdr z) k := fun k hk => by
        rw [lookup_evalGates_prefix emptyOracle z mc.1 vs k (by omega), hhdr k hk]
      have hw_len : w.length = n := hws w (List.mem_cons_self ..)
      have hn_vs : OracleCircuit.lookup vs n = true := by
        rw [hhdr n (by omega), ← hz, lookup_vsHdr_true z]
      have hmc_eq : OracleCircuit.lookup vs1 mc.2 = (w == z) := by
        rw [hev_mc, hn_vs, Bool.true_and, wordLits_all_eval hz hhdr w hw_len]
      let b1 := base + mc.1.length
      let b2 := b1 + 1
      let vs2 := vs1 ++ [!(OracleCircuit.lookup vs1 mc.2)]
      let vs3 := vs2 ++ [OracleCircuit.lookup vs2 acc && OracleCircuit.lookup vs2 b1]
      have hvs1_len' : vs1.length = b1 := by
        dsimp only [vs1, b1]; rw [hvs1_len, conjChain_length]
      have hvs2_len : vs2.length = b2 := by simp [vs2, b2, hvs1_len']
      have hvs3_len : vs3.length = b2 + 1 := by simp [vs3, hvs2_len]
      have hlook_b1 : OracleCircuit.lookup vs2 b1 = !(w == z) := by
        dsimp only [vs2, OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega), hvs1_len', Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        exact congrArg Bool.not hmc_eq
      have hlook_acc : OracleCircuit.lookup vs2 acc = OracleCircuit.lookup vs acc := by
        have h1 : OracleCircuit.lookup vs2 acc = OracleCircuit.lookup vs1 acc := by
          simp [vs2, OracleCircuit.lookup, List.getElem?_append_left (by omega : acc < vs1.length)]
        exact h1.trans (lookup_evalGates_prefix emptyOracle z mc.1 vs acc (by omega))
      have hlook_b2 : OracleCircuit.lookup vs3 b2 = (OracleCircuit.lookup vs acc && !(w == z)) := by
        dsimp only [vs3, OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega), hvs2_len, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        change (OracleCircuit.lookup vs2 acc && OracleCircuit.lookup vs2 b1) = _
        rw [hlook_acc, hlook_b1]; rfl
      have hvs3_hdr : ∀ k < 2 * n + 2,
          OracleCircuit.lookup vs3 k = OracleCircuit.lookup (vsHdr z) k := fun k hk => by
        have hk2 : k < vs2.length := by omega
        have hk1 : k < vs1.length := by omega
        have e3 : OracleCircuit.lookup vs3 k = OracleCircuit.lookup vs2 k := by
          simp [vs3, OracleCircuit.lookup, List.getElem?_append_left hk2]
        have e2 : OracleCircuit.lookup vs2 k = OracleCircuit.lookup vs1 k := by
          simp [vs2, OracleCircuit.lookup, List.getElem?_append_left hk1]
        exact e3.trans (e2.trans (hvs1_hdr k hk))
      have ih := disjWordsGates_eval n hz ws (b2 + 1) b2 vs3 (by omega) (Nat.lt_succ_self b2)
        hvs3_len hvs3_hdr (fun u hu => hws u (List.mem_cons_of_mem _ hu))
      simp only [disjWordsGates, OracleCircuit.evalGates_append]
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z
        (disjWordsGates n (b2 + 1) b2 ws).1 vs3) (disjWordsGates n (b2 + 1) b2 ws).2 = _
      rw [ih, hlook_b2, List.any_cons, Bool.not_or, Bool.and_assoc]

private def sparseSliceCircuit (n : Nat) (W : List Word) : OracleCircuit.Circuit :=
  let hdr := hdrGates n
  let body := disjWordsGates n hdr.length n W
  ⟨n, (hdr ++ body.1) ++ [OracleCircuit.Gate.neg body.2], hdr.length + body.1.length⟩

private theorem sparseSliceCircuit_gates_length (n : Nat) (W : List Word) :
    (sparseSliceCircuit n W).gates.length = 2 * n + 2 + W.length * (n + 2) + 1 := by
  simp only [sparseSliceCircuit, List.length_append, List.length_cons, List.length_nil,
    hdrGates_length, disjWordsGates_length]

private theorem sparseSliceCircuit_pure (n : Nat) (W : List Word) :
    ∀ g ∈ (sparseSliceCircuit n W).gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
  intro g hg us h
  simp only [sparseSliceCircuit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (hg_hdr | hg_body) | rfl
  · exact hdrGates_pure n g hg_hdr us h
  · exact disjWordsGates_pure n (hdrGates n).length n W g hg_body us h
  · cases h

private theorem sparseSliceCircuit_wf (n : Nat) (W : List Word) :
    (sparseSliceCircuit n W).WellFormed := by
  let hdr := hdrGates n
  let body := disjWordsGates n hdr.length n W
  obtain ⟨hbody_out, hbody_wf⟩ :=
    disjWordsGates_wf n W hdr.length n (by simp [hdr]) (by simp [hdr]; omega)
  have hbody_len : body.1.length = W.length * (n + 2) := disjWordsGates_length n hdr.length n W
  have hcat_len : (hdr ++ body.1).length = hdr.length + body.1.length := List.length_append
  have hbody_out' : body.2 < hdr.length + body.1.length := by
    simpa only [hbody_len] using hbody_out
  constructor
  · simp [sparseSliceCircuit]
  · intro ⟨i, hi⟩
    let lhs := (hdr ++ body.1) ++ [OracleCircuit.Gate.neg body.2]
    have hi' : i < hdr.length + body.1.length + 1 := by
      simpa only [sparseSliceCircuit, List.length_append, List.length_cons, List.length_nil] using hi
    have hi_lhs : i < lhs.length := by
      dsimp only [lhs]; rw [List.length_append, hcat_len]; exact hi'
    change (lhs[i]'hi_lhs).valid n i = true
    simp only [lhs, List.getElem_append, hcat_len, List.length_append]
    split_ifs with h12 h1
    · exact hdrGates_valid n i h1
    · have hbd_len : i - hdr.length < (disjWordsGates n hdr.length n W).1.length := by
        change i - hdr.length < body.1.length; omega
      have hvalid := hbody_wf (i - hdr.length) hbd_len
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_lt h1)] using hvalid
    · have hieq : i = hdr.length + body.1.length := by omega
      simp only [hieq, Nat.sub_self, List.getElem_cons_zero,
        OracleCircuit.Gate.valid, decide_eq_true_eq]
      exact hbody_out'

private theorem sparseSliceCircuit_eval (n : Nat) (W : List Word)
    (hW : ∀ w ∈ W, w.length = n) (z : Word) (hz : z.length = n) :
    evalPure (sparseSliceCircuit n W) z = W.any (fun w => w == z) := by
  let hdr := hdrGates n
  let body := disjWordsGates n hdr.length n W
  have hev_hdr : OracleCircuit.evalGates emptyOracle z hdr [] = vsHdr z := evalGates_hdrGates n z hz
  let vsBody := OracleCircuit.evalGates emptyOracle z body.1 (vsHdr z)
  have hvsBody_len : vsBody.length = hdr.length + body.1.length := by
    dsimp only [vsBody]; rw [evalGates_length, vsHdr_length, hz, hdrGates_length]
  have hev_body : OracleCircuit.lookup vsBody body.2 = !(W.any (fun w => w == z)) := by
    have hlook := disjWordsGates_eval n hz W hdr.length n (vsHdr z)
      (by simp [hdr]) (by simp [hdr]; omega) (by rw [vsHdr_length, hz, hdrGates_length])
      (fun _ _ => rfl) hW
    have htrue : OracleCircuit.lookup (vsHdr z) n = true := by rw [← hz]; exact lookup_vsHdr_true z
    simpa only [vsBody, body, htrue, Bool.true_and] using hlook
  have hev_all : OracleCircuit.evalGates emptyOracle z (sparseSliceCircuit n W).gates [] =
      vsBody ++ [!(OracleCircuit.lookup vsBody body.2)] := by
    simp only [sparseSliceCircuit, OracleCircuit.evalGates_append]
    change OracleCircuit.evalGates emptyOracle z [OracleCircuit.Gate.neg body.2]
      (OracleCircuit.evalGates emptyOracle z body.1
        (OracleCircuit.evalGates emptyOracle z hdr [])) = _
    rw [hev_hdr]
    simp [OracleCircuit.evalGates, OracleCircuit.Gate.eval, vsBody]
  simp only [evalPure, OracleCircuit.evaluate, hev_all]
  change OracleCircuit.lookup (vsBody ++ [!(OracleCircuit.lookup vsBody body.2)])
    (hdr.length + body.1.length) = _
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_right hvsBody_len.le, hvsBody_len, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  change (!(OracleCircuit.lookup vsBody body.2)) = _
  rw [hev_body, Bool.not_not]

/-- **Sparse Languages Lie Constructively in `P/poly` (`isSparse_implies_pureCircuit_hasBitSize`):**
given any `SparseWitness S cs ks`, every input slice `n` has an explicitly constructed,
well-formed, oracle-free (`emptyOracle`) `OracleCircuit.Circuit` of polynomial encoded bit-length
`≤ 8 * (2 * cs + 4) ^ 2 * (n + 1) ^ (2 * (ks + 1))` computing `S` on `{0,1}^n`. -/
theorem isSparse_implies_pureCircuit_hasBitSize {S : Word → Bool} {cs ks : Nat}
    (hS : SparseWitness S cs ks) :
    ∀ n : Nat, ∃ C : OracleCircuit.Circuit,
      (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
      (OracleCircuit.encode C).length ≤ 8 * (2 * cs + 4) ^ 2 * (n + 1) ^ (2 * (ks + 1)) ∧
      ComputesSlice C S n := by
  intro n
  let W : List Word := (wordsOfLen n).filter S
  have hW_len_word : ∀ w ∈ W, w.length = n := fun w hw =>
    (mem_wordsOfLen_iff n w).mp (List.mem_filter.mp hw).1
  have hW_bound : W.length ≤ cs * (n + 1) ^ ks :=
    sparseWitness_nodup_length_le hS ((wordsOfLen_nodup n).filter S) fun w hw => by
      rw [List.mem_filter] at hw
      exact ⟨by rw [(mem_wordsOfLen_iff n w).mp hw.1], hw.2⟩
  let C := sparseSliceCircuit n W
  have hwfC : C.WellFormed := sparseSliceCircuit_wf n W
  have hpureC := sparseSliceCircuit_pure n W
  have henc_le := encode_pure_length_le C hwfC rfl hpureC
  have h1_pow : 1 ≤ (n + 1) ^ ks := Nat.one_le_pow ks (n + 1) (Nat.succ_pos n)
  have hhead : 3 * n + 4 ≤ 4 * (n + 1) ^ (ks + 1) := by
    calc 3 * n + 4 ≤ 4 * (n + 1) := by omega
      _ = 4 * (n + 1) * 1 := by ring
      _ ≤ 4 * (n + 1) * (n + 1) ^ ks := Nat.mul_le_mul_left _ h1_pow
      _ = 4 * (n + 1) ^ (ks + 1) := by rw [Nat.pow_succ']; ring
  have htail : W.length * (n + 2) ≤ 2 * cs * (n + 1) ^ (ks + 1) := by
    calc W.length * (n + 2) ≤ (cs * (n + 1) ^ ks) * (2 * (n + 1)) :=
          Nat.mul_le_mul hW_bound (by omega)
      _ = 2 * cs * ((n + 1) * (n + 1) ^ ks) := by ring
      _ = 2 * cs * (n + 1) ^ (ks + 1) := by rw [← Nat.pow_succ']
  have hN_le : n + C.gates.length + 1 ≤ (2 * cs + 4) * (n + 1) ^ (ks + 1) := by
    rw [sparseSliceCircuit_gates_length]
    calc n + (2 * n + 2 + W.length * (n + 2) + 1) + 1
        = (3 * n + 4) + W.length * (n + 2) := by omega
      _ ≤ 4 * (n + 1) ^ (ks + 1) + 2 * cs * (n + 1) ^ (ks + 1) := Nat.add_le_add hhead htail
      _ = (2 * cs + 4) * (n + 1) ^ (ks + 1) := by ring
  have henc_poly : (OracleCircuit.encode C).length ≤
      8 * (2 * cs + 4) ^ 2 * (n + 1) ^ (2 * (ks + 1)) := by
    calc (OracleCircuit.encode C).length ≤ 8 * (n + C.gates.length + 1) ^ 2 := henc_le
      _ ≤ 8 * ((2 * cs + 4) * (n + 1) ^ (ks + 1)) ^ 2 :=
          Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hN_le 2)
      _ = 8 * (2 * cs + 4) ^ 2 * (n + 1) ^ (2 * (ks + 1)) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, show (ks + 1) * 2 = 2 * (ks + 1) by omega]; ring
  refine ⟨C, hpureC, henc_poly, hwfC, rfl, fun z hz => ?_⟩
  rw [sparseSliceCircuit_eval n W hW_len_word z hz]
  cases hSz : S z
  · apply Bool.eq_false_iff.mpr
    rw [ne_eq, List.any_eq_true]
    rintro ⟨w, hw, heq⟩
    have hSw : S w = true := (List.mem_filter.mp hw).2
    have hweq : w = z := beq_iff_eq.mp heq
    rw [hweq, hSz] at hSw
    cases hSw
  · rw [List.any_eq_true]
    exact ⟨z, List.mem_filter.mpr ⟨(mem_wordsOfLen_iff n z).mpr hz, hSz⟩, beq_self_eq_true z⟩

/-- Every sparse binary language `S` lies in pure `ConstructiveKarpLipton.InPPoly`. -/
theorem isSparse_implies_inPPoly {S : Word → Bool} (hS : IsSparse S) : InPPoly S := by
  rcases hS with ⟨cs, ks, hW⟩
  refine ⟨8 * (2 * cs + 4) ^ 2, 2 * (ks + 1), fun n => ?_⟩
  obtain ⟨C, _, hlen, hslice⟩ := isSparse_implies_pureCircuit_hasBitSize hW n
  exact ⟨C, hlen, hslice⟩

/-- Every tally binary language `T` lies in pure `ConstructiveKarpLipton.InPPoly`. -/
theorem isTally_implies_inPPoly {T : Word → Bool} (hT : IsTally T) : InPPoly T :=
  isSparse_implies_inPPoly (isTally_implies_isSparse hT)

/-! ## Section 2: Ogiwara–Watanabe (1991) Bounded Truth-Table `P = NP` Tier -/

/-- **Ogiwara–Watanabe Collapse Tier (`ow91_btt_collapse_pack`):**
unifies the constructive `owSatSolver` collapse (`BTTReduces k satWord S ⇒ satWord ∈ P`),
the arbitrary-`NP` collapse `BTTReduces k satWord S ⇒ P = NP`, the quantifier-free bounded
truth-table theorem (`BoundedTTReduces satWord S ⇒ P = NP`), and reduction from any `NP`-hard
language `H`. -/
theorem ow91_btt_collapse_pack :
    (type_of% @ogiwara_watanabe_ktt_sparse_implies_inP_satWord) ∧
    (type_of% @ogiwara_watanabe_ktt_sparse_implies_p_eq_np) ∧
    (type_of% @ogiwara_watanabe_btt_sparse_implies_p_eq_np) ∧
    (type_of% @ogiwara_watanabe_np_hard_btt_sparse_implies_p_eq_np) :=
  ⟨@ogiwara_watanabe_ktt_sparse_implies_inP_satWord,
   @ogiwara_watanabe_ktt_sparse_implies_p_eq_np,
   @ogiwara_watanabe_btt_sparse_implies_p_eq_np,
   @ogiwara_watanabe_np_hard_btt_sparse_implies_p_eq_np⟩

/-! ## Section 3: Classical Sparse-Set Collapse Corollaries & Bounds Tier -/

/-- **Classical Sparse Collapse Corollaries (`classical_sparse_btt_corollaries`):**
collects Mahaney (1982) for many-one and tally sets, Fortune (1979) for co-`NP` sparse hard sets,
bounded disjunctive (`≤^p_{k-dtt}`) and conjunctive (`≤^p_{k-ctt}`) sparse collapses, the
contrapositive separation assuming `satWord ∉ InP`, and the explicit fixed-`k` polynomial vs.
`k`-exponential frontier bounds (`owBound_le_poly`, `owBound_ge_factorial_exp`). -/
theorem classical_sparse_btt_corollaries :
    (type_of% @mahaney_manyOne_sparse_implies_p_eq_np) ∧
    (type_of% @fortune_coManyOne_sparse_implies_p_eq_np) ∧
    (type_of% @mahaney_tally_implies_p_eq_np) ∧
    (type_of% @disjunctive_btt_sparse_implies_p_eq_np) ∧
    (type_of% @conjunctive_btt_sparse_implies_p_eq_np) ∧
    (type_of% p_ne_np_implies_no_btt_sparse_for_sat) ∧
    (type_of% owBound_le_poly) ∧
    (type_of% owBound_ge_factorial_exp) :=
  ⟨@mahaney_manyOne_sparse_implies_p_eq_np,
   @fortune_coManyOne_sparse_implies_p_eq_np,
   @mahaney_tally_implies_p_eq_np,
   @disjunctive_btt_sparse_implies_p_eq_np,
   @conjunctive_btt_sparse_implies_p_eq_np,
   p_ne_np_implies_no_btt_sparse_for_sat,
   owBound_le_poly,
   owBound_ge_factorial_exp⟩

/-! ## Section 4: Karp–Lipton, Cook–Krajíček (2007), and GST Self-Reduction Contrast -/

/-- Under a `k`-truth-table reduction from `SATCertificate.satWord` to a sparse set `S`, every
`InNP` language collapses not just to `P` (`ogiwara_watanabe_ktt_sparse_implies_p_eq_np`)
but also constructively into pure `InPPoly` via `inP_implies_inPPoly`. -/
theorem ktt_sparse_implies_inPPoly_all_np {k : Nat} {S : Word → Bool}
    (hS : IsSparse S) (hred : BTTReduces k SATCertificate.satWord S) :
    ∀ L : Word → Bool, InNP L → InPPoly L :=
  fun L hNP => inP_implies_inPPoly ((satInP_iff_inP L).mpr
    (ogiwara_watanabe_ktt_sparse_implies_p_eq_np hS hred L hNP))

/-- Combining `UniformSATRefuter.not_inP_satWord_iff_gst_refuter` with Ogiwara–Watanabe (1991):
if every packed polynomial-time decider `w` has a counterexample in `gstRefuterCandidates w m`,
then no sparse language `S` can receive a bounded truth-table reduction from `satWord`. -/
theorem gst_refuter_implies_no_btt_sparse_for_sat
    (hRef : ∀ w : Nat, ∃ m : Nat, ∃ y ∈ UniformSATRefuter.gstRefuterCandidates w m,
      CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) :
    ∀ S : Word → Bool, IsSparse S → ¬BoundedTTReduces SATCertificate.satWord S := by
  have hnot : ¬SATCertificate.InP SATCertificate.satWord :=
    not_inP_satWord_iff_gst_refuter.mpr hRef
  exact p_ne_np_implies_no_btt_sparse_for_sat fun h =>
    hnot ((satInP_iff_inP SATCertificate.satWord).mpr h)

/-- **Karp–Lipton vs. Ogiwara–Watanabe Contrast (`karp_lipton_vs_ow91_sparse_contrast`):**
contrasts non-uniform sparse advice (`isSparse_implies_inPPoly`, `isTally_implies_inPPoly`,
`constructive_karp_lipton_word_packet`, and `cook_krajicek_2007_grand_atlas`) against uniform
`≤^p_{btt}` `P = NP` collapse (`ktt_sparse_implies_inPPoly_all_np`) and `UniformSATRefuter`
(`gst_self_reduction_refuter`, `gst_refuter_implies_no_btt_sparse_for_sat`). -/
theorem karp_lipton_vs_ow91_sparse_contrast :
    (type_of% @isSparse_implies_pureCircuit_hasBitSize) ∧
    (type_of% @isSparse_implies_inPPoly) ∧
    (type_of% @isTally_implies_inPPoly) ∧
    (type_of% @ktt_sparse_implies_inPPoly_all_np) ∧
    (type_of% @constructive_karp_lipton_word_packet) ∧
    (type_of% cook_krajicek_2007_grand_atlas) ∧
    (type_of% @gst_self_reduction_refuter) ∧
    (type_of% not_inP_satWord_iff_gst_refuter) ∧
    (type_of% not_inP_iff_uniform_self_reduction_refuter) ∧
    (type_of% gst_refuter_implies_no_btt_sparse_for_sat) :=
  ⟨@isSparse_implies_pureCircuit_hasBitSize,
   @isSparse_implies_inPPoly,
   @isTally_implies_inPPoly,
   @ktt_sparse_implies_inPPoly_all_np,
   @constructive_karp_lipton_word_packet,
   cook_krajicek_2007_grand_atlas,
   @gst_self_reduction_refuter,
   not_inP_satWord_iff_gst_refuter,
   not_inP_iff_uniform_self_reduction_refuter,
   gst_refuter_implies_no_btt_sparse_for_sat⟩

/-! ## Section 5: Grand Ogiwara–Watanabe (1991) Bounded Truth-Table Sparse Atlas -/

/-- **Grand Bounded Truth-Table Sparse-Set Atlas (`bounded_truth_table_sparse_ow91_atlas`):**
assembles the core `leftSatWord` `NP`-membership and Cook–Levin transfer foundations, tree-pruning
specifications, full Ogiwara–Watanabe (1991) `P = NP` collapse pack, Mahaney/Fortune/disjunctive/
conjunctive corollaries and frontier bounds, and the Karp–Lipton / Cook–Krajíček / GST contrast. -/
theorem bounded_truth_table_sparse_ow91_atlas :
    (type_of% inBM_NP_leftSatWord) ∧
    (type_of% @leftSatWord_bttReduces_of_satWord) ∧
    (type_of% @owPruneToBound_spec) ∧
    (type_of% @owPruneIntervals_spec) ∧
    (type_of% ow91_btt_collapse_pack) ∧
    (type_of% classical_sparse_btt_corollaries) ∧
    (type_of% karp_lipton_vs_ow91_sparse_contrast) :=
  ⟨inBM_NP_leftSatWord,
   @leftSatWord_bttReduces_of_satWord,
   @owPruneToBound_spec,
   @owPruneIntervals_spec,
   ow91_btt_collapse_pack,
   classical_sparse_btt_corollaries,
   karp_lipton_vs_ow91_sparse_contrast⟩

end PNP.BoundedTruthTableSparseOW91Atlas
