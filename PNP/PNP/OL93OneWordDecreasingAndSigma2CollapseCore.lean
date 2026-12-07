/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.OL93CountingClassesAndSelfReducibleCore
import PNP.OL93MonotoneErrorPruningAndCollapseCore
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Ogiwara–Lozano (1993): Tree Pruning, `1-wd` Conjunctive Collapse, and `Σ_2^P` Engines

This module builds the three core collapse engines supporting the counting-class sparse-hardness
theorems of Mitsunori Ogiwara and Antoni Lozano, *"On sparse hard sets for counting classes"*,
*Theoretical Computer Science* **112**(2):255–275 (1993), `doi:10.1016/0304-3975(93)90020-t`:

1. **Monotone Prefix-Tree Search (`ol93_monotone_tree_search`):** Iterates `ol93_monotone_btt_prune`
   level by level down a binary prefix tree, yielding:
   - `ol93_np_btt_sparse_implies_eq_P` (`NP ≤_{k-tt}^p SPARSE ⇒ NP = P` for every `k : Nat`),
   - `ol93_np_eq_P_implies_sigma2_eq_P` (`NP = P ⇒ Σ_2^P = P`), and
   - `ol93_modp_btt_sparse_poly_enum` (`FP^{Mod_p P}` polynomial-time candidate enumeration under
     `Mod_p P ≤_{k-tt}^p SPARSE` for every prime `p` and every `k : Nat`).
2. **One-Word-Decreasing (`1-wd`) Conjunctive Collapse (`ol93_modp_ctt_sparse_implies_eq_P`):**
   Uses `msbBinarySearch` on `uptoCount V x m w % p` to discover new elements of the sparse oracle
   `S` on every failed transition without tracking negative queries, proving `Mod_p P ≤_c^p SPARSE
   ⇒ Mod_p P = P` (and hence `Mod_p P ≤_m^p SPARSE ⇒ Mod_p P = P`) unconditionally for every prime
   `p` with no `NP`-hardness assumption.
3. **Downward Self-Reducible `Σ_2^P` Verification Engines (`ol93_pspace_btt_sparse_in_sigma2`,
   `ol93_pp_btt_sparse_in_sigma2`, `ol93_ceqp_btt_sparse_in_sigma2`,
   `ol93_modk_btt_sparse_in_sigma2`):** Guess the polynomial-size slice `S^{≤ Q}` of the sparse
   oracle and universally verify the exact downward self-reduction recurrences across all tree
   nodes, yielding `PSPACE`, `PP`, `C=P`, and `Mod_k P` membership in `Σ_2^P` for every `k : Nat`.
-/

namespace PNP.OL93OneWordDecreasingAndSigma2CollapseCore

open PNP.HeytingRefutationLattice hiding encodeWordList
open PNP.HeytingFPBinaryBridge
open PNP.OL93CountingClassesAndSelfReducibleCore
open PNP.OL93MonotoneErrorPruningAndCollapseCore

/-! ## Section 1: Monotone Tree Search, `NP` Collapse, `Σ_2^P` Collapse, and `Mod_p P` Enumeration -/

/-- Expand every word `u` in an encoded word list into its two one-bit extensions `u ++ [false]`
and `u ++ [true]`, preserving lexicographic order. -/
def expandWordList (zs : Word) : Word :=
  encodeWordList ((decodeWordList zs).flatMap (fun u => [u ++ [false], u ++ [true]]))

/-- Decoding `expandWordList zs` yields `[u ++ [false], u ++ [true]]` for each `u ∈ decodeWordList zs`. -/
theorem decodeWordList_expandWordList (zs : Word) :
    decodeWordList (expandWordList zs) =
      (decodeWordList zs).flatMap (fun u => [u ++ [false], u ++ [true]]) := by
  unfold expandWordList
  exact decodeWordList_encodeWordList _

/-- Length of the decoded expanded list is twice the input list length. -/
theorem decodeWordList_expandWordList_length (zs : Word) :
    (decodeWordList (expandWordList zs)).length = 2 * (decodeWordList zs).length := by
  rw [decodeWordList_expandWordList]
  induction decodeWordList zs with
  | nil => simp
  | cons u us ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Every bit-extension `u ++ [b]` of a member `u ∈ decodeWordList zs` belongs to
`decodeWordList (expandWordList zs)`. -/
theorem mem_decodeWordList_expandWordList {u zs : Word} (hu : u ∈ decodeWordList zs) (b : Bool) :
    u ++ [b] ∈ decodeWordList (expandWordList zs) := by
  rw [decodeWordList_expandWordList, List.mem_flatMap]
  refine ⟨u, hu, ?_⟩
  cases b <;> simp

/-- Lexicographic order extends strictly under one-bit suffix extensions. -/
theorem lexLtWord_append_bit_of_lt {u v : Word} (hlen : u.length = v.length)
    (hlt : lexLtWord u v = true) (b₁ b₂ : Bool) :
    lexLtWord (u ++ [b₁]) (v ++ [b₂]) = true := by
  rw [lexLtWord_iff_natOfWord_lt (by simp [hlen])]
  rw [lexLtWord_iff_natOfWord_lt hlen] at hlt
  rw [natOfWord_append, natOfWord_append]
  have hb₁ : natOfWord [b₁] < 2 := by cases b₁ <;> decide
  have hb₂ : natOfWord [b₂] < 2 := by cases b₂ <;> decide
  simp only [List.length_singleton, Nat.pow_one]
  omega

/-- For equal words `u`, `u ++ [false]` is strictly smaller than `u ++ [true]`. -/
theorem lexLtWord_append_false_true (u : Word) :
    lexLtWord (u ++ [false]) (u ++ [true]) = true := by
  rw [lexLtWord_iff_natOfWord_lt (by simp)]
  rw [natOfWord_append, natOfWord_append]
  have hf : natOfWord [false] = 0 := by decide
  have ht : natOfWord [true] = 1 := by decide
  simp only [List.length_singleton, Nat.pow_one, hf, ht]
  omega

/-- Expanding an equal-length strictly `lexLtWord`-sorted list preserves strict `lexLtWord` order. -/
theorem expandWordList_pairwise_lexLt {cs : List Word} {d : Nat}
    (hlen : ∀ u ∈ cs, u.length = d)
    (hsort : cs.Pairwise (fun u v => lexLtWord u v = true)) :
    (decodeWordList (expandWordList (encodeWordList cs))).Pairwise
      (fun u v => lexLtWord u v = true) := by
  rw [decodeWordList_expandWordList, decodeWordList_encodeWordList]
  induction cs with
  | nil => simp
  | cons u us ih =>
      simp only [List.pairwise_cons] at hsort
      have hu : u.length = d := hlen u (by simp)
      have hus : ∀ v ∈ us, v.length = d := fun v hv => hlen v (by simp [hv])
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.pairwise_cons]
      refine ⟨?_, ?_, ih hus hsort.2⟩
      · intro w hw
        simp only [List.mem_cons, List.mem_flatMap] at hw
        rcases hw with rfl | ⟨v, hv, hwv⟩
        · exact lexLtWord_append_false_true u
        · have hvlen : v.length = d := hus v hv
          have hlt : lexLtWord u v = true := hsort.1 v hv
          simp only [List.not_mem_nil, or_false] at hwv
          rcases hwv with rfl | rfl
          · exact lexLtWord_append_bit_of_lt (by omega) hlt false false
          · exact lexLtWord_append_bit_of_lt (by omega) hlt false true
      · intro w hw
        rw [List.mem_flatMap] at hw
        rcases hw with ⟨v, hv, hwv⟩
        have hvlen : v.length = d := hus v hv
        have hlt : lexLtWord u v = true := hsort.1 v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwv
        rcases hwv with rfl | rfl
        · exact lexLtWord_append_bit_of_lt (by omega) hlt true false
        · exact lexLtWord_append_bit_of_lt (by omega) hlt true true

/-- Single-step helper for `core_expandWordList`: pops one element `u` from the remaining list
and pushes `u ++ [true]` then `u ++ [false]` onto the reversed accumulator. -/
private def expandStep (_b : Bool) (acc _x : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if isPairWord rem then
    let u := fstWord rem
    let out1 := pairWord (u ++ [false]) out
    let out2 := pairWord (u ++ [true]) out1
    pairWord (sndWord rem) out2
  else
    acc

/-- `expandWordList` is computable in `CorePolyTimeFn`. -/
theorem core_expandWordList : CorePolyTimeFn expandWordList := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hu := core_fst_of hrem
  have htail := core_snd_of hrem
  have hout1 := core_pair (core_append hu (core_const [false])) hout
  have hout2 := core_pair (core_append hu (core_const [true])) hout1
  have hisP : CorePolyTimeFn (fun p => [isPairWord (fstWord (fstWord (sndWord p)))]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hrem
  have hstep : CorePolyTimeFn (fun p =>
      expandStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hisP (core_pair htail hout2) hacc).of_eq fun _ => rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun zs acc => ∃ rem out : Word, acc = pairWord rem out ∧
      rem.length ≤ zs.length ∧
      out.length ≤ 18 * (zs.length - rem.length))
    40 1
    (fun zs => ⟨zs, [], rfl, Nat.le_refl _, by simp⟩)
    (fun zs _ acc ⟨rem, out, hacc_eq, hrem_le, hout_le⟩ => by
      subst hacc_eq
      have hlen_bound : (pairWord rem out).length ≤ 40 * (zs.length + 1) ^ 1 := by
        rw [pairWord_length]; simp only [Nat.pow_one]; omega
      refine ⟨hlen_bound, ?_⟩
      cases hup : unpairWord rem with
      | none =>
          have hnp : isPairWord rem = false := by
            rw [Bool.eq_false_iff]; intro hb
            obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb
            simp [hup] at hxy
          exact ⟨rem, out, by simp [expandStep, fstWord_pairWord, hnp], hrem_le, hout_le⟩
      | some pr =>
          rcases pr with ⟨w, rest⟩
          have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
          have hfst : fstWord rem = w := by simp [fstWord, hup]
          have hsnd : sndWord rem = rest := by simp [sndWord, hup]
          have hrem_eq : rem = pairWord w rest := by
            have h1 : pairWord (fstWord rem) (sndWord rem) = rem := by
              simpa only [isPairWord, beq_iff_eq] using hp
            rw [hfst, hsnd] at h1; exact h1.symm
          have hlen_rem : rem.length = 2 * w.length + 1 + rest.length := by
            rw [hrem_eq, pairWord_length]; omega
          refine ⟨rest, pairWord (w ++ [true]) (pairWord (w ++ [false]) out), ?_,
            by omega, ?_⟩
          · simp only [expandStep, fstWord_pairWord, sndWord_pairWord, hp, ↓reduceIte, hfst, hsnd]
          · rw [pairWord_length, pairWord_length]
            simp only [List.length_append, List.length_singleton]
            omega)
  have hrev := core_revWordList (core_snd_of hloop)
  have hfold : ∀ (bs : Word) (zs rem : Word) (accL : List Word),
      sndWord (bs.foldl (fun acc b => expandStep b acc zs) (pairWord rem (encodeWordList accL))) =
        encodeWordList (((decodeWordListAux bs.length rem).flatMap
          (fun u => [u ++ [false], u ++ [true]])).reverse ++ accL) := by
    intro bs zs
    induction bs with
    | nil =>
        intro rem accL
        simp [decodeWordListAux]
    | cons b bs ih =>
        intro rem accL
        simp only [List.foldl_cons, List.length_cons, decodeWordListAux]
        cases hup : unpairWord rem with
        | none =>
            have hnp : isPairWord rem = false := by
              rw [Bool.eq_false_iff]; intro hb
              obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb
              simp [hup] at hxy
            have hstep_eq : expandStep b (pairWord rem (encodeWordList accL)) zs =
                pairWord rem (encodeWordList accL) := by
              simp only [expandStep, fstWord_pairWord, hnp, Bool.false_eq_true, ↓reduceIte]
            rw [hstep_eq, ih]
            have hnil : decodeWordListAux bs.length rem = [] := by
              cases bs with
              | nil => rfl
              | cons _ _ => simp [decodeWordListAux, hup]
            simp [hnil]
        | some pr =>
            rcases pr with ⟨w, rest⟩
            have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
            have hfst : fstWord rem = w := by simp [fstWord, hup]
            have hsnd : sndWord rem = rest := by simp [sndWord, hup]
            have hstep_eq : expandStep b (pairWord rem (encodeWordList accL)) zs =
                pairWord rest (encodeWordList ((w ++ [true]) :: (w ++ [false]) :: accL)) := by
              simp only [expandStep, fstWord_pairWord, sndWord_pairWord, hp, ↓reduceIte,
                hfst, hsnd, encodeWordList]
            rw [hstep_eq, ih]
            simp only [List.flatMap_cons, List.reverse_cons,
              List.nil_append, List.append_assoc, List.cons_append]
  refine hrev.of_eq fun zs => ?_
  have hspec := hfold zs zs zs []
  simp only [encodeWordList, List.append_nil] at hspec
  change encodeWordList (decodeWordList (sndWord (zs.foldl
    (fun acc b => expandStep b acc zs) (pairWord zs [])))).reverse = expandWordList zs
  rw [hspec, decodeWordList_encodeWordList, List.reverse_reverse]
  rfl

/-- Canonicalize an encoded word list to `encodeWordList (decodeWordList zs)` via double reversal. -/
theorem core_canonWordList {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => encodeWordList (decodeWordList (f x))) := by
  have hrev2 := core_revWordList (core_revWordList hf)
  exact hrev2.of_eq fun x => by
    rw [decodeWordList_encodeWordList, List.reverse_reverse]

/-- Prefix monotonicity under `lexLeWord`: if `u` and `v` have the same length and
`lexLeWord u v = true`, then `lexLeWord (u.take d) (v.take d) = true` for every `d`. -/
theorem lexLeWord_take_of_lexLeWord {u v : Word} (hlen : u.length = v.length)
    (hle : lexLeWord u v = true) (d : Nat) :
    lexLeWord (u.take d) (v.take d) = true := by
  by_cases hd : d ≤ u.length
  · have hlen_t : (u.take d).length = (v.take d).length := by simp [hlen]
    rw [lexLeWord_iff_natOfWord_le hlen_t]
    rw [lexLeWord_iff_natOfWord_le hlen] at hle
    have hu : u = u.take d ++ u.drop d := (List.take_append_drop d u).symm
    have hv : v = v.take d ++ v.drop d := (List.take_append_drop d v).symm
    have hdu : (u.drop d).length = u.length - d := List.length_drop
    have hdv : (v.drop d).length = u.length - d := by rw [List.length_drop, ← hlen]
    have hnu : natOfWord u = natOfWord (u.take d) * 2 ^ (u.length - d) + natOfWord (u.drop d) := by
      conv_lhs => rw [hu]
      rw [natOfWord_append, hdu]
    have hnv : natOfWord v = natOfWord (v.take d) * 2 ^ (u.length - d) + natOfWord (v.drop d) := by
      conv_lhs => rw [hv]
      rw [natOfWord_append, hdv]
    have hlt_drop : natOfWord (v.drop d) < 2 ^ (u.length - d) := by
      rw [← hdv]; exact natOfWord_lt _
    by_contra hnot
    have hgt : natOfWord (v.take d) + 1 ≤ natOfWord (u.take d) := by omega
    have hmul : (natOfWord (v.take d) + 1) * 2 ^ (u.length - d) ≤
        natOfWord (u.take d) * 2 ^ (u.length - d) :=
      Nat.mul_le_mul_right _ hgt
    have : natOfWord v < natOfWord u := by
      rw [hnu, hnv]
      have hadd : (natOfWord (v.take d) + 1) * 2 ^ (u.length - d) =
          natOfWord (v.take d) * 2 ^ (u.length - d) + 2 ^ (u.length - d) := by ring
      omega
    omega
  · have hu : u.take d = u := List.take_of_length_le (by omega)
    have hv : v.take d = v := List.take_of_length_le (by omega)
    rw [hu, hv]; exact hle

/-- Reusable level-by-level monotone prefix-tree search backed by `ol93_monotone_btt_prune`.

Given a `k`-bounded truth-table reduction `(queries, ttGen)` for a prefix predicate `L x u`
(`|u| ≤ mLen.eval x.length`) to a sparse oracle `S`, this produces a single `CorePolyTimeFn`
`search` returning an encoded candidate list of bounded polynomial size such that whenever a
target word `wStar` of length `mLen.eval x.length` satisfies `L x u = true ↔ lexLeWord u
(wStar.take u.length) = true` for all prefixes `u` of length `≤ mLen.eval x.length`, the leaf
`wStar` survives in `decodeWordList (search x)`. -/
theorem ol93_monotone_tree_search
    (k : Nat) {queries : Fin k → Word → Word} {ttGen : Word → Word}
    (mLen : PolyExpr) (cS dS : Nat)
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (htt : CorePolyTimeFn ttGen) :
    ∃ (search : Word → Word) (MP : PolyExpr),
      CorePolyTimeFn search ∧
      (∀ x : Word, (decodeWordList (search x)).length ≤ MP.eval x.length) ∧
      (∀ (S : Lang) (L : Word → Word → Bool) (x wStar : Word),
        (∀ Lq : Nat, ∃ T : Finset Word,
          (∀ w : Word, w ∈ T ↔ w.length ≤ Lq ∧ S w = true) ∧
          T.card ≤ cS * (Lq + 1) ^ dS) →
        wStar.length = mLen.eval x.length →
        (∀ u : Word, u.length ≤ mLen.eval x.length →
          L x u = evalTTWord k (ttGen (pairWord x u)) (fun i => S (queries i (pairWord x u)))) →
        (∀ u : Word, u.length ≤ mLen.eval x.length →
          (L x u = true ↔ lexLeWord u (wStar.take u.length) = true)) →
        wStar ∈ decodeWordList (search x)) := by
  have hpair_mk : CorePolyTimeFn (fun p : Word => pairWord (fstWord p) (sndWord p)) :=
    core_pair core_fst core_snd
  rcases exists_poly_bound_fin hq with ⟨cq, dq, hq_bound⟩
  rcases mLen.exists_dom with ⟨cm, dm, hm_bound⟩
  let lenPairP : PolyExpr := PolyExpr.pairLen mLen
  let qBoundP : PolyExpr := (PolyExpr.monomial cq dq).comp lenPairP
  let sCardP : PolyExpr := (PolyExpr.monomial cS dS).comp qBoundP
  let BP : PolyExpr := PolyExpr.add qBoundP sCardP
  have hqBound_spec : ∀ (x u : Word) (i : Fin k), u.length ≤ mLen.eval x.length →
      (queries i (pairWord x u)).length ≤ qBoundP.eval x.length := by
    intro x u i hu
    have h1 : (queries i (pairWord x u)).length ≤ cq * ((pairWord x u).length + 1) ^ dq :=
      hq_bound (pairWord x u) i
    have h2 : (pairWord x u).length ≤ lenPairP.eval x.length := by
      rw [pairWord_length, PolyExpr.eval_pairLen]; omega
    have h3 : cq * ((pairWord x u).length + 1) ^ dq ≤ qBoundP.eval x.length := by
      simp only [qBoundP, PolyExpr.eval_comp, PolyExpr.eval_monomial]
      exact Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq)
    omega
  rcases ol93_monotone_btt_prune k BP hq htt hpair_mk k with
    ⟨prune, MP, hprune_core, hprune_sub, hprune_len, hprune_surv⟩
  let emptySig : Word := pairWord [] []
  let canonPrune : Word → Word → Word := fun x cs =>
    encodeWordList (decodeWordList (prune x emptySig (expandWordList cs)))
  let treeStep : Bool → Word → Word → Word := fun _b acc x =>
    let cs := fstWord acc
    let rem := sndWord acc
    if rem.isEmpty then acc
    else pairWord (canonPrune x cs) rem.tail
  have hstep_core : CorePolyTimeFn (fun p =>
      treeStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hx := core_snd_of core_snd
    have hcs := core_fst_of hacc
    have hrem := core_snd_of hacc
    have hexp := core_comp core_expandWordList hcs
    have hpr := core_comp hprune_core (core_pair (core_pair hx (core_const emptySig)) hexp)
    have hcan := core_canonWordList hpr
    exact (core_iteBool (core_isNil_of hrem) hacc (core_pair hcan (core_tailW_of hrem))).of_eq
      fun p => by simp only [treeStep, canonPrune, fstWord_pairWord, sndWord_pairWord]
  rcases MP.exists_dom with ⟨cM, dM, hM_bound⟩
  let degB : Nat := dM + dm + 1
  let cB : Nat := 2 * (cM + 1) * (2 * cm + 2) + cm + 8
  have hbud := core_polyExpr mLen
  have hinit : CorePolyTimeFn (fun x => pairWord (encodeWordList [[]]) (List.replicate (mLen.eval x.length) true)) :=
    core_pair (core_const (encodeWordList [[]])) hbud
  have hloop_core := core_loopBits_bounded hbud hinit hstep_core
    (fun x acc => ∃ (d : Nat) (cs rem : Word),
      acc = pairWord cs rem ∧
      d + rem.length = mLen.eval x.length ∧
      (∀ u ∈ decodeWordList cs, u.length = d) ∧
      (decodeWordList cs).Pairwise (fun u v => lexLtWord u v = true) ∧
      (decodeWordList cs).length ≤ MP.eval x.length + 1 ∧
      cs = encodeWordList (decodeWordList cs))
    cB degB
    (fun x => ⟨0, encodeWordList [[]], List.replicate (mLen.eval x.length) true, rfl, by simp,
      fun u hu => by
        rw [decodeWordList_encodeWordList] at hu
        simp only [List.mem_singleton] at hu; subst hu; rfl,
      by rw [decodeWordList_encodeWordList]; simp,
      by rw [decodeWordList_encodeWordList]; simp,
      by rw [decodeWordList_encodeWordList]⟩)
    (fun x _ acc ⟨d, cs, rem, hacc_eq, hdrem, hulen, hsort, hcard, hcs_enc⟩ => by
      subst hacc_eq
      have h1_dM : 1 ≤ (x.length + 1) ^ dM := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h1_dm : 1 ≤ (x.length + 1) ^ dm := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h1_deg : 1 ≤ (x.length + 1) ^ degB := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpow_mul : (x.length + 1) ^ dM * (x.length + 1) ^ dm ≤ (x.length + 1) ^ degB := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hpow_dm : (x.length + 1) ^ dm ≤ (x.length + 1) ^ degB :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hlen_acc : (pairWord cs rem).length ≤ cB * (x.length + 1) ^ degB := by
        rw [pairWord_length, hcs_enc]
        have henc : (encodeWordList (decodeWordList cs)).length ≤
            (decodeWordList cs).length * (2 * d + 1) :=
          encodeWordList_length_le_of_bound (decodeWordList cs) d (fun u hu => by rw [hulen u hu])
        have hM := hM_bound x.length
        have hm := hm_bound x.length
        have hmul1 : (decodeWordList cs).length * (2 * d + 1) ≤
            (cM * (x.length + 1) ^ dM + 1) * (2 * (cm * (x.length + 1) ^ dm) + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hmul2 : (cM * (x.length + 1) ^ dM + 1) ≤ (cM + 1) * (x.length + 1) ^ dM := by
          have : (cM + 1) * (x.length + 1) ^ dM = cM * (x.length + 1) ^ dM + (x.length + 1) ^ dM := by ring
          omega
        have hmul3 : (2 * (cm * (x.length + 1) ^ dm) + 2) ≤ (2 * cm + 2) * (x.length + 1) ^ dm := by
          have : (2 * cm + 2) * (x.length + 1) ^ dm =
              2 * (cm * (x.length + 1) ^ dm) + 2 * (x.length + 1) ^ dm := by ring
          omega
        have hmul4 : (encodeWordList (decodeWordList cs)).length ≤
            ((cM + 1) * (2 * cm + 2)) * (x.length + 1) ^ degB := by
          calc (encodeWordList (decodeWordList cs)).length
              ≤ (decodeWordList cs).length * (2 * d + 1) := henc
            _ ≤ ((cM + 1) * (x.length + 1) ^ dM) * ((2 * cm + 2) * (x.length + 1) ^ dm) :=
                Nat.le_trans hmul1 (Nat.mul_le_mul hmul2 hmul3)
            _ = ((cM + 1) * (2 * cm + 2)) * ((x.length + 1) ^ dM * (x.length + 1) ^ dm) := by ring
            _ ≤ ((cM + 1) * (2 * cm + 2)) * (x.length + 1) ^ degB :=
                Nat.mul_le_mul_left _ hpow_mul
        have hrem_le : rem.length ≤ cm * (x.length + 1) ^ degB := by
          calc rem.length ≤ mLen.eval x.length := by omega
            _ ≤ cm * (x.length + 1) ^ dm := hm
            _ ≤ cm * (x.length + 1) ^ degB := Nat.mul_le_mul_left _ hpow_dm
        have hcB_exp : cB * (x.length + 1) ^ degB =
            2 * (((cM + 1) * (2 * cm + 2)) * (x.length + 1) ^ degB) +
            cm * (x.length + 1) ^ degB + 8 * (x.length + 1) ^ degB := by
          simp only [cB]; ring
        omega
      refine ⟨hlen_acc, ?_⟩
      cases rem with
      | nil =>
          exact ⟨d, cs, [], by simp [treeStep, sndWord_pairWord],
            hdrem, hulen, hsort, hcard, hcs_enc⟩
      | cons b rs =>
          simp only [treeStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          have hexp_len : ∀ u ∈ decodeWordList (expandWordList cs), u.length = d + 1 := by
            intro u hu
            rw [decodeWordList_expandWordList, List.mem_flatMap] at hu
            rcases hu with ⟨v, hv, huv⟩
            have hvl := hulen v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at huv
            rcases huv with rfl | rfl <;> simp [hvl]
          have hexp_sort : (decodeWordList (expandWordList cs)).Pairwise
              (fun u v => lexLtWord u v = true) := by
            rw [hcs_enc]
            exact expandWordList_pairwise_lexLt hulen hsort
          have hsub : (decodeWordList (canonPrune x cs)).Sublist
              (decodeWordList (expandWordList cs)) := by
            simp only [canonPrune, decodeWordList_encodeWordList]
            exact hprune_sub x emptySig (expandWordList cs)
          have hcard' : (decodeWordList (canonPrune x cs)).length ≤ MP.eval x.length := by
            simp only [canonPrune, decodeWordList_encodeWordList]
            have hrew : expandWordList cs =
                encodeWordList (decodeWordList (expandWordList cs)) := by
              unfold expandWordList; rw [decodeWordList_encodeWordList]
            rw [hrew]
            exact hprune_len x emptySig (decodeWordList (expandWordList cs)) (d + 1)
              hexp_len hexp_sort
          refine ⟨d + 1, canonPrune x cs, rs, rfl, by simp at hdrem; omega,
            fun u hu => hexp_len u (hsub.subset hu),
            hexp_sort.sublist hsub,
            Nat.le_trans hcard' (Nat.le_succ _),
            by simp only [canonPrune, decodeWordList_encodeWordList]⟩)
  let search : Word → Word := fun x =>
    fstWord ((List.replicate (mLen.eval x.length) true).foldl
      (fun acc b => treeStep b acc x)
      (pairWord (encodeWordList [[]]) (List.replicate (mLen.eval x.length) true)))
  let MP' : PolyExpr := PolyExpr.add MP (PolyExpr.const 1)
  refine ⟨search, MP', (core_fst_of hloop_core).of_eq (fun _ => rfl), ?_, ?_⟩
  · -- Polynomial size bound on `decodeWordList (search x)` for all `x`.
    intro x
    have hstep_inv : ∀ (r : Nat) (d : Nat) (cs : Word),
        d + r = mLen.eval x.length →
        (∀ u ∈ decodeWordList cs, u.length = d) →
        (decodeWordList cs).Pairwise (fun u v => lexLtWord u v = true) →
        (decodeWordList cs).length ≤ MP.eval x.length + 1 →
        cs = encodeWordList (decodeWordList cs) →
        (decodeWordList (fstWord ((List.replicate r true).foldl
          (fun acc b => treeStep b acc x)
          (pairWord cs (List.replicate r true))))).length ≤ MP.eval x.length + 1 := by
      intro r
      induction r with
      | zero =>
          intro d cs _ _ _ hcard _
          simpa using hcard
      | succ r ih =>
          intro d cs hdr hulen hsort _ hcs_enc
          simp only [List.replicate_succ, List.foldl_cons]
          have hst : treeStep true (pairWord cs (true :: List.replicate r true)) x =
              pairWord (canonPrune x cs) (List.replicate r true) := by
            simp only [treeStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          rw [hst]
          have hexp_len : ∀ u ∈ decodeWordList (expandWordList cs), u.length = d + 1 := by
            intro u hu
            rw [decodeWordList_expandWordList, List.mem_flatMap] at hu
            rcases hu with ⟨v, hv, huv⟩
            have hvl := hulen v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at huv
            rcases huv with rfl | rfl <;> simp [hvl]
          have hexp_sort : (decodeWordList (expandWordList cs)).Pairwise
              (fun u v => lexLtWord u v = true) := by
            rw [hcs_enc]; exact expandWordList_pairwise_lexLt hulen hsort
          have hsub : (decodeWordList (canonPrune x cs)).Sublist
              (decodeWordList (expandWordList cs)) := by
            simp only [canonPrune, decodeWordList_encodeWordList]
            exact hprune_sub x emptySig (expandWordList cs)
          have hcard' : (decodeWordList (canonPrune x cs)).length ≤ MP.eval x.length := by
            simp only [canonPrune, decodeWordList_encodeWordList]
            have hrew : expandWordList cs =
                encodeWordList (decodeWordList (expandWordList cs)) := by
              unfold expandWordList; rw [decodeWordList_encodeWordList]
            rw [hrew]
            exact hprune_len x emptySig (decodeWordList (expandWordList cs)) (d + 1)
              hexp_len hexp_sort
          exact ih (d + 1) (canonPrune x cs) (by omega)
            (fun u hu => hexp_len u (hsub.subset hu))
            (hexp_sort.sublist hsub)
            (Nat.le_trans hcard' (Nat.le_succ _))
            (by simp only [canonPrune, decodeWordList_encodeWordList])
    have h0 := hstep_inv (mLen.eval x.length) 0 (encodeWordList [[]]) (by omega)
      (fun u hu => by
        rw [decodeWordList_encodeWordList] at hu
        simp only [List.mem_singleton] at hu; subst hu; rfl)
      (by rw [decodeWordList_encodeWordList]; simp)
      (by rw [decodeWordList_encodeWordList]; simp)
      (by rw [decodeWordList_encodeWordList])
    simpa only [search, MP', PolyExpr.eval] using h0
  · -- Target survival invariant across all `mLen.eval x.length` rounds.
    intro S L x wStar hSfin hwLen hred hmono
    rcases hSfin (qBoundP.eval x.length) with ⟨T, hTmem, hTcard⟩
    let Sx : Lang := fun q => if q.length ≤ qBoundP.eval x.length then S q else false
    have hTcard_BP : T.card ≤ BP.eval x.length := by
      have hsc : sCardP.eval x.length = cS * (qBoundP.eval x.length + 1) ^ dS := by
        simp only [sCardP, PolyExpr.eval_comp, PolyExpr.eval_monomial]
      have hbp : sCardP.eval x.length ≤ BP.eval x.length := by simp only [BP, PolyExpr.eval]; omega
      omega
    have hSx_mem : ∀ q : Word, Sx q = true → q.length ≤ BP.eval x.length → q ∈ T := by
      intro q hSq _
      by_cases hql : q.length ≤ qBoundP.eval x.length
      · simp only [Sx, hql, ↓reduceIte] at hSq
        exact (hTmem q).mpr ⟨hql, hSq⟩
      · simp only [Sx, hql, ↓reduceIte, Bool.false_eq_true] at hSq
    have hsurv_loop : ∀ (r d : Nat) (cs : Word),
        d + r = mLen.eval x.length →
        (∀ u ∈ decodeWordList cs, u.length = d) →
        (decodeWordList cs).Pairwise (fun u v => lexLtWord u v = true) →
        cs = encodeWordList (decodeWordList cs) →
        wStar.take d ∈ decodeWordList cs →
        wStar ∈ decodeWordList (fstWord ((List.replicate r true).foldl
          (fun acc b => treeStep b acc x)
          (pairWord cs (List.replicate r true)))) := by
      intro r
      induction r with
      | zero =>
          intro d cs hdr _ _ _ hmem
          have hd : d = wStar.length := by omega
          simp only [List.replicate_zero, List.foldl_nil, fstWord_pairWord]
          simpa only [hd, List.take_length] using hmem
      | succ r ih =>
          intro d cs hdr hulen hsort hcs_enc hmem
          simp only [List.replicate_succ, List.foldl_cons]
          have hst : treeStep true (pairWord cs (true :: List.replicate r true)) x =
              pairWord (canonPrune x cs) (List.replicate r true) := by
            simp only [treeStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          rw [hst]
          have hexp_len : ∀ u ∈ decodeWordList (expandWordList cs), u.length = d + 1 := by
            intro u hu
            rw [decodeWordList_expandWordList, List.mem_flatMap] at hu
            rcases hu with ⟨v, hv, huv⟩
            have hvl := hulen v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at huv
            rcases huv with rfl | rfl <;> simp [hvl]
          have hexp_sort : (decodeWordList (expandWordList cs)).Pairwise
              (fun u v => lexLtWord u v = true) := by
            rw [hcs_enc]; exact expandWordList_pairwise_lexLt hulen hsort
          have hsub : (decodeWordList (canonPrune x cs)).Sublist
              (decodeWordList (expandWordList cs)) := by
            simp only [canonPrune, decodeWordList_encodeWordList]
            exact hprune_sub x emptySig (expandWordList cs)
          have hdl_lt : d < wStar.length := by omega
          have htake_succ : wStar.take (d + 1) = wStar.take d ++ [wStar[d]] :=
            List.take_succ_eq_append_getElem hdl_lt
          have hmem_exp : wStar.take (d + 1) ∈ decodeWordList (expandWordList cs) := by
            rw [htake_succ]
            exact mem_decodeWordList_expandWordList hmem wStar[d]
          have hmem_next : wStar.take (d + 1) ∈ decodeWordList (canonPrune x cs) := by
            simp only [canonPrune, decodeWordList_encodeWordList]
            have hrew : expandWordList cs =
                encodeWordList (decodeWordList (expandWordList cs)) := by
              unfold expandWordList; rw [decodeWordList_encodeWordList]
            rw [hrew]
            refine hprune_surv Sx L x [] [] (decodeWordList (expandWordList cs)) T
              (wStar.take (d + 1)) (d + 1) hTcard_BP hSx_mem ?_ (by simp) (by simp)
              hexp_len hexp_sort ?_ ?_ ?_ hmem_exp ?_ ?_
            · intro u hu i
              have hul := hexp_len u hu
              have hq1 := hqBound_spec x u i (by omega)
              have hq2 : qBoundP.eval x.length ≤ BP.eval x.length := by
                simp only [BP, PolyExpr.eval]; omega
              omega
            · intro u hu
              have hul := hexp_len u hu
              rw [hred u (by omega)]
              congr 1; funext i
              have hq1 := hqBound_spec x u i (by omega)
              simp only [Sx, hq1, ↓reduceIte]
            · intro u hu v hv hle hLv
              have hul := hexp_len u hu
              have hvl := hexp_len v hv
              have hv_le := (hmono v (by omega)).mp hLv
              have hwt_len : (wStar.take (d + 1)).length = d + 1 := by simp; omega
              rw [hvl] at hv_le
              rw [hmono u (by omega), hul]
              exact lexLeWord_trans (by omega) (by omega) hle hv_le
            · intro u _
              simp only [unfixedQueries]
              exact Nat.le_trans (List.length_filter_le _ _) (by simp)
            · have hwt_len : (wStar.take (d + 1)).length = d + 1 := by simp; omega
              rw [hmono (wStar.take (d + 1)) (by omega), hwt_len]
              exact lexLeWord_refl _
            · intro v hv hLv
              have hvl := hexp_len v hv
              have hv_le := (hmono v (by omega)).mp hLv
              simpa only [hvl] using hv_le
          exact ih (d + 1) (canonPrune x cs) (by omega)
            (fun u hu => hexp_len u (hsub.subset hu))
            (hexp_sort.sublist hsub)
            (by simp only [canonPrune, decodeWordList_encodeWordList])
            hmem_next
    exact hsurv_loop (mLen.eval x.length) 0 (encodeWordList [[]]) (by omega)
      (fun u hu => by
        rw [decodeWordList_encodeWordList] at hu
        simp only [List.mem_singleton] at hu; subst hu; rfl)
      (by rw [decodeWordList_encodeWordList]; simp)
      (by rw [decodeWordList_encodeWordList])
      (by rw [decodeWordList_encodeWordList]; simp)

/-- Left-prefix language of an `NP` verifier `(m, V)`: `leftNP m V (pairWord x u)` holds iff
`|u| ≤ m(|x|)` and some accepting witness `w` of length `m(|x|)` satisfies `u ≤ w.take |u|`. -/
def leftNP (m : PolyExpr) (V : Lang) (z : Word) : Bool :=
  decide ((sndWord z).length ≤ m.eval (fstWord z).length ∧
    ∃ i : Fin (2 ^ m.eval (fstWord z).length),
      V (pairWord (fstWord z) (wordOfFin (m.eval (fstWord z).length) i)) = true ∧
      lexLeWord (sndWord z)
        ((wordOfFin (m.eval (fstWord z).length) i).take (sndWord z).length) = true)

/-- The left-prefix language `leftNP m V` belongs to `InNP` whenever `V ∈ InP`. -/
theorem leftNP_in_np (m : PolyExpr) {V : Lang} (hV : InP V) :
    InNP (leftNP m V) := by
  let V' : Lang := fun p =>
    let z := fstWord p
    let w := sndWord p
    let x := fstWord z
    let u := sndWord z
    let y := w.take (m.eval x.length)
    decide (u.length ≤ m.eval x.length) &&
      V (pairWord x y) &&
      lexLeWord u (y.take u.length)
  have hV'_inP : InP V' := by
    have hz := core_fst
    have hw := core_snd
    have hx := core_fst_of hz
    have hu := core_snd_of hz
    have hmbud := core_polyExpr_of m hx
    have hy : CorePolyTimeFn (fun p => (sndWord p).take (m.eval (fstWord (fstWord p)).length)) := by
      simpa only [List.length_replicate] using core_take hw hmbud
    have hlen_ok : InP (fun p => decide ((sndWord (fstWord p)).length ≤ m.eval (fstWord (fstWord p)).length)) := by
      simpa only [List.length_replicate] using inP_lenLe hu hmbud
    have hVxy : InP (fun p => V (pairWord (fstWord (fstWord p))
        ((sndWord p).take (m.eval (fstWord (fstWord p)).length)))) :=
      inP_comp hV (core_pair hx hy)
    have hlex : InP (fun p => lexLeWord (sndWord (fstWord p))
        (((sndWord p).take (m.eval (fstWord (fstWord p)).length)).take
          (sndWord (fstWord p)).length)) :=
      core_lexLeWord hu (core_take hy hu)
    exact (inP_and (inP_and hlen_ok hVxy) hlex).of_eq fun _ => rfl
  refine ⟨m, V', hV'_inP, fun z => ?_⟩
  have hfst_le : (fstWord z).length ≤ z.length := fstWord_length_le z
  have hm_le : m.eval (fstWord z).length ≤ m.eval z.length := m.mono hfst_le
  simp only [leftNP, decide_eq_true_eq]
  constructor
  · rintro ⟨hu_le, i, hVi, hlex⟩
    let y := wordOfFin (m.eval (fstWord z).length) i
    let pad := List.replicate (m.eval z.length - m.eval (fstWord z).length) false
    have hlen_yp : (y ++ pad).length = m.eval z.length := by
      simp only [y, pad, List.length_append, wordOfFin_length, List.length_replicate]; omega
    refine ⟨finOfWord (m.eval z.length) (y ++ pad) hlen_yp, ?_⟩
    have htake : (y ++ pad).take (m.eval (fstWord z).length) = y := by
      rw [List.take_left' (by simp [y])]
    simp only [V', fstWord_pairWord, sndWord_pairWord, wordOfFin_finOfWord, htake]
    dsimp only [y]
    simp only [hu_le, decide_true, Bool.true_and, hVi, hlex]
  · rintro ⟨j, hVj⟩
    simp only [V', fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hVj
    rcases hVj with ⟨⟨hu_le, hVy⟩, hlex⟩
    let y := (wordOfFin (m.eval z.length) j).take (m.eval (fstWord z).length)
    have hylen : y.length = m.eval (fstWord z).length := by
      simp only [y, List.length_take, wordOfFin_length]; omega
    refine ⟨hu_le, finOfWord (m.eval (fstWord z).length) y hylen, ?_, ?_⟩
    · simpa only [wordOfFin_finOfWord] using hVy
    · simpa only [wordOfFin_finOfWord] using hlex

/-- Ogiwara–Watanabe (1991) / Ogiwara–Lozano (1993) bounded truth-table sparse-hardness collapse
for `NP`: if every `NP` language `k`-tt reduces to a sparse oracle `S`, then `NP = P`. -/
theorem ol93_np_btt_sparse_implies_eq_P
    (k : Nat) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InNP L → ReducesBTT k L S) :
    ∀ L : Lang, InNP L → InP L := by
  intro L hL
  rcases hL with ⟨m, V, hV, hLspec⟩
  rcases hS.exists_upto_finset with ⟨cS, dS, hSfin⟩
  rcases hHard (leftNP m V) (leftNP_in_np m hV) with ⟨queries, ttGen, hq, htt, hred⟩
  rcases ol93_monotone_tree_search k m cS dS hq htt with ⟨search, _MP, hsearch_core, _, hsearch_spec⟩
  have hcheckP : InP (fun p =>
      decide ((sndWord p).length = m.eval (fstWord p).length) && V (pairWord (fstWord p) (sndWord p))) := by
    have hlen : InP (fun p => decide ((sndWord p).length = m.eval (fstWord p).length)) :=
      (inP_lenEq core_snd (core_polyExpr_of m core_fst)).of_eq fun p => by
        simp only [List.length_replicate]
        apply Bool.eq_iff_iff.mpr; simp
    have hVp := inP_comp hV (core_pair core_fst core_snd)
    exact (inP_and hlen hVp).of_eq fun _ => rfl
  have hdec : InP (fun x =>
      (decodeWordList (search x)).any
        (fun w => decide (w.length = m.eval x.length) && V (pairWord x w))) :=
    inP_anyWordList (P := fun x w => decide (w.length = m.eval x.length) && V (pairWord x w))
      hsearch_core hcheckP
  refine hdec.of_eq fun x => ?_
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, hLspec x]
  constructor
  · rintro ⟨w, _, hw⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    refine ⟨finOfWord (m.eval x.length) w hw.1, ?_⟩
    simpa only [wordOfFin_finOfWord] using hw.2
  · rintro ⟨i0, hVi0⟩
    let good : Finset (Fin (2 ^ m.eval x.length)) :=
      Finset.univ.filter (fun i => V (pairWord x (wordOfFin (m.eval x.length) i)) = true)
    have hne : good.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVi0⟩⟩
    let iStar := good.max' hne
    have hiStar_mem : iStar ∈ good := Finset.max'_mem good hne
    have hViStar : V (pairWord x (wordOfFin (m.eval x.length) iStar)) = true :=
      (Finset.mem_filter.mp hiStar_mem).2
    let wStar := wordOfFin (m.eval x.length) iStar
    have hwStar_len : wStar.length = m.eval x.length := wordOfFin_length _ _
    have hmono : ∀ u : Word, u.length ≤ m.eval x.length →
        (leftNP m V (pairWord x u) = true ↔ lexLeWord u (wStar.take u.length) = true) := by
      intro u hu
      have hleft_eq : leftNP m V (pairWord x u) =
          decide (u.length ≤ m.eval x.length ∧
            ∃ i : Fin (2 ^ m.eval x.length),
              V (pairWord x (wordOfFin (m.eval x.length) i)) = true ∧
              lexLeWord u ((wordOfFin (m.eval x.length) i).take u.length) = true) := by
        unfold leftNP
        rw [fstWord_pairWord, sndWord_pairWord]
      rw [hleft_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨_, j, hVj, hlex⟩
        have hj_mem : j ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVj⟩
        have hj_le : j.val ≤ iStar.val := Fin.le_def.mp (Finset.le_max' good j hj_mem)
        have hnat_le : natOfWord (wordOfFin (m.eval x.length) j) ≤ natOfWord wStar := by
          simpa only [wStar, natOfWord_wordOfFin] using hj_le
        have hw_lex : lexLeWord (wordOfFin (m.eval x.length) j) wStar = true :=
          (lexLeWord_iff_natOfWord_le (by simp [wStar])).mpr hnat_le
        have htake_lex : lexLeWord ((wordOfFin (m.eval x.length) j).take u.length)
            (wStar.take u.length) = true :=
          lexLeWord_take_of_lexLeWord (by simp [wStar]) hw_lex u.length
        exact lexLeWord_trans (by simp; omega) (by simp [wStar]) hlex htake_lex
      · intro hlex
        exact ⟨hu, iStar, hViStar, hlex⟩
    have hsurv : wStar ∈ decodeWordList (search x) :=
      hsearch_spec S (fun x' u' => leftNP m V (pairWord x' u')) x wStar hSfin hwStar_len
        (fun u _ => hred (pairWord x u)) hmono
    exact ⟨wStar, hsurv, by simp only [hwStar_len, decide_true, Bool.true_and]; exact hViStar⟩

/-- Collapse of `Σ_2^P` to `P` whenever `NP = P`. -/
theorem ol93_np_eq_P_implies_sigma2_eq_P
    (hNP : ∀ L : Lang, InNP L → InP L) :
    ∀ L : Lang, InSigmaP2 L → InP L := by
  intro L hL
  rcases hL with ⟨m, F, hF_coNP, hLspec⟩
  have hF_not_P : InP (fun z => !F z) := hNP _ hF_coNP
  have hF_P : InP F := (inP_not hF_not_P).of_eq fun z => by simp
  exact hNP L ⟨m, F, hF_P, hLspec⟩

/-- Left-prefix language of a function `F : Word → Word` with output length `m(|x|)`. -/
def leftFn (m : PolyExpr) (F : Word → Word) (z : Word) : Bool :=
  decide ((sndWord z).length ≤ m.eval (fstWord z).length) &&
    lexLeWord (sndWord z) ((F (fstWord z)).take (sndWord z).length)

/-- Polynomial-time candidate enumeration for `FP^{Mod_p P}` functions under `Mod_p P ≤_{k-tt}^p S`:
if `p` is prime, `S` is sparse, `Mod_p P ≤_{k-tt}^p S`, and `F : Word → Word` has output length
`m(|x|)` with `leftFn m F ∈ P^{Mod_p P}`, then a single `CorePolyTimeFn` enumerates at most
`MP(|x|)` candidates containing `F x` for every input `x`. -/
theorem ol93_modp_btt_sparse_poly_enum
    {p : Nat} (hp : Nat.Prime p) (k : Nat) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InModP p L → ReducesBTT k L S)
    (m : PolyExpr) (F : Word → Word)
    (hFlen : ∀ x : Word, (F x).length = m.eval x.length)
    (hFrel : InPRel (modPComplete p) (leftFn m F)) :
    ∃ (enum : Word → Word) (MP : PolyExpr),
      CorePolyTimeFn enum ∧
      (∀ x : Word, (decodeWordList (enum x)).length ≤ MP.eval x.length) ∧
      (∀ x : Word, F x ∈ decodeWordList (enum x)) := by
  have hMod : InModP p (leftFn m F) := (ol93_P_modP_eq_modP hp (leftFn m F)).mp hFrel
  rcases hHard (leftFn m F) hMod with ⟨queries, ttGen, hq, htt, hred⟩
  rcases hS.exists_upto_finset with ⟨cS, dS, hSfin⟩
  rcases ol93_monotone_tree_search k m cS dS hq htt with
    ⟨search, MP, hsearch_core, hsearch_len, hsearch_spec⟩
  refine ⟨search, MP, hsearch_core, hsearch_len, fun x => ?_⟩
  refine hsearch_spec S (fun x' u' => leftFn m F (pairWord x' u')) x (F x) hSfin (hFlen x)
    (fun u _ => hred (pairWord x u)) ?_
  intro u hu
  simp only [leftFn, fstWord_pairWord, sndWord_pairWord, hu, decide_true, Bool.true_and]

/-! ## Section 2: Unconditional `1-wd` Conjunctive (`≤_c^p`) and Many-One (`≤_m^p`) Collapse for `Mod_p P` -/

/-- Every polynomial-time many-one reduction `L ≤_m^p S` is a single-query conjunctive reduction
`L ≤_c^p S`. -/
theorem reducesM_implies_ctt {L S : Lang} (h : ReducesM L S) : ReducesCTT L S := by
  rcases h with ⟨f, hf, hspec⟩
  refine ⟨fun x => encodeWordList [f x], (core_pair hf (core_const [])).of_eq fun _ => rfl, fun x => ?_⟩
  rw [decodeWordList_encodeWordList, hspec x]
  cases hsf : S (f x) <;> simp [hsf]

/-- Closure of `InModP p` under complementation and conjunction with `InP` languages for prime `p`,
derived directly from `P^{Mod_p P} = Mod_p P`. -/
theorem ol93_modp_closed_and_not {p : Nat} (hp : Nat.Prime p) {A B : Lang}
    (hA : InP A) (hB : InModP p B) :
    InModP p (fun x => A x && !B x) := by
  rw [← ol93_P_modP_eq_modP hp]
  rcases inModP_reducesM_modPComplete hB with ⟨f, hf, hred⟩
  let M : OraclePolyMachine := {
    rounds := PolyExpr.const 1
    initFn := fun _ => []
    queryFn := fun z => f (fstWord z)
    stepFn := fun z => fstWord z
    acceptFn := fun z => A (fstWord z) && !(sndWord z).headD false
    hInit := core_const []
    hQuery := core_comp hf core_fst
    hStep := core_fst
    hAccept := by
      have hx := core_fst
      have hst := core_snd
      exact (inP_and (inP_comp hA hx) (inP_not (core_headBool hst))).of_eq fun _ => rfl
    stateCoeff := 1
    stateDeg := 0
    hInitLen := fun _ => by simp
    hStepLen := fun _ _ _ _ => by simp
  }
  refine ⟨M, fun x => ?_⟩
  simp only [OraclePolyMachine.decide, OraclePolyMachine.runSteps, M, PolyExpr.eval,
    fstWord_pairWord, sndWord_pairWord, List.headD_cons]
  rw [← hred x]

/-- Adding a fixed natural-number constant `c` preserves `#P`. -/
theorem inSharpP_add_const {f : Word → Nat} (hf : InSharpP f) (c : Nat) :
    InSharpP (fun x => f x + c) := by
  rcases hf with ⟨m, V, hV, hf_spec⟩
  let k : Nat := c + 1
  have hc_lt : c < 2 ^ k := by
    have := Nat.lt_two_pow_self (n := c)
    simp only [k, Nat.pow_succ]; omega
  let m' : PolyExpr := PolyExpr.add (PolyExpr.const k) m
  let isDummyHi : Word → Bool := fun hi =>
    (List.finRange c).any (fun j : Fin c => hi == wordOfFin k ⟨j.val + 1, by omega⟩)
  have hisDummyHi_P : InP isDummyHi :=
    inP_listAny (List.finRange c) (fun j hi => hi == wordOfFin k ⟨j.val + 1, by omega⟩)
      (fun j _ => inP_eqWord core_id (core_const _))
  let V' : Lang := fun p =>
    let x := fstWord p
    let w := sndWord p
    let hi := w.take k
    let lo := w.drop k
    (hi.all (fun b => !b) && V (pairWord x lo)) ||
      (isDummyHi hi && lo.all (fun b => !b))
  have hV'_inP : InP V' := by
    have hx := core_fst
    have hw := core_snd
    have hhi : CorePolyTimeFn (fun p => (sndWord p).take k) := by
      simpa only [List.length_replicate] using core_take hw (core_const (List.replicate k true))
    have hlo : CorePolyTimeFn (fun p => (sndWord p).drop k) := by
      simpa only [List.length_replicate] using core_drop hw (core_const (List.replicate k true))
    have h1 := inP_and (inP_comp core_allFalse hhi) (inP_comp hV (core_pair hx hlo))
    have h2 := inP_and (inP_comp hisDummyHi_P hhi) (inP_comp core_allFalse hlo)
    exact (inP_or h1 h2).of_eq fun _ => rfl
  refine ⟨m', V', hV'_inP, fun x => ?_⟩
  dsimp only
  rw [hf_spec x]
  unfold countWitnesses
  have hm'_eq : m'.eval x.length = k + m.eval x.length := by simp [m', PolyExpr.eval]
  rw [hm'_eq]
  -- Split `Fin (2 ^ (k + m(|x|)))` into `Fin (2 ^ k) × Fin (2 ^ m(|x|))`.
  let P : Fin (2 ^ k) → Fin (2 ^ m.eval x.length) → Bool := fun j i =>
    V' (pairWord x (wordOfFin k j ++ wordOfFin (m.eval x.length) i))
  have hsplit : (Finset.univ.filter (fun idx : Fin (2 ^ (k + m.eval x.length)) =>
        V' (pairWord x (wordOfFin (k + m.eval x.length) idx)) = true)).card =
      (Finset.univ.filter (fun pr : Fin (2 ^ k) × Fin (2 ^ m.eval x.length) =>
        P pr.1 pr.2 = true)).card := by
    have h := card_filter_splitFinPow k (m.eval x.length) P
    rw [← h]
    congr 1; ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, wordOfFin_splitFinPow]
  rw [hsplit]
  -- Evaluate `P j i` explicitly using `wordOfFin_length`.
  have hP_eval : ∀ (j : Fin (2 ^ k)) (i : Fin (2 ^ m.eval x.length)),
      P j i = true ↔
        (j.val = 0 ∧ V (pairWord x (wordOfFin (m.eval x.length) i)) = true) ∨
        (1 ≤ j.val ∧ j.val ≤ c ∧ i.val = 0) := by
    intro j i
    have htake : (wordOfFin k j ++ wordOfFin (m.eval x.length) i).take k = wordOfFin k j :=
      List.take_left' (wordOfFin_length k j)
    have hdrop : (wordOfFin k j ++ wordOfFin (m.eval x.length) i).drop k =
        wordOfFin (m.eval x.length) i :=
      List.drop_left' (wordOfFin_length k j)
    simp only [P, V', fstWord_pairWord, sndWord_pairWord, htake, hdrop,
      Bool.or_eq_true, Bool.and_eq_true, allFalse_wordOfFin_iff]
    have hdum : isDummyHi (wordOfFin k j) = true ↔ 1 ≤ j.val ∧ j.val ≤ c := by
      simp only [isDummyHi, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
      constructor
      · rintro ⟨t, heq⟩
        have hval := congrArg Fin.val (wordOfFin_inj heq)
        simp only at hval; omega
      · rintro ⟨h1, h2⟩
        refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
        congr 1; apply Fin.ext; simp; omega
    rw [hdum]
    tauto
  -- Partition into disjoint finsets `A` (`j = 0`) and `B` (`1 ≤ j ≤ c ∧ i = 0`).
  let A : Finset (Fin (2 ^ k) × Fin (2 ^ m.eval x.length)) :=
    Finset.univ.filter (fun pr => pr.1.val = 0 ∧ V (pairWord x (wordOfFin (m.eval x.length) pr.2)) = true)
  let B : Finset (Fin (2 ^ k) × Fin (2 ^ m.eval x.length)) :=
    Finset.univ.filter (fun pr => 1 ≤ pr.1.val ∧ pr.1.val ≤ c ∧ pr.2.val = 0)
  have hfilt_eq : Finset.univ.filter (fun pr : Fin (2 ^ k) × Fin (2 ^ m.eval x.length) =>
      P pr.1 pr.2 = true) = A ∪ B := by
    ext pr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B]
    exact hP_eval pr.1 pr.2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro pr hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    omega
  rw [hfilt_eq, Finset.card_union_of_disjoint hdisj]
  have hcardA : A.card = (Finset.univ.filter (fun i : Fin (2 ^ m.eval x.length) =>
      V (pairWord x (wordOfFin (m.eval x.length) i)) = true)).card := by
    refine Finset.card_bij (fun pr _ => pr.2) ?_ ?_ ?_
    · intro pr hpr
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hpr ⊢
      exact hpr.2
    · intro pr₁ h₁ pr₂ h₂ heq
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (Fin.ext (by omega)) heq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨(⟨0, Nat.two_pow_pos k⟩, i), ?_, rfl⟩
      simp [A, hi]
  have hcardB : B.card = c := by
    have hcard_range : (Finset.range c).card = c := Finset.card_range c
    rw [← hcard_range]
    refine Finset.card_bij (fun pr _ => pr.1.val - 1) ?_ ?_ ?_
    · intro pr hpr
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hpr ⊢
      omega
    · intro pr₁ h₁ pr₂ h₂ heq
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro t ht
      rw [Finset.mem_range] at ht
      refine ⟨(⟨t + 1, by omega⟩, ⟨0, Nat.two_pow_pos _⟩), ?_, by simp⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega, trivial⟩
  rw [hcardA, hcardB]

/-- Guarded `uptoCount` function returning `uptoCount V x (m(|x|)) (natOfWord w)` when `|w| = m(|x|)`
and `0` otherwise. -/
def uptoCountFn (m : PolyExpr) (V : Lang) (z : Word) : Nat :=
  if (sndWord z).length = m.eval (fstWord z).length then
    uptoCount V (fstWord z) (m.eval (fstWord z).length) (natOfWord (sndWord z))
  else 0

/-- `uptoCountFn m V` belongs to `#P` whenever `V ∈ InP`. -/
theorem inSharpP_uptoCount (m : PolyExpr) {V : Lang} (hV : InP V) :
    InSharpP (uptoCountFn m V) := by
  let V' : Lang := fun p =>
    let z := fstWord p
    let y := sndWord p
    let x := fstWord z
    let w := sndWord z
    let mx := m.eval x.length
    let pref := y.take mx
    let pad := y.drop mx
    decide (w.length = mx) && pad.all (fun b => !b) && lexLeWord pref w && V (pairWord x pref)
  have hV'_inP : InP V' := by
    have hz := core_fst
    have hy := core_snd
    have hx := core_fst_of hz
    have hw := core_snd_of hz
    have hmx := core_polyExpr_of m hx
    have hpref : CorePolyTimeFn (fun p => (sndWord p).take (m.eval (fstWord (fstWord p)).length)) := by
      simpa only [List.length_replicate] using core_take hy hmx
    have hpad : CorePolyTimeFn (fun p => (sndWord p).drop (m.eval (fstWord (fstWord p)).length)) := by
      simpa only [List.length_replicate] using core_drop hy hmx
    have hlen : InP (fun p => decide ((sndWord (fstWord p)).length = m.eval (fstWord (fstWord p)).length)) :=
      (inP_lenEq hw hmx).of_eq fun p => by
        simp only [List.length_replicate]; apply Bool.eq_iff_iff.mpr; simp
    have h1 := inP_and hlen (inP_comp core_allFalse hpad)
    have h2 := inP_and h1 (core_lexLeWord hpref hw)
    have h3 := inP_and h2 (inP_comp hV (core_pair hx hpref))
    exact h3.of_eq fun _ => rfl
  refine ⟨m, V', hV'_inP, fun z => ?_⟩
  unfold uptoCountFn countWitnesses
  have hm_le : m.eval (fstWord z).length ≤ m.eval z.length := m.mono (fstWord_length_le z)
  by_cases hwl : (sndWord z).length = m.eval (fstWord z).length
  · simp only [hwl, ↓reduceIte]
    let mx := m.eval (fstWord z).length
    let d := m.eval z.length - mx
    have hsum : m.eval z.length = mx + d := by omega
    -- Biject accepting witnesses in `Fin (2 ^ m(|z|))` with accepting `i ∈ Fin (2 ^ mx)` having `i ≤ natOfWord w`.
    unfold uptoCount
    symm
    refine Finset.card_bij
      (fun idx _ =>
        finOfWord mx ((wordOfFin (m.eval z.length) idx).take mx)
          (by simp [List.length_take]; omega))
      ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V', fstWord_pairWord,
        sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hidx ⊢
      rcases hidx with ⟨⟨⟨_, _⟩, hlex⟩, hVok⟩
      have hlen_t : ((wordOfFin (m.eval z.length) idx).take mx).length = mx := by
        simp [List.length_take]; omega
      have hle_nat : natOfWord ((wordOfFin (m.eval z.length) idx).take mx) ≤ natOfWord (sndWord z) :=
        (lexLeWord_iff_natOfWord_le (by omega)).mp hlex
      refine ⟨?_, ?_⟩
      · simpa only [finOfWord] using hle_nat
      · dsimp only [mx] at *
        simpa only [wordOfFin_finOfWord] using hVok
    · intro idx₁ h₁ idx₂ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V', fstWord_pairWord,
        sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
      have ht_eq : (wordOfFin (m.eval z.length) idx₁).take mx =
          (wordOfFin (m.eval z.length) idx₂).take mx := by
        have := congrArg (wordOfFin mx) heq
        simpa only [wordOfFin_finOfWord] using this
      have hd1 : (wordOfFin (m.eval z.length) idx₁).drop mx = List.replicate d false := by
        have hall := h₁.1.1.2
        have hbeq := (beq_replicate_false_eq_allFalse ((wordOfFin (m.eval z.length) idx₁).drop mx)).symm
        rw [hall] at hbeq
        have hlen_d : ((wordOfFin (m.eval z.length) idx₁).drop mx).length = d := by
          simp [List.length_drop, d, mx]
        rw [hlen_d] at hbeq
        exact beq_iff_eq.mp hbeq.symm
      have hd2 : (wordOfFin (m.eval z.length) idx₂).drop mx = List.replicate d false := by
        have hall := h₂.1.1.2
        have hbeq := (beq_replicate_false_eq_allFalse ((wordOfFin (m.eval z.length) idx₂).drop mx)).symm
        rw [hall] at hbeq
        have hlen_d : ((wordOfFin (m.eval z.length) idx₂).drop mx).length = d := by
          simp [List.length_drop, d, mx]
        rw [hlen_d] at hbeq
        exact beq_iff_eq.mp hbeq.symm
      have hw_eq : wordOfFin (m.eval z.length) idx₁ = wordOfFin (m.eval z.length) idx₂ := by
        rw [← List.take_append_drop mx (wordOfFin (m.eval z.length) idx₁),
            ← List.take_append_drop mx (wordOfFin (m.eval z.length) idx₂), ht_eq, hd1, hd2]
      exact wordOfFin_inj hw_eq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let wfull := wordOfFin mx i ++ List.replicate d false
      have hwfull_len : wfull.length = m.eval z.length := by
        simp only [wfull, List.length_append, wordOfFin_length, List.length_replicate, d, mx]; omega
      let idx := finOfWord (m.eval z.length) wfull hwfull_len
      have htake : (wordOfFin (m.eval z.length) idx).take mx = wordOfFin mx i := by
        simp only [idx, wordOfFin_finOfWord, wfull]
        exact List.take_left' (wordOfFin_length mx i)
      have hdrop : (wordOfFin (m.eval z.length) idx).drop mx = List.replicate d false := by
        simp only [idx, wordOfFin_finOfWord, wfull]
        exact List.drop_left' (wordOfFin_length mx i)
      refine ⟨idx, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, V', fstWord_pairWord,
          sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
        dsimp only [mx] at htake hdrop hi ⊢
        rw [htake, hdrop]
        refine ⟨⟨⟨hwl, by simp⟩, ?_⟩, hi.2⟩
        rw [lexLeWord_iff_natOfWord_le (by simp [hwl]), natOfWord_wordOfFin]
        exact hi.1
      · apply Fin.ext
        simp only [finOfWord, htake, natOfWord_wordOfFin]
  · simp only [hwl, ↓reduceIte]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro idx _
    simp [V', hwl]

/-- Residue-equality language for the `1-wd` counting chain:
`uptoEqLang p m V r (pairWord x w)` holds iff `|w| = m(|x|)` and `uptoCount V x m(|x|) (natOfWord w) % p = r`. -/
def uptoEqLang (p : Nat) (m : PolyExpr) (V : Lang) (r : Fin p) (z : Word) : Bool :=
  decide ((sndWord z).length = m.eval (fstWord z).length ∧
    uptoCount V (fstWord z) (m.eval (fstWord z).length) (natOfWord (sndWord z)) % p = r.val)

/-- For every prime `p`, `m : PolyExpr`, `V ∈ InP`, and residue `r : Fin p`, `uptoEqLang p m V r ∈ InModP p`. -/
theorem uptoEqLang_in_modP {p : Nat} (hp : Nat.Prime p) (m : PolyExpr) {V : Lang} (hV : InP V)
    (r : Fin p) :
    InModP p (uptoEqLang p m V r) := by
  let shift : Nat := (p - r.val) % p
  have hf_shift : InSharpP (fun z => uptoCountFn m V z + shift) :=
    inSharpP_add_const (inSharpP_uptoCount m hV) shift
  let Lnz : Lang := fun z => decide ((uptoCountFn m V z + shift) % p ≠ 0)
  have hLnz : InModP p Lnz := ⟨_, hf_shift, fun _ => rfl⟩
  have hlenP : InP (fun z => decide ((sndWord z).length = m.eval (fstWord z).length)) :=
    (inP_lenEq core_snd (core_polyExpr_of m core_fst)).of_eq fun z => by
      simp only [List.length_replicate]; apply Bool.eq_iff_iff.mpr; simp
  have hcomb : InModP p (fun z => decide ((sndWord z).length = m.eval (fstWord z).length) && !Lnz z) :=
    ol93_modp_closed_and_not hp hlenP hLnz
  rcases hcomb with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun z => ?_⟩
  rw [← hspec z]
  apply Bool.eq_iff_iff.mpr
  simp only [uptoEqLang, Lnz, uptoCountFn, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨hlen, hmod⟩
    refine ⟨hlen, ?_⟩
    simp only [hlen, ↓reduceIte, decide_eq_false_iff_not, not_not]
    have hr_lt : r.val < p := r.isLt
    by_cases hr0 : r.val = 0
    · simp only [shift, hr0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
      omega
    · have hsh : shift = p - r.val := Nat.mod_eq_of_lt (by omega)
      rw [hsh, Nat.add_mod, hmod]
      have : r.val + (p - r.val) = p := by omega
      have h1 : (r.val + (p - r.val) % p) % p = (r.val + (p - r.val)) % p := by
        rw [Nat.add_mod_mod]
      rw [h1, this, Nat.mod_self]
  · rintro ⟨hlen, hzero⟩
    simp only [hlen, ↓reduceIte, decide_eq_false_iff_not, not_not] at hzero
    refine ⟨hlen, ?_⟩
    have hr_lt : r.val < p := r.isLt
    by_cases hr0 : r.val = 0
    · simp only [shift, hr0, Nat.sub_zero, Nat.mod_self, Nat.add_zero] at hzero
      omega
    · have hsh : shift = p - r.val := Nat.mod_eq_of_lt (by omega)
      rw [hsh] at hzero
      have hm_lt : uptoCount V (fstWord z) (m.eval (fstWord z).length) (natOfWord (sndWord z)) % p < p :=
        Nat.mod_lt _ hp.pos
      have hmod_sum : (uptoCount V (fstWord z) (m.eval (fstWord z).length) (natOfWord (sndWord z)) % p +
          (p - r.val)) % p = 0 := by
        simpa only [Nat.mod_add_mod] using hzero
      have hlt2p : uptoCount V (fstWord z) (m.eval (fstWord z).length) (natOfWord (sndWord z)) % p +
          (p - r.val) < 2 * p := by omega
      by_cases hge : p ≤ uptoCount V (fstWord z) (m.eval (fstWord z).length) (natOfWord (sndWord z)) % p +
          (p - r.val)
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod_sum
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod_sum
        omega

/-- Helper step for `addMissingWordList`: pops one string `q` from `rem` and prepends it to `pos`
if `q` is not already present in `pos`. -/
private def addMissingStep (_b : Bool) (acc _ctx : Word) : Word :=
  let rem := fstWord acc
  let pos := sndWord acc
  if isPairWord rem then
    let q := fstWord rem
    let nextPos := if memWordList q pos then pos else pairWord q pos
    pairWord (sndWord rem) nextPos
  else
    acc

/-- Append every string in `decodeWordList xs` that is not already in `decodeWordList pos` onto
`pos`, maintaining deduplication without sorting. -/
def addMissingWordList (xs pos : Word) : Word :=
  sndWord (xs.foldl (fun acc b => addMissingStep b acc (pairWord xs pos)) (pairWord xs pos))

/-- `addMissingWordList` is computable in `CorePolyTimeFn`. -/
theorem core_addMissingWordList {fxs fpos : Word → Word}
    (hxs : CorePolyTimeFn fxs) (hpos : CorePolyTimeFn fpos) :
    CorePolyTimeFn (fun x => addMissingWordList (fxs x) (fpos x)) := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hpos' := core_snd_of hacc
  have hq := core_fst_of hrem
  have htail := core_snd_of hrem
  have hisP : CorePolyTimeFn (fun p => [isPairWord (fstWord (fstWord (sndWord p)))]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hrem
  have hmem := core_memWordList hq hpos'
  have hnextPos := core_iteBool hmem hpos' (core_pair hq hpos')
  have hstep : CorePolyTimeFn (fun p =>
      addMissingStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hisP (core_pair htail hnextPos) hacc).of_eq fun _ => rfl
  have hloop2 := core_loopBits_bounded core_fst (core_pair core_fst core_snd) hstep
    (fun ctx acc => ∃ rem pos : Word, acc = pairWord rem pos ∧
      rem.length + pos.length ≤ (fstWord ctx).length + (sndWord ctx).length)
    4 1
    (fun ctx => ⟨fstWord ctx, sndWord ctx, rfl, Nat.le_refl _⟩)
    (fun ctx _ acc ⟨rem, pos, hacc_eq, hsum⟩ => by
      subst hacc_eq
      have h1 := fstWord_length_le ctx
      have h2 := sndWord_length_le ctx
      have hbound : (pairWord rem pos).length ≤ 4 * (ctx.length + 1) ^ 1 := by
        rw [pairWord_length]; simp only [Nat.pow_one]; omega
      refine ⟨hbound, ?_⟩
      cases hup : unpairWord rem with
      | none =>
          have hnp : isPairWord rem = false := by
            rw [Bool.eq_false_iff]; intro hb
            obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb
            simp [hup] at hxy
          exact ⟨rem, pos, by simp [addMissingStep, fstWord_pairWord, hnp], hsum⟩
      | some pr =>
          rcases pr with ⟨q, rest⟩
          have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨q, rest, hup⟩
          have hfst : fstWord rem = q := by simp [fstWord, hup]
          have hsnd : sndWord rem = rest := by simp [sndWord, hup]
          have hrem_eq : rem = pairWord q rest := by
            have h1' : pairWord (fstWord rem) (sndWord rem) = rem := by
              simpa only [isPairWord, beq_iff_eq] using hp
            rw [hfst, hsnd] at h1'; exact h1'.symm
          have hrem_len : rem.length = 2 * q.length + 1 + rest.length := by
            rw [hrem_eq, pairWord_length]; omega
          simp only [addMissingStep, fstWord_pairWord, sndWord_pairWord, hp, ↓reduceIte, hfst, hsnd]
          split_ifs
          · exact ⟨rest, pos, rfl, by omega⟩
          · refine ⟨rest, pairWord q pos, rfl, ?_⟩
            rw [pairWord_length]; omega)
  exact (core_comp (core_snd_of hloop2) (core_pair hxs hpos)).of_eq fun x => by
    simp only [addMissingWordList, fstWord_pairWord, sndWord_pairWord]

/-- Exact specification of `addMissingWordList`: preserves canonical encoding, deduplication,
membership monotonicity, length bound, and strictly increases cardinality whenever `xs` contains
at least one element absent from `pos`. -/
theorem addMissingWordList_spec (xs pos : Word)
    (hpos_enc : pos = encodeWordList (decodeWordList pos))
    (hpos_nd : (decodeWordList pos).Nodup) :
    let res := addMissingWordList xs pos
    res = encodeWordList (decodeWordList res) ∧
    (decodeWordList res).Nodup ∧
    res.length ≤ xs.length + pos.length ∧
    (∀ q : Word, q ∈ decodeWordList res ↔ q ∈ decodeWordList xs ∨ q ∈ decodeWordList pos) ∧
    (decodeWordList pos).length ≤ (decodeWordList res).length ∧
    ((∃ q ∈ decodeWordList xs, q ∉ decodeWordList pos) →
      (decodeWordList pos).length < (decodeWordList res).length) := by
  have hfold : ∀ (bs : Word) (ctx rem pos0 : Word),
      pos0 = encodeWordList (decodeWordList pos0) →
      (decodeWordList pos0).Nodup →
      let res := sndWord (bs.foldl (fun acc b => addMissingStep b acc ctx) (pairWord rem pos0))
      res = encodeWordList (decodeWordList res) ∧
      (decodeWordList res).Nodup ∧
      res.length ≤ rem.length + pos0.length ∧
      (∀ q : Word, q ∈ decodeWordList res ↔
        q ∈ decodeWordListAux bs.length rem ∨ q ∈ decodeWordList pos0) ∧
      (decodeWordList pos0).length ≤ (decodeWordList res).length ∧
      ((∃ q ∈ decodeWordListAux bs.length rem, q ∉ decodeWordList pos0) →
        (decodeWordList pos0).length < (decodeWordList res).length) := by
    intro bs ctx
    induction bs with
    | nil =>
        intro rem pos0 henc hnd
        simp only [List.foldl_nil, sndWord_pairWord, List.length_nil, decodeWordListAux,
          List.not_mem_nil, false_or, false_and, exists_false, IsEmpty.forall_iff]
        exact ⟨henc, hnd, by omega, fun _ => trivial, Nat.le_refl _, trivial⟩
    | cons b bs ih =>
        intro rem pos0 henc hnd
        simp only [List.foldl_cons, List.length_cons, decodeWordListAux]
        cases hup : unpairWord rem with
        | none =>
            have hnp : isPairWord rem = false := by
              rw [Bool.eq_false_iff]; intro hb
              obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb
              simp [hup] at hxy
            have hst : addMissingStep b (pairWord rem pos0) ctx = pairWord rem pos0 := by
              simp [addMissingStep, fstWord_pairWord, hnp]
            rw [hst]
            have hnil : decodeWordListAux bs.length rem = [] := by
              cases bs with
              | nil => rfl
              | cons _ _ => simp [decodeWordListAux, hup]
            simpa only [hnil] using ih rem pos0 henc hnd
        | some pr =>
            rcases pr with ⟨w, rest⟩
            have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
            have hfst : fstWord rem = w := by simp [fstWord, hup]
            have hsnd : sndWord rem = rest := by simp [sndWord, hup]
            have hrem_eq : rem = pairWord w rest := by
              have h1 : pairWord (fstWord rem) (sndWord rem) = rem := by
                simpa only [isPairWord, beq_iff_eq] using hp
              rw [hfst, hsnd] at h1; exact h1.symm
            have hrem_len : rem.length = 2 * w.length + 1 + rest.length := by
              rw [hrem_eq, pairWord_length]; omega
            by_cases hm : memWordList w pos0 = true
            · have hw_in : w ∈ decodeWordList pos0 := (memWordList_iff_mem w pos0).mp hm
              have hst : addMissingStep b (pairWord rem pos0) ctx = pairWord rest pos0 := by
                simp only [addMissingStep, fstWord_pairWord, sndWord_pairWord, hp, ↓reduceIte,
                  hfst, hsnd, hm]
              rw [hst]
              rcases ih rest pos0 henc hnd with ⟨h1, h2, h3, h4, h5, h6⟩
              refine ⟨h1, h2, by omega, fun q => ?_, h5, ?_⟩
              · rw [h4 q, List.mem_cons]
                constructor
                · rintro (hq | hq)
                  · exact Or.inl (Or.inr hq)
                  · exact Or.inr hq
                · rintro ((rfl | hq) | hq)
                  · exact Or.inr hw_in
                  · exact Or.inl hq
                  · exact Or.inr hq
              · rintro ⟨q, hq_mem, hq_not⟩
                rw [List.mem_cons] at hq_mem
                rcases hq_mem with rfl | hq_rest
                · exact absurd hw_in hq_not
                · exact h6 ⟨q, hq_rest, hq_not⟩
            · have hmf : memWordList w pos0 = false := Bool.eq_false_iff.mpr hm
              have hw_not : w ∉ decodeWordList pos0 := fun hmem =>
                hm ((memWordList_iff_mem w pos0).mpr hmem)
              let pos1 := pairWord w pos0
              have hst : addMissingStep b (pairWord rem pos0) ctx = pairWord rest pos1 := by
                simp only [addMissingStep, fstWord_pairWord, sndWord_pairWord, hp, ↓reduceIte,
                  hfst, hsnd, hmf, Bool.false_eq_true, pos1]
              rw [hst]
              have hdec1 : decodeWordList pos1 = w :: decodeWordList pos0 := by
                have hpos1_enc : pos1 = encodeWordList (w :: decodeWordList pos0) := by
                  simp only [pos1, encodeWordList, ← henc]
                rw [hpos1_enc, decodeWordList_encodeWordList]
              have henc1 : pos1 = encodeWordList (decodeWordList pos1) := by
                rw [hdec1]; simp only [encodeWordList, pos1, ← henc]
              have hnd1 : (decodeWordList pos1).Nodup := by
                rw [hdec1]; exact List.nodup_cons.mpr ⟨hw_not, hnd⟩
              have hlen1 : pos1.length = 2 * w.length + 1 + pos0.length := by
                simp only [pos1, pairWord_length]; omega
              rcases ih rest pos1 henc1 hnd1 with ⟨h1, h2, h3, h4, h5, _h6⟩
              refine ⟨h1, h2, by omega, fun q => ?_, ?_, ?_⟩
              · rw [h4 q, hdec1, List.mem_cons, List.mem_cons]
                constructor
                · rintro (hq | rfl | hq)
                  · exact Or.inl (Or.inr hq)
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inr hq
                · rintro ((rfl | hq) | hq)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl hq
                  · exact Or.inr (Or.inr hq)
              · rw [hdec1, List.length_cons] at h5; omega
              · intro _
                rw [hdec1, List.length_cons] at h5; omega
  exact hfold xs (pairWord xs pos) xs pos hpos_enc hpos_nd

/-- Every word decoded from an encoded word list `zs` has length at most `zs.length`. -/
theorem mem_decodeWordList_length_le {q zs : Word} (hq : q ∈ decodeWordList zs) :
    q.length ≤ zs.length := by
  have haux : ∀ (fuel : Nat) (z : Word), q ∈ decodeWordListAux fuel z → q.length ≤ z.length := by
    intro fuel
    induction fuel with
    | zero => intro z h; simp [decodeWordListAux] at h
    | succ f ih =>
        intro z h
        simp only [decodeWordListAux] at h
        cases hup : unpairWord z with
        | none => simp [hup] at h
        | some pr =>
            rcases pr with ⟨w, rest⟩
            simp only [hup, List.mem_cons] at h
            have hp : isPairWord z = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
            have hfst : fstWord z = w := by simp [fstWord, hup]
            have hsnd : sndWord z = rest := by simp [sndWord, hup]
            have hz_eq : z = pairWord w rest := by
              have h1 : pairWord (fstWord z) (sndWord z) = z := by
                simpa only [isPairWord, beq_iff_eq] using hp
              rw [hfst, hsnd] at h1; exact h1.symm
            have hz_len : z.length = 2 * w.length + 1 + rest.length := by
              rw [hz_eq, pairWord_length]; omega
            rcases h with rfl | hrest
            · omega
            · have := ih rest hrest; omega
  exact haux zs.length zs hq

/-- Step helper for `msbBinarySearchFst`. -/
private def msbSearchFstStep (pred : Word → Word → Bool) (_ : Bool) (acc ctx : Word) : Word :=
  let pref := fstWord acc
  let rem := sndWord acc
  if rem.isEmpty then acc
  else
    let mid := pref ++ true :: List.replicate rem.tail.length false
    if pred ctx mid then pairWord (pref ++ [true]) rem.tail
    else pairWord (pref ++ [false]) rem.tail

/-- MSB-first binary search over `[0, 2^(m(|fstWord ctx|)) - 1]` using the length budget determined
by `fstWord ctx` rather than the full auxiliary context `ctx`. -/
def msbBinarySearchFst (m : PolyExpr) (pred : Word → Word → Bool) (ctx : Word) : Word :=
  let bud := List.replicate (m.eval (fstWord ctx).length) true
  fstWord (bud.foldl (fun acc bit => msbSearchFstStep pred bit acc ctx) (pairWord [] bud))

/-- `msbBinarySearchFst m pred` is computable in `CorePolyTimeFn` whenever `pred` is in `InP`. -/
theorem core_msbBinarySearchFst (m : PolyExpr) {pred : Word → Word → Bool}
    (hpred : InP (fun p => pred (fstWord p) (sndWord p))) :
    CorePolyTimeFn (msbBinarySearchFst m pred) := by
  have hacc := core_fst_of core_snd
  have hctx := core_snd_of core_snd
  have hpref := core_fst_of hacc
  have hrem := core_snd_of hacc
  have hrtail := core_tailW_of hrem
  have hmid : CorePolyTimeFn (fun p =>
      fstWord (fstWord (sndWord p)) ++ true :: List.replicate (sndWord (fstWord (sndWord p))).tail.length false) :=
    core_append hpref (core_consBit_of (core_replicateFalse hrtail) true)
  have hcond : InP (fun p =>
      pred (sndWord (sndWord p))
        (fstWord (fstWord (sndWord p)) ++
          true :: List.replicate (sndWord (fstWord (sndWord p))).tail.length false)) :=
    (inP_comp hpred (core_pair hctx hmid)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun p =>
      msbSearchFstStep pred ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_iteBool hcond
        (core_pair (core_append hpref (core_const [true])) hrtail)
        (core_pair (core_append hpref (core_const [false])) hrtail))).of_eq fun _ => rfl
  rcases m.exists_dom with ⟨cm, dm, hdm⟩
  have hbud := core_polyExpr_of m core_fst
  have hloop := core_loopBits_bounded hbud (core_pair (core_const []) hbud) hstep
    (fun ctx acc => ∃ pref rem, acc = pairWord pref rem ∧
      pref.length + rem.length = m.eval (fstWord ctx).length) (3 * cm + 2) dm
    (fun ctx => ⟨[], List.replicate (m.eval (fstWord ctx).length) true, rfl, by simp⟩)
    (fun ctx _ acc ⟨pref, rem, hacc_eq, hl⟩ => by
      subst hacc_eq
      have hml := m.mono (fstWord_length_le ctx)
      have hlen := hdm ctx.length
      have h1 : 1 ≤ (ctx.length + 1) ^ dm := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by
        rw [pairWord_length]
        have : (3 * cm + 2) * (ctx.length + 1) ^ dm =
            3 * (cm * (ctx.length + 1) ^ dm) + 2 * (ctx.length + 1) ^ dm := by ring
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨pref, [], by simp [msbSearchFstStep, sndWord_pairWord], hl⟩
      | cons _ rs =>
          simp only [msbSearchFstStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          split_ifs
          · refine ⟨pref ++ [true], rs, rfl, ?_⟩
            simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega
          · refine ⟨pref ++ [false], rs, rfl, ?_⟩
            simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega)
  exact (core_fst_of hloop).of_eq fun _ => rfl

/-- Unconditional output length of `msbBinarySearchFst`. -/
theorem msbBinarySearchFst_length (m : PolyExpr) (pred : Word → Word → Bool) (ctx : Word) :
    (msbBinarySearchFst m pred ctx).length = m.eval (fstWord ctx).length := by
  have hinv : ∀ (k : Nat) (pref : Word),
      (fstWord ((List.replicate k true).foldl
        (fun acc b => msbSearchFstStep pred b acc ctx)
        (pairWord pref (List.replicate k true)))).length = pref.length + k := by
    intro k
    induction k with
    | zero => intro pref; simp
    | succ k ih =>
        intro pref
        simp only [List.replicate_succ, List.foldl_cons]
        by_cases hmid : pred ctx (pref ++ true :: List.replicate k false) = true
        · have hst : msbSearchFstStep pred true (pairWord pref (true :: List.replicate k true)) ctx =
              pairWord (pref ++ [true]) (List.replicate k true) := by
            simp only [msbSearchFstStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_replicate, hmid]
          rw [hst, ih]; simp; omega
        · have hmidf : pred ctx (pref ++ true :: List.replicate k false) = false :=
            Bool.eq_false_iff.mpr hmid
          have hst : msbSearchFstStep pred true (pairWord pref (true :: List.replicate k true)) ctx =
              pairWord (pref ++ [false]) (List.replicate k true) := by
            simp only [msbSearchFstStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_replicate, hmidf]
          rw [hst, ih]; simp; omega
  simpa [msbBinarySearchFst] using hinv (m.eval (fstWord ctx).length) []

/-- Exact soundness and boundary specification of `msbBinarySearchFst`. -/
theorem msbBinarySearchFst_spec (m : PolyExpr) (pred : Word → Word → Bool) (ctx : Word)
    (h0 : pred ctx (List.replicate (m.eval (fstWord ctx).length) false) = true)
    (h1 : pred ctx (List.replicate (m.eval (fstWord ctx).length) true) = false) :
    let w := msbBinarySearchFst m pred ctx
    w.length = m.eval (fstWord ctx).length ∧
    pred ctx w = true ∧
    natOfWord w + 1 < 2 ^ (m.eval (fstWord ctx).length) ∧
    pred ctx (incFixedWord w) = false := by
  let len := m.eval (fstWord ctx).length
  have hinv : ∀ (k : Nat) (pref : Word), pref.length + k = len →
      pred ctx (pref ++ List.replicate k false) = true →
      (pref.all id = true ∨ pred ctx (incFixedWord (pref ++ List.replicate k true)) = false) →
      let res := fstWord ((List.replicate k true).foldl
        (fun acc b => msbSearchFstStep pred b acc ctx)
        (pairWord pref (List.replicate k true)))
      res.length = len ∧ pred ctx res = true ∧
      (res.all id = true ∨ pred ctx (incFixedWord res) = false) := by
    intro k
    induction k with
    | zero =>
        intro pref hlen hp0 hright
        simp only [List.replicate_zero, List.foldl_nil, fstWord_pairWord, List.append_nil] at hp0 hright ⊢
        exact ⟨by omega, hp0, hright⟩
    | succ k ih =>
        intro pref hlen hp0 hright
        simp only [List.replicate_succ, List.foldl_cons, msbSearchFstStep, fstWord_pairWord,
          sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          List.length_replicate]
        by_cases hmid : pred ctx (pref ++ true :: List.replicate k false) = true
        · simp only [hmid, ↓reduceIte]
          apply ih (pref ++ [true]) (by simp; omega)
          · simpa only [List.append_assoc, List.singleton_append] using hmid
          · rcases hright with hall | hinc
            · left; simp [hall]
            · right; simpa only [List.append_assoc, List.singleton_append, List.replicate_succ] using hinc
        · have hmidf : pred ctx (pref ++ true :: List.replicate k false) = false :=
            Bool.eq_false_iff.mpr hmid
          simp only [hmidf, Bool.false_eq_true, ↓reduceIte]
          apply ih (pref ++ [false]) (by simp; omega)
          · simpa only [List.append_assoc, List.singleton_append, List.replicate_succ] using hp0
          · right
            rw [List.append_assoc, List.singleton_append, incFixedWord_mid]
            exact hmidf
  have hfin := hinv len [] (by simp) (by simpa using h0) (Or.inl rfl)
  change let w := fstWord ((List.replicate len true).foldl
      (fun acc b => msbSearchFstStep pred b acc ctx) (pairWord [] (List.replicate len true)))
    w.length = len ∧ pred ctx w = true ∧ natOfWord w + 1 < 2 ^ len ∧ pred ctx (incFixedWord w) = false
  set w := fstWord ((List.replicate len true).foldl
      (fun acc b => msbSearchFstStep pred b acc ctx) (pairWord [] (List.replicate len true)))
  rcases hfin with ⟨hwlen, hwt, hright⟩
  have hrep_all : ∀ u : Word, u.all id = true → u = List.replicate u.length true := by
    intro u
    induction u with
    | nil => intro _; rfl
    | cons b bs ih =>
        intro h
        simp only [List.all_cons, id_eq, Bool.and_eq_true] at h
        rw [h.1, List.length_cons, List.replicate_succ]
        congr 1; exact ih h.2
  have hnotall : w.all id ≠ true := by
    intro hall
    have heq := hrep_all w hall
    rw [hwlen] at heq
    rw [heq] at hwt
    rw [h1] at hwt; cases hwt
  refine ⟨hwlen, hwt, ?_, ?_⟩
  · have hlt := natOfWord_lt w
    rw [hwlen] at hlt
    have hlt_max : natOfWord w < 2 ^ len - 1 := by
      by_contra hge
      have heq_val : natOfWord w = 2 ^ len - 1 := by omega
      have hrep : w = List.replicate len true := by
        have e1 := wordOfFin_finOfWord len w hwlen
        have e2 := wordOfFin_finOfWord len (List.replicate len true) List.length_replicate
        rw [← e1, ← e2]
        congr 1; apply Fin.ext; simp [finOfWord, heq_val, natOfWord_replicate_true]
      rw [hrep] at hnotall; exact hnotall (by simp)
    omega
  · rcases hright with hall | hinc
    · exact absurd hall hnotall
    · exact hinc

/-- Unconditional Ogiwara–Lozano (1993) conjunctive sparse-hardness collapse for `Mod_p P`
(`p` prime): if every `Mod_p P` language reduces via an unbounded-arity conjunctive reduction
`≤_c^p` to a sparse oracle `S`, then `Mod_p P = P` (with no `NP`-hardness hypothesis). -/
theorem ol93_modp_ctt_sparse_implies_eq_P
    {p : Nat} (hp : Nat.Prime p) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InModP p L → ReducesCTT L S) :
    ∀ L : Lang, InModP p L → InP L := by
  intro L hL
  rcases hL with ⟨fL, ⟨m, V, hV, hfL⟩, hLspec⟩
  rcases hS.exists_upto_finset with ⟨cS, dS, hSfin⟩
  have hAll : ∀ r : Fin p, ∃ qL : Word → Word, CorePolyTimeFn qL ∧
      ∀ z : Word, uptoEqLang p m V r z = decide (∀ q ∈ decodeWordList (qL z), S q = true) :=
    fun r => hHard (uptoEqLang p m V r) (uptoEqLang_in_modP hp m hV r)
  choose qList hqCore hqSpec using hAll
  rcases exists_poly_bound_fin hqCore with ⟨cq, dq, hqBound⟩
  let lenPairP : PolyExpr := PolyExpr.pairLen m
  let qBoundP : PolyExpr := (PolyExpr.monomial cq dq).comp lenPairP
  let sCardP : PolyExpr := (PolyExpr.monomial cS dS).comp qBoundP
  let stepsP : PolyExpr := PolyExpr.add sCardP (PolyExpr.const 1)
  have hqLen : ∀ (x w : Word) (r : Fin p), w.length = m.eval x.length →
      (qList r (pairWord x w)).length ≤ qBoundP.eval x.length := by
    intro x w r hw
    have h1 := hqBound (pairWord x w) r
    have h2 : (pairWord x w).length ≤ lenPairP.eval x.length := by
      rw [pairWord_length, PolyExpr.eval_pairLen]; omega
    have h3 : cq * ((pairWord x w).length + 1) ^ dq ≤ qBoundP.eval x.length := by
      simp only [qBoundP, PolyExpr.eval_comp, PolyExpr.eval_monomial]
      exact Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq)
    omega
  let coversR : Fin p → Word → Word → Word → Bool := fun r x pos w =>
    (decodeWordList (qList r (pairWord x w))).all (fun q => memWordList q pos)
  have hcoversR_P : ∀ r : Fin p, InP (fun p0 =>
      coversR r (fstWord (fstWord p0)) (sndWord (fstWord p0)) (sndWord p0)) := by
    intro r
    have hctx := core_fst
    have hx := core_fst_of hctx
    have hw := core_snd
    have hqL := core_comp (hqCore r) (core_pair hx hw)
    have hmem : InP (fun p1 => memWordList (sndWord p1) (sndWord (fstWord (fstWord p1)))) :=
      core_memWordList core_snd (core_snd_of (core_fst_of core_fst))
    exact (inP_allWordList (P := fun p0 q => memWordList q (sndWord (fstWord p0)))
      hqL hmem).of_eq fun _ => rfl
  let known : Word → Word → Word → Bool := fun x pos w =>
    (List.finRange p).any (fun r => coversR r x pos w)
  have hknown_P : InP (fun p0 =>
      known (fstWord (fstWord p0)) (sndWord (fstWord p0)) (sndWord p0)) :=
    inP_listAny (List.finRange p)
      (fun r p0 => coversR r (fstWord (fstWord p0)) (sndWord (fstWord p0)) (sndWord p0))
      (fun r _ => hcoversR_P r)
  let chooseNextQList : Word → Word → Word → Word := fun x pos w =>
    let wNext := incFixedWord w
    let bit := if V (pairWord x wNext) then 1 else 0
    (List.finRange p).foldl
      (fun acc r =>
        if coversR r x pos w then
          qList ⟨(r.val + bit) % p, Nat.mod_lt _ hp.pos⟩ (pairWord x wNext)
        else acc)
      []
  have hchoose_core : CorePolyTimeFn (fun p0 =>
      chooseNextQList (fstWord (fstWord p0)) (sndWord (fstWord p0)) (sndWord p0)) := by
    have hctx := core_fst
    have hx := core_fst_of hctx
    have hw := core_snd
    have hwNext := core_comp core_incFixedWord hw
    have hbitP : InP (fun p0 => V (pairWord (fstWord (fstWord p0)) (incFixedWord (sndWord p0)))) :=
      inP_comp hV (core_pair hx hwNext)
    suffices ∀ (rs : List (Fin p)) (base : Word → Word), CorePolyTimeFn base →
        CorePolyTimeFn (fun p0 =>
          rs.foldl (fun acc r =>
            if coversR r (fstWord (fstWord p0)) (sndWord (fstWord p0)) (sndWord p0) then
              qList ⟨(r.val + if V (pairWord (fstWord (fstWord p0)) (incFixedWord (sndWord p0)))
                then 1 else 0) % p, Nat.mod_lt _ hp.pos⟩
                (pairWord (fstWord (fstWord p0)) (incFixedWord (sndWord p0)))
            else acc) (base p0)) by
      exact this (List.finRange p) (fun _ => []) (core_const [])
    intro rs
    induction rs with
    | nil => intro base hb; exact hb
    | cons r rs ih =>
        intro base hb
        simp only [List.foldl_cons]
        apply ih
        have hq0 := core_comp (hqCore ⟨(r.val + 0) % p, Nat.mod_lt _ hp.pos⟩) (core_pair hx hwNext)
        have hq1 := core_comp (hqCore ⟨(r.val + 1) % p, Nat.mod_lt _ hp.pos⟩) (core_pair hx hwNext)
        have hqBit := core_iteBool hbitP hq1 hq0
        exact (core_iteBool (hcoversR_P r) hqBit hb).of_eq fun p0 => by
          by_cases hc : coversR r (fstWord (fstWord p0)) (sndWord (fstWord p0)) (sndWord p0) = true
          · cases V (pairWord (fstWord (fstWord p0)) (incFixedWord (sndWord p0))) <;>
              simp [hc]
          · have hcf : coversR r (fstWord (fstWord p0)) (sndWord (fstWord p0)) (sndWord p0) = false :=
              Bool.eq_false_iff.mpr hc
            simp [hcf]
  have hchoose_len : ∀ (x pos w : Word), w.length = m.eval x.length →
      (chooseNextQList x pos w).length ≤ qBoundP.eval x.length := by
    intro x pos w hw
    have hwN : (incFixedWord w).length = m.eval x.length := by simp [hw]
    suffices ∀ (rs : List (Fin p)) (base : Word), base.length ≤ qBoundP.eval x.length →
        (rs.foldl (fun acc r =>
          if coversR r x pos w then
            qList ⟨(r.val + if V (pairWord x (incFixedWord w)) then 1 else 0) % p, Nat.mod_lt _ hp.pos⟩
              (pairWord x (incFixedWord w))
          else acc) base).length ≤ qBoundP.eval x.length by
      exact this (List.finRange p) [] (Nat.zero_le _)
    intro rs
    induction rs with
    | nil => intro base hb; exact hb
    | cons r rs ih =>
        intro base hb
        simp only [List.foldl_cons]
        apply ih
        by_cases hc : coversR r x pos w = true
        · simp only [hc, ↓reduceIte]
          exact hqLen x (incFixedWord w) _ hwN
        · have hcf : coversR r x pos w = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          exact hb
  let initPos : Word → Word := fun x =>
    let w0 := List.replicate (m.eval x.length) false
    let r0 : Fin p := ⟨(if V (pairWord x w0) then 1 else 0) % p, Nat.mod_lt _ hp.pos⟩
    addMissingWordList (qList r0 (pairWord x w0)) []
  have hinitPos_core : CorePolyTimeFn initPos := by
    have hw0 := core_replicateFalse (core_polyExpr m)
    have hV0 := inP_comp hV (core_pair core_id hw0)
    have hq0 := core_comp (hqCore ⟨0 % p, Nat.mod_lt _ hp.pos⟩) (core_pair core_id hw0)
    have hq1 := core_comp (hqCore ⟨1 % p, Nat.mod_lt _ hp.pos⟩) (core_pair core_id hw0)
    have hqSel := core_iteBool hV0 hq1 hq0
    exact (core_addMissingWordList hqSel (core_const [])).of_eq fun x => by
      cases hVb : V (pairWord x (List.replicate (m.eval x.length) false)) <;>
        simp [initPos, hVb]
  let searchKnown : Word → Word :=
    msbBinarySearchFst m (fun ctx w' => known (fstWord ctx) (sndWord ctx) w')
  have hsearch_core : CorePolyTimeFn searchKnown :=
    core_msbBinarySearchFst m hknown_P
  let cttStep : Bool → Word → Word → Word := fun _b acc x =>
    let pos := fstWord acc
    let rem := sndWord acc
    if rem.isEmpty then acc
    else
      let wMax := List.replicate (m.eval x.length) true
      if known x pos wMax then pairWord pos rem.tail
      else
        let w := searchKnown (pairWord x pos)
        let nextQs := chooseNextQList x pos w
        pairWord (addMissingWordList nextQs pos) rem.tail
  have hcttStep_core : CorePolyTimeFn (fun p0 =>
      cttStep ((fstWord p0).headD false) (fstWord (sndWord p0)) (sndWord (sndWord p0))) := by
    have hacc := core_fst_of core_snd
    have hx := core_snd_of core_snd
    have hpos := core_fst_of hacc
    have hrem := core_snd_of hacc
    have hrtail := core_tailW_of hrem
    have hwMax := core_polyExpr_of m hx
    have hxp := core_pair hx hpos
    have hknownMax : InP (fun p0 =>
        known (sndWord (sndWord p0)) (fstWord (fstWord (sndWord p0)))
          (List.replicate (m.eval (sndWord (sndWord p0)).length) true)) :=
      (inP_comp hknown_P (core_pair hxp hwMax)).of_eq fun p0 => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hw := core_comp hsearch_core hxp
    have hnextQs : CorePolyTimeFn (fun p0 =>
        chooseNextQList (sndWord (sndWord p0)) (fstWord (fstWord (sndWord p0)))
          (searchKnown (pairWord (sndWord (sndWord p0)) (fstWord (fstWord (sndWord p0)))))) :=
      (core_comp hchoose_core (core_pair hxp hw)).of_eq fun p0 => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hpos' := core_addMissingWordList hnextQs hpos
    exact (core_iteBool (core_isNil_of hrem) hacc
      (core_iteBool hknownMax (core_pair hpos hrtail) (core_pair hpos' hrtail))).of_eq
      fun _ => rfl
  -- Polynomial length bound for the discovery loop.
  rcases stepsP.exists_dom with ⟨cSt, dSt, hStDom⟩
  rcases qBoundP.exists_dom with ⟨cQ, dQ, hQDom⟩
  let degLoop : Nat := dSt + dQ + 1
  let cLoop : Nat := 2 * (cSt + 1) * cQ + cSt + 8
  have hbud := core_polyExpr stepsP
  have hinitLoop : CorePolyTimeFn (fun x => pairWord (initPos x) (List.replicate (stepsP.eval x.length) true)) :=
    core_pair hinitPos_core hbud
  have hloop_core := core_loopBits_bounded hbud hinitLoop hcttStep_core
    (fun x acc => ∃ (t : Nat) (pos rem : Word),
      acc = pairWord pos rem ∧
      t + rem.length = stepsP.eval x.length ∧
      pos = encodeWordList (decodeWordList pos) ∧
      (decodeWordList pos).Nodup ∧
      pos.length ≤ (t + 1) * qBoundP.eval x.length)
    cLoop degLoop
    (fun x => by
      let w0 := List.replicate (m.eval x.length) false
      let r0 : Fin p := ⟨(if V (pairWord x w0) then 1 else 0) % p, Nat.mod_lt _ hp.pos⟩
      have hsp := addMissingWordList_spec (qList r0 (pairWord x w0)) [] rfl List.nodup_nil
      have hql := hqLen x w0 r0 List.length_replicate
      have hlen0 : (initPos x).length ≤ (qList r0 (pairWord x w0)).length + 0 := hsp.2.2.1
      refine ⟨0, initPos x, List.replicate (stepsP.eval x.length) true, rfl, by simp,
        hsp.1, hsp.2.1, ?_⟩
      simp only [Nat.zero_add, Nat.one_mul]; omega)
    (fun x _ acc ⟨t, pos, rem, hacc_eq, htrem, henc, hnd, hplen⟩ => by
      subst hacc_eq
      have h1_st : 1 ≤ (x.length + 1) ^ dSt := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h1_q : 1 ≤ (x.length + 1) ^ dQ := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h1_deg : 1 ≤ (x.length + 1) ^ degLoop := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpow_mul : (x.length + 1) ^ dSt * (x.length + 1) ^ dQ ≤ (x.length + 1) ^ degLoop := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hpow_st : (x.length + 1) ^ dSt ≤ (x.length + 1) ^ degLoop :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hlen_acc : (pairWord pos rem).length ≤ cLoop * (x.length + 1) ^ degLoop := by
        rw [pairWord_length]
        have hS := hStDom x.length
        have hQ := hQDom x.length
        have ht1 : t + 1 ≤ (cSt + 1) * (x.length + 1) ^ dSt := by
          have : (cSt + 1) * (x.length + 1) ^ dSt = cSt * (x.length + 1) ^ dSt + (x.length + 1) ^ dSt := by ring
          omega
        have hpos_b : pos.length ≤ ((cSt + 1) * cQ) * (x.length + 1) ^ degLoop := by
          calc pos.length ≤ (t + 1) * qBoundP.eval x.length := hplen
            _ ≤ ((cSt + 1) * (x.length + 1) ^ dSt) * (cQ * (x.length + 1) ^ dQ) :=
                Nat.mul_le_mul ht1 hQ
            _ = ((cSt + 1) * cQ) * ((x.length + 1) ^ dSt * (x.length + 1) ^ dQ) := by ring
            _ ≤ ((cSt + 1) * cQ) * (x.length + 1) ^ degLoop :=
                Nat.mul_le_mul_left _ hpow_mul
        have hrem_b : rem.length ≤ cSt * (x.length + 1) ^ degLoop := by
          calc rem.length ≤ stepsP.eval x.length := by omega
            _ ≤ cSt * (x.length + 1) ^ dSt := hS
            _ ≤ cSt * (x.length + 1) ^ degLoop := Nat.mul_le_mul_left _ hpow_st
        have hcL : cLoop * (x.length + 1) ^ degLoop =
            2 * (((cSt + 1) * cQ) * (x.length + 1) ^ degLoop) +
            cSt * (x.length + 1) ^ degLoop + 8 * (x.length + 1) ^ degLoop := by
          simp only [cLoop]; ring
        omega
      refine ⟨hlen_acc, ?_⟩
      cases rem with
      | nil =>
          exact ⟨t, pos, [], by simp [cttStep, sndWord_pairWord], htrem, henc, hnd, hplen⟩
      | cons _ rs =>
          simp only [cttStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          by_cases hk : known x pos (List.replicate (m.eval x.length) true) = true
          · simp only [hk, ↓reduceIte]
            refine ⟨t + 1, pos, rs, rfl, by simp at htrem; omega, henc, hnd, ?_⟩
            have : (t + 1) * qBoundP.eval x.length ≤ (t + 1 + 1) * qBoundP.eval x.length :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · have hkf : known x pos (List.replicate (m.eval x.length) true) = false :=
              Bool.eq_false_iff.mpr hk
            simp only [hkf, Bool.false_eq_true, ↓reduceIte]
            set w := searchKnown (pairWord x pos)
            have hw_len : w.length = m.eval x.length := by
              simpa only [w, searchKnown, fstWord_pairWord] using
                msbBinarySearchFst_length m (fun ctx w' => known (fstWord ctx) (sndWord ctx) w')
                  (pairWord x pos)
            have hadd := addMissingWordList_spec (chooseNextQList x pos w) pos henc hnd
            have hclen := hchoose_len x pos w hw_len
            refine ⟨t + 1, addMissingWordList (chooseNextQList x pos w) pos, rs, rfl,
              by simp at htrem; omega, hadd.1, hadd.2.1, ?_⟩
            have hstep_mul : (t + 1 + 1) * qBoundP.eval x.length =
                qBoundP.eval x.length + (t + 1) * qBoundP.eval x.length := by ring
            omega)
  let finalPos : Word → Word := fun x =>
    fstWord ((List.replicate (stepsP.eval x.length) true).foldl
      (fun acc b => cttStep b acc x)
      (pairWord (initPos x) (List.replicate (stepsP.eval x.length) true)))
  have hfinalPos_core : CorePolyTimeFn finalPos :=
    (core_fst_of hloop_core).of_eq fun _ => rfl
  let dec : Lang := fun x =>
    !coversR ⟨0, hp.pos⟩ x (finalPos x) (List.replicate (m.eval x.length) true)
  have hdec_P : InP dec := by
    have hcov0 : InP (fun x => coversR ⟨0, hp.pos⟩ x (finalPos x) (List.replicate (m.eval x.length) true)) :=
      (inP_comp (hcoversR_P ⟨0, hp.pos⟩)
        (core_pair (core_pair core_id hfinalPos_core) (core_polyExpr m))).of_eq fun x => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact (inP_not hcov0).of_eq fun _ => rfl
  refine hdec_P.of_eq fun x => ?_
  -- Prove correctness of `finalPos x` by tracking soundness + strictly increasing cardinality.
  rcases hSfin (qBoundP.eval x.length) with ⟨T, hTmem, hTcard⟩
  have hTcard_le : T.card ≤ sCardP.eval x.length := by
    simpa only [sCardP, PolyExpr.eval_comp, PolyExpr.eval_monomial] using hTcard
  have hcovers_sound : ∀ (pos w : Word) (r : Fin p),
      (∀ q ∈ decodeWordList pos, S q = true) →
      w.length = m.eval x.length →
      coversR r x pos w = true →
      uptoCount V x (m.eval x.length) (natOfWord w) % p = r.val := by
    intro pos w r hposS hw hcov
    have hall : ∀ q ∈ decodeWordList (qList r (pairWord x w)), S q = true := by
      intro q hq
      have hmem : memWordList q pos = true := by
        simp only [coversR, List.all_eq_true] at hcov
        exact hcov q hq
      exact hposS q ((memWordList_iff_mem q pos).mp hmem)
    have hup := hqSpec r (pairWord x w)
    have hdecT : decide (∀ q ∈ decodeWordList (qList r (pairWord x w)), S q = true) = true :=
      decide_eq_true hall
    rw [hdecT] at hup
    simp only [uptoEqLang, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq] at hup
    exact hup.2
  have hchoose_spec : ∀ (pos w : Word) (r : Fin p),
      (∀ q ∈ decodeWordList pos, S q = true) →
      w.length = m.eval x.length →
      coversR r x pos w = true →
      chooseNextQList x pos w =
        qList ⟨(r.val + if V (pairWord x (incFixedWord w)) then 1 else 0) % p, Nat.mod_lt _ hp.pos⟩
          (pairWord x (incFixedWord w)) := by
    intro pos w r hposS hw hcov
    have huniq : ∀ r' : Fin p, coversR r' x pos w = true → r' = r := by
      intro r' hr'
      have h1 := hcovers_sound pos w r hposS hw hcov
      have h2 := hcovers_sound pos w r' hposS hw hr'
      exact Fin.ext (by omega)
    let target := qList ⟨(r.val + if V (pairWord x (incFixedWord w)) then 1 else 0) % p,
      Nat.mod_lt _ hp.pos⟩ (pairWord x (incFixedWord w))
    have hfold_uniq : ∀ (rs : List (Fin p)) (acc : Word),
        (r ∈ rs →
          rs.foldl (fun a r' =>
            if coversR r' x pos w then
              qList ⟨(r'.val + if V (pairWord x (incFixedWord w)) then 1 else 0) % p,
                Nat.mod_lt _ hp.pos⟩ (pairWord x (incFixedWord w))
            else a) acc = target) ∧
        (r ∉ rs →
          rs.foldl (fun a r' =>
            if coversR r' x pos w then
              qList ⟨(r'.val + if V (pairWord x (incFixedWord w)) then 1 else 0) % p,
                Nat.mod_lt _ hp.pos⟩ (pairWord x (incFixedWord w))
            else a) acc = acc) := by
      intro rs
      induction rs with
      | nil => intro acc; exact ⟨fun h => by simp at h, fun _ => rfl⟩
      | cons r' rs ih =>
          intro acc
          simp only [List.foldl_cons, List.mem_cons]
          by_cases hrr : r' = r
          · subst hrr
            simp only [hcov, ↓reduceIte]
            constructor
            · intro _
              by_cases hmem : r' ∈ rs
              · exact (ih target).1 hmem
              · exact (ih target).2 hmem
            · intro hnot; exact absurd (Or.inl trivial) hnot
          · have hcovf : coversR r' x pos w = false := by
              rw [Bool.eq_false_iff]; intro ht; exact hrr (huniq r' ht)
            simp only [hcovf, Bool.false_eq_true, ↓reduceIte]
            constructor
            · rintro (heq | hmem)
              · exact absurd heq.symm hrr
              · exact (ih acc).1 hmem
            · intro hnot
              exact (ih acc).2 (fun hm => hnot (Or.inr hm))
    exact (hfold_uniq (List.finRange p) []).1 (List.mem_finRange r)
  -- Initial soundness and `known x (initPos x) w0 = true`.
  let w0 := List.replicate (m.eval x.length) false
  let r0 : Fin p := ⟨(if V (pairWord x w0) then 1 else 0) % p, Nat.mod_lt _ hp.pos⟩
  have hq0_S : ∀ q ∈ decodeWordList (qList r0 (pairWord x w0)), S q = true := by
    have hup := hqSpec r0 (pairWord x w0)
    have htrue : uptoEqLang p m V r0 (pairWord x w0) = true := by
      simp only [uptoEqLang, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
      refine ⟨List.length_replicate, ?_⟩
      rw [natOfWord_replicate_false, uptoCount_zero, wordOfFin_zero]
    rw [htrue] at hup
    exact of_decide_eq_true hup.symm
  have hinit_spec := addMissingWordList_spec (qList r0 (pairWord x w0)) [] rfl List.nodup_nil
  have hinit_S : ∀ q ∈ decodeWordList (initPos x), S q = true ∧ q.length ≤ qBoundP.eval x.length := by
    intro q hq
    have hmem : q ∈ decodeWordList (qList r0 (pairWord x w0)) := by
      have := (hinit_spec.2.2.2.1 q).mp hq
      simpa [decodeWordList, decodeWordListAux] using this
    exact ⟨hq0_S q hmem, Nat.le_trans (mem_decodeWordList_length_le hmem)
      (hqLen x w0 r0 List.length_replicate)⟩
  have hinit_known0 : known x (initPos x) w0 = true := by
    simp only [known, List.any_eq_true, List.mem_finRange, true_and]
    refine ⟨r0, ?_⟩
    simp only [coversR, List.all_eq_true]
    intro q hq
    rw [memWordList_iff_mem]
    exact (hinit_spec.2.2.2.1 q).mpr (Or.inl hq)
  -- Main loop invariant tracking soundness, monotonicity of `known w0`, and cardinality progress.
  have hloop_inv : ∀ (k : Nat) (pos : Word),
      pos = encodeWordList (decodeWordList pos) →
      (decodeWordList pos).Nodup →
      (∀ q ∈ decodeWordList pos, S q = true ∧ q.length ≤ qBoundP.eval x.length) →
      known x pos w0 = true →
      let posEnd := fstWord ((List.replicate k true).foldl
        (fun acc b => cttStep b acc x) (pairWord pos (List.replicate k true)))
      posEnd = encodeWordList (decodeWordList posEnd) ∧
      (decodeWordList posEnd).Nodup ∧
      (∀ q ∈ decodeWordList posEnd, S q = true ∧ q.length ≤ qBoundP.eval x.length) ∧
      (known x posEnd (List.replicate (m.eval x.length) true) = true ∨
        (decodeWordList pos).length + k ≤ (decodeWordList posEnd).length) := by
    intro k
    induction k with
    | zero =>
        intro pos henc hnd hSinv _
        simp only [List.replicate_zero, List.foldl_nil, fstWord_pairWord, Nat.add_zero]
        exact ⟨henc, hnd, hSinv, Or.inr (Nat.le_refl _)⟩
    | succ k ih =>
        intro pos henc hnd hSinv hkw0
        simp only [List.replicate_succ, List.foldl_cons]
        by_cases hkMax : known x pos (List.replicate (m.eval x.length) true) = true
        · have hst : cttStep true (pairWord pos (true :: List.replicate k true)) x =
              pairWord pos (List.replicate k true) := by
            simp only [cttStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hkMax, List.tail_cons]
          rw [hst]
          have hstay : ∀ (j : Nat) (p0 : Word),
              known x p0 (List.replicate (m.eval x.length) true) = true →
              fstWord ((List.replicate j true).foldl
                (fun acc b => cttStep b acc x) (pairWord p0 (List.replicate j true))) = p0 := by
            intro j
            induction j with
            | zero => intro p0 _; simp
            | succ j ihj =>
                intro p0 hp0
                simp only [List.replicate_succ, List.foldl_cons]
                have hst' : cttStep true (pairWord p0 (true :: List.replicate j true)) x =
                    pairWord p0 (List.replicate j true) := by
                  simp only [cttStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte, hp0, List.tail_cons]
                rw [hst', ihj p0 hp0]
          rw [hstay k pos hkMax]
          exact ⟨henc, hnd, hSinv, Or.inl hkMax⟩
        · have hkMaxf : known x pos (List.replicate (m.eval x.length) true) = false :=
            Bool.eq_false_iff.mpr hkMax
          set w := searchKnown (pairWord x pos)
          set pos' := addMissingWordList (chooseNextQList x pos w) pos
          have hst : cttStep true (pairWord pos (true :: List.replicate k true)) x =
              pairWord pos' (List.replicate k true) := by
            simp only [cttStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hkMaxf, List.tail_cons, w, pos']
          rw [hst]
          -- Apply `msbBinarySearchFst_spec` to get transition `(w, incFixedWord w)`.
          have hsearch_sp := msbBinarySearchFst_spec m
            (fun ctx w' => known (fstWord ctx) (sndWord ctx) w') (pairWord x pos)
            (by simpa only [fstWord_pairWord, sndWord_pairWord] using hkw0)
            (by simpa only [fstWord_pairWord, sndWord_pairWord] using hkMaxf)
          simp only [fstWord_pairWord, sndWord_pairWord] at hsearch_sp
          rcases hsearch_sp with ⟨hwlen, hkw, hwlt, hkwNext_f⟩
          -- Extract the unique residue `r` covered at `w`.
          have hkw_ex := (List.any_eq_true.mp hkw)
          rcases hkw_ex with ⟨r, _, hcov_r⟩
          have hr_eq : uptoCount V x (m.eval x.length) (natOfWord w) % p = r.val :=
            hcovers_sound pos w r (fun q hq => (hSinv q hq).1) hwlen hcov_r
          let rNext : Fin p := ⟨(r.val + if V (pairWord x (incFixedWord w)) then 1 else 0) % p,
            Nat.mod_lt _ hp.pos⟩
          have hchoose_eq : chooseNextQList x pos w = qList rNext (pairWord x (incFixedWord w)) :=
            hchoose_spec pos w r (fun q hq => (hSinv q hq).1) hwlen hcov_r
          -- Verify `uptoEqLang p m V rNext (pairWord x (incFixedWord w)) = true`.
          have hupNext : uptoEqLang p m V rNext (pairWord x (incFixedWord w)) = true := by
            simp only [uptoEqLang, fstWord_pairWord, sndWord_pairWord, incFixedWord_length,
              decide_eq_true_eq]
            refine ⟨hwlen, ?_⟩
            rw [natOfWord_incFixedWord, hwlen, Nat.mod_eq_of_lt hwlt,
              uptoCount_succ V x (m.eval x.length) (natOfWord w) hwlt]
            have hword_inc : wordOfFin (m.eval x.length) ⟨natOfWord w + 1, hwlt⟩ = incFixedWord w := by
              have hlen_i : (incFixedWord w).length = m.eval x.length := by
                rw [incFixedWord_length, hwlen]
              have e := wordOfFin_finOfWord (m.eval x.length) (incFixedWord w) hlen_i
              rw [← e]; congr 1; apply Fin.ext
              simp only [finOfWord, natOfWord_incFixedWord]
              rw [hwlen, Nat.mod_eq_of_lt hwlt]
            rw [hword_inc, Nat.add_mod, hr_eq]
            simp only [rNext]
            rw [Nat.add_mod_mod]
          have hqNext_S : ∀ q ∈ decodeWordList (chooseNextQList x pos w), S q = true := by
            rw [hchoose_eq]
            have hspec := hqSpec rNext (pairWord x (incFixedWord w))
            rw [hupNext] at hspec
            exact of_decide_eq_true hspec.symm
          have hqNext_miss : ∃ q ∈ decodeWordList (chooseNextQList x pos w), q ∉ decodeWordList pos := by
            rw [hchoose_eq]
            have hnotcov : coversR rNext x pos (incFixedWord w) = false := by
              rw [Bool.eq_false_iff]; intro hc
              have : known x pos (incFixedWord w) = true := by
                simp only [known, List.any_eq_true, List.mem_finRange, true_and]
                exact ⟨rNext, hc⟩
              rw [hkwNext_f] at this; cases this
            simp only [coversR, List.all_eq_false] at hnotcov
            rcases hnotcov with ⟨q, hq_mem, hq_nf⟩
            refine ⟨q, hq_mem, fun hmem => ?_⟩
            have := (memWordList_iff_mem q pos).mpr hmem
            rw [this] at hq_nf; simp at hq_nf
          have hadd := addMissingWordList_spec (chooseNextQList x pos w) pos henc hnd
          have hpos'_S : ∀ q ∈ decodeWordList pos', S q = true ∧ q.length ≤ qBoundP.eval x.length := by
            intro q hq
            rcases (hadd.2.2.2.1 q).mp hq with hnew | hold
            · exact ⟨hqNext_S q hnew, Nat.le_trans (mem_decodeWordList_length_le hnew)
                (hchoose_len x pos w hwlen)⟩
            · exact hSinv q hold
          have hkw0' : known x pos' w0 = true := by
            simp only [known, List.any_eq_true, List.mem_finRange, true_and] at hkw0 ⊢
            rcases hkw0 with ⟨r', hr'⟩
            refine ⟨r', ?_⟩
            simp only [coversR, List.all_eq_true] at hr' ⊢
            intro q hq
            rw [memWordList_iff_mem]
            exact (hadd.2.2.2.1 q).mpr (Or.inr ((memWordList_iff_mem q pos).mp (hr' q hq)))
          have hlt_len : (decodeWordList pos).length < (decodeWordList pos').length :=
            hadd.2.2.2.2.2 hqNext_miss
          rcases ih pos' hadd.1 hadd.2.1 hpos'_S hkw0' with ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, h3, ?_⟩
          rcases h4 with hdone | hgrow
          · exact Or.inl hdone
          · exact Or.inr (by omega)
  rcases hloop_inv (stepsP.eval x.length) (initPos x) hinit_spec.1 hinit_spec.2.1 hinit_S hinit_known0 with
    ⟨_, hfin_nd, hfin_S, hfin_case⟩
  -- Rule out the growth branch by the cumulative sparsity bound `T.card ≤ sCardP.eval x.length`.
  have hfin_known : known x (finalPos x) (List.replicate (m.eval x.length) true) = true := by
    rcases hfin_case with hdone | hgrow
    · exact hdone
    · exfalso
      have hsub : ∀ q ∈ decodeWordList (finalPos x), q ∈ T := fun q hq =>
        (hTmem q).mpr ⟨(hfin_S q hq).2, (hfin_S q hq).1⟩
      have hcard_fin : (decodeWordList (finalPos x)).length ≤ T.card := by
        rw [← List.toFinset_card_of_nodup hfin_nd]
        exact Finset.card_le_card (fun q hq => hsub q (List.mem_toFinset.mp hq))
      change (decodeWordList (initPos x)).length + stepsP.eval x.length ≤
        (decodeWordList (finalPos x)).length at hgrow
      have hst_val : stepsP.eval x.length = sCardP.eval x.length + 1 := by simp [stepsP, PolyExpr.eval]
      omega
  -- Conclude `dec x = L x` from `hfin_known` and `uptoCount_top`.
  rw [hLspec x, hfL x]
  simp only [dec]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_true_eq]
  have htop_eq : uptoCount V x (m.eval x.length)
      (natOfWord (List.replicate (m.eval x.length) true)) =
      countWitnesses V x (m.eval x.length) := by
    rw [natOfWord_replicate_true, uptoCount_top]
  constructor
  · intro hcov0_f hmod0
    rcases List.any_eq_true.mp hfin_known with ⟨r, _, hcov_r⟩
    have hr_val := hcovers_sound (finalPos x) (List.replicate (m.eval x.length) true) r
      (fun q hq => (hfin_S q hq).1) List.length_replicate hcov_r
    rw [htop_eq, hmod0] at hr_val
    have hr0_eq : r = ⟨0, hp.pos⟩ := Fin.ext hr_val.symm
    subst hr0_eq
    rw [hcov_r] at hcov0_f; cases hcov0_f
  · intro hne
    rw [Bool.eq_false_iff]; intro hcov0_t
    have h0 := hcovers_sound (finalPos x) (List.replicate (m.eval x.length) true) ⟨0, hp.pos⟩
      (fun q hq => (hfin_S q hq).1) List.length_replicate hcov0_t
    rw [htop_eq] at h0
    exact hne h0

/-! ## Section 3: Downward Self-Reducible `Σ_2^P` Verification Engines (All `k : Nat`) -/

/-- Convenience constructor for `InSigmaP2`: a language `L` lies in `Σ_2^P` whenever `L x = true`
iff there exists a fixed-length witness `wA` (`|wA| = mA(|x|)`) such that a polynomial-time
predicate `Check x wA wU` holds for every fixed-length witness `wU` (`|wU| = mU(|x|)`). -/
theorem inSigmaP2_of_exists_forall {L : Lang} (mA mU : PolyExpr)
    (Check : Word → Word → Word → Bool)
    (hCheck : InP (fun p => Check (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p)))
    (hSpec : ∀ x : Word, L x = true ↔
      ∃ wA : Word, wA.length = mA.eval x.length ∧
        ∀ wU : Word, wU.length = mU.eval x.length → Check x wA wU = true) :
    InSigmaP2 L := by
  let F : Lang := fun z =>
    decide (∀ j : Fin (2 ^ mU.eval (fstWord z).length),
      Check (fstWord z) (sndWord z) (wordOfFin (mU.eval (fstWord z).length) j) = true)
  have hF_coNP : InCoNP F := by
    let Vbad : Lang := fun p =>
      let z := fstWord p
      let w := sndWord p
      let y := w.take (mU.eval (fstWord z).length)
      !Check (fstWord z) (sndWord z) y
    have hVbad_P : InP Vbad := by
      have hz := core_fst
      have hw := core_snd
      have hx := core_fst_of hz
      have hmbud := core_polyExpr_of mU hx
      have hy : CorePolyTimeFn (fun p => (sndWord p).take (mU.eval (fstWord (fstWord p)).length)) := by
        simpa only [List.length_replicate] using core_take hw hmbud
      have hC := inP_comp hCheck (core_pair hz hy)
      exact (inP_not hC).of_eq fun p => by
        simp only [Vbad, fstWord_pairWord, sndWord_pairWord]
    refine ⟨mU, Vbad, hVbad_P, fun z => ?_⟩
    have hm_le : mU.eval (fstWord z).length ≤ mU.eval z.length := mU.mono (fstWord_length_le z)
    simp only [F, Bool.not_eq_true', decide_eq_false_iff_not, not_forall]
    constructor
    · rintro ⟨j, hj⟩
      have hjf : Check (fstWord z) (sndWord z) (wordOfFin (mU.eval (fstWord z).length) j) = false :=
        Bool.eq_false_iff.mpr hj
      let y := wordOfFin (mU.eval (fstWord z).length) j
      let pad := List.replicate (mU.eval z.length - mU.eval (fstWord z).length) false
      have hlen_yp : (y ++ pad).length = mU.eval z.length := by
        simp only [y, pad, List.length_append, wordOfFin_length, List.length_replicate]; omega
      refine ⟨finOfWord (mU.eval z.length) (y ++ pad) hlen_yp, ?_⟩
      have htake : (y ++ pad).take (mU.eval (fstWord z).length) = y :=
        List.take_left' (wordOfFin_length _ _)
      simp only [Vbad, fstWord_pairWord, sndWord_pairWord, wordOfFin_finOfWord, htake]
      simp only [y, hjf, Bool.not_false]
    · rintro ⟨i, hi⟩
      simp only [Vbad, fstWord_pairWord, sndWord_pairWord, Bool.not_eq_true'] at hi
      let y := (wordOfFin (mU.eval z.length) i).take (mU.eval (fstWord z).length)
      have hylen : y.length = mU.eval (fstWord z).length := by
        simp only [y, List.length_take, wordOfFin_length]; omega
      refine ⟨finOfWord (mU.eval (fstWord z).length) y hylen, ?_⟩
      rw [wordOfFin_finOfWord]
      simp only [y] at hi ⊢
      rw [hi]; decide
  refine ⟨mA, F, hF_coNP, fun x => ?_⟩
  rw [hSpec x]
  constructor
  · rintro ⟨wA, hwA_len, hall⟩
    refine ⟨finOfWord (mA.eval x.length) wA hwA_len, ?_⟩
    have hF_eq : F (pairWord x wA) =
        decide (∀ j : Fin (2 ^ mU.eval x.length),
          Check x wA (wordOfFin (mU.eval x.length) j) = true) := by
      unfold F; rw [fstWord_pairWord, sndWord_pairWord]
    rw [wordOfFin_finOfWord, hF_eq, decide_eq_true_eq]
    intro j
    exact hall (wordOfFin (mU.eval x.length) j) (wordOfFin_length _ _)
  · rintro ⟨i, hi⟩
    let wA := wordOfFin (mA.eval x.length) i
    have hF_eq : F (pairWord x wA) =
        decide (∀ j : Fin (2 ^ mU.eval x.length),
          Check x wA (wordOfFin (mU.eval x.length) j) = true) := by
      unfold F; rw [fstWord_pairWord, sndWord_pairWord]
    rw [hF_eq, decide_eq_true_eq] at hi
    refine ⟨wA, wordOfFin_length _ _, fun wU hwU => ?_⟩
    have := hi (finOfWord (mU.eval x.length) wU hwU)
    simpa only [wordOfFin_finOfWord] using this

/-- Evaluate a `k`-bounded truth-table reduction `(queries, ttGen)` under a candidate encoded
sparse-oracle list `A` (treating strings in `decodeWordList A` as `true` and all others as `false`). -/
def evalCandOracle (k : Nat) (queries : Fin k → Word → Word) (ttGen : Word → Word)
    (A z : Word) : Bool :=
  evalTTUnder k queries ttGen (pairWord A []) z

/-- `evalCandOracle` is decidable in `InP` as a function of `(A, z)`. -/
theorem inP_evalCandOracle (k : Nat) {queries : Fin k → Word → Word} {ttGen : Word → Word}
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (htt : CorePolyTimeFn ttGen) :
    InP (fun p => evalCandOracle k queries ttGen (fstWord p) (sndWord p)) := by
  have hU := inP_evalTTUnder k hq htt
  exact (inP_comp hU (core_pair (core_pair core_fst (core_const [])) core_snd)).of_eq fun p => by
    simp only [evalCandOracle, fstWord_pairWord, sndWord_pairWord]

/-- When `A = encodeWordList A_list` agrees with oracle `S` on all queries made at `z`,
`evalCandOracle k queries ttGen A z` equals `evalTTWord k (ttGen z) (fun i => S (queries i z))`. -/
theorem evalCandOracle_eq_true_oracle {k : Nat} {queries : Fin k → Word → Word}
    {ttGen : Word → Word} {S : Lang} {A_list : List Word} {z : Word}
    (hagree : ∀ i : Fin k, (queries i z ∈ A_list ↔ S (queries i z) = true)) :
    evalCandOracle k queries ttGen (encodeWordList A_list) z =
      evalTTWord k (ttGen z) (fun i => S (queries i z)) := by
  unfold evalCandOracle evalTTUnder
  congr 1; funext i
  apply Bool.eq_iff_iff.mpr
  rw [fstWord_pairWord, memWordList_iff_mem, decodeWordList_encodeWordList]
  exact hagree i

/-- Encode a sparse-slice finset `T` into a padded fixed-length word `wA` of exact length
`mA = 2 * (cardBound * (2 * lenBound + 1)) + 2` such that `fstWord wA = encodeWordList T.toList`. -/
theorem exists_padded_oracle_word {T : Finset Word} {cardBound lenBound : Nat}
    (hcard : T.card ≤ cardBound)
    (hlen : ∀ q ∈ T, q.length ≤ lenBound) :
    ∃ wA : Word,
      wA.length = 2 * (cardBound * (2 * lenBound + 1)) + 2 ∧
      fstWord wA = encodeWordList T.toList := by
  let A := encodeWordList T.toList
  have hAlen : A.length ≤ cardBound * (2 * lenBound + 1) := by
    have h1 := encodeWordList_length_le_of_bound T.toList lenBound
      (fun q hq => hlen q (Finset.mem_toList.mp hq))
    have h2 : T.toList.length = T.card := Finset.length_toList T
    have h3 : T.card * (2 * lenBound + 1) ≤ cardBound * (2 * lenBound + 1) :=
      Nat.mul_le_mul_right _ hcard
    dsimp only [A]
    rw [h2] at h1
    omega
  let pad := List.replicate (2 * (cardBound * (2 * lenBound + 1)) + 1 - 2 * A.length) false
  refine ⟨pairWord A pad, ?_, fstWord_pairWord A pad⟩
  rw [pairWord_length]
  simp only [pad, List.length_replicate]
  omega

/-- Shifted nonzero-residue language for the `1-wd` counting chain (valid for every modulus `k ≥ 2`):
`uptoShiftNzLang k m V r z` holds iff `(uptoCountFn m V z + r) % k ≠ 0`. -/
def uptoShiftNzLang (k : Nat) (m : PolyExpr) (V : Lang) (r : Fin k) (z : Word) : Bool :=
  decide ((uptoCountFn m V z + r.val) % k ≠ 0)

/-- For every modulus `k ≥ 2`, `m : PolyExpr`, `V ∈ InP`, and `r : Fin k`,
`uptoShiftNzLang k m V r ∈ InModP k`. -/
theorem uptoShiftNzLang_in_modP {k : Nat} (m : PolyExpr) {V : Lang} (hV : InP V) (r : Fin k) :
    InModP k (uptoShiftNzLang k m V r) :=
  ⟨fun z => uptoCountFn m V z + r.val, inSharpP_add_const (inSharpP_uptoCount m hV) r.val, fun _ => rfl⟩

/-- For every modulus `k ≥ 2` (prime or composite) and every `bttArity : Nat`, if `Mod_k P` has a
`bttArity`-bounded truth-table hard sparse set `S`, then `Mod_k P ⊆ Σ_2^P`. -/
theorem ol93_modk_btt_sparse_in_sigma2
    {modK : Nat} (hmodK : 2 ≤ modK) (k : Nat) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InModP modK L → ReducesBTT k L S) :
    ∀ L : Lang, InModP modK L → InSigmaP2 L := by
  have hmodPos : 0 < modK := by omega
  intro L hL
  rcases hL with ⟨fL, ⟨m, V, hV, hfL⟩, hLspec⟩
  rcases hS.exists_upto_finset with ⟨cS, dS, hSfin⟩
  have hAll : ∀ r : Fin modK, ∃ (qs : Fin k → Word → Word) (tt : Word → Word),
      (∀ i : Fin k, CorePolyTimeFn (qs i)) ∧ CorePolyTimeFn tt ∧
      ∀ z : Word, uptoShiftNzLang modK m V r z = evalTTWord k (tt z) (fun i => S (qs i z)) :=
    fun r => hHard (uptoShiftNzLang modK m V r) (uptoShiftNzLang_in_modP m hV r)
  choose qs tt hqCore httCore hqSpec using hAll
  have hAllBound : ∀ r : Fin modK, ∃ c d : Nat, ∀ (z : Word) (i : Fin k),
      (qs r i z).length ≤ c * (z.length + 1) ^ d :=
    fun r => exists_poly_bound_fin (hqCore r)
  choose cR dR hRBound using hAllBound
  let cq : Nat := (List.finRange modK).foldl (fun acc r => acc + cR r) 1
  let dq : Nat := (List.finRange modK).foldl (fun acc r => acc + dR r) 0
  have hcR_le : ∀ r : Fin modK, cR r ≤ cq := by
    intro r
    have hfold : ∀ (rs : List (Fin modK)) (base : Nat),
        (r ∈ rs → cR r ≤ rs.foldl (fun acc s => acc + cR s) base) ∧
        base ≤ rs.foldl (fun acc s => acc + cR s) base := by
      intro rs
      induction rs with
      | nil => intro base; exact ⟨fun h => by simp at h, Nat.le_refl _⟩
      | cons s rs ih =>
          intro base
          simp only [List.foldl_cons, List.mem_cons]
          have h2 := (ih (base + cR s)).2
          constructor
          · rintro (rfl | hmem)
            · omega
            · exact (ih (base + cR s)).1 hmem
          · omega
    exact (hfold (List.finRange modK) 1).1 (List.mem_finRange r)
  have hdR_le : ∀ r : Fin modK, dR r ≤ dq := by
    intro r
    have hfold : ∀ (rs : List (Fin modK)) (base : Nat),
        (r ∈ rs → dR r ≤ rs.foldl (fun acc s => acc + dR s) base) ∧
        base ≤ rs.foldl (fun acc s => acc + dR s) base := by
      intro rs
      induction rs with
      | nil => intro base; exact ⟨fun h => by simp at h, Nat.le_refl _⟩
      | cons s rs ih =>
          intro base
          simp only [List.foldl_cons, List.mem_cons]
          have h2 := (ih (base + dR s)).2
          constructor
          · rintro (rfl | hmem)
            · omega
            · exact (ih (base + dR s)).1 hmem
          · omega
    exact (hfold (List.finRange modK) 0).1 (List.mem_finRange r)
  let lenPairP : PolyExpr := PolyExpr.pairLen m
  let qBoundP : PolyExpr := (PolyExpr.monomial cq dq).comp lenPairP
  let sCardP : PolyExpr := (PolyExpr.monomial cS dS).comp qBoundP
  let mA : PolyExpr := PolyExpr.add
    (PolyExpr.mul (PolyExpr.const 2)
      (PolyExpr.mul sCardP (PolyExpr.add (PolyExpr.mul (PolyExpr.const 2) qBoundP) (PolyExpr.const 1))))
    (PolyExpr.const 2)
  have hqLen : ∀ (x w : Word) (r : Fin modK) (i : Fin k), w.length = m.eval x.length →
      (qs r i (pairWord x w)).length ≤ qBoundP.eval x.length := by
    intro x w r i hw
    have h1 := hRBound r (pairWord x w) i
    have h2 : (pairWord x w).length ≤ lenPairP.eval x.length := by
      rw [pairWord_length, PolyExpr.eval_pairLen]; omega
    have h3 : cR r * ((pairWord x w).length + 1) ^ dR r ≤
        cq * (lenPairP.eval x.length + 1) ^ dq := by
      have hp1 : ((pairWord x w).length + 1) ^ dR r ≤ (lenPairP.eval x.length + 1) ^ dR r :=
        Nat.pow_le_pow_left (by omega) _
      have hp2 : (lenPairP.eval x.length + 1) ^ dR r ≤ (lenPairP.eval x.length + 1) ^ dq :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (hdR_le r)
      exact Nat.mul_le_mul (hcR_le r) (Nat.le_trans hp1 hp2)
    simpa only [qBoundP, PolyExpr.eval_comp, PolyExpr.eval_monomial] using Nat.le_trans h1 h3
  -- Candidate residue-equality predicate: `G r A x w = !evalCandOracle(shift (modK - r) % modK)`.
  let shiftOf : Fin modK → Fin modK := fun r => ⟨(modK - r.val) % modK, Nat.mod_lt _ hmodPos⟩
  let G : Fin modK → Word → Word → Word → Bool := fun r A x w =>
    !evalCandOracle k (qs (shiftOf r)) (tt (shiftOf r)) A (pairWord x w)
  have hG_P : ∀ r : Fin modK, InP (fun p0 =>
      G r (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0)) (sndWord p0)) := by
    intro r
    have hEv := inP_evalCandOracle k (hqCore (shiftOf r)) (httCore (shiftOf r))
    exact (inP_not (inP_comp hEv
      (core_pair (core_fst_of (core_snd_of core_fst))
        (core_pair (core_fst_of core_fst) core_snd)))).of_eq fun p0 => by
      simp only [G, fstWord_pairWord, sndWord_pairWord]
  let hasSome : Word → Word → Word → Bool := fun A x w =>
    (List.finRange modK).any (fun r => G r A x w)
  let atMostOne : Word → Word → Word → Bool := fun A x w =>
    (List.finRange modK).all (fun r₁ =>
      (List.finRange modK).all (fun r₂ =>
        if r₁ == r₂ then true else !(G r₁ A x w && G r₂ A x w)))
  let Check : Word → Word → Word → Bool := fun x wA wU =>
    let A := fstWord wA
    let w0 := List.replicate (m.eval x.length) false
    let wMax := List.replicate (m.eval x.length) true
    let r0Val := (if V (pairWord x w0) then 1 else 0) % modK
    let baseOk := (List.finRange modK).all (fun r => G r A x w0 == decide (r.val = r0Val))
    let topOk := !G ⟨0, hmodPos⟩ A x wMax
    let uniqOk := hasSome A x wU && atMostOne A x wU
    let wNext := incFixedWord wU
    let bit := if V (pairWord x wNext) then 1 else 0
    let stepOk := wU.all id ||
      (List.finRange modK).all (fun r =>
        !G r A x wU || G ⟨(r.val + bit) % modK, Nat.mod_lt _ hmodPos⟩ A x wNext)
    baseOk && topOk && uniqOk && stepOk
  have hCheck_P : InP (fun p0 =>
      Check (fstWord (fstWord p0)) (sndWord (fstWord p0)) (sndWord p0)) := by
    have hx := core_fst_of core_fst
    have hwU := core_snd
    have hw0 : CorePolyTimeFn (fun p0 => List.replicate (m.eval (fstWord (fstWord p0)).length) false) :=
      (core_replicateFalse (core_polyExpr_of m hx)).of_eq fun _ => by simp only [List.length_replicate]
    have hwMax := core_polyExpr_of m hx
    have hwNext := core_comp core_incFixedWord hwU
    have hV0 := inP_comp hV (core_pair hx hw0)
    have hVNext := inP_comp hV (core_pair hx hwNext)
    have hG_at : ∀ (r : Fin modK) (fw : Word → Word), CorePolyTimeFn fw →
        InP (fun p0 => G r (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0)) (fw p0)) := by
      intro r fw hfw
      exact (inP_comp (hG_P r) (core_pair core_fst hfw)).of_eq fun p0 => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hbase : InP (fun p0 =>
        (List.finRange modK).all (fun r =>
          G r (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
            (List.replicate (m.eval (fstWord (fstWord p0)).length) false) ==
          decide (r.val = (if V (pairWord (fstWord (fstWord p0))
            (List.replicate (m.eval (fstWord (fstWord p0)).length) false)) then 1 else 0) % modK))) := by
      refine inP_listAll (List.finRange modK) _ fun r _ => ?_
      have hGr0 := hG_at r _ hw0
      have hRhs : InP (fun p0 =>
          decide (r.val = (if V (pairWord (fstWord (fstWord p0))
            (List.replicate (m.eval (fstWord (fstWord p0)).length) false)) then 1 else 0) % modK)) :=
        (inP_ite hV0 (inP_const (decide (r.val = 1 % modK))) (inP_const (decide (r.val = 0 % modK)))).of_eq
          fun p0 => by
            cases V (pairWord (fstWord (fstWord p0))
              (List.replicate (m.eval (fstWord (fstWord p0)).length) false)) <;>
            simp only [Bool.false_eq_true, ↓reduceIte]
      exact (inP_not (inP_xor hGr0 hRhs)).of_eq fun p0 => by
        cases h1 : G r (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
          (List.replicate (m.eval (fstWord (fstWord p0)).length) false) <;>
        cases h2 : decide (r.val = (if V (pairWord (fstWord (fstWord p0))
          (List.replicate (m.eval (fstWord (fstWord p0)).length) false)) then 1 else 0) % modK) <;>
        rfl
    have htop : InP (fun p0 =>
        !G ⟨0, hmodPos⟩ (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
          (List.replicate (m.eval (fstWord (fstWord p0)).length) true)) :=
      inP_not (hG_at ⟨0, hmodPos⟩ _ hwMax)
    have hsome : InP (fun p0 =>
        hasSome (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0)) (sndWord p0)) :=
      inP_listAny (List.finRange modK) _ fun r _ => hG_P r
    have hamo : InP (fun p0 =>
        atMostOne (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0)) (sndWord p0)) := by
      refine inP_listAll (List.finRange modK) _ fun r₁ _ => ?_
      refine inP_listAll (List.finRange modK) _ fun r₂ _ => ?_
      by_cases heq : (r₁ == r₂) = true
      · exact (inP_const true).of_eq fun _ => by simp [heq]
      · have hne : (r₁ == r₂) = false := Bool.eq_false_iff.mpr heq
        exact (inP_not (inP_and (hG_P r₁) (hG_P r₂))).of_eq fun _ => by simp [hne]
    have hallTrue : InP (fun p0 => (sndWord p0).all id) := by
      have hlenW : CorePolyTimeFn (fun p0 => List.replicate (sndWord p0).length true) :=
        core_comp (core_polyExpr PolyExpr.var) hwU
      refine (inP_eqWord hwU hlenW).of_eq fun p0 => ?_
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, List.all_eq_true, id_eq]
      constructor
      · intro heq b hb; rw [heq] at hb; exact List.eq_of_mem_replicate hb
      · intro hall
        exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hstepAll : InP (fun p0 =>
        (List.finRange modK).all (fun r =>
          !G r (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0)) (sndWord p0) ||
          G ⟨(r.val + if V (pairWord (fstWord (fstWord p0)) (incFixedWord (sndWord p0)))
              then 1 else 0) % modK, Nat.mod_lt _ hmodPos⟩
            (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0)) (incFixedWord (sndWord p0)))) := by
      refine inP_listAll (List.finRange modK) _ fun r _ => ?_
      have h0 := hG_at ⟨(r.val + 0) % modK, Nat.mod_lt _ hmodPos⟩ _ hwNext
      have h1 := hG_at ⟨(r.val + 1) % modK, Nat.mod_lt _ hmodPos⟩ _ hwNext
      have hNext : InP (fun p0 =>
          G ⟨(r.val + if V (pairWord (fstWord (fstWord p0)) (incFixedWord (sndWord p0)))
              then 1 else 0) % modK, Nat.mod_lt _ hmodPos⟩
            (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0)) (incFixedWord (sndWord p0))) :=
        (inP_ite hVNext h1 h0).of_eq fun p0 => by
          cases V (pairWord (fstWord (fstWord p0)) (incFixedWord (sndWord p0))) <;> simp
      exact inP_or (inP_not (hG_P r)) hNext
    exact (inP_and (inP_and (inP_and hbase htop) (inP_and hsome hamo))
      (inP_or hallTrue hstepAll)).of_eq fun _ => rfl
  refine inSigmaP2_of_exists_forall mA m Check hCheck_P fun x => ?_
  rw [hLspec x, hfL x, decide_eq_true_eq]
  constructor
  · intro hne
    rcases hSfin (qBoundP.eval x.length) with ⟨T, hTmem, hTcard⟩
    have hTcard_le : T.card ≤ sCardP.eval x.length := by
      simpa only [sCardP, PolyExpr.eval_comp, PolyExpr.eval_monomial] using hTcard
    rcases exists_padded_oracle_word hTcard_le (fun q hq => ((hTmem q).mp hq).1) with ⟨wA, hwAlen, hAfst⟩
    refine ⟨wA, by simpa only [mA, PolyExpr.eval] using hwAlen, fun wU hwU => ?_⟩
    have hG_true : ∀ (w : Word) (r : Fin modK), w.length = m.eval x.length →
        G r (fstWord wA) x w = decide (uptoCount V x (m.eval x.length) (natOfWord w) % modK = r.val) := by
      intro w r hw
      rw [hAfst]
      have h1 : evalCandOracle k (qs (shiftOf r)) (tt (shiftOf r)) (encodeWordList T.toList) (pairWord x w) =
          evalTTWord k (tt (shiftOf r) (pairWord x w)) (fun i => S (qs (shiftOf r) i (pairWord x w))) := by
        refine evalCandOracle_eq_true_oracle fun i => ?_
        rw [Finset.mem_toList, hTmem]
        exact ⟨fun h => h.2, fun hS => ⟨hqLen x w (shiftOf r) i hw, hS⟩⟩
      simp only [G, h1, ← hqSpec (shiftOf r) (pairWord x w), uptoShiftNzLang, uptoCountFn,
        fstWord_pairWord, sndWord_pairWord, hw, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not, decide_eq_true_eq, shiftOf]
      have hr_lt : r.val < modK := r.isLt
      constructor
      · intro hzero
        by_cases hr0 : r.val = 0
        · simp only [hr0, Nat.sub_zero, Nat.mod_self, Nat.add_zero] at hzero; omega
        · have hsh : (modK - r.val) % modK = modK - r.val := Nat.mod_eq_of_lt (by omega)
          rw [hsh] at hzero
          have hm_lt : uptoCount V x (m.eval x.length) (natOfWord w) % modK < modK :=
            Nat.mod_lt _ hmodPos
          have hmod_sum : (uptoCount V x (m.eval x.length) (natOfWord w) % modK +
              (modK - r.val)) % modK = 0 := by
            simpa only [Nat.mod_add_mod] using hzero
          by_cases hge : modK ≤ uptoCount V x (m.eval x.length) (natOfWord w) % modK + (modK - r.val)
          · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod_sum; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hmod_sum; omega
      · intro hmod
        by_cases hr0 : r.val = 0
        · simp only [hr0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; omega
        · have hsh : (modK - r.val) % modK = modK - r.val := Nat.mod_eq_of_lt (by omega)
          rw [hsh, Nat.add_mod, hmod]
          have : r.val + (modK - r.val) = modK := by omega
          rw [Nat.add_mod_mod, this, Nat.mod_self]
    simp only [Check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.mem_finRange, true_implies, hasSome, atMostOne, List.any_eq_true, true_and]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro r
      rw [hG_true _ r List.length_replicate, natOfWord_replicate_false, uptoCount_zero, wordOfFin_zero]
      apply beq_iff_eq.mpr; apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]; exact eq_comm
    · rw [hG_true _ ⟨0, hmodPos⟩ List.length_replicate, natOfWord_replicate_true, uptoCount_top]
      exact decide_eq_false hne
    · refine ⟨⟨uptoCount V x (m.eval x.length) (natOfWord wU) % modK, Nat.mod_lt _ hmodPos⟩, ?_⟩
      rw [hG_true wU _ hwU]; simp
    · intro r₁ r₂
      by_cases heq : (r₁ == r₂) = true
      · simp [heq]
      · have hne_r : r₁ ≠ r₂ := fun h => heq (beq_iff_eq.mpr h)
        simp only [heq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff]
        rw [hG_true wU r₁ hwU, hG_true wU r₂ hwU]
        by_cases h1 : uptoCount V x (m.eval x.length) (natOfWord wU) % modK = r₁.val
        · right; apply decide_eq_false; intro h2; exact hne_r (Fin.ext (by omega))
        · left; exact decide_eq_false h1
    · by_cases hall : wU.all id = true
      · exact Or.inl (fun b hb => List.all_eq_true.mp hall b hb)
      · right
        intro r
        rw [hG_true wU r hwU]
        by_cases h1 : uptoCount V x (m.eval x.length) (natOfWord wU) % modK = r.val
        · right
          rw [hG_true (incFixedWord wU) _ (by rw [incFixedWord_length, hwU])]
          have hwlt : natOfWord wU + 1 < 2 ^ m.eval x.length := by
            have hlt := natOfWord_lt wU; rw [hwU] at hlt
            by_contra hge
            have hval : natOfWord wU = 2 ^ m.eval x.length - 1 := by omega
            have hrep : wU = List.replicate (m.eval x.length) true := by
              have e1 := wordOfFin_finOfWord (m.eval x.length) wU hwU
              have e2 := wordOfFin_finOfWord (m.eval x.length) (List.replicate (m.eval x.length) true)
                List.length_replicate
              rw [← e1, ← e2]; congr 1; apply Fin.ext
              simp [finOfWord, hval, natOfWord_replicate_true]
            rw [hrep] at hall; exact hall (by simp)
          rw [natOfWord_incFixedWord, hwU, Nat.mod_eq_of_lt hwlt,
            uptoCount_succ V x (m.eval x.length) (natOfWord wU) hwlt]
          have hword_inc : wordOfFin (m.eval x.length) ⟨natOfWord wU + 1, hwlt⟩ = incFixedWord wU := by
            have e := wordOfFin_finOfWord (m.eval x.length) (incFixedWord wU) (by rw [incFixedWord_length, hwU])
            rw [← e]; congr 1; apply Fin.ext
            simp only [finOfWord, natOfWord_incFixedWord]; rw [hwU, Nat.mod_eq_of_lt hwlt]
          rw [hword_inc, Nat.add_mod, h1, Nat.add_mod_mod]; simp
        · left; exact decide_eq_false h1
  · rintro ⟨wA, _, hall⟩
    have hstep_ind : ∀ (n : Nat) (hn : n < 2 ^ m.eval x.length),
        G ⟨uptoCount V x (m.eval x.length) n % modK, Nat.mod_lt _ hmodPos⟩
          (fstWord wA) x (wordOfFin (m.eval x.length) ⟨n, hn⟩) = true := by
      intro n
      induction n with
      | zero =>
          intro hn
          have hc0 := hall (List.replicate (m.eval x.length) false) List.length_replicate
          simp only [Check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hc0
          have hb := hc0.1.1.1 ⟨uptoCount V x (m.eval x.length) 0 % modK, Nat.mod_lt _ hmodPos⟩
          rw [beq_iff_eq] at hb
          rw [wordOfFin_zero]
          rw [hb, uptoCount_zero, wordOfFin_zero]
          simp
      | succ n ih =>
          intro hn
          have hn' : n < 2 ^ m.eval x.length := by omega
          let wn := wordOfFin (m.eval x.length) ⟨n, hn'⟩
          have hwn_len : wn.length = m.eval x.length := wordOfFin_length _ _
          have hih := ih hn'
          have hcn := hall wn hwn_len
          simp only [Check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            List.all_eq_true, List.mem_finRange, true_implies] at hcn
          have hnotall : ¬ ∀ x ∈ wn, id x = true := by
            intro ha
            have hrep : wn = List.replicate (m.eval x.length) true :=
              List.eq_replicate_iff.mpr ⟨hwn_len, by simpa using ha⟩
            have hnv : natOfWord wn = 2 ^ m.eval x.length - 1 := by
              rw [hrep, natOfWord_replicate_true]
            have hnv2 : natOfWord wn = n := natOfWord_wordOfFin _ _
            omega
          have hst := hcn.2.resolve_left hnotall
            ⟨uptoCount V x (m.eval x.length) n % modK, Nat.mod_lt _ hmodPos⟩
          have hst' := hst.resolve_left (by rw [hih]; decide)
          have hinc_eq : incFixedWord wn = wordOfFin (m.eval x.length) ⟨n + 1, hn⟩ := by
            have hlen_i : (incFixedWord wn).length = m.eval x.length := by
              rw [incFixedWord_length, hwn_len]
            have e := wordOfFin_finOfWord (m.eval x.length) (incFixedWord wn) hlen_i
            rw [← e]; congr 1; apply Fin.ext
            simp only [finOfWord, natOfWord_incFixedWord, hwn_len, wn, natOfWord_wordOfFin,
              Nat.mod_eq_of_lt hn]
          rw [hinc_eq] at hst'
          have hmod_eq : (uptoCount V x (m.eval x.length) n % modK +
              if V (pairWord x (wordOfFin (m.eval x.length) ⟨n + 1, hn⟩)) = true then 1 else 0) % modK =
              uptoCount V x (m.eval x.length) (n + 1) % modK := by
            rw [uptoCount_succ V x (m.eval x.length) n hn, Nat.mod_add_mod]
          simpa only [hmod_eq] using hst'
    have htop_idx : 2 ^ m.eval x.length - 1 < 2 ^ m.eval x.length := by
      have := Nat.two_pow_pos (m.eval x.length); omega
    have htop_G := hstep_ind (2 ^ m.eval x.length - 1) htop_idx
    have htop_word : wordOfFin (m.eval x.length) ⟨2 ^ m.eval x.length - 1, htop_idx⟩ =
        List.replicate (m.eval x.length) true := by
      have e := wordOfFin_finOfWord (m.eval x.length) (List.replicate (m.eval x.length) true)
        List.length_replicate
      rw [← e]; congr 1; apply Fin.ext
      simp [finOfWord, natOfWord_replicate_true]
    rw [htop_word, uptoCount_top] at htop_G
    have hchk := hall (List.replicate (m.eval x.length) true) List.length_replicate
    simp only [Check, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    have htopF := hchk.1.1.2
    intro hzero
    have heq0 : (⟨countWitnesses V x (m.eval x.length) % modK, Nat.mod_lt _ hmodPos⟩ : Fin modK) =
        ⟨0, hmodPos⟩ := Fin.ext hzero
    rw [heq0, htopF] at htop_G
    cases htop_G

/-- Keep all `true` bits of a word `w`, producing a unary word of length at most `w.length`. -/
def filterTrueWord (w : Word) : Word :=
  w.filter id

/-- Single-step helper for `core_filterTrueWord`. -/
private def filterTrueStep (b : Bool) (acc _w : Word) : Word :=
  let out := fstWord acc
  let rem := sndWord acc
  if rem.isEmpty then acc
  else pairWord (if b then true :: out else out) rem.tail

/-- `filterTrueWord` is computable in `CorePolyTimeFn`. -/
theorem core_filterTrueWord : CorePolyTimeFn filterTrueWord := by
  have hacc := core_fst_of core_snd
  have hout := core_fst_of hacc
  have hrem := core_snd_of hacc
  have hb := core_headBool core_fst
  have hnextOut := core_iteBool hb (core_consBit_of hout true) hout
  have hstep : CorePolyTimeFn (fun p =>
      filterTrueStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair hnextOut (core_tailW_of hrem))).of_eq fun _ => rfl
  have hloop := core_loopBits_bounded core_id (core_pair (core_const []) core_id) hstep
    (fun w acc => ∃ out rem : Word, acc = pairWord out rem ∧ out.length + rem.length ≤ w.length)
    3 1
    (fun w => ⟨[], w, rfl, by simp⟩)
    (fun w b acc ⟨out, rem, hacc_eq, hlen⟩ => by
      subst hacc_eq
      refine ⟨by rw [pairWord_length]; simp only [Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨out, [], by simp [filterTrueStep, sndWord_pairWord], hlen⟩
      | cons _ rs =>
          simp only [filterTrueStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          cases b
          · exact ⟨out, rs, rfl, by simp at hlen ⊢; omega⟩
          · exact ⟨true :: out, rs, rfl, by simp at hlen ⊢; omega⟩)
  have hfold : ∀ (bs : Word) (w out rem : Word),
      bs.length ≤ rem.length →
      fstWord (bs.foldl (fun acc b => filterTrueStep b acc w) (pairWord out rem)) =
        (bs.filter id) ++ out := by
    intro bs w
    induction bs with
    | nil => intro out rem _; simp
    | cons b bs ih =>
        intro out rem hle
        cases rem with
        | nil => simp at hle
        | cons c rs =>
            simp only [List.foldl_cons]
            have hst : filterTrueStep b (pairWord out (c :: rs)) w =
                pairWord (if b then true :: out else out) rs := by
              simp only [filterTrueStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [hst, ih _ rs (by simp at hle; omega)]
            cases b
            · simp
            · simp only [List.filter_cons, id_eq, ↓reduceIte, List.cons_append]
              -- `bs.filter id` consists solely of `true`, so appending `true :: out` commutes with `true :: ...`.
              have hall : ∀ l : Word, l.all id = true → l ++ true :: out = true :: (l ++ out) := by
                intro l
                induction l with
                | nil => intro _; rfl
                | cons c cs ihc =>
                    intro hc
                    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hc
                    rw [hc.1, List.cons_append, ihc hc.2, List.cons_append]
              exact hall (bs.filter id) (by simp)
  exact (core_fst_of hloop).of_eq fun w => by
    have := hfold w w [] w (Nat.le_refl _)
    simpa [filterTrueWord] using this

/-- Length-parity predicate `decide (u.length % 2 = 1)` is decidable in `InP`. -/
theorem inP_lenOdd {f : Word → Word} (hf : CorePolyTimeFn f) :
    InP (fun x => decide ((f x).length % 2 = 1)) := by
  let parStep : Bool → Word → Word → Word := fun _ acc _ =>
    if acc.headD false then [false] else [true]
  have hparStep : CorePolyTimeFn (fun p =>
      parStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_headBool (core_fst_of core_snd)) (core_const [false]) (core_const [true])).of_eq
      fun _ => rfl
  have hparLoop := core_loopBits_bounded core_id (core_const [false]) hparStep
    (fun _ acc => acc.length ≤ 1) 1 0
    (fun _ => by simp)
    (fun _ _ acc h => ⟨by simpa using h, by simp only [parStep]; split_ifs <;> simp⟩)
  have hparSpec : ∀ u : Word,
      (u.foldl (fun acc b => parStep b acc u) [false]).headD false = decide (u.length % 2 = 1) := by
    intro u
    have hgen : ∀ (bs : Word) (st : Bool),
        (bs.foldl (fun acc b => parStep b acc u) [st]).headD false =
          xor st (decide (bs.length % 2 = 1)) := by
      intro bs
      induction bs with
      | nil => intro st; cases st <;> simp
      | cons c bs ih =>
          intro st
          simp only [List.foldl_cons]
          have hst : parStep c [st] u = [!st] := by cases st <;> rfl
          rw [hst, ih (!st)]
          by_cases h : bs.length % 2 = 1
          · have h1 : (bs.length + 1) % 2 = 0 := by omega
            cases st <;> simp [h, h1]
          · have h1 : (bs.length + 1) % 2 = 1 := by omega
            cases st <;> simp [h, h1]
    simpa using hgen u false
  exact InP.of_eq (core_headBool (core_comp hparLoop hf)) fun x => hparSpec (f x)

/-- Subtree evaluation language of an alternating `PSPACE` witness tree `(m, V)`:
`altSubtreeLang m V (pairWord x u)` holds iff `|u| ≤ m(|x|)` and `evalAltTree V x (m(|x|) - |u|) u`. -/
def altSubtreeLang (m : PolyExpr) (V : Lang) (z : Word) : Bool :=
  if (sndWord z).length ≤ m.eval (fstWord z).length then
    evalAltTree V (fstWord z) (m.eval (fstWord z).length - (sndWord z).length) (sndWord z)
  else false

/-- `altSubtreeLang m V` belongs to `InPSPACE` whenever `V ∈ InP`. -/
theorem altSubtreeLang_in_pspace (m : PolyExpr) {V : Lang} (hV : InP V) :
    InPSPACE (altSubtreeLang m V) := by
  let m' : PolyExpr := PolyExpr.add (PolyExpr.mul (PolyExpr.const 2) m) (PolyExpr.const 2)
  let V' : Lang := fun p =>
    let z := fstWord p
    let w := sndWord p
    let x := fstWord z
    let u := sndWord z
    let mx := m.eval x.length
    let off := if u.length % 2 == 0 then 0 else 1
    let leaf := u ++ (w.drop off).take (mx - u.length)
    decide (u.length ≤ mx) && V (pairWord x leaf)
  have hV'_inP : InP V' := by
    have hz := core_fst
    have hw := core_snd
    have hx := core_fst_of hz
    have hu := core_snd_of hz
    have hmx := core_polyExpr_of m hx
    have hlenLe : InP (fun p => decide ((sndWord (fstWord p)).length ≤ m.eval (fstWord (fstWord p)).length)) := by
      simpa only [List.length_replicate] using inP_lenLe hu hmx
    have hremBud : CorePolyTimeFn (fun p =>
        (List.replicate (m.eval (fstWord (fstWord p)).length) true).drop (sndWord (fstWord p)).length) :=
      core_drop hmx hu
    have hisOdd : InP (fun p => decide ((sndWord (fstWord p)).length % 2 = 1)) :=
      inP_lenOdd hu
    have hwDrop : CorePolyTimeFn (fun p =>
        (sndWord p).drop (if (sndWord (fstWord p)).length % 2 == 0 then 0 else 1)) :=
      (core_iteBool hisOdd (core_tailW_of hw) hw).of_eq fun p => by
        by_cases h : (sndWord (fstWord p)).length % 2 = 1
        · have h0 : ((sndWord (fstWord p)).length % 2 == 0) = false := by
            rw [beq_eq_false_iff_ne]; omega
          rw [h0]
          simp only [h, decide_true, ↓reduceIte, Bool.false_eq_true, List.drop_one]
        · have h0 : ((sndWord (fstWord p)).length % 2 == 0) = true := by
            rw [beq_iff_eq]; omega
          rw [h0]
          simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
    have htake : CorePolyTimeFn (fun p =>
        ((sndWord p).drop (if (sndWord (fstWord p)).length % 2 == 0 then 0 else 1)).take
          (m.eval (fstWord (fstWord p)).length - (sndWord (fstWord p)).length)) := by
      simpa only [List.length_drop, List.length_replicate] using core_take hwDrop hremBud
    have hleaf := core_append hu htake
    exact (inP_and hlenLe (inP_comp hV (core_pair hx hleaf))).of_eq fun _ => rfl
  refine ⟨m', V', hV'_inP, fun z => ?_⟩
  unfold altSubtreeLang
  set x := fstWord z
  set u := sndWord z
  set mx := m.eval x.length
  have hmx_le : mx ≤ m.eval z.length := m.mono (fstWord_length_le z)
  by_cases hule : u.length ≤ mx
  · simp only [hule, ↓reduceIte]
    let off : Nat := if u.length % 2 == 0 then 0 else 1
    have hoff_par : ∀ v : Word, (off + v.length) % 2 = (u.length + v.length) % 2 := by
      intro v
      by_cases h0 : u.length % 2 = 0
      · have hb : (u.length % 2 == 0) = true := by simp [h0]
        simp only [off, hb, ↓reduceIte, Nat.zero_add]; omega
      · have hb : (u.length % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [off, hb, Bool.false_eq_true, ↓reduceIte]; omega
    have hleaf_pad : ∀ (k : Nat) (pre v : Word),
        pre.length = off → v.length = mx - u.length →
        evalAltTree V' z k (pre ++ v) = V (pairWord x (u ++ v)) := by
      intro k
      induction k with
      | zero =>
          intro pre v hpre hv
          simp only [evalAltTree, V', fstWord_pairWord, sndWord_pairWord, x, u, mx, hule,
            decide_true, Bool.true_and]
          have hdrop : (pre ++ v).drop off = v := List.drop_left' hpre
          have htake : v.take (mx - u.length) = v := List.take_of_length_le (by omega)
          simp only [off] at hdrop
          rw [hdrop, htake]
      | succ k ih =>
          intro pre v hpre hv
          simp only [evalAltTree]
          have hgen : ∀ (j : Nat) (ext : Word),
              evalAltTree V' z j (pre ++ v ++ ext) = V (pairWord x (u ++ v)) := by
            intro j
            induction j with
            | zero =>
                intro ext
                simp only [evalAltTree, V', fstWord_pairWord, sndWord_pairWord, x, u, mx, hule,
                  decide_true, Bool.true_and]
                rw [List.append_assoc]
                have hdrop : (pre ++ (v ++ ext)).drop off = v ++ ext := List.drop_left' hpre
                have htake : (v ++ ext).take (mx - u.length) = v := List.take_left' hv
                simp only [off] at hdrop
                rw [hdrop, htake]
            | succ j ihj =>
                intro ext
                simp only [evalAltTree]
                have h0 : evalAltTree V' z j (pre ++ v ++ ext ++ [false]) = V (pairWord x (u ++ v)) := by
                  rw [List.append_assoc]; exact ihj (ext ++ [false])
                have h1 : evalAltTree V' z j (pre ++ v ++ ext ++ [true]) = V (pairWord x (u ++ v)) := by
                  rw [List.append_assoc]; exact ihj (ext ++ [true])
                rw [h0, h1]
                cases (pre ++ v ++ ext).length % 2 == 0 <;> simp
          have h0 := hgen k [false]
          have h1 := hgen k [true]
          rw [h0, h1]
          cases (pre ++ v).length % 2 == 0 <;> simp
    have halign : ∀ (r : Nat) (pre v : Word) (k : Nat),
        pre.length = off → v.length + r = mx - u.length → r ≤ k →
        evalAltTree V' z k (pre ++ v) = evalAltTree V x r (u ++ v) := by
      intro r
      induction r with
      | zero =>
          intro pre v k hpre hv _
          exact hleaf_pad k pre v hpre (by omega)
      | succ r ih =>
          intro pre v k hpre hv hrk
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simp only [evalAltTree]
          have h0 := ih pre (v ++ [false]) k' hpre (by simp; omega) (by omega)
          have h1 := ih pre (v ++ [true]) k' hpre (by simp; omega) (by omega)
          rw [List.append_assoc, h0, List.append_assoc, h1, List.append_assoc, List.append_assoc]
          have hpar : ((pre ++ v).length % 2 == 0) = ((u ++ v).length % 2 == 0) := by
            simp only [List.length_append, hpre]
            have := hoff_par v
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
          rw [hpar]
    have htot : m'.eval z.length = 2 * m.eval z.length + 2 := by simp [m', PolyExpr.eval]
    rw [htot]
    by_cases h0 : u.length % 2 = 0
    · have hoff0 : off = 0 := by simp [off, h0]
      have hres := halign (mx - u.length) [] [] (2 * m.eval z.length + 2)
        (by simp [hoff0]) (by simp) (by omega)
      simpa only [List.nil_append, List.append_nil] using hres.symm
    · have hoff1 : off = 1 := by
        have hb : (u.length % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
        simp [off, hb]
      have hrew : 2 * m.eval z.length + 2 = (2 * m.eval z.length + 1) + 1 := by omega
      rw [hrew]
      have htop_unfold : evalAltTree V' z ((2 * m.eval z.length + 1) + 1) [] =
          (evalAltTree V' z (2 * m.eval z.length + 1) [false] ||
            evalAltTree V' z (2 * m.eval z.length + 1) [true]) := rfl
      rw [htop_unfold]
      have h0' := halign (mx - u.length) [false] [] (2 * m.eval z.length + 1)
        (by simp [hoff1]) (by simp) (by omega)
      have h1' := halign (mx - u.length) [true] [] (2 * m.eval z.length + 1)
        (by simp [hoff1]) (by simp) (by omega)
      simp only [List.append_nil] at h0' h1'
      rw [h0', h1', Bool.or_self]
  · simp only [hule, ↓reduceIte]
    have hfalse : ∀ (k : Nat) (w : Word), evalAltTree V' z k w = false := by
      intro k
      induction k with
      | zero =>
          intro w
          simp only [evalAltTree, V', fstWord_pairWord]
          rw [decide_eq_false (by simpa only [x, u, mx] using hule)]
          rfl
      | succ k ih =>
          intro w
          simp only [evalAltTree, ih]
          cases w.length % 2 == 0 <;> simp
    exact (hfalse _ _).symm

/-- For every `k : Nat`, if `PSPACE` has a `k`-bounded truth-table hard sparse set `S`, then
`PSPACE ⊆ Σ_2^P`. -/
theorem ol93_pspace_btt_sparse_in_sigma2
    (k : Nat) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InPSPACE L → ReducesBTT k L S) :
    ∀ L : Lang, InPSPACE L → InSigmaP2 L := by
  intro L hL
  rcases hL with ⟨m, V, hV, hLspec⟩
  rcases hS.exists_upto_finset with ⟨cS, dS, hSfin⟩
  rcases hHard (altSubtreeLang m V) (altSubtreeLang_in_pspace m hV) with
    ⟨qs, tt, hqCore, httCore, hqSpec⟩
  rcases exists_poly_bound_fin hqCore with ⟨cq, dq, hqBound⟩
  let lenPairP : PolyExpr := PolyExpr.pairLen m
  let qBoundP : PolyExpr := (PolyExpr.monomial cq dq).comp lenPairP
  let sCardP : PolyExpr := (PolyExpr.monomial cS dS).comp qBoundP
  let mA : PolyExpr := PolyExpr.add
    (PolyExpr.mul (PolyExpr.const 2)
      (PolyExpr.mul sCardP (PolyExpr.add (PolyExpr.mul (PolyExpr.const 2) qBoundP) (PolyExpr.const 1))))
    (PolyExpr.const 2)
  let mU : PolyExpr := PolyExpr.mul (PolyExpr.const 2) m
  have hqLen : ∀ (x u : Word) (i : Fin k), u.length ≤ m.eval x.length →
      (qs i (pairWord x u)).length ≤ qBoundP.eval x.length := by
    intro x u i hu
    have h1 := hqBound (pairWord x u) i
    have h2 : (pairWord x u).length ≤ lenPairP.eval x.length := by
      rw [pairWord_length, PolyExpr.eval_pairLen]; omega
    have h3 : cq * ((pairWord x u).length + 1) ^ dq ≤ qBoundP.eval x.length := by
      simp only [qBoundP, PolyExpr.eval_comp, PolyExpr.eval_monomial]
      exact Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq)
    omega
  -- Decode a universal `2 * m(|x|)`-bit witness `wU` into a prefix `u` of length `≤ m(|x|)`.
  let decodeU : Word → Word → Word := fun x wU =>
    let mx := m.eval x.length
    let d := (filterTrueWord (wU.take mx)).length
    (wU.drop mx).take d
  let G : Word → Word → Word → Bool := fun A x u =>
    evalCandOracle k qs tt A (pairWord x u)
  let Check : Word → Word → Word → Bool := fun x wA wU =>
    let A := fstWord wA
    let u := decodeU x wU
    let rootOk := G A x []
    let nodeOk :=
      if u.length == m.eval x.length then
        G A x u == V (pairWord x u)
      else
        let b0 := G A x (u ++ [false])
        let b1 := G A x (u ++ [true])
        G A x u == (if u.length % 2 == 0 then (b0 || b1) else (b0 && b1))
    rootOk && nodeOk
  have hCheck_P : InP (fun p0 =>
      Check (fstWord (fstWord p0)) (sndWord (fstWord p0)) (sndWord p0)) := by
    have hx := core_fst_of core_fst
    have hA := core_fst_of (core_snd_of core_fst)
    have hwU := core_snd
    have hmx := core_polyExpr_of m hx
    have htakeM : CorePolyTimeFn (fun p0 => (sndWord p0).take (m.eval (fstWord (fstWord p0)).length)) := by
      simpa only [List.length_replicate] using core_take hwU hmx
    have hdropM : CorePolyTimeFn (fun p0 => (sndWord p0).drop (m.eval (fstWord (fstWord p0)).length)) := by
      simpa only [List.length_replicate] using core_drop hwU hmx
    have hdBud := core_comp core_filterTrueWord htakeM
    have hu : CorePolyTimeFn (fun p0 => decodeU (fstWord (fstWord p0)) (sndWord p0)) :=
      (core_take hdropM hdBud).of_eq fun _ => rfl
    have hEv := inP_evalCandOracle k hqCore httCore
    have hG_at : ∀ fw : Word → Word, CorePolyTimeFn fw →
        InP (fun p0 => G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0)) (fw p0)) := by
      intro fw hfw
      exact (inP_comp hEv (core_pair hA (core_pair hx hfw))).of_eq fun p0 => by
        simp only [G, fstWord_pairWord, sndWord_pairWord]
    have hroot := hG_at (fun _ => []) (core_const [])
    have hGu := hG_at _ hu
    have hGu0 := hG_at _ (core_append hu (core_const [false]))
    have hGu1 := hG_at _ (core_append hu (core_const [true]))
    have hVu := inP_comp hV (core_pair hx hu)
    have hlenEq : InP (fun p0 => (decodeU (fstWord (fstWord p0)) (sndWord p0)).length ==
        m.eval (fstWord (fstWord p0)).length) := by
      simpa only [List.length_replicate] using inP_lenEq hu hmx
    have hisEven : InP (fun p0 => (decodeU (fstWord (fstWord p0)) (sndWord p0)).length % 2 == 0) :=
      (inP_not (inP_lenOdd hu)).of_eq fun p0 => by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]; omega
    have hleafEq : InP (fun p0 => G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
        (decodeU (fstWord (fstWord p0)) (sndWord p0)) ==
        V (pairWord (fstWord (fstWord p0)) (decodeU (fstWord (fstWord p0)) (sndWord p0)))) :=
      (inP_not (inP_xor hGu hVu)).of_eq fun p0 => by
        cases G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
          (decodeU (fstWord (fstWord p0)) (sndWord p0)) <;>
        cases V (pairWord (fstWord (fstWord p0)) (decodeU (fstWord (fstWord p0)) (sndWord p0))) <;>
        decide
    have hcomb := inP_ite hisEven (inP_or hGu0 hGu1) (inP_and hGu0 hGu1)
    have hintEq : InP (fun p0 => G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
        (decodeU (fstWord (fstWord p0)) (sndWord p0)) ==
        (if (decodeU (fstWord (fstWord p0)) (sndWord p0)).length % 2 == 0 then
          G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
            (decodeU (fstWord (fstWord p0)) (sndWord p0) ++ [false]) ||
          G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
            (decodeU (fstWord (fstWord p0)) (sndWord p0) ++ [true])
         else
          G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
            (decodeU (fstWord (fstWord p0)) (sndWord p0) ++ [false]) &&
          G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
            (decodeU (fstWord (fstWord p0)) (sndWord p0) ++ [true]))) :=
      (inP_not (inP_xor hGu hcomb)).of_eq fun p0 => by
        cases G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
          (decodeU (fstWord (fstWord p0)) (sndWord p0)) <;>
        cases (if (decodeU (fstWord (fstWord p0)) (sndWord p0)).length % 2 == 0 then
          G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
            (decodeU (fstWord (fstWord p0)) (sndWord p0) ++ [false]) ||
          G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
            (decodeU (fstWord (fstWord p0)) (sndWord p0) ++ [true])
         else
          G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
            (decodeU (fstWord (fstWord p0)) (sndWord p0) ++ [false]) &&
          G (fstWord (sndWord (fstWord p0))) (fstWord (fstWord p0))
            (decodeU (fstWord (fstWord p0)) (sndWord p0) ++ [true])) <;>
        decide
    exact (inP_and hroot (inP_ite hlenEq hleafEq hintEq)).of_eq fun _ => rfl
  refine inSigmaP2_of_exists_forall mA mU Check hCheck_P fun x => ?_
  rw [hLspec x]
  have hdecodeU_len : ∀ wU : Word, (decodeU x wU).length ≤ m.eval x.length := by
    intro wU
    simp only [decodeU, filterTrueWord, List.length_take]
    exact Nat.le_trans (Nat.min_le_left _ _)
      (Nat.le_trans (List.length_filter_le _ _) (by simp))
  have hdecodeU_surj : ∀ u : Word, u.length ≤ m.eval x.length →
      ∃ wU : Word, wU.length = mU.eval x.length ∧ decodeU x wU = u := by
    intro u hu
    let mx := m.eval x.length
    let dPart := List.replicate u.length true ++ List.replicate (mx - u.length) false
    let uPart := u ++ List.replicate (mx - u.length) false
    have hdLen : dPart.length = mx := by simp [dPart, mx]; omega
    have huLen : uPart.length = mx := by simp [uPart, mx]; omega
    refine ⟨dPart ++ uPart, ?_, ?_⟩
    · simp only [mU, PolyExpr.eval, List.length_append, hdLen, huLen, mx]; omega
    · simp only [decodeU, filterTrueWord]
      have ht : (dPart ++ uPart).take mx = dPart := List.take_left' hdLen
      have hdp : (dPart ++ uPart).drop mx = uPart := List.drop_left' hdLen
      rw [ht, hdp]
      have hfilt : (dPart.filter id).length = u.length := by
        simp [dPart, List.filter_append]
      rw [hfilt]
      exact List.take_left' rfl
  constructor
  · intro hLx
    rcases hSfin (qBoundP.eval x.length) with ⟨T, hTmem, hTcard⟩
    have hTcard_le : T.card ≤ sCardP.eval x.length := by
      simpa only [sCardP, PolyExpr.eval_comp, PolyExpr.eval_monomial] using hTcard
    rcases exists_padded_oracle_word hTcard_le (fun q hq => ((hTmem q).mp hq).1) with ⟨wA, hwAlen, hAfst⟩
    refine ⟨wA, by simpa only [mA, PolyExpr.eval] using hwAlen, fun wU _ => ?_⟩
    have hG_true : ∀ u : Word, u.length ≤ m.eval x.length →
        G (fstWord wA) x u = evalAltTree V x (m.eval x.length - u.length) u := by
      intro u hu
      rw [hAfst]
      have h1 : G (encodeWordList T.toList) x u =
          evalTTWord k (tt (pairWord x u)) (fun i => S (qs i (pairWord x u))) := by
        refine evalCandOracle_eq_true_oracle fun i => ?_
        rw [Finset.mem_toList, hTmem]
        exact ⟨fun h => h.2, fun hS => ⟨hqLen x u i hu, hS⟩⟩
      rw [h1, ← hqSpec (pairWord x u)]
      simp only [altSubtreeLang, fstWord_pairWord, sndWord_pairWord, hu, ↓reduceIte]
    simp only [Check, Bool.and_eq_true]
    refine ⟨by rw [hG_true [] (Nat.zero_le _)]; simpa using hLx, ?_⟩
    set u := decodeU x wU
    have hu_le : u.length ≤ m.eval x.length := hdecodeU_len wU
    by_cases hEq : u.length = m.eval x.length
    · have hb : (u.length == m.eval x.length) = true := beq_iff_eq.mpr hEq
      simp only [hb, ↓reduceIte, beq_iff_eq]
      rw [hG_true u hu_le, hEq, Nat.sub_self]; rfl
    · have hb : (u.length == m.eval x.length) = false := by rw [beq_eq_false_iff_ne]; exact hEq
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [beq_iff_eq]
      have hu_lt : u.length < m.eval x.length := by omega
      have hsub : m.eval x.length - u.length = (m.eval x.length - (u.length + 1)) + 1 := by omega
      rw [hG_true u hu_le, hG_true (u ++ [false]) (by simp; omega),
          hG_true (u ++ [true]) (by simp; omega), hsub]
      simp only [evalAltTree, List.length_append, List.length_singleton]
  · rintro ⟨wA, _, hall⟩
    have hind : ∀ (r : Nat) (u : Word), u.length + r = m.eval x.length →
        G (fstWord wA) x u = evalAltTree V x r u := by
      intro r
      induction r with
      | zero =>
          intro u hu
          rcases hdecodeU_surj u (by omega) with ⟨wU, hwU_len, hwU_eq⟩
          have hchk := hall wU hwU_len
          simp only [Check, hwU_eq, Bool.and_eq_true] at hchk
          have hb : (u.length == m.eval x.length) = true := beq_iff_eq.mpr (by omega)
          have h2 := hchk.2
          simp only [hb, ↓reduceIte] at h2
          exact beq_iff_eq.mp h2
      | succ r ih =>
          intro u hu
          rcases hdecodeU_surj u (by omega) with ⟨wU, hwU_len, hwU_eq⟩
          have hchk := hall wU hwU_len
          simp only [Check, hwU_eq, Bool.and_eq_true] at hchk
          have hb : (u.length == m.eval x.length) = false := by rw [beq_eq_false_iff_ne]; omega
          have h2 := hchk.2
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2
          have h2eq := beq_iff_eq.mp h2
          rw [h2eq, ih (u ++ [false]) (by simp; omega), ih (u ++ [true]) (by simp; omega)]
          rfl
    have hroot := hind (m.eval x.length) [] (by simp)
    rcases hdecodeU_surj [] (Nat.zero_le _) with ⟨wU, hwU_len, _⟩
    have hchk := hall wU hwU_len
    simp only [Check, Bool.and_eq_true] at hchk
    rw [← hroot]; exact hchk.1

end PNP.OL93OneWordDecreasingAndSigma2CollapseCore

