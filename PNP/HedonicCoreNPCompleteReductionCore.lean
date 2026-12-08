/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HedonicStabilityLatticeAndPotentialCore
import PNP.Wrathall76QBFkCompletenessCore

/-!
# NP-Completeness of Core Stability in Hedonic Games (`Ballester '04`)

This module formalizes Coralio Ballester, *"NP-completeness in hedonic games"*, *Games and
Economic Behavior* **49**(1):1–30 (2004), `doi:10.1016/j.geb.2003.10.003`, proving that deciding
whether a hedonic game in the individually rational coalition-listing encoding admits a
core-stable partition is `NP`-complete — even when every player's preferences over individually
rational coalitions are **strict** (tie-free).
## Main Contents
1. **Exact Individually Rational Listing Encoding & Bridge to Module 1 (Section 1):**
   - Exact representation `HedonicCoreInstance := ℕ × List (List (List ℕ × ℕ))` together with
     `listing`, `WellFormed`, `StrictWellFormed`, `Prefers`, `IsCoreStableInst`, and
     `HedonicCoreFeasible`, matching the definitions in
     `https://github.com/facebookresearch/atlas-lean`
     (`CSLibExt/Complexity/NPComplete/HedonicCoreStablePartitionDefs.lean`, commit
     `ecdb46911bb280bde488cb169f1e5d03a0841718`, definitions-only `96` lines, `0` theorems).
   - Equivalence with general `HedonicGame.IsCoreStable` (`wellFormed_toHedonicGame_core_iff`) and
     the key polynomial-verification lemma (`isCoreStableInst_iff_listed_only`): checking core
     stability against all `2^n - 1` nonempty coalitions reduces to checking only the polynomially
     many listed individually rational coalitions.
2. **Strict Preferences vs. Weak-Order Ties on Variable Gadgets (Section 2):**
   - Explicitly separates strict preferences from weak-order ties:
     - `onePlayer_gadget_fails_strict_prefs`: a 1-player variable gadget cannot support an
       unbiased binary choice under strict preferences (whichever branch the player ranks strictly
       better blocks the other).
     - `onePlayer_gadget_works_weak_ties`: under weak-order ties (`rank(T) = rank(F)`), a
       1-player gadget admits both branches as core-stable partitions.
     - `twoPlayer_gadget_strict_prefs_both_core`: a 2-player symmetric variable gadget `(t, f)`
       (paired with a distinguisher `d` so `A_v ≠ B_v`) satisfies `StrictWellFormed` (zero ties)
       and admits **both** `A_v` (`true`) and `B_v` (`false`) as core-stable partitions.
3. **Lossless Fixed-Width Binary Codec & `NP` Membership (`hedonicCoreExist_in_sigma1`, Section 3):**
   - Fixed-width bitmask-and-binary-rank table representation `HedonicTable` with lossless binary
     codec `encodeHedonicTable` / `decodeHedonicTable` (`decodeHedonicTable_encodeHedonicTable`),
     defining `HedonicCoreExistLang` and `StrictHedonicCoreExistLang`.
   - Concrete uniform polynomial-time `BoolProg` verifier taking an `n × n` partition-equivalence
     matrix witness, proving `InQuantSigma 1 HedonicCoreExistLang` and
     `InQuantSigma 1 StrictHedonicCoreExistLang` — discharging the `NP`-membership half of
     `atlas-lean` `WantedExt/Complexity/NPComplete/HedonicCoreStablePartitionWanted.lean`
     (`hedonicCoreStablePartition_mem_NP`).
4. **Ballester (2004) Strict-Preference `3-SAT ≤_m^p HedonicCoreExist` Reduction (Section 4):**
   - Compiles any `QBFkInst 1` (`3-SAT`) instance into a `StrictWellFormed` `HedonicTable` using
     strict-preference 2-player variable gadgets (`t_v, f_v, d_v`), literal-occurrence capture
     players (`u_{c,r}`), and 3-player Condorcet empty-core clause cycles (`a_{c,0}, a_{c,1},
     a_{c,2}`).
   - Concrete `WordProg` transducer `qbf1ToHedonicProg` proving
     `PolyTimeReducible (QBFkLang 1) HedonicCoreExistLang` and
     `PolyTimeReducible (QBFkLang 1) StrictHedonicCoreExistLang` — discharging the `NP`-hardness
     half (`satDec_polyManyOneRed_hedonicCoreStablePartition`) and establishing full
     `NP`-completeness (`ballester04_hedonic_core_np_complete`).
## Prior Art Attribution
- C. Ballester, *"NP-completeness in hedonic games"*, *Games and Economic Behavior*
  **49**(1):1–30 (2004), `doi:10.1016/j.geb.2003.10.003`.
- Credits `https://github.com/facebookresearch/atlas-lean` (`HedonicCoreStablePartitionDefs.lean`
  and `HedonicCoreStablePartitionWanted.lean`, commit `ecdb46911bb280bde488cb169f1e5d03a0841718`)
  for the definitions-only problem statement; deducts
  `https://github.com/cslib-community/complexitylib` (`Roommates.lean`, commit `6992f3ef`,
  restricted to `Even n` 2-person matchings rather than arbitrary `Finpartition` coalitions).
-/
set_option autoImplicit false
namespace PNP.HedonicCoreNPCompleteReductionCore
open Finset
open PNP.HedonicStabilityLatticeAndPotentialCore
open PNP.Wrathall76AlternatingQuantifierCore
open PNP.Wrathall76QBFkCompletenessCore

/-! ## Section 1: Individually Rational Listing Encoding & Polynomial Core Verification -/
/-- Individually rational hedonic-game instance: number of players `n` and, for each player
`p < n`, a list of pairs `(S, r)` where `S` is an individually rational coalition containing `p`
and `r` is its rank (smaller rank is strictly better; equal ranks indicate indifference). -/
abbrev HedonicCoreInstance := ℕ × List (List (List ℕ × ℕ))
/-- The listed individually rational coalitions and ranks for player `p`. -/
def listing (i : HedonicCoreInstance) (p : ℕ) : List (List ℕ × ℕ) := i.2.getD p []
/-- Well-formedness of an individually rational hedonic-game instance: one listing per player; every coalition
listed by `p` contains `p` and consists of valid player indices `< n`; no player lists the same coalition twice;
every player lists `{p}`; and every listed coalition has rank at most that of `{p}`. -/
def WellFormed (i : HedonicCoreInstance) : Prop := i.2.length = i.1 ∧
    ∀ p < i.1, (∀ c ∈ listing i p, p ∈ c.1 ∧ ∀ q ∈ c.1, q < i.1) ∧ ((listing i p).map fun c => c.1.toFinset).Nodup ∧
      ∃ c ∈ listing i p, c.1.toFinset = {p} ∧ ∀ c' ∈ listing i p, c'.2 ≤ c.2
/-- Strict-preference well-formedness: `WellFormed i` and every player assigns **strictly
distinct** ranks to distinct listed coalitions (no ties among individually rational coalitions). -/
def StrictWellFormed (i : HedonicCoreInstance) : Prop := WellFormed i ∧ ∀ p < i.1, ((listing i p).map Prod.snd).Nodup
/-- Player `p` strictly prefers coalition `S` to coalition `T`: `p` lists `S`, and either does
not list `T` or lists `T` with a strictly larger (worse) rank. -/
def Prefers (i : HedonicCoreInstance) (p : Fin i.1) (S T : Finset (Fin i.1)) : Prop :=
  ∃ c ∈ listing i p.1, c.1.toFinset = S.image Fin.val ∧
    ∀ c' ∈ listing i p.1, c'.1.toFinset = T.image Fin.val → c.2 < c'.2
/-- Core stability of a partition `P` for an individually rational listing instance `i`: no
nonempty coalition `S` has every member strictly preferring `S` to `P.part p`. -/
def IsCoreStableInst (i : HedonicCoreInstance) (P : CoalitionPartition i.1) : Prop :=
  ∀ S : Finset (Fin i.1), S.Nonempty → ∃ p ∈ S, ¬ Prefers i p S (P.part p)
/-- Existence of a core-stable partition for instance `i`. -/
def HedonicCoreFeasible (i : HedonicCoreInstance) : Prop := ∃ P : CoalitionPartition i.1, IsCoreStableInst i P
/-- Extracts the numeric rank of coalition `S` in `p`'s listing (or `none` if unlisted). -/
def lookupRank (xs : List (List ℕ × ℕ)) (S : Finset ℕ) : Option ℕ :=
  match xs.find? (fun c => decide (c.1.toFinset = S)) with
  | some c => some c.2
  | none => none
/-- Maximum rank appearing in a player's listing (`0` if empty). -/
def maxRank (xs : List (List ℕ × ℕ)) : ℕ := xs.foldl (fun acc c => max acc c.2) 0
private theorem le_foldl_max : ∀ (xs : List (List ℕ × ℕ)) (acc : ℕ), acc ≤ xs.foldl (fun a c => max a c.2) acc
  | [], _ => le_rfl
  | c :: cs, acc => le_trans (le_max_left acc c.2) (le_foldl_max cs (max acc c.2))
private theorem mem_le_foldl_max : ∀ (xs : List (List ℕ × ℕ)) (acc : ℕ) {c : List ℕ × ℕ},
    c ∈ xs → c.2 ≤ xs.foldl (fun a d => max a d.2) acc
  | [], _, _, h => nomatch h
  | d :: ds, acc, c, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_trans (le_max_right acc c.2) (le_foldl_max ds (max acc c.2))
    · exact mem_le_foldl_max ds (max acc d.2) hmem
/-- Every listed coalition has rank `≤ maxRank`. -/
theorem rank_le_maxRank {xs : List (List ℕ × ℕ)} {c : List ℕ × ℕ} (hc : c ∈ xs) : c.2 ≤ maxRank xs :=
  mem_le_foldl_max xs 0 hc
/-- Totalized rank of coalition `S` for player `p`: listed rank if present, else `maxRank + 1`. -/
def totalRank (i : HedonicCoreInstance) (p : Fin i.1) (S : Finset (Fin i.1)) : ℕ :=
  match lookupRank (listing i p.1) (S.image Fin.val) with
  | some r => r
  | none => maxRank (listing i p.1) + 1
/-- Converts any `HedonicCoreInstance` into a `HedonicGame i.1` via `totalRank` (smaller rank is better). -/
def toHedonicGame (i : HedonicCoreInstance) : HedonicGame i.1 where
  weakPref p S T := totalRank i p S ≤ totalRank i p T
  pref_refl _ _ := le_rfl
  pref_trans _ _ _ _ h1 h2 := le_trans h1 h2
  pref_total p S T := le_total (totalRank i p S) (totalRank i p T)
private theorem nodup_unique_entry {xs : List (List ℕ × ℕ)}
    (hnd : (xs.map fun c => c.1.toFinset).Nodup) {c₁ c₂ : List ℕ × ℕ}
    (h1 : c₁ ∈ xs) (h2 : c₂ ∈ xs) (heq : c₁.1.toFinset = c₂.1.toFinset) : c₁ = c₂ := by
  induction xs with
  | nil => cases h1
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd ⟨c₂, h2', heq.symm⟩ hnd.1
    · exact absurd ⟨c₁, h1', heq⟩ hnd.1
    · exact ih hnd.2 h1' h2'
/-- Under `Nodup`, `lookupRank xs S = some r` iff there exists `(c, r) ∈ xs` with `c.toFinset = S`. -/
theorem lookupRank_eq_some_iff {xs : List (List ℕ × ℕ)}
    (hnd : (xs.map fun c => c.1.toFinset).Nodup) (S : Finset ℕ) (r : ℕ) :
    lookupRank xs S = some r ↔ ∃ c ∈ xs, c.1.toFinset = S ∧ c.2 = r := by
  unfold lookupRank; cases hf : xs.find? (fun c => decide (c.1.toFinset = S)) with
  | none =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]; intro c hc hS _
    have hnone := List.find?_eq_none.mp hf c hc; simp [hS] at hnone
  | some d =>
    have hdMem : d ∈ xs := List.mem_of_find?_eq_some hf
    have hdEq : d.1.toFinset = S := (by simpa using List.find?_some hf); simp only [Option.some.injEq]; constructor
    · intro hr; exact ⟨d, hdMem, hdEq, hr⟩
    · rintro ⟨c, hc, hS, rfl⟩; have hcd : c = d := nodup_unique_entry hnd hc hdMem (hS.trans hdEq.symm); rw [hcd]
/-- Under `Nodup`, `lookupRank xs S = none` iff no entry in `xs` has `toFinset = S`. -/
theorem lookupRank_eq_none_iff {xs : List (List ℕ × ℕ)} (S : Finset ℕ) :
    lookupRank xs S = none ↔ ∀ c ∈ xs, c.1.toFinset ≠ S := by
  unfold lookupRank; cases hf : xs.find? (fun c => decide (c.1.toFinset = S)) with
  | none => simp only [true_iff]; intro c hc hS; have hnone := List.find?_eq_none.mp hf c hc; simp [hS] at hnone
  | some d =>
    have hdMem : d ∈ xs := List.mem_of_find?_eq_some hf
    have hdEq : d.1.toFinset = S := by simpa using List.find?_some hf
    simp only [reduceCtorEq, false_iff]; intro hall; exact hall d hdMem hdEq
/-- On any well-formed instance, `Prefers i p S T` coincides identically with
`(toHedonicGame i).strictPref p S T`. -/
theorem prefers_iff_toHedonicGame_strictPref {i : HedonicCoreInstance} (hwf : WellFormed i)
    (p : Fin i.1) (S T : Finset (Fin i.1)) : Prefers i p S T ↔ (toHedonicGame i).strictPref p S T := by
  have hnd := (hwf.2 p.1 p.2).2.1; unfold Prefers HedonicGame.strictPref toHedonicGame totalRank; simp only [not_le]
  cases hS : lookupRank (listing i p.1) (S.image Fin.val) with
  | none =>
    have hSnone := (lookupRank_eq_none_iff _).mp hS; constructor
    · rintro ⟨c, hc, hce, _⟩; exact absurd hce (hSnone c hc)
    · rintro ⟨_, hlt⟩
      cases hT : lookupRank (listing i p.1) (T.image Fin.val) with
      | none => simp [hT] at hlt
      | some rT =>
        obtain ⟨c', hc', _, rfl⟩ := (lookupRank_eq_some_iff hnd _ rT).mp hT; have hle := rank_le_maxRank hc'
        simp [hT] at hlt; omega
  | some rS =>
    obtain ⟨c, hc, hce, rfl⟩ := (lookupRank_eq_some_iff hnd _ rS).mp hS
    cases hT : lookupRank (listing i p.1) (T.image Fin.val) with
    | none =>
      have hTnone := (lookupRank_eq_none_iff _).mp hT; have hle := rank_le_maxRank hc; dsimp only; constructor
      · intro _; exact ⟨by omega, by omega⟩
      · intro _; exact ⟨c, hc, hce, fun c' hc' hce' => absurd hce' (hTnone c' hc')⟩
    | some rT =>
      obtain ⟨c', hc', hce', rfl⟩ := (lookupRank_eq_some_iff hnd _ rT).mp hT; dsimp only; constructor
      · rintro ⟨d, hd, hde, hall⟩; have hdc : d = c := nodup_unique_entry hnd hd hc (hde.trans hce.symm)
        subst hdc; have hlt := hall c' hc' hce'; exact ⟨Nat.le_of_lt hlt, hlt⟩
      · rintro ⟨_, hlt⟩; refine ⟨c, hc, hce, fun d hd hde => ?_⟩
        have hdc' : d = c' := nodup_unique_entry hnd hd hc' (hde.trans hce'.symm); subst hdc'; exact hlt
/-- **Equivalence with Module 1 Core Stability (`wellFormed_toHedonicGame_core_iff`):**
For every well-formed individually rational instance `i` and partition `P`, `IsCoreStableInst i P`
holds iff `IsCoreStable (toHedonicGame i) P` holds. -/
theorem wellFormed_toHedonicGame_core_iff {i : HedonicCoreInstance} (hwf : WellFormed i) (P : CoalitionPartition i.1) :
    IsCoreStableInst i P ↔ IsCoreStable (toHedonicGame i) P := by
  unfold IsCoreStableInst IsCoreStable StronglyBlocks; constructor
  · intro h S ⟨hSne, hS⟩; obtain ⟨p, hpS, hnot⟩ := h S hSne
    exact hnot ((prefers_iff_toHedonicGame_strictPref hwf p S (P.part p)).mpr (hS p hpS))
  · intro h S hSne
    by_contra hno
    push Not at hno
    exact h S ⟨hSne, fun p hp => (prefers_iff_toHedonicGame_strictPref hwf p S (P.part p)).mp (hno p hp)⟩
/-- Converts a list of natural numbers `< n` into a `Finset (Fin n)`. -/
def listToFinsetFin (n : ℕ) (xs : List ℕ) : Finset (Fin n) := Finset.univ.filter fun q : Fin n => q.1 ∈ xs
/-- Exact image of `listToFinsetFin n xs` under `Fin.val` when all entries are `< n`. -/
theorem image_val_listToFinsetFin {n : ℕ} {xs : List ℕ} (hb : ∀ q ∈ xs, q < n) :
    (listToFinsetFin n xs).image Fin.val = xs.toFinset := by
  ext x
  simp only [Finset.mem_image, listToFinsetFin, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact hq
  · intro hx; exact ⟨⟨x, hb x hx⟩, hx, rfl⟩
/-- **Key Polynomial-Verification Lemma (`isCoreStableInst_iff_listed_only`):**
For any well-formed instance `i` and partition `P`, `P` is core-stable against all `2^n - 1`
nonempty coalitions IF AND ONLY IF no coalition appearing in any player's IR listing blocks `P`. -/
theorem isCoreStableInst_iff_listed_only {i : HedonicCoreInstance} (hwf : WellFormed i) (P : CoalitionPartition i.1) :
    IsCoreStableInst i P ↔ ∀ p : Fin i.1, ∀ c ∈ listing i p.1,
        ∃ q : Fin i.1, q.1 ∈ c.1 ∧ ¬ Prefers i q (listToFinsetFin i.1 c.1) (P.part q) := by
  constructor
  · intro hCore p c hc; have hmem := (hwf.2 p.1 p.2).1 c hc
    have hne : (listToFinsetFin i.1 c.1).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hmem.1⟩⟩
    obtain ⟨q, hq, hnot⟩ := hCore (listToFinsetFin i.1 c.1) hne; exact ⟨q, (Finset.mem_filter.mp hq).2, hnot⟩
  · intro hList S ⟨p, hpS⟩
    by_contra hno
    push Not at hno; obtain ⟨c, hc, hce, _⟩ := hno p hpS; have hmem := (hwf.2 p.1 p.2).1 c hc
    have hSeq : listToFinsetFin i.1 c.1 = S := by
      ext q
      simp only [listToFinsetFin, Finset.mem_filter, Finset.mem_univ, true_and]
      have := congrArg (fun A => q.1 ∈ A) hce; simp only [List.mem_toFinset, Finset.mem_image] at this
      rw [this]; exact ⟨fun ⟨r, hrS, hrq⟩ => Fin.ext hrq ▸ hrS, fun hqS => ⟨q, hqS, rfl⟩⟩
    obtain ⟨q, hqc, hnot⟩ := hList p c hc; rw [hSeq] at hnot
    have hqS : q ∈ S := (by rw [← hSeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqc⟩); exact hnot (hno q hqS)

/-! ## Section 2: Strict Preferences vs. Weak-Order Ties on Variable Gadgets -/
/-- **1-Player Variable Gadget Impossibility Under Strict Preferences (`onePlayer_gadget_fails_strict_prefs`):**
Suppose a single variable player `v` has strict preferences over two distinct coalitions `T` and `F` (both
containing `v`) and two partitions `P_T` (where `P_T.part v = T` and all other members of `F` strictly prefer `F`
to their parts in `P_T`) and `P_F` (where `P_F.part v = F` and all other members of `T` strictly prefer `T` to
their parts in `P_F`). Then `P_T` and `P_F` CANNOT both be core-stable: whichever of `T, F` player `v` ranks
strictly higher blocks the other! -/
theorem onePlayer_gadget_fails_strict_prefs {n : ℕ} (G : HedonicGame n) (hstrict : G.IsStrictGame)
    (v : Fin n) (T F : Finset (Fin n)) (hvT : v ∈ T) (hvF : v ∈ F) (hne : T ≠ F) (P_T P_F : CoalitionPartition n)
    (hPT_v : P_T.part v = T) (hPF_v : P_F.part v = F) (hF_other : ∀ q ∈ F, q ≠ v → G.strictPref q F (P_T.part q))
    (hT_other : ∀ q ∈ T, q ≠ v → G.strictPref q T (P_F.part q)) : ¬ (IsCoreStable G P_T ∧ IsCoreStable G P_F) := by
  rintro ⟨hCoreT, hCoreF⟩; rcases G.pref_total v T F with hTF | hFT
  · by_cases hFT' : G.weakPref v F T
    · exact hne (hstrict v T F hvT hvF ⟨hTF, hFT'⟩)
    · -- `v` strictly prefers `T` to `F`, so `T` blocks `P_F`!
      refine hCoreF T ⟨⟨v, hvT⟩, fun q hq => ?_⟩; by_cases hqv : q = v
      · subst hqv; rw [hPF_v]; exact ⟨hTF, hFT'⟩
      · exact hT_other q hq hqv
  · by_cases hTF' : G.weakPref v T F
    · exact hne (hstrict v T F hvT hvF ⟨hTF', hFT⟩)
    · -- `v` strictly prefers `F` to `T`, so `F` blocks `P_T`!
      refine hCoreT F ⟨⟨v, hvF⟩, fun q hq => ?_⟩; by_cases hqv : q = v
      · subst hqv; rw [hPT_v]; exact ⟨hFT, hTF'⟩
      · exact hF_other q hq hqv
/-- Explicit 3-player weak-order 1-player variable gadget (`0` is variable player, `1` is true-witness, `2` is
false-witness): player `0` assigns the **same** rank `0` (a tie!) to both `{0, 1}` and `{0, 2}`. -/
def weakOrderOnePlayerGadget : HedonicCoreInstance := (3, [[([0, 1], 0), ([0, 2], 0), ([0], 1)],
    [([0, 1], 0), ([1], 1)], [([0, 2], 0), ([2], 1)]
  ])
/-- Decidable core-stability helper for a fixed 3-player `HedonicCoreInstance` given explicit
coalition-part images `partImg : Fin 3 → Finset ℕ`. -/
private theorem isCoreStableInst3_of_listed {i : HedonicCoreInstance} (hn : i.1 = 3)
    (hwf : WellFormed i) (P : CoalitionPartition i.1) (partImg : Fin 3 → Finset ℕ)
    (himg : ∀ q : Fin i.1, (P.part q).image Fin.val = partImg ⟨q.1, hn ▸ q.2⟩)
    (hcheck : ∀ p : Fin 3, ∀ c ∈ listing i p.1, ∃ q : Fin 3, q.1 ∈ c.1 ∧
        ∀ d ∈ listing i q.1, d.1.toFinset = c.1.toFinset →
          ∃ d' ∈ listing i q.1, d'.1.toFinset = partImg q ∧ d'.2 ≤ d.2) :
    IsCoreStableInst i P := by
  rw [isCoreStableInst_iff_listed_only hwf]; intro p c hc; obtain ⟨q, hqc, hqno⟩ := hcheck ⟨p.1, hn ▸ p.2⟩ c hc
  refine ⟨⟨q.1, hn.symm ▸ q.2⟩, hqc, fun ⟨d, hd, hde, hall⟩ => ?_⟩; have hmem := (hwf.2 p.1 p.2).1 c hc
  have hde' : d.1.toFinset = c.1.toFinset := hde.trans (image_val_listToFinsetFin hmem.2)
  obtain ⟨d', hd', hd'Eq, hle⟩ := hqno d hd hde'
  have hlt := hall d' hd' (hd'Eq.trans (himg ⟨q.1, hn.symm ▸ q.2⟩).symm); omega
/-- Image of `(pairSing3 c).part q` under `Fin.val`. -/
private theorem image_val_pairSing3 (c q : Fin 3) : ((pairSing3 c).part q).image Fin.val =
      if q.1 = c.1 then {c.1} else ({0, 1, 2} : Finset ℕ).erase c.1 := by
  ext x
  simp only [Finset.mem_image, pairSing3, mem_part_partitionOfFn]; by_cases hx : x < 3
  · have hx3 : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    fin_cases c <;> fin_cases q <;> rcases hx3 with rfl | rfl | rfl <;> decide
  · constructor
    · rintro ⟨r, _, rfl⟩; exact absurd r.2 hx
    · intro h; fin_cases c <;> fin_cases q <;> (simp at h; omega)
/-- Image of `(grandPartition (by omega : 0 < 3)).part q` under `Fin.val`. -/
private theorem image_val_grand3 (q : Fin 3) :
    ((grandPartition (by omega : 0 < 3)).part q).image Fin.val = {0, 1, 2} := by
  ext x
  simp only [Finset.mem_image, grandPartition_part, Finset.mem_univ, true_and]; by_cases hx : x < 3
  · have hx3 : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hx3 with rfl | rfl | rfl <;> decide
  · constructor
    · rintro ⟨r, rfl⟩; exact absurd r.2 hx
    · intro h; simp at h; omega
/-- **Weak-Order Ties Rescue the 1-Player Variable Gadget (`onePlayer_gadget_works_weak_ties`):**
`weakOrderOnePlayerGadget` is `WellFormed`, NOT `StrictWellFormed`, and admits BOTH
`{{0, 1}, {2}}` (`true`) and `{{0, 2}, {1}}` (`false`) as core-stable partitions. -/
theorem onePlayer_gadget_works_weak_ties : WellFormed weakOrderOnePlayerGadget ∧
    ¬ StrictWellFormed weakOrderOnePlayerGadget ∧ IsCoreStableInst weakOrderOnePlayerGadget (pairSing3 2) ∧
    IsCoreStableInst weakOrderOnePlayerGadget (pairSing3 1) := by
  have hwf : WellFormed weakOrderOnePlayerGadget := by
    refine ⟨rfl, fun p hp => ?_⟩; change p < 3 at hp
    have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := (by omega); rcases hp3 with rfl | rfl | rfl
    · refine ⟨by decide, by decide, ([0], 1), by decide, by decide, by decide⟩
    · refine ⟨by decide, by decide, ([1], 1), by decide, by decide, by decide⟩
    · refine ⟨by decide, by decide, ([2], 1), by decide, by decide, by decide⟩
  have hnotStrict : ¬ StrictWellFormed weakOrderOnePlayerGadget := fun hS => absurd (hS.2 0 (by decide)) (by decide)
  have hCore2 : IsCoreStableInst weakOrderOnePlayerGadget (pairSing3 2) :=
    isCoreStableInst3_of_listed rfl hwf (pairSing3 2)
      (fun q => if q.1 = 2 then {2} else ({0, 1, 2} : Finset ℕ).erase 2)
      (fun q => image_val_pairSing3 2 q) (by decide)
  have hCore1 : IsCoreStableInst weakOrderOnePlayerGadget (pairSing3 1) :=
    isCoreStableInst3_of_listed rfl hwf (pairSing3 1)
      (fun q => if q.1 = 1 then {1} else ({0, 1, 2} : Finset ℕ).erase 1)
      (fun q => image_val_pairSing3 1 q) (by decide)
  exact ⟨hwf, hnotStrict, hCore2, hCore1⟩
/-- Explicit strict-preference 2-player symmetric variable gadget (`0 = t`, `1 = f`, `2 = d`):
- `t`: `{0, 1, 2} ≻ {0, 1} ≻ {0}`
- `f`: `{0, 1} ≻ {0, 1, 2} ≻ {1}`
- `d`: `{0, 1, 2} ≻ {2}`
Zero ties (`StrictWellFormed`), and admits BOTH `{{0, 1, 2}}` (`true`) and `{{0, 1}, {2}}` (`false`)
as core-stable partitions! -/
def strictTwoPlayerVarGadget : HedonicCoreInstance := (3, [[([0, 1, 2], 0), ([0, 1], 1), ([0], 2)],
    [([0, 1], 0), ([0, 1, 2], 1), ([1], 2)], [([0, 1, 2], 0), ([2], 1)]
  ])
/-- **Strict-Preference 2-Player Variable Gadget (`twoPlayer_gadget_strict_prefs_both_core`):**
`strictTwoPlayerVarGadget` satisfies `StrictWellFormed` (zero ties) and admits BOTH
`grandPartition` (`true`) and `pairSing3 2` (`false`) as core-stable partitions. -/
theorem twoPlayer_gadget_strict_prefs_both_core : StrictWellFormed strictTwoPlayerVarGadget ∧
    IsCoreStableInst strictTwoPlayerVarGadget (grandPartition (by omega : 0 < 3)) ∧
    IsCoreStableInst strictTwoPlayerVarGadget (pairSing3 2) := by
  have hwf : WellFormed strictTwoPlayerVarGadget := by
    refine ⟨rfl, fun p hp => ?_⟩; change p < 3 at hp
    have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := (by omega); rcases hp3 with rfl | rfl | rfl
    · refine ⟨by decide, by decide, ([0], 2), by decide, by decide, by decide⟩
    · refine ⟨by decide, by decide, ([1], 2), by decide, by decide, by decide⟩
    · refine ⟨by decide, by decide, ([2], 1), by decide, by decide, by decide⟩
  have hstrict : StrictWellFormed strictTwoPlayerVarGadget := by
    refine ⟨hwf, fun p hp => ?_⟩; change p < 3 at hp
    have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := (by omega); rcases hp3 with rfl | rfl | rfl <;> decide
  have hCoreT : IsCoreStableInst strictTwoPlayerVarGadget (grandPartition (by omega : 0 < 3)) :=
    isCoreStableInst3_of_listed rfl hwf (grandPartition (by omega : 0 < 3))
      (fun _ => {0, 1, 2}) (fun q => image_val_grand3 q) (by decide)
  have hCoreF : IsCoreStableInst strictTwoPlayerVarGadget (pairSing3 2) :=
    isCoreStableInst3_of_listed rfl hwf (pairSing3 2)
      (fun q => if q.1 = 2 then {2} else ({0, 1, 2} : Finset ℕ).erase 2)
      (fun q => image_val_pairSing3 2 q) (by decide)
  exact ⟨hstrict, hCoreT, hCoreF⟩

/-! ## Section 3: Fixed-Width Binary Codec (`HedonicTable`) & `NP` Membership (`InQuantSigma 1`) -/
/-- A single fixed-width IR coalition slot `(active, mask, rankBits)`:
when `active = true`, represents coalition `{q < n | mask[q] = true}` with rank `bitsToNat rankBits`. -/
structure IRSlot where
  /- Whether this slot is populated (`false` denotes an unused padding slot). -/
  active : Bool
  /- Length-`n` coalition membership bitmask. -/
  mask : Word
  /- Length-`W` LSB-first binary rank. -/
  rankBits : Word
  deriving DecidableEq, Repr
/-- Fixed-width tabular binary representation of an individually rational hedonic game:
`n` players, `L` slots per player, `W`-bit binary ranks, and `n * L` flattened `IRSlot` entries. -/
structure HedonicTable where
  /- Number of players (`0, ..., numPlayers - 1`). -/
  numPlayers : ℕ
  /- Number of IR coalition slots per player. -/
  slotsPerPlayer : ℕ
  /- Bit-width of binary coalition ranks. -/
  rankWidth : ℕ
  /- Flattened list of `numPlayers * slotsPerPlayer` slots. -/
  slots : List IRSlot
  deriving DecidableEq, Repr
/-- Exact bit-width of one encoded `IRSlot` for `(n, W)`: `1 + n + W`. -/
def slotBitWidth (n W : ℕ) : ℕ := 1 + n + W
/-- Encodes one `IRSlot` into `1 + n + W` bits (when `mask.length = n` and `rankBits.length = W`). -/
def encodeIRSlot (s : IRSlot) : Word := s.active :: (s.mask ++ s.rankBits)
/-- Decodes one `IRSlot` from a bitstring given `(n, W)`. -/
def decodeIRSlot (n W : ℕ) (w : Word) : IRSlot := ⟨w.headD false, (w.drop 1).take n, (w.drop (1 + n)).take W⟩
/-- Round-trip law for `decodeIRSlot (encodeIRSlot s)`. -/
theorem decodeIRSlot_encodeIRSlot {n W : ℕ} {s : IRSlot} (hm : s.mask.length = n) (hr : s.rankBits.length = W) :
    decodeIRSlot n W (encodeIRSlot s) = s := by
  cases s with
  | mk act m r =>
    simp only at hm hr
    simp only [decodeIRSlot, encodeIRSlot, List.headD_cons, List.drop_succ_cons, List.drop_zero]
    congr 1
    · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · rw [Nat.add_comm 1 n, List.drop_succ_cons, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega), List.nil_append, List.take_of_length_le (by omega)]
/-- Decodes `count` consecutive fixed-width `IRSlot` records from `bodyW`. -/
def decodeIRSlots (n W : ℕ) : ℕ → Word → List IRSlot
  | 0, _ => []
  | k + 1, w => decodeIRSlot n W (w.take (slotBitWidth n W)) ::
      decodeIRSlots n W k (w.drop (slotBitWidth n W))
/-- Exact length of `decodeIRSlots`. -/
@[simp] theorem decodeIRSlots_length (n W k : ℕ) (w : Word) : (decodeIRSlots n W k w).length = k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [decodeIRSlots, ih]
/-- Exact `i`-th entry of `decodeIRSlots`. -/
theorem decodeIRSlots_getD (n W : ℕ) : ∀ (k i : ℕ) (w : Word), i < k → (decodeIRSlots n W k w).getD i ⟨false, [], []⟩ =
        decodeIRSlot n W ((w.drop (i * slotBitWidth n W)).take (slotBitWidth n W))
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, 0, w, _ => by simp [decodeIRSlots]
  | k + 1, i + 1, w, hi => by
    simp only [decodeIRSlots, List.getD_cons_succ, decodeIRSlots_getD n W k i _ (by omega), List.drop_drop]
    congr 2; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
/-- Well-formedness of bit-widths for `HedonicTable` binary serialization. -/
def HedonicTable.WFShape (t : HedonicTable) : Prop := t.slots.length = t.numPlayers * t.slotsPerPlayer ∧
  ∀ s ∈ t.slots, s.mask.length = t.numPlayers ∧ s.rankBits.length = t.rankWidth
/-- Encodes a `HedonicTable` into a self-delimiting binary `Word`:
`pairWord (pairWord 1^n (pairWord 1^L 1^W)) bodyW`. -/
def encodeHedonicTable (t : HedonicTable) : Word := pairWord (pairWord (List.replicate t.numPlayers true)
      (pairWord (List.replicate t.slotsPerPlayer true) (List.replicate t.rankWidth true)))
    (t.slots.flatMap encodeIRSlot)
/-- Decodes a binary `Word` into `Option HedonicTable`. -/
def decodeHedonicTable (w : Word) : Option HedonicTable := match unpairWord w with
  | none => none
  | some (hdr, bodyW) =>
    match unpairWord hdr with
    | none => none
    | some (nU, lwPair) =>
      match unpairWord lwPair with
      | none => none
      | some (lU, wU) =>
        if nU.all (· == true) && lU.all (· == true) && wU.all (· == true) &&
            decide (bodyW.length = nU.length * lU.length * slotBitWidth nU.length wU.length) then
          some ⟨nU.length, lU.length, wU.length, decodeIRSlots nU.length wU.length (nU.length * lU.length) bodyW⟩
        else none
private theorem decodeIRSlots_flatMap (n W : ℕ) :
    ∀ (xs : List IRSlot), (∀ s ∈ xs, s.mask.length = n ∧ s.rankBits.length = W) →
      decodeIRSlots n W xs.length (xs.flatMap encodeIRSlot) = xs
  | [], _ => rfl
  | s :: ss, h => by
    have hs := h s (List.mem_cons_self ..)
    have hss := decodeIRSlots_flatMap n W ss fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hlen : (encodeIRSlot s).length = slotBitWidth n W := by
      simp only [encodeIRSlot, slotBitWidth, List.length_cons, List.length_append, hs.1, hs.2]; omega
    simp only [List.length_cons, decodeIRSlots, List.flatMap_cons]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, decodeIRSlot_encodeIRSlot hs.1 hs.2, hss]
/-- Exact round-trip theorem for `decodeHedonicTable (encodeHedonicTable t)`. -/
theorem decodeHedonicTable_encodeHedonicTable {t : HedonicTable} (hsh : t.WFShape) :
    decodeHedonicTable (encodeHedonicTable t) = some t := by
  have hlen : (t.slots.flatMap encodeIRSlot).length =
      t.numPlayers * t.slotsPerPlayer * slotBitWidth t.numPlayers t.rankWidth := by
    have hgen : ∀ xs : List IRSlot, (∀ s ∈ xs, (encodeIRSlot s).length = slotBitWidth t.numPlayers t.rankWidth) →
        (xs.flatMap encodeIRSlot).length = xs.length * slotBitWidth t.numPlayers t.rankWidth := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          hxs a (List.mem_cons_self ..), ih fun d hd => hxs d (List.mem_cons_of_mem _ hd)]
        ring
    rw [hgen t.slots (fun s hs => by
      have hsr := hsh.2 s hs
      simp only [encodeIRSlot, slotBitWidth, List.length_cons, List.length_append, hsr.1, hsr.2]; omega), hsh.1]
  have hallN : (List.replicate t.numPlayers true).all (· == true) = true := by simp
  have hallL : (List.replicate t.slotsPerPlayer true).all (· == true) = true := by simp
  have hallW : (List.replicate t.rankWidth true).all (· == true) = true := by simp
  simp only [decodeHedonicTable, encodeHedonicTable, unpairWord_pairWord, hallN, hallL, hallW,
    List.length_replicate, hlen, decide_true, Bool.and_self, ↓reduceIte, ← hsh.1,
    decodeIRSlots_flatMap t.numPlayers t.rankWidth t.slots hsh.2]
/-- Converts a bitmask word `m` of length `n` into the list of player indices `{q < n | m[q] = true}`. -/
def maskToList (n : ℕ) (m : Word) : List ℕ := (List.range n).filter fun q => m.getD q false
/-- Membership in `maskToList n m`: `q ∈ maskToList n m ↔ q < n ∧ m.getD q false = true`. -/
@[simp] theorem mem_maskToList (n : ℕ) (m : Word) (q : ℕ) : q ∈ maskToList n m ↔ q < n ∧ m.getD q false = true := by
  simp [maskToList]
/-- Two length-`n` bitmasks have the same `maskToList.toFinset` iff they are equal words. -/
theorem maskToList_toFinset_eq_iff {n : ℕ} {m₁ m₂ : Word} (h1 : m₁.length = n) (h2 : m₂.length = n) :
    (maskToList n m₁).toFinset = (maskToList n m₂).toFinset ↔ m₁ = m₂ := by
  constructor
  · intro h; apply List.ext_getElem (h1.trans h2.symm); intro q hq1 hq2
    have hq : q < n := (by omega); have hmem := congrArg (fun S => q ∈ S) h
    simp only [List.mem_toFinset, mem_maskToList, hq, true_and,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq1, List.getElem?_eq_getElem hq2, Option.getD_some] at hmem
    exact Bool.eq_iff_iff.mpr (iff_of_eq hmem)
  · rintro rfl; rfl
/-- Converts a `HedonicTable` into an exact `HedonicCoreInstance` (matching `atlas-lean`'s
`ℕ × List (List (List ℕ × ℕ))`), keeping all active slots per player `p < n`. -/
def HedonicTable.toInstance (t : HedonicTable) : HedonicCoreInstance := (t.numPlayers,
   (List.range t.numPlayers).map fun p => ((List.range t.slotsPerPlayer).filterMap fun s =>
       let sl := t.slots.getD (p * t.slotsPerPlayer + s) ⟨false, [], []⟩
       if sl.active then some (maskToList t.numPlayers sl.mask, bitsToNat sl.rankBits) else none))
/-- Exact `listing` of `t.toInstance` for `p < t.numPlayers`. -/
theorem HedonicTable.listing_toInstance (t : HedonicTable) {p : ℕ} (hp : p < t.numPlayers) : listing t.toInstance p =
      (List.range t.slotsPerPlayer).filterMap fun s =>
        let sl := t.slots.getD (p * t.slotsPerPlayer + s) ⟨false, [], []⟩
        if sl.active then some (maskToList t.numPlayers sl.mask, bitsToNat sl.rankBits) else none := by
  unfold listing HedonicTable.toInstance
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp, Option.map_some, Option.getD_some]
/-- Exact `WFShape` recovered from `decodeHedonicTable w = some t`. -/
theorem decodeHedonicTable_wfShape {w : Word} {t : HedonicTable} (hdec : decodeHedonicTable w = some t) :
    t.WFShape ∧ t.numPlayers ≤ w.length ∧ t.slotsPerPlayer ≤ w.length ∧ t.rankWidth ≤ w.length := by
  unfold decodeHedonicTable at hdec; cases hu : unpairWord w with
  | none => simp [hu] at hdec
  | some p0 =>
    rcases p0 with ⟨hdr, bodyW⟩; simp only [hu] at hdec; cases hu1 : unpairWord hdr with
    | none => simp [hu1] at hdec
    | some p1 =>
      rcases p1 with ⟨nU, lwPair⟩; simp only [hu1] at hdec; cases hu2 : unpairWord lwPair with
      | none => simp [hu2] at hdec
      | some p2 =>
        rcases p2 with ⟨lU, wU⟩; simp only [hu2] at hdec; split_ifs at hdec with hc
        simp only [Option.some.injEq] at hdec; subst hdec
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; obtain ⟨⟨⟨_, _⟩, _⟩, hbodyLen⟩ := hc
        have hw1 := congrArg List.length (unpairWord_sound hu); have hw2 := congrArg List.length (unpairWord_sound hu1)
        have hw3 := congrArg List.length (unpairWord_sound hu2); simp only [pairWord_length] at hw1 hw2 hw3
        refine ⟨⟨by simp, fun s hs => ?_⟩, ?_, ?_, ?_⟩
        · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hs; rw [decodeIRSlots_length] at hidx
          have hget : (decodeIRSlots nU.length wU.length (nU.length * lU.length) bodyW)[idx] =
              (decodeIRSlots nU.length wU.length (nU.length * lU.length) bodyW).getD idx ⟨false, [], []⟩ := by
            simp [List.getD_eq_getElem?_getD, hidx]
          rw [hget, decodeIRSlots_getD _ _ _ _ _ hidx]
          have hchunk : ((bodyW.drop (idx * slotBitWidth nU.length wU.length)).take
              (slotBitWidth nU.length wU.length)).length = slotBitWidth nU.length wU.length := by
            rw [List.length_take, List.length_drop, hbodyLen]
            have hmul : (idx + 1) * slotBitWidth nU.length wU.length ≤
                nU.length * lU.length * slotBitWidth nU.length wU.length :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
          simp only [decodeIRSlot, List.length_take, List.length_drop, hchunk]
          unfold slotBitWidth at *
          omega
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only; omega
/-- **CORE STABLE PARTITION EXISTENCE decision language (`HedonicCoreExistLang`):** accepts `w` iff `w` decodes to
a `HedonicTable` whose `HedonicCoreInstance` is `WellFormed` and admits a core-stable partition. -/
noncomputable def HedonicCoreExistLang : Lang := fun w =>
  match decodeHedonicTable w with
  | none => false
  | some t => @decide (WellFormed t.toInstance ∧ HedonicCoreFeasible t.toInstance) (Classical.propDecidable _)
/-- **Strict-Preference CORE STABLE PARTITION EXISTENCE decision language
(`StrictHedonicCoreExistLang`):** accepts `w` iff `w` decodes to a `HedonicTable` whose
`HedonicCoreInstance` is `StrictWellFormed` (zero ties) and admits a core-stable partition. -/
noncomputable def StrictHedonicCoreExistLang : Lang := fun w =>
  match decodeHedonicTable w with
  | none => false
  | some t => @decide (StrictWellFormed t.toInstance ∧ HedonicCoreFeasible t.toInstance)
      (Classical.propDecidable _)
/-- Semantic characterization of `HedonicCoreExistLang`. -/
theorem hedonicCoreExistLang_iff (w : Word) : HedonicCoreExistLang w = true ↔
      ∃ t : HedonicTable, decodeHedonicTable w = some t ∧
        WellFormed t.toInstance ∧ HedonicCoreFeasible t.toInstance := by
  unfold HedonicCoreExistLang; cases hdec : decodeHedonicTable w with
  | none => simp
  | some t => simp
/-- Semantic characterization of `StrictHedonicCoreExistLang`. -/
theorem strictHedonicCoreExistLang_iff (w : Word) : StrictHedonicCoreExistLang w = true ↔
      ∃ t : HedonicTable, decodeHedonicTable w = some t ∧
        StrictWellFormed t.toInstance ∧ HedonicCoreFeasible t.toInstance := by
  unfold StrictHedonicCoreExistLang; cases hdec : decodeHedonicTable w with
  | none => simp
  | some t => simp

/-! ### Bit-Level `BoolProg` Helpers & Concrete `NP` Verifier -/
/-- `BoolProg` checking `|u| < |v|` via `|u| + 1 ≤ |v|`. -/
def ltLenP (u v : WordProg) : BoolProg := .leLen (.cons true u) v
/-- `BoolProg` checking `|u| = |v|`. -/
def eqLenP (u v : WordProg) : BoolProg := .and (.leLen u v) (.leLen v u)
/-- `BoolProg` implication `p → q`. -/
def impB (p q : BoolProg) : BoolProg := .or (.not p) q
/-- `BoolProg` iff `p ↔ q`. -/
def iffB (p q : BoolProg) : BoolProg := .and (impB p q) (impB q p)
/-- `evalB` law for `ltLenP`. -/
@[simp] theorem evalB_ltLenP (u v : WordProg) (x : Word) (env : List ℕ) :
    evalB (ltLenP u v) x env = decide ((evalW u x env).length < (evalW v x env).length) := by
  unfold ltLenP; simp only [evalB]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, evalW_cons, List.length_cons]; exact Nat.succ_le_iff
/-- `evalB` law for `eqLenP`. -/
@[simp] theorem evalB_eqLenP (u v : WordProg) (x : Word) (env : List ℕ) :
    evalB (eqLenP u v) x env = decide ((evalW u x env).length = (evalW v x env).length) := by
  rw [Bool.eq_iff_iff]; simp only [eqLenP, evalB, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> omega
/-- `evalB` law for `impB`. -/
@[simp] theorem evalB_impB (p q : BoolProg) (x : Word) (env : List ℕ) :
    evalB (impB p q) x env = (!(evalB p x env) || evalB q x env) := by
  simp [impB, BoolProg.or, evalB]
/-- `evalB` law for `iffB`. -/
@[simp] theorem evalB_iffB (p q : BoolProg) (x : Word) (env : List ℕ) :
    evalB (iffB p q) x env = (evalB p x env == evalB q x env) := by
  cases hp : evalB p x env <;> cases hq : evalB q x env <;> simp [iffB, evalB_impB, evalB, hp, hq]
/-- First-order `= true` law for `BoolProg.forAllIdx`. -/
private theorem evalB_forAllIdx_iff (bnd : PolyNatExpr) (body : BoolProg) (z : Word) (env : List ℕ) :
    evalB (.forAllIdx bnd body) z env = true ↔ ∀ i < bnd.eval z.length env, evalB body z (i :: env) = true := by
  simp only [evalB, List.all_eq_true, List.mem_range]
/-- First-order `= true` law for `BoolProg.existsIdx`. -/
private theorem evalB_existsIdx_iff (bnd : PolyNatExpr) (body : BoolProg) (z : Word) (env : List ℕ) :
    evalB (.existsIdx bnd body) z env = true ↔ ∃ i < bnd.eval z.length env, evalB body z (i :: env) = true := by
  simp only [BoolProg.existsIdx, evalB, Bool.not_eq_true', List.all_eq_false, List.mem_range]
  exact exists_congr fun i => and_congr_right fun _ => by cases evalB body z (i :: env) <;> simp
/-- First-order `= true` law for `impB`. -/
private theorem evalB_impB_iff (p q : BoolProg) (z : Word) (env : List ℕ) :
    evalB (impB p q) z env = true ↔ (evalB p z env = true → evalB q z env = true) := by
  rw [evalB_impB]; cases evalB p z env <;> cases evalB q z env <;> simp
/-- First-order `= true` law for `BoolProg.and`. -/
private theorem evalB_and_iff (p q : BoolProg) (z : Word) (env : List ℕ) :
    evalB (.and p q) z env = true ↔ evalB p z env = true ∧ evalB q z env = true := by
  simp [evalB]
/-- First-order `= true` law for `BoolProg.not`. -/
private theorem evalB_not_iff (p : BoolProg) (z : Word) (env : List ℕ) :
    evalB (.not p) z env = true ↔ evalB p z env ≠ true := by
  cases h : evalB p z env <;> simp [evalB, h]
/-- First-order `= true` law for `iffB`. -/
private theorem evalB_iffB_iff (p q : BoolProg) (z : Word) (env : List ℕ) :
    evalB (iffB p q) z env = true ↔ (evalB p z env = evalB q z env) := by
  rw [evalB_iffB, beq_iff_eq]
/-- First-order `= true` law for `BoolProg.eqWord`. -/
private theorem evalB_eqWord_iff (u v : WordProg) (z : Word) (env : List ℕ) :
    evalB (.eqWord u v) z env = true ↔ evalW u z env = evalW v z env := by
  simp [evalB]
/-- First-order `= true` law for `BoolProg.natCmp`. -/
private theorem evalB_natCmp_iff (p : PolyNatBool) (z : Word) (env : List ℕ) :
    evalB (.natCmp p) z env = true ↔ p.eval z.length env = true := Iff.rfl
/-- First-order `= true` law for `.not (.eqWord u v)`. -/
private theorem evalB_not_eqWord_iff (u v : WordProg) (z : Word) (env : List ℕ) :
    evalB (.not (.eqWord u v)) z env = true ↔ evalW u z env ≠ evalW v z env := by
  simp [evalB]
/-- First-order `= true` law for `.not (.natCmp (.eq a b))`. -/
private theorem evalB_not_eqNat_iff (a b : PolyNatExpr) (z : Word) (env : List ℕ) :
    evalB (.not (.natCmp (.eq a b))) z env = true ↔ a.eval z.length env ≠ b.eval z.length env := by
  simp [evalB, PolyNatBool.eval]
/-- Direct evaluation law for `WordProg.unaryExpr (.loopVar idx)` without unfolding other `WordProg`s. -/
private theorem evalW_unaryLoopVar (idx : ℕ) (z : Word) (env : List ℕ) :
    evalW (.unaryExpr (.loopVar idx)) z env = List.replicate (env.getD idx 0) true := rfl
/-- Exact evaluation of `BoolProg.bitAt u (.unaryExpr (.loopVar idx))` as `getD`. -/
private theorem evalB_bitAt_loopVar (u : WordProg) (idx : ℕ) (z : Word) (env : List ℕ) :
    evalB (.bitAt u (.unaryExpr (.loopVar idx))) z env = (evalW u z env).getD (env.getD idx 0) false := by
  simp only [BoolProg.bitAt, evalB, evalW, PolyNatExpr.eval, List.length_replicate, List.length_cons, List.length_nil]
  set k := env.getD idx 0; cases h : (evalW u z env).drop k with
  | nil =>
    have hge : (evalW u z env).length ≤ k := List.drop_eq_nil_iff.mp h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
  | cons c cs =>
    have hlt : k < (evalW u z env).length := by
      by_contra hge; push Not at hge; rw [List.drop_eq_nil_iff.mpr hge] at h; cases h
    have hc : (evalW u z env)[k] = c := by rw [List.drop_eq_getElem_cons hlt] at h; injection h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, hc]
    simp only [List.take_succ_cons, List.take_zero]; cases c <;> rfl
/-- `evalB` law for `allTrueProg`. -/
theorem evalB_allTrueProg_eq (u : WordProg) (x : Word) (env : List ℕ) :
    evalB (allTrueProg u) x env = (evalW u x env).all (· == true) := by
  unfold allTrueProg; simp only [evalB, evalW, PolyNatExpr.eval, BoolProg.bitAt, List.getD_cons_zero]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]; constructor
  · intro h b hb; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb; have hi' := h i (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq, List.length_replicate, List.length_cons, List.length_nil] at hi'
    have htake : ((evalW u x env).drop i).take 1 = [(evalW u x env)[i]] := by rw [List.drop_eq_getElem_cons hi]; rfl
    rw [htake] at hi'
    injection hi' with hb1; simp [hb1]
  · intro h i hi; have hlt : i < (evalW u x env).length := List.mem_range.mp hi
    have hb : (evalW u x env)[i] = true := by simpa using h _ (List.getElem_mem hlt)
    simp only [decide_eq_true_eq, List.length_replicate, List.length_cons, List.length_nil]
    rw [List.drop_eq_getElem_cons hlt]; simp [hb]
/-- Exact LSB-first binary `<` characterization for equal-length `W`-bit words. -/
theorem bitsToNat_lt_iff_exists_msb {W : ℕ} : ∀ (a b : Word), a.length = W → b.length = W →
      (bitsToNat a < bitsToNat b ↔ ∃ k < W, a.getD k false = false ∧ b.getD k false = true ∧
          ∀ j < W, k < j → a.getD j false = b.getD j false) := by
  induction W with
  | zero =>
    intro a b ha hb; have ha0 : a = [] := List.eq_nil_of_length_eq_zero ha
    have hb0 : b = [] := List.eq_nil_of_length_eq_zero hb; subst ha0; subst hb0; simp [bitsToNat]
  | succ W ih =>
    intro a b ha hb; cases a with
    | nil => simp at ha
    | cons a0 as =>
      cases b with
      | nil => simp at hb
      | cons b0 bs =>
        simp only [List.length_cons] at ha hb; have ih' := ih as bs (by omega) (by omega); simp only [bitsToNat]
        constructor
        · intro hlt; by_cases htail : bitsToNat as < bitsToNat bs
          · obtain ⟨k, hk, hak, hbk, hall⟩ := ih'.mp htail
            refine ⟨k + 1, by omega, by simpa using hak, by simpa using hbk, fun j hj hkj => ?_⟩; cases j with
            | zero => omega
            | succ j' => simpa using hall j' (by omega) (by omega)
          · have heq : bitsToNat as = bitsToNat bs := by cases a0 <;> cases b0 <;> simp at hlt <;> omega
            have hab0 : a0 = false ∧ b0 = true := by cases a0 <;> cases b0 <;> simp at hlt ⊢ <;> omega
            have htailEq : as = bs := by
              by_contra hne
              have hneNat : bitsToNat as ≠ bitsToNat bs := by
                intro heqN
                have hbit : ∀ j, as.getD j false = bs.getD j false := by
                  have htb : ∀ (w : Word) (j : ℕ), (bitsToNat w).testBit j = w.getD j false := by
                    intro w; induction w with
                    | nil => intro j; simp [bitsToNat]
                    | cons c cs ihw =>
                      intro j; cases j with
                      | zero => cases c <;> simp [bitsToNat, Nat.testBit_zero]
                      | succ j' =>
                        rw [bitsToNat, Nat.testBit_succ]
                        have hdiv : ((if c then 1 else 0) + 2 * bitsToNat cs) / 2 = bitsToNat cs := by
                          cases c <;> simp; omega
                        rw [hdiv, ihw j']; rfl
                  intro j; rw [← htb as j, ← htb bs j, heqN]
                apply hne; apply List.ext_getElem (by omega); intro j hj1 hj2; have := hbit j
                simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
                  List.getElem?_eq_getElem hj2] using this
              exact hneNat heq
            subst htailEq; refine ⟨0, by omega, hab0.1, hab0.2, fun j _ h0j => ?_⟩; cases j with
            | zero => omega
            | succ j' => rfl
        · rintro ⟨k, hk, hak, hbk, hall⟩
          cases k with
          | zero =>
            simp only [List.getD_cons_zero] at hak hbk
            have htailEq : as = bs := by
              apply List.ext_getElem (by omega); intro j hj1 hj2; have := hall (j + 1) (by omega) (by omega)
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] using this
            subst htailEq; subst hak; subst hbk; simp
          | succ k' =>
            simp only [List.getD_cons_succ] at hak hbk
            have hlt' : bitsToNat as < bitsToNat bs := ih'.mpr
              ⟨k', by omega, hak, hbk, fun j hj hkj => by simpa using hall (j + 1) (by omega) (by omega)⟩
            cases a0 <;> cases b0 <;> simp <;> omega
/-- `BoolProg` comparing two `W`-bit LSB-first words `a < b` (where `W = |wU|` and `W ≤ |x|`).
`a` and `b` take the de Bruijn binder depth offset (`1` at outer `existsIdx`, `2` at inner `forAllIdx`). -/
def binLtProg (wU : WordProg) (a b : ℕ → WordProg) : BoolProg := .existsIdx .inputLen
    (.and (ltLenP (.unaryExpr (.loopVar 0)) wU) (.and (.and (.not (.bitAt (a 1) (.unaryExpr (.loopVar 0))))
                (.bitAt (b 1) (.unaryExpr (.loopVar 0))))
          (.forAllIdx .inputLen (impB (.and (ltLenP (.unaryExpr (.loopVar 0)) wU)
                        (.natCmp (.lt (.loopVar 1) (.loopVar 0))))
              (iffB (.bitAt (a 2) (.unaryExpr (.loopVar 0))) (.bitAt (b 2) (.unaryExpr (.loopVar 0))))))))
/-- Exact evaluation of `binLtProg wU a b` when `a 1`, `b 1` at `k :: env` and `a 2`, `b 2` at
`j :: k :: env` all evaluate to `av`, `bv` of length `|wU| ≤ |z|`. -/
theorem evalB_binLtProg (wU : WordProg) (a b : ℕ → WordProg) (z : Word) (env : List ℕ) (av bv : Word)
    (hwEnv : ∀ env', evalW wU z env' = evalW wU z env) (ha1 : ∀ k, evalW (a 1) z (k :: env) = av)
    (hb1 : ∀ k, evalW (b 1) z (k :: env) = bv) (ha2 : ∀ j k, evalW (a 2) z (j :: k :: env) = av)
    (hb2 : ∀ j k, evalW (b 2) z (j :: k :: env) = bv) (haLen : av.length = (evalW wU z env).length)
    (hbLen : bv.length = (evalW wU z env).length) (hwLe : (evalW wU z env).length ≤ z.length) :
    evalB (binLtProg wU a b) z env = decide (bitsToNat av < bitsToNat bv) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, bitsToNat_lt_iff_exists_msb av bv haLen hbLen]; unfold binLtProg
  simp only [evalB_existsIdx_iff, evalB_forAllIdx_iff, evalB_and_iff, evalB_not_iff,
    evalB_impB_iff, evalB_iffB_iff, evalB_ltLenP, evalB_bitAt_loopVar, evalB_natCmp_iff, evalW,
    hwEnv, ha1, hb1, ha2, hb2, PolyNatExpr.eval, PolyNatBool.eval,
    List.getD_cons_zero, List.getD_cons_succ, List.length_replicate, decide_eq_true_eq]
  constructor
  · rintro ⟨k, _, hk, ⟨hak, hbk⟩, hall⟩
    exact ⟨k, hk, Bool.eq_false_iff.mpr hak, hbk, fun j hj hkj => hall j (by omega) ⟨hj, hkj⟩⟩
  · rintro ⟨k, hk, hak, hbk, hall⟩
    exact ⟨k, by omega, hk, ⟨by rw [hak]; exact Bool.false_ne_true, hbk⟩, fun j _ ⟨hj, hkj⟩ => hall j hj hkj⟩
/-- Header projection `WordProg`s for an encoded `HedonicTable` word `x`:
`nU = 1^n`, `lU = 1^L`, `wU = 1^W`, `bodyW`. -/
def htN (x : WordProg) : WordProg := .fst (.fst x)
/-- Slot-count unary word `1^L` of an encoded `HedonicTable`. -/
def htL (x : WordProg) : WordProg := .fst (.snd (.fst x))
/-- Rank bit-width unary word `1^W` of an encoded `HedonicTable`. -/
def htW (x : WordProg) : WordProg := .snd (.snd (.fst x))
/-- Flattened slot body word of an encoded `HedonicTable`. -/
def htBody (x : WordProg) : WordProg := .snd x
/-- Unary word of length `slotBitWidth n W = 1 + n + W`. -/
def htSlotWid (x : WordProg) : WordProg := .cons true (.append (htN x) (htW x))
/-- `BoolProg` checking `decodeHedonicTable x ≠ none`. -/
def validHedonicHeaderProg (x : WordProg) : BoolProg :=
  .and (.and (.and (.isPair x) (.isPair (.fst x))) (.isPair (.snd (.fst x))))
  (.and (.and (.and (allTrueProg (htN x)) (allTrueProg (htL x))) (allTrueProg (htW x)))
        (eqLenP (htBody x) (.mulUnary (.mulUnary (htN x) (htL x)) (htSlotWid x))))
/-- Exact equivalence between `validHedonicHeaderProg` and `(decodeHedonicTable x).isSome`. -/
theorem evalB_validHedonicHeaderProg (x : WordProg) (z : Word) (env : List ℕ) :
    evalB (validHedonicHeaderProg x) z env = (decodeHedonicTable (evalW x z env)).isSome := by
  unfold validHedonicHeaderProg decodeHedonicTable htSlotWid htN htL htW htBody
  simp only [evalB, evalB_allTrueProg_eq, evalB_eqLenP, evalW, evalW_cons]; cases hu : unpairWord (evalW x z env) with
  | none => simp
  | some p0 =>
    rcases p0 with ⟨hdr, bodyW⟩; simp only [fstWord, sndWord, hu, Option.isSome_some, Bool.true_and]
    cases hu1 : unpairWord hdr with
    | none => simp
    | some p1 =>
      rcases p1 with ⟨nU, lw⟩; simp only [Option.isSome_some, Bool.true_and]; cases hu2 : unpairWord lw with
      | none => simp
      | some p2 =>
        rcases p2 with ⟨lU, wU⟩
        simp only [Option.isSome_some, Bool.true_and, List.length_replicate, List.length_cons, List.length_append]
        have hlen : (bodyW.length = nU.length * lU.length * (nU.length + wU.length + 1)) ↔
            (bodyW.length = nU.length * lU.length * slotBitWidth nU.length wU.length) := by
          simp only [slotBitWidth]; constructor <;> intro h <;>
            (convert h using 2; omega)
        rw [decide_eq_decide.mpr hlen]
        cases nU.all (· == true) <;> cases lU.all (· == true) <;> cases wU.all (· == true) <;>
          cases decide (bodyW.length = nU.length * lU.length * slotBitWidth nU.length wU.length) <;>
          simp
/-- Unary bit-offset of slot `(p, s)` inside `htBody x`: `(p * L + s) * (1 + n + W)`. -/
def slotOffP (x pU sU : WordProg) : WordProg := .mulUnary (.append (.mulUnary pU (htL x)) sU) (htSlotWid x)
/-- `BoolProg` testing whether slot `(p, s)` is active (`active = true`). -/
def slotActP (x pU sU : WordProg) : BoolProg := .bitAt (htBody x) (slotOffP x pU sU)
/-- `WordProg` slicing the length-`n` coalition bitmask of slot `(p, s)`. -/
def slotMaskP (x pU sU : WordProg) : WordProg := .slice (htBody x) (.cons true (slotOffP x pU sU)) (htN x)
/-- `WordProg` slicing the length-`W` binary rank of slot `(p, s)`. -/
def slotRankP (x pU sU : WordProg) : WordProg :=
  .slice (htBody x) (.cons true (.append (slotOffP x pU sU) (htN x))) (htW x)
/-- `BoolProg` testing whether bitmask `m 1` (at depth `+1`) equals singleton `{p}`:
`∀ q < n, (m 1)[q] ↔ q = p`. -/
def isSingletonMaskP (x : WordProg) (m : ℕ → WordProg) (pIdx : ℕ) : BoolProg := .forAllIdx .inputLen
    (impB (ltLenP (.unaryExpr (.loopVar 0)) (htN x)) (iffB (.bitAt (m 1) (.unaryExpr (.loopVar 0)))
            (.natCmp (.eq (.loopVar 0) (.loopVar (pIdx + 1))))))
/-- `BoolProg` verifying `WellFormed t.toInstance` on a valid encoded `HedonicTable` word `x`:
1. Every active slot `(p, s)` has `mask[p] = true`;
2. No two distinct active slots `(p, s₁)` and `(p, s₂)` have identical masks (`Nodup`);
3. Every player `p` has an active slot `s₀` whose mask is `{p}` and whose rank is `≥` every
   active slot's rank (i.e., no active slot has rank strictly greater than `s₀`'s rank). -/
def wfHedonicProg (x : WordProg) : BoolProg :=
  -- Loop variable stack inside player loop `p`: `[p]` (`loopVar 0 = p`)
  .forAllIdx .inputLen
    (impB (ltLenP (.unaryExpr (.loopVar 0)) (htN x))
      -- (1) Every active slot `s` of `p` has `mask[p] = true` (env: `[s, p]`)
      (.and (.forAllIdx .inputLen (impB (.and (ltLenP (.unaryExpr (.loopVar 0)) (htL x))
                      (slotActP x (.unaryExpr (.loopVar 1)) (.unaryExpr (.loopVar 0))))
            (.bitAt (slotMaskP x (.unaryExpr (.loopVar 1)) (.unaryExpr (.loopVar 0))) (.unaryExpr (.loopVar 1)))))
      -- (2) Nodup: distinct active slots `s₁ ≠ s₂` of `p` have distinct masks (env: `[s₂, s₁, p]`)
      (.and (.forAllIdx .inputLen (impB (.and (ltLenP (.unaryExpr (.loopVar 0)) (htL x))
                      (slotActP x (.unaryExpr (.loopVar 1)) (.unaryExpr (.loopVar 0))))
            (.forAllIdx .inputLen (impB (.and (ltLenP (.unaryExpr (.loopVar 0)) (htL x))
                    (.and (slotActP x (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 0)))
                          (.not (.natCmp (.eq (.loopVar 0) (.loopVar 1))))))
                (.not (.eqWord (slotMaskP x (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 1)))
                  (slotMaskP x (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 0)))))))))
      -- (3) Singleton `{p}` is listed at some slot `s₀` with rank `≥` every active slot `s'`
      -- env inside `s₀`: `[s₀, p]`
      (.existsIdx .inputLen (.and (ltLenP (.unaryExpr (.loopVar 0)) (htL x))
        (.and (slotActP x (.unaryExpr (.loopVar 1)) (.unaryExpr (.loopVar 0))) (.and (isSingletonMaskP x
                (fun d => slotMaskP x (.unaryExpr (.loopVar (1 + d))) (.unaryExpr (.loopVar d))) 1)
              (.forAllIdx .inputLen (impB (.and (ltLenP (.unaryExpr (.loopVar 0)) (htL x))
                            (slotActP x (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 0))))
                  (.not (binLtProg (htW x)
                    (fun d => slotRankP x (.unaryExpr (.loopVar (2 + d))) (.unaryExpr (.loopVar (1 + d))))
                    (fun d => slotRankP x (.unaryExpr (.loopVar (2 + d))) (.unaryExpr (.loopVar d))))))))))))))
/-- `BoolProg` verifying strictness (no two distinct active slots of `p` share the same rank). -/
def strictRanksProg (x : WordProg) : BoolProg := .forAllIdx .inputLen
    (impB (ltLenP (.unaryExpr (.loopVar 0)) (htN x)) (.forAllIdx .inputLen
        (impB (.and (ltLenP (.unaryExpr (.loopVar 0)) (htL x))
                    (slotActP x (.unaryExpr (.loopVar 1)) (.unaryExpr (.loopVar 0))))
          (.forAllIdx .inputLen (impB (.and (ltLenP (.unaryExpr (.loopVar 0)) (htL x))
                  (.and (slotActP x (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 0)))
                        (.not (.natCmp (.eq (.loopVar 0) (.loopVar 1))))))
              (.not (.eqWord (slotRankP x (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 1)))
                (slotRankP x (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 0))))))))))
/-- Slices row `p` (length `n`) from an `n × n` equivalence-matrix witness `y`. -/
def matRowP (x y pU : WordProg) : WordProg := .slice y (.mulUnary pU (htN x)) (htN x)
/-- `BoolProg` checking that `y` has exact length `n * n` and encodes an equivalence relation
(reflexive, symmetric, transitive) on `Fin n`. -/
def validEquivMatProg (x y : WordProg) : BoolProg := .and (eqLenP y (.mulUnary (htN x) (htN x))) (.and
    -- Reflexive: `∀ p < n, M[p, p] = true`
    (.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) (htN x))
        (.bitAt (matRowP x y (.unaryExpr (.loopVar 0))) (.unaryExpr (.loopVar 0)))))
  (.and
    -- Symmetric: `∀ p < n, ∀ q < n, M[p, q] ↔ M[q, p]`
    (.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) (htN x))
        (.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) (htN x))
            (iffB (.bitAt (matRowP x y (.unaryExpr (.loopVar 1))) (.unaryExpr (.loopVar 0)))
                  (.bitAt (matRowP x y (.unaryExpr (.loopVar 0))) (.unaryExpr (.loopVar 1))))))))
    -- Transitive: `∀ p, q, r < n, (M[p, q] ∧ M[q, r]) → M[p, r]`
    (.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) (htN x))
        (.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) (htN x))
            (.forAllIdx .inputLen (impB (ltLenP (.unaryExpr (.loopVar 0)) (htN x))
                (impB (.and (.bitAt (matRowP x y (.unaryExpr (.loopVar 2))) (.unaryExpr (.loopVar 1)))
                    (.bitAt (matRowP x y (.unaryExpr (.loopVar 1))) (.unaryExpr (.loopVar 0))))
                  (.bitAt (matRowP x y (.unaryExpr (.loopVar 2))) (.unaryExpr (.loopVar 0))))))))))))
/-- `BoolProg` checking `Prefers q S M_q` where `S = slotMaskP x p₀ s₀` and `M_q = matRowP x y q`,
with loop environment `[q, s₀, p₀]` (`q = loopVar 0`, `s₀ = loopVar 1`, `p₀ = loopVar 2`). -/
def prefersSlotOverPartProg (x y : WordProg) : BoolProg :=
  -- `∃ s₁ < L` (env `[s₁, q, s₀, p₀]`): `s₁` active for `q`, `mask(q, s₁) = mask(p₀, s₀)`,
  -- and `∀ s₂ < L` (env `[s₂, s₁, q, s₀, p₀]`): `(s₂ active for q ∧ mask(q, s₂) = M_q) → rank(q, s₁) < rank(q, s₂)`
  .existsIdx .inputLen
    (.and (ltLenP (.unaryExpr (.loopVar 0)) (htL x))
    (.and (slotActP x (.unaryExpr (.loopVar 1)) (.unaryExpr (.loopVar 0))) (.and (.eqWord
            (slotMaskP x (.unaryExpr (.loopVar 1)) (.unaryExpr (.loopVar 0)))
            (slotMaskP x (.unaryExpr (.loopVar 3)) (.unaryExpr (.loopVar 2))))
          (.forAllIdx .inputLen (impB (.and (ltLenP (.unaryExpr (.loopVar 0)) (htL x))
                  (.and (slotActP x (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 0))) (.eqWord
                          (slotMaskP x (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 0)))
                          (matRowP x y (.unaryExpr (.loopVar 2))))))
              (binLtProg (htW x) (fun d => slotRankP x (.unaryExpr (.loopVar (2 + d))) (.unaryExpr (.loopVar (1 + d))))
                (fun d => slotRankP x (.unaryExpr (.loopVar (2 + d))) (.unaryExpr (.loopVar d)))))))))
/-- `BoolProg` verifying core stability of equivalence-matrix witness `y` against all active listed
coalitions in `x`: for every player `p₀ < n` and active slot `s₀ < L`, there exists `q < n` in
`mask(p₀, s₀)` such that `¬ Prefers(q, mask(p₀, s₀), M_q)`. -/
def coreStableMatProg (x y : WordProg) : BoolProg := .forAllIdx .inputLen
    (impB (ltLenP (.unaryExpr (.loopVar 0)) (htN x)) (.forAllIdx .inputLen
        (impB (.and (ltLenP (.unaryExpr (.loopVar 0)) (htL x))
                    (slotActP x (.unaryExpr (.loopVar 1)) (.unaryExpr (.loopVar 0))))
          (.existsIdx .inputLen (.and (ltLenP (.unaryExpr (.loopVar 0)) (htN x))
            (.and (.bitAt (slotMaskP x (.unaryExpr (.loopVar 2)) (.unaryExpr (.loopVar 1))) (.unaryExpr (.loopVar 0)))
                  (.not (prefersSlotOverPartProg x y))))))))
/-- Full `NP` certificate verifier `BoolProg` on `pairWord x y` for `HedonicCoreExistLang`. -/
def hedonicCoreNPVerifierProg : BoolProg := .and (validHedonicHeaderProg (.fst .id))
  (.and (wfHedonicProg (.fst .id)) (.and (validEquivMatProg (.fst .id) (.snd .id))
        (coreStableMatProg (.fst .id) (.snd .id))))
/-- Full `NP` certificate verifier `BoolProg` on `pairWord x y` for `StrictHedonicCoreExistLang`. -/
def strictHedonicCoreNPVerifierProg : BoolProg := .and hedonicCoreNPVerifierProg (strictRanksProg (.fst .id))
/-- Encodes any `CoalitionPartition n` as an `n * n`-bit equivalence matrix word. -/
def encodePartitionMat {n : ℕ} (P : CoalitionPartition n) : Word := (List.range n).flatMap fun p =>
    (List.range n).map fun q =>
      if hp : p < n then
        if hq : q < n then decide (⟨q, hq⟩ ∈ P.part ⟨p, hp⟩) else false
      else false
/-- Length of `encodePartitionMat P` is `n * n`. -/
theorem encodePartitionMat_length {n : ℕ} (P : CoalitionPartition n) : (encodePartitionMat P).length = n * n := by
  unfold encodePartitionMat
  have hgen : ∀ (xs : List ℕ) (f : ℕ → Word), (∀ a ∈ xs, (f a).length = n) →
      (xs.flatMap f).length = xs.length * n := by
    intro xs f hf; induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hf a (List.mem_cons_self ..), ih fun b hb => hf b (List.mem_cons_of_mem _ hb)]
      ring
  rw [hgen _ _ fun _ _ => by simp, List.length_range]
/-- Helper: extracts row `p` from `encodePartitionMat P`. -/
theorem encodePartitionMat_row {n : ℕ} (P : CoalitionPartition n) {p : ℕ} (hp : p < n) :
    ((encodePartitionMat P).drop (p * n)).take n = (List.range n).map fun q =>
        if hq : q < n then decide (⟨q, hq⟩ ∈ P.part ⟨p, hp⟩) else false := by
  have hgen : ∀ (k : ℕ) (f : ℕ → Word), (∀ a, (f a).length = n) →
      ∀ i < k, (((List.range k).flatMap f).drop (i * n)).take n = f i := by
    intro k f hf; induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hpref : ((List.range k).flatMap f).length = k * n := by
        have hlen : ∀ (xs : List ℕ), (xs.flatMap f).length = xs.length * n := by
          intro xs; induction xs with
          | nil => simp
          | cons a as iha => simp [List.flatMap_cons, hf a, iha]; ring
        rw [hlen, List.length_range]
      by_cases hik : i < k
      · have hle : i * n + n ≤ k * n := by
          have : (i + 1) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
          linarith
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop, hpref]; omega)]
        exact ih i hik
      · have heq : i = k := by omega
        subst heq
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
          List.nil_append, List.take_of_length_le (by rw [hf])]
  have hrow := hgen n (fun p' => (List.range n).map fun q =>
      if hp' : p' < n then if hq : q < n then decide (⟨q, hq⟩ ∈ P.part ⟨p', hp'⟩) else false else false)
    (fun _ => by simp) p hp
  simpa [encodePartitionMat, hp] using hrow
/-- Setoid on `Fin n` induced by a valid `n * n`-bit equivalence matrix `y`. -/
def equivMatSetoid (n : ℕ) (y : Word) (hrefl : ∀ p : Fin n, y.getD (p.1 * n + p.1) false = true)
    (hsym : ∀ p q : Fin n, y.getD (p.1 * n + q.1) false = y.getD (q.1 * n + p.1) false)
    (htrans : ∀ p q r : Fin n, y.getD (p.1 * n + q.1) false = true →
      y.getD (q.1 * n + r.1) false = true → y.getD (p.1 * n + r.1) false = true) :
    Setoid (Fin n) where
  r p q := y.getD (p.1 * n + q.1) false = true
  iseqv := ⟨hrefl, fun {p q} h => by rw [← hsym p q]; exact h, fun h1 h2 => htrans _ _ _ h1 h2⟩
/- Decidability of `equivMatSetoid`. -/
instance instDecidableRelEquivMatSetoid (n : ℕ) (y : Word) (hrefl hsym htrans) :
    DecidableRel (equivMatSetoid n y hrefl hsym htrans).r :=
  fun p q => inferInstanceAs (Decidable (y.getD (p.1 * n + q.1) false = true))
/-- Reconstructs a `CoalitionPartition n` from a valid `n * n`-bit equivalence matrix `y`. -/
def partitionOfEquivMat (n : ℕ) (y : Word) (hrefl : ∀ p : Fin n, y.getD (p.1 * n + p.1) false = true)
    (hsym : ∀ p q : Fin n, y.getD (p.1 * n + q.1) false = y.getD (q.1 * n + p.1) false)
    (htrans : ∀ p q r : Fin n, y.getD (p.1 * n + q.1) false = true →
      y.getD (q.1 * n + r.1) false = true → y.getD (p.1 * n + r.1) false = true) :
    CoalitionPartition n :=
  Finpartition.ofSetoid (equivMatSetoid n y hrefl hsym htrans)
/-- Membership in a part of `partitionOfEquivMat` matches bit `(p, q)` of `y`. -/
theorem mem_part_partitionOfEquivMat (n : ℕ) (y : Word) (hrefl hsym htrans) (p q : Fin n) :
    q ∈ (partitionOfEquivMat n y hrefl hsym htrans).part p ↔ y.getD (p.1 * n + q.1) false = true :=
  Finpartition.mem_part_ofSetoid_iff_rel
/-- Exact `getD` lemma for slicing a contiguous fixed-width chunk from a flat-mapped word. -/
private theorem slice_slot_of_decode {w : Word} {t : HedonicTable} (hdec : decodeHedonicTable w = some t) :
    ∃ bodyW : Word, w = pairWord (pairWord (List.replicate t.numPlayers true)
            (pairWord (List.replicate t.slotsPerPlayer true) (List.replicate t.rankWidth true))) bodyW ∧
      bodyW.length = t.numPlayers * t.slotsPerPlayer * slotBitWidth t.numPlayers t.rankWidth ∧
      (∀ p < t.numPlayers, ∀ s < t.slotsPerPlayer,
        let off := (p * t.slotsPerPlayer + s) * slotBitWidth t.numPlayers t.rankWidth
        let sl := t.slots.getD (p * t.slotsPerPlayer + s) ⟨false, [], []⟩
        bodyW.getD off false = sl.active ∧ ((bodyW.drop (off + 1)).take t.numPlayers) = sl.mask ∧
        ((bodyW.drop (off + 1 + t.numPlayers)).take t.rankWidth) = sl.rankBits) := by
  unfold decodeHedonicTable at hdec; cases hu : unpairWord w with
  | none => simp [hu] at hdec
  | some p0 =>
    rcases p0 with ⟨hdr, bodyW⟩; simp only [hu] at hdec; cases hu1 : unpairWord hdr with
    | none => simp [hu1] at hdec
    | some p1 =>
      rcases p1 with ⟨nU, lw⟩; simp only [hu1] at hdec; cases hu2 : unpairWord lw with
      | none => simp [hu2] at hdec
      | some p2 =>
        rcases p2 with ⟨lU, wU⟩; simp only [hu2] at hdec; split_ifs at hdec with hc
        simp only [Option.some.injEq] at hdec; subst hdec; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hnT, hlT⟩, hwT⟩, hbodyLen⟩ := hc
        have hallEq : ∀ u : Word, u.all (· == true) = true → u = List.replicate u.length true := by
          intro u hu'; apply List.ext_getElem (by simp); intro i hi _; simp only [List.getElem_replicate]
          have := List.all_eq_true.mp hu' u[i] (List.getElem_mem hi); simpa using this
        have hwForm : w = pairWord (pairWord (List.replicate nU.length true)
            (pairWord (List.replicate lU.length true) (List.replicate wU.length true))) bodyW := by
          rw [unpairWord_sound hu, unpairWord_sound hu1, unpairWord_sound hu2,
            ← hallEq nU hnT, ← hallEq lU hlT, ← hallEq wU hwT]
        refine ⟨bodyW, hwForm, hbodyLen, fun p hp s hs => ?_⟩; dsimp only at hp hs ⊢
        have hidx : p * lU.length + s < nU.length * lU.length := by
          have h1 : (p + 1) * lU.length ≤ nU.length * lU.length := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rw [decodeIRSlots_getD _ _ _ _ _ hidx]; set off := (p * lU.length + s) * slotBitWidth nU.length wU.length
        set sw := slotBitWidth nU.length wU.length
        have hidx1 : p * lU.length + s + 1 ≤ nU.length * lU.length := by omega
        have hoffLe : off + sw ≤ bodyW.length := by
          rw [hbodyLen]
          have h1 : (p * lU.length + s + 1) * sw ≤ nU.length * lU.length * sw := Nat.mul_le_mul_right _ hidx1
          rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
        have hswEq : sw = (nU.length + wU.length) + 1 := by simp only [sw, slotBitWidth]; omega
        simp only [decodeIRSlot]; refine ⟨?_, ?_, ?_⟩
        · have hlt : off < bodyW.length := by omega
          rw [List.drop_eq_getElem_cons hlt, hswEq, List.take_succ_cons, List.headD_cons,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        · rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by simp only [sw, slotBitWidth]; omega)]
        · rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by simp only [sw, slotBitWidth]; omega)]
          congr 2; omega
/-- Helper: `slotActP`, `slotMaskP`, `slotRankP` evaluate directly to the `(p, s)` `IRSlot` fields. -/
private theorem eval_slotProgs_of_decode {x : Word} (y : Word) {t : HedonicTable}
    (hdec : decodeHedonicTable x = some t) {p s : ℕ} (hp : p < t.numPlayers)
    (hs : s < t.slotsPerPlayer) (env : List ℕ) (pi si : ℕ) (hpi : env.getD pi 0 = p) (hsi : env.getD si 0 = s) :
    let sl := t.slots.getD (p * t.slotsPerPlayer + s) ⟨false, [], []⟩
    evalB (slotActP (.fst .id) (.unaryExpr (.loopVar pi)) (.unaryExpr (.loopVar si)))
        (pairWord x y) env = sl.active ∧
    evalW (slotMaskP (.fst .id) (.unaryExpr (.loopVar pi)) (.unaryExpr (.loopVar si)))
        (pairWord x y) env = sl.mask ∧
    evalW (slotRankP (.fst .id) (.unaryExpr (.loopVar pi)) (.unaryExpr (.loopVar si)))
        (pairWord x y) env = sl.rankBits := by
  obtain ⟨bodyW, hxForm, _, hslots⟩ := slice_slot_of_decode hdec; obtain ⟨hact, hmask, hrank⟩ := hslots p hp s hs
  have hbody : evalW (htBody (.fst .id)) (pairWord x y) env = bodyW := by simp [htBody, evalW, hxForm]
  have hN : evalW (htN (.fst .id)) (pairWord x y) env = List.replicate t.numPlayers true := by
    simp [htN, evalW, hxForm]
  have hL : evalW (htL (.fst .id)) (pairWord x y) env = List.replicate t.slotsPerPlayer true := by
    simp [htL, evalW, hxForm]
  have hW : evalW (htW (.fst .id)) (pairWord x y) env = List.replicate t.rankWidth true := by simp [htW, evalW, hxForm]
  have hSW : (evalW (htSlotWid (.fst .id)) (pairWord x y) env).length = slotBitWidth t.numPlayers t.rankWidth := by
    simp only [htSlotWid, evalW, evalW_cons, hN, hW, List.length_cons, List.length_append,
      List.length_replicate, slotBitWidth]; omega
  have hlenOff : (evalW (slotOffP (.fst .id) (.unaryExpr (.loopVar pi)) (.unaryExpr (.loopVar si)))
      (pairWord x y) env).length =
      (p * t.slotsPerPlayer + s) * slotBitWidth t.numPlayers t.rankWidth := by
    simp only [slotOffP, evalW, hL, hSW, PolyNatExpr.eval, hpi, hsi, List.length_replicate, List.length_append]
  refine ⟨?_, ?_, ?_⟩
  · simp only [slotActP, BoolProg.bitAt, evalB, evalW, hbody, hlenOff, List.length_cons, List.length_nil]
    set off := (p * t.slotsPerPlayer + s) * slotBitWidth t.numPlayers t.rankWidth; cases h : bodyW.drop off with
    | nil =>
      have hge : bodyW.length ≤ off := List.drop_eq_nil_iff.mp h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none] at hact; rw [← hact]; rfl
    | cons c cs =>
      have hlt : off < bodyW.length := by
        by_contra hge; push Not at hge; rw [List.drop_eq_nil_iff.mpr hge] at h; cases h
      have hc : bodyW[off] = c := by rw [List.drop_eq_getElem_cons hlt] at h; injection h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, hc] at hact
      rw [← hact]; simp only [List.take_succ_cons, List.take_zero]; cases c <;> rfl
  · simp only [slotMaskP, evalW, evalW_cons, hbody, hN, List.length_cons, hlenOff, List.length_replicate]; exact hmask
  · simp only [slotRankP, evalW, evalW_cons, hbody, hN, hW, List.length_cons, List.length_append,
      hlenOff, List.length_replicate]
    have heq : (p * t.slotsPerPlayer + s) * slotBitWidth t.numPlayers t.rankWidth + t.numPlayers + 1 =
        (p * t.slotsPerPlayer + s) * slotBitWidth t.numPlayers t.rankWidth + 1 + t.numPlayers := by omega
    rw [heq]; exact hrank
/-- Helper: `filterMap` membership for `t.toInstance` listings. -/
private theorem mem_listing_toInstance_iff {t : HedonicTable} {p : ℕ} (hp : p < t.numPlayers) (c : List ℕ × ℕ) :
    c ∈ listing t.toInstance p ↔ ∃ s < t.slotsPerPlayer,
        let sl := t.slots.getD (p * t.slotsPerPlayer + s) ⟨false, [], []⟩
        sl.active = true ∧ c = (maskToList t.numPlayers sl.mask, bitsToNat sl.rankBits) := by
  rw [t.listing_toInstance hp, List.mem_filterMap]; constructor
  · rintro ⟨s, hs, hsome⟩; have hsLt : s < t.slotsPerPlayer := List.mem_range.mp hs
    dsimp only at hsome; split_ifs at hsome with hact
    injection hsome with hc
    exact ⟨s, hsLt, hact, hc.symm⟩
  · rintro ⟨s, hs, hact, rfl⟩; refine ⟨s, List.mem_range.mpr hs, ?_⟩; simp only [hact, ↓reduceIte]
/-- Helper: `Nodup` of mapped `filterMap` over `List.range L` reduces to pairwise distinctness on
active indices `s₁ ≠ s₂`. -/
private theorem nodup_map_filterMap_range {α β : Type*} (L : ℕ) (f : ℕ → Option α) (g : α → β) :
    (((List.range L).filterMap f).map g).Nodup ↔
      ∀ s₁ < L, ∀ s₂ < L, ∀ a₁ a₂, f s₁ = some a₁ → f s₂ = some a₂ → s₁ ≠ s₂ → g a₁ ≠ g a₂ := by
  have hgen : ∀ (xs : List ℕ), xs.Nodup → (((xs.filterMap f).map g).Nodup ↔
        ∀ s₁ ∈ xs, ∀ s₂ ∈ xs, ∀ a₁ a₂, f s₁ = some a₁ → f s₂ = some a₂ → s₁ ≠ s₂ → g a₁ ≠ g a₂) := by
    intro xs hnd; induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd; have ih' := ih hnd.2; simp only [List.filterMap_cons]; cases hfx : f x with
      | none =>
        rw [ih']; constructor
        · intro h s₁ hs₁ s₂ hs₂ a₁ a₂ hf1 hf2 hne; rcases List.mem_cons.mp hs₁ with rfl | hs₁'
          · rw [hfx] at hf1; cases hf1
          · rcases List.mem_cons.mp hs₂ with rfl | hs₂'
            · rw [hfx] at hf2; cases hf2
            · exact h s₁ hs₁' s₂ hs₂' a₁ a₂ hf1 hf2 hne
        · intro h s₁ hs₁ s₂ hs₂ a₁ a₂ hf1 hf2 hne
          exact h s₁ (List.mem_cons_of_mem _ hs₁) s₂ (List.mem_cons_of_mem _ hs₂) a₁ a₂ hf1 hf2 hne
      | some a =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_filterMap, not_exists, not_and, ih']
        constructor
        · rintro ⟨hnot, hrest⟩ s₁ hs₁ s₂ hs₂ a₁ a₂ hf1 hf2 hne
          rcases List.mem_cons.mp hs₁ with rfl | hs₁' <;> rcases List.mem_cons.mp hs₂ with rfl | hs₂'
          · exact absurd rfl hne
          · rw [hfx] at hf1; injection hf1 with ha1; subst ha1; intro heq; exact hnot a₂ ⟨s₂, hs₂', hf2⟩ heq.symm
          · rw [hfx] at hf2; injection hf2 with ha2; subst ha2; intro heq; exact hnot a₁ ⟨s₁, hs₁', hf1⟩ heq
          · exact hrest s₁ hs₁' s₂ hs₂' a₁ a₂ hf1 hf2 hne
        · intro h
          refine ⟨fun b ⟨s₂, hs₂, hf2⟩ hgb => ?_, fun s₁ hs₁ s₂ hs₂ a₁ a₂ hf1 hf2 hne =>
            h s₁ (List.mem_cons_of_mem _ hs₁) s₂ (List.mem_cons_of_mem _ hs₂) a₁ a₂ hf1 hf2 hne⟩
          have hne : x ≠ s₂ := fun heq => hnd.1 (heq ▸ hs₂)
          exact h x (List.mem_cons_self ..) s₂ (List.mem_cons_of_mem _ hs₂) a b hfx hf2 hne hgb.symm
  simpa [List.mem_range] using hgen (List.range L) List.nodup_range
/-- Helper: `slot.mask.length = t.numPlayers` and `slot.rankBits.length = t.rankWidth` for all
in-bounds `(p, s)`. -/
private theorem slot_lengths_of_wfShape {t : HedonicTable} (hsh : t.WFShape)
    {p s : ℕ} (hp : p < t.numPlayers) (hs : s < t.slotsPerPlayer) :
    let sl := t.slots.getD (p * t.slotsPerPlayer + s) ⟨false, [], []⟩
    sl.mask.length = t.numPlayers ∧ sl.rankBits.length = t.rankWidth := by
  have hidx : p * t.slotsPerPlayer + s < t.slots.length := by
    rw [hsh.1]
    have h1 : (p + 1) * t.slotsPerPlayer ≤ t.numPlayers * t.slotsPerPlayer := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hget : t.slots.getD (p * t.slotsPerPlayer + s) ⟨false, [], []⟩ = t.slots[p * t.slotsPerPlayer + s] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  dsimp only; rw [hget]; exact hsh.2 _ (List.getElem_mem hidx)
/-- Soundness & completeness of `wfHedonicProg` on `pairWord x y` when `decodeHedonicTable x = some t`. -/
theorem evalB_wfHedonicProg {x y : Word} {t : HedonicTable} (hdec : decodeHedonicTable x = some t) :
    evalB (wfHedonicProg (.fst .id)) (pairWord x y) [] = true ↔ WellFormed t.toInstance := by
  obtain ⟨hsh, hnLe, hlLe, hwLe⟩ := decodeHedonicTable_wfShape hdec
  obtain ⟨_, hxForm, _, _⟩ := slice_slot_of_decode hdec
  have hN : ∀ env, evalW (htN (.fst .id)) (pairWord x y) env = List.replicate t.numPlayers true :=
    fun _ => by simp [htN, evalW, hxForm]
  have hL : ∀ env, evalW (htL (.fst .id)) (pairWord x y) env = List.replicate t.slotsPerPlayer true :=
    fun _ => by simp [htL, evalW, hxForm]
  have hW : ∀ env, evalW (htW (.fst .id)) (pairWord x y) env = List.replicate t.rankWidth true :=
    fun _ => by simp [htW, evalW, hxForm]
  have hxLen : x.length ≤ (pairWord x y).length := (by rw [pairWord_length]; omega); set z := pairWord x y
  have hsing : ∀ (p s : ℕ) (hp : p < t.numPlayers) (hs : s < t.slotsPerPlayer), evalB (isSingletonMaskP (.fst .id)
        (fun d => slotMaskP (.fst .id) (.unaryExpr (.loopVar (1 + d))) (.unaryExpr (.loopVar d))) 1)
        z [s, p] = true ↔
        (maskToList t.numPlayers (t.slots.getD (p * t.slotsPerPlayer + s) ⟨false, [], []⟩).mask).toFinset = {p} := by
    intro p s hp hs; unfold isSingletonMaskP
    simp only [evalB_forAllIdx_iff, evalB_impB_iff, evalB_iffB_iff, evalB_ltLenP,
      evalB_bitAt_loopVar, evalW_unaryLoopVar, hN, PolyNatExpr.eval,
      List.length_replicate, List.getD_cons_zero, decide_eq_true_eq]
    constructor
    · intro h
      ext q
      simp only [List.mem_toFinset, mem_maskToList, Finset.mem_singleton]; constructor
      · rintro ⟨hq, hbit⟩; have hq' := h q (by omega) hq
        rw [(eval_slotProgs_of_decode y hdec hp hs [q, s, p] 2 1 rfl rfl).2.1, hbit] at hq'
        exact of_decide_eq_true (by simpa [evalB, PolyNatBool.eval, PolyNatExpr.eval] using hq'.symm)
      · intro hqp; rw [hqp]; have hp' := h p (by omega) hp
        rw [(eval_slotProgs_of_decode y hdec hp hs [p, s, p] 2 1 rfl rfl).2.1] at hp'
        exact ⟨hp, by simpa [evalB, PolyNatBool.eval, PolyNatExpr.eval] using hp'⟩
    · intro hEq q _ hqn; rw [(eval_slotProgs_of_decode y hdec hp hs [q, s, p] 2 1 rfl rfl).2.1]
      have hmem := congrArg (fun S => q ∈ S) hEq
      simp only [List.mem_toFinset, mem_maskToList, hqn, true_and, Finset.mem_singleton] at hmem
      exact Bool.eq_iff_iff.mpr (by simpa [evalB, PolyNatBool.eval, PolyNatExpr.eval] using hmem)
  have hrankLt : ∀ (p s₀ s' : ℕ) (hp : p < t.numPlayers) (hs₀ : s₀ < t.slotsPerPlayer) (hs' : s' < t.slotsPerPlayer),
      evalB (binLtProg (htW (.fst .id))
        (fun d => slotRankP (.fst .id) (.unaryExpr (.loopVar (2 + d))) (.unaryExpr (.loopVar (1 + d))))
        (fun d => slotRankP (.fst .id) (.unaryExpr (.loopVar (2 + d))) (.unaryExpr (.loopVar d))))
        z [s', s₀, p] =
      decide (bitsToNat (t.slots.getD (p * t.slotsPerPlayer + s₀) ⟨false, [], []⟩).rankBits <
              bitsToNat (t.slots.getD (p * t.slotsPerPlayer + s') ⟨false, [], []⟩).rankBits) := by
    intro p s₀ s' hp hs₀ hs'
    exact evalB_binLtProg (htW (.fst .id)) _ _ z [s', s₀, p]
      (t.slots.getD (p * t.slotsPerPlayer + s₀) ⟨false, [], []⟩).rankBits
      (t.slots.getD (p * t.slotsPerPlayer + s') ⟨false, [], []⟩).rankBits
      (fun _ => by simp [hW])
      (fun k => (eval_slotProgs_of_decode y hdec hp hs₀ [k, s', s₀, p] 3 2 rfl rfl).2.2)
      (fun k => (eval_slotProgs_of_decode y hdec hp hs' [k, s', s₀, p] 3 1 rfl rfl).2.2)
      (fun j k => (eval_slotProgs_of_decode y hdec hp hs₀ [j, k, s', s₀, p] 4 3 rfl rfl).2.2)
      (fun j k => (eval_slotProgs_of_decode y hdec hp hs' [j, k, s', s₀, p] 4 2 rfl rfl).2.2)
      (by rw [hW, List.length_replicate]; exact (slot_lengths_of_wfShape hsh hp hs₀).2)
      (by rw [hW, List.length_replicate]; exact (slot_lengths_of_wfShape hsh hp hs').2)
      (by rw [hW, List.length_replicate]; omega)
  have hwfLen : t.toInstance.2.length = t.toInstance.1 := by simp [HedonicTable.toInstance]
  have hwf1 : t.toInstance.1 = t.numPlayers := rfl; rw [WellFormed, hwfLen, hwf1]
  simp only [true_and]; unfold wfHedonicProg
  simp only [evalB_forAllIdx_iff, evalB_existsIdx_iff, evalB_impB_iff, evalB_and_iff,
    evalB_not_eqWord_iff, evalB_not_eqNat_iff, evalB_ltLenP,
    evalB_bitAt_loopVar, evalW_unaryLoopVar, hN, hL, PolyNatExpr.eval, List.length_replicate,
    List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq]
  simp only [evalB_not_iff]; constructor
  · intro hall p hp; obtain ⟨h1, h2, h3⟩ := hall p (by omega) hp; refine ⟨?_, ?_, ?_⟩
    · intro c hc; obtain ⟨s, hs, hact, rfl⟩ := (mem_listing_toInstance_iff hp c).mp hc
      refine ⟨(mem_maskToList _ _ _).mpr ⟨hp, ?_⟩, fun q hq => (mem_maskToList _ _ _).mp hq |>.1⟩
      have hactE := (eval_slotProgs_of_decode y hdec hp hs [s, p] 1 0 rfl rfl).1
      have hbit := h1 s (by omega) ⟨hs, hactE ▸ hact⟩
      rwa [(eval_slotProgs_of_decode y hdec hp hs [s, p] 1 0 rfl rfl).2.1] at hbit
    · rw [t.listing_toInstance hp, nodup_map_filterMap_range]; intro s₁ hs₁ s₂ hs₂ a₁ a₂ hf1 hf2 hne
      dsimp only at hf1 hf2; split_ifs at hf1 with hact1; split_ifs at hf2 with hact2
      injection hf1 with ha1; subst ha1
      injection hf2 with ha2; subst ha2
      have hact1E := (eval_slotProgs_of_decode y hdec hp hs₁ [s₁, p] 1 0 rfl rfl).1
      have hact2E := (eval_slotProgs_of_decode y hdec hp hs₂ [s₂, s₁, p] 2 0 rfl rfl).1
      have hneqM := h2 s₁ (by omega) ⟨hs₁, hact1E ▸ hact1⟩ s₂ (by omega) ⟨hs₂, hact2E ▸ hact2, Ne.symm hne⟩
      rw [(eval_slotProgs_of_decode y hdec hp hs₁ [s₂, s₁, p] 2 1 rfl rfl).2.1,
          (eval_slotProgs_of_decode y hdec hp hs₂ [s₂, s₁, p] 2 0 rfl rfl).2.1] at hneqM
      intro heqF
      exact hneqM ((maskToList_toFinset_eq_iff (slot_lengths_of_wfShape hsh hp hs₁).1
        (slot_lengths_of_wfShape hsh hp hs₂).1).mp heqF)
    · obtain ⟨s₀, _, hs₀, hact0, hsing0, hmax0⟩ := h3
      rw [(eval_slotProgs_of_decode y hdec hp hs₀ [s₀, p] 1 0 rfl rfl).1] at hact0
      refine ⟨(maskToList t.numPlayers (t.slots.getD (p * t.slotsPerPlayer + s₀) ⟨false, [], []⟩).mask,
          bitsToNat (t.slots.getD (p * t.slotsPerPlayer + s₀) ⟨false, [], []⟩).rankBits),
        (mem_listing_toInstance_iff hp _).mpr ⟨s₀, hs₀, hact0, rfl⟩, (hsing p s₀ hp hs₀).mp hsing0, ?_⟩
      intro c' hc'; obtain ⟨s', hs', hact', rfl⟩ := (mem_listing_toInstance_iff hp c').mp hc'
      have hact'E := (eval_slotProgs_of_decode y hdec hp hs' [s', s₀, p] 2 0 rfl rfl).1
      have hnotLt := hmax0 s' (by omega) ⟨hs', hact'E ▸ hact'⟩
      rw [ne_eq, hrankLt p s₀ s' hp hs₀ hs', decide_eq_true_eq] at hnotLt; omega
  · intro hWF p _ hp; obtain ⟨h1, h2, ⟨c0, hc0, hc0Sing, hc0Max⟩⟩ := hWF p hp; refine ⟨?_, ?_, ?_⟩
    · intro s _ ⟨hs, hactE⟩; rw [(eval_slotProgs_of_decode y hdec hp hs [s, p] 1 0 rfl rfl).1] at hactE
      rw [(eval_slotProgs_of_decode y hdec hp hs [s, p] 1 0 rfl rfl).2.1]
      exact ((mem_maskToList _ _ _).mp (h1 _ ((mem_listing_toInstance_iff hp _).mpr ⟨s, hs, hactE, rfl⟩)).1).2
    · rw [t.listing_toInstance hp, nodup_map_filterMap_range] at h2; intro s₁ _ ⟨hs₁, hact1E⟩ s₂ _ ⟨hs₂, hact2E, hneE⟩
      rw [(eval_slotProgs_of_decode y hdec hp hs₁ [s₁, p] 1 0 rfl rfl).1] at hact1E
      rw [(eval_slotProgs_of_decode y hdec hp hs₂ [s₂, s₁, p] 2 0 rfl rfl).1] at hact2E
      rw [(eval_slotProgs_of_decode y hdec hp hs₁ [s₂, s₁, p] 2 1 rfl rfl).2.1,
          (eval_slotProgs_of_decode y hdec hp hs₂ [s₂, s₁, p] 2 0 rfl rfl).2.1]
      intro heqM
      exact h2 s₁ hs₁ s₂ hs₂ _ _ (by dsimp only; rw [hact1E]; rfl) (by dsimp only; rw [hact2E]; rfl)
        (Ne.symm hneE) (congrArg (fun m => (maskToList t.numPlayers m).toFinset) heqM)
    · obtain ⟨s₀, hs₀, hact0, rfl⟩ := (mem_listing_toInstance_iff hp c0).mp hc0
      refine ⟨s₀, by omega, hs₀, ?_, (hsing p s₀ hp hs₀).mpr hc0Sing, ?_⟩
      · rw [(eval_slotProgs_of_decode y hdec hp hs₀ [s₀, p] 1 0 rfl rfl).1]; exact hact0
      · intro s' _ ⟨hs', hact'E⟩; rw [(eval_slotProgs_of_decode y hdec hp hs' [s', s₀, p] 2 0 rfl rfl).1] at hact'E
        rw [ne_eq, hrankLt p s₀ s' hp hs₀ hs', decide_eq_true_eq]
        have hle := hc0Max _ ((mem_listing_toInstance_iff hp _).mpr ⟨s', hs', hact'E, rfl⟩); omega
/-- Soundness & completeness of `strictRanksProg` on `pairWord x y` when `decodeHedonicTable x = some t`. -/
theorem evalB_strictRanksProg {x y : Word} {t : HedonicTable} (hdec : decodeHedonicTable x = some t) :
    evalB (strictRanksProg (.fst .id)) (pairWord x y) [] = true ↔
      ∀ p < t.numPlayers, ((listing t.toInstance p).map Prod.snd).Nodup := by
  obtain ⟨hsh, hnLe, hlLe, _⟩ := decodeHedonicTable_wfShape hdec; obtain ⟨_, hxForm, _, _⟩ := slice_slot_of_decode hdec
  have hN : ∀ env, evalW (htN (.fst .id)) (pairWord x y) env = List.replicate t.numPlayers true :=
    fun _ => by simp [htN, evalW, hxForm]
  have hL : ∀ env, evalW (htL (.fst .id)) (pairWord x y) env = List.replicate t.slotsPerPlayer true :=
    fun _ => by simp [htL, evalW, hxForm]
  have hxLen : x.length ≤ (pairWord x y).length := by rw [pairWord_length]; omega
  have hbitsInj : ∀ {w₁ w₂ : Word}, w₁.length = t.rankWidth → w₂.length = t.rankWidth →
      (bitsToNat w₁ = bitsToNat w₂ ↔ w₁ = w₂) := by
    intro w₁ w₂ h1 h2; refine ⟨fun h => ?_, fun h => congrArg bitsToNat h⟩
    have htb : ∀ (w : Word) (j : ℕ), (bitsToNat w).testBit j = w.getD j false := by
      intro w; induction w with
      | nil => intro j; simp [bitsToNat]
      | cons c cs ihw =>
        intro j; cases j with
        | zero => cases c <;> simp [bitsToNat, Nat.testBit_zero]
        | succ j' =>
          rw [bitsToNat, Nat.testBit_succ]
          have hdiv : ((if c then 1 else 0) + 2 * bitsToNat cs) / 2 = bitsToNat cs := by cases c <;> simp; omega
          rw [hdiv, ihw j']; rfl
    apply List.ext_getElem (h1.trans h2.symm); intro j hj1 hj2
    have := congrArg (fun m => m.testBit j) h; rw [htb w₁ j, htb w₂ j] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] using this
  unfold strictRanksProg
  simp only [evalB_forAllIdx_iff, evalB_impB_iff, evalB_and_iff, evalB_not_eqWord_iff,
    evalB_not_eqNat_iff, evalB_ltLenP, evalW_unaryLoopVar, hN, hL, PolyNatExpr.eval,
    List.length_replicate, List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq]
  constructor
  · intro hall p hp; rw [t.listing_toInstance hp, nodup_map_filterMap_range]
    intro s₁ hs₁ s₂ hs₂ a₁ a₂ hf1 hf2 hne; dsimp only at hf1 hf2; split_ifs at hf1 with hact1
    split_ifs at hf2 with hact2
    injection hf1 with ha1; subst ha1
    injection hf2 with ha2; subst ha2
    have hact1E := (eval_slotProgs_of_decode y hdec hp hs₁ [s₁, p] 1 0 rfl rfl).1
    have hact2E := (eval_slotProgs_of_decode y hdec hp hs₂ [s₂, s₁, p] 2 0 rfl rfl).1
    have hneqR := hall p (by omega) hp s₁ (by omega) ⟨hs₁, hact1E ▸ hact1⟩ s₂ (by omega)
      ⟨hs₂, hact2E ▸ hact2, Ne.symm hne⟩
    rw [(eval_slotProgs_of_decode y hdec hp hs₁ [s₂, s₁, p] 2 1 rfl rfl).2.2,
        (eval_slotProgs_of_decode y hdec hp hs₂ [s₂, s₁, p] 2 0 rfl rfl).2.2] at hneqR
    intro heqN
    exact hneqR ((hbitsInj (slot_lengths_of_wfShape hsh hp hs₁).2 (slot_lengths_of_wfShape hsh hp hs₂).2).mp heqN)
  · intro hS p _ hp s₁ _ ⟨hs₁, hact1E⟩ s₂ _ ⟨hs₂, hact2E, hneE⟩; have hnd := hS p hp
    rw [t.listing_toInstance hp, nodup_map_filterMap_range] at hnd
    rw [(eval_slotProgs_of_decode y hdec hp hs₁ [s₁, p] 1 0 rfl rfl).1] at hact1E
    rw [(eval_slotProgs_of_decode y hdec hp hs₂ [s₂, s₁, p] 2 0 rfl rfl).1] at hact2E
    rw [(eval_slotProgs_of_decode y hdec hp hs₁ [s₂, s₁, p] 2 1 rfl rfl).2.2,
        (eval_slotProgs_of_decode y hdec hp hs₂ [s₂, s₁, p] 2 0 rfl rfl).2.2]
    intro heqR
    exact hnd s₁ hs₁ s₂ hs₂ _ _ (by dsimp only; rw [hact1E]; rfl) (by dsimp only; rw [hact2E]; rfl)
      (Ne.symm hneE) (congrArg bitsToNat heqR)
/-- Soundness & completeness of `validEquivMatProg` on `pairWord x y` when `decodeHedonicTable x = some t`. -/
theorem evalB_validEquivMatProg {x y : Word} {t : HedonicTable} (hdec : decodeHedonicTable x = some t) :
    evalB (validEquivMatProg (.fst .id) (.snd .id)) (pairWord x y) [] = true ↔ y.length = t.numPlayers * t.numPlayers ∧
      (∀ p : Fin t.numPlayers, y.getD (p.1 * t.numPlayers + p.1) false = true) ∧
      (∀ p q : Fin t.numPlayers, y.getD (p.1 * t.numPlayers + q.1) false = y.getD (q.1 * t.numPlayers + p.1) false) ∧
      (∀ p q r : Fin t.numPlayers, y.getD (p.1 * t.numPlayers + q.1) false = true →
        y.getD (q.1 * t.numPlayers + r.1) false = true → y.getD (p.1 * t.numPlayers + r.1) false = true) := by
  obtain ⟨_, hnLe, _, _⟩ := decodeHedonicTable_wfShape hdec; obtain ⟨_, hxForm, _, _⟩ := slice_slot_of_decode hdec
  have hN : ∀ env, evalW (htN (.fst .id)) (pairWord x y) env = List.replicate t.numPlayers true :=
    fun _ => by simp [htN, evalW, hxForm]
  have hxLen : x.length ≤ (pairWord x y).length := by rw [pairWord_length]; omega
  have hbitRow : ∀ (env : List ℕ) (pi qi : ℕ) (p q : ℕ), env.getD pi 0 = p → env.getD qi 0 = q → q < t.numPlayers →
      evalB (.bitAt (matRowP (.fst .id) (.snd .id) (.unaryExpr (.loopVar pi))) (.unaryExpr (.loopVar qi)))
        (pairWord x y) env = y.getD (p * t.numPlayers + q) false := by
    intro env pi qi p q hpi hqi hq; rw [evalB_bitAt_loopVar, hqi]
    simp only [matRowP, evalW, hN, PolyNatExpr.eval, hpi, sndWord_pairWord, List.length_replicate]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hq, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  unfold validEquivMatProg
  simp only [evalB_and_iff, evalB_forAllIdx_iff, evalB_impB_iff, evalB_iffB_iff, evalB_eqLenP,
    evalB_ltLenP, hN, evalW, sndWord_pairWord, PolyNatExpr.eval,
    List.length_replicate, List.getD_cons_zero, decide_eq_true_eq]
  constructor
  · rintro ⟨hlen, hrefl, hsym, htrans⟩
    refine ⟨hlen, fun p => by simpa [hbitRow [p.1] 0 0 p.1 p.1 rfl rfl p.2] using hrefl p.1 (by omega) p.2,
      fun p q => by
        have h := hsym p.1 (by omega) p.2 q.1 (by omega) q.2
        rwa [hbitRow [q.1, p.1] 1 0 p.1 q.1 rfl rfl q.2, hbitRow [q.1, p.1] 0 1 q.1 p.1 rfl rfl p.2] at h,
      fun p q r hpq hqr => by
        have h := htrans p.1 (by omega) p.2 q.1 (by omega) q.2 r.1 (by omega) r.2
          ⟨by rwa [hbitRow [r.1, q.1, p.1] 2 1 p.1 q.1 rfl rfl q.2],
           by rwa [hbitRow [r.1, q.1, p.1] 1 0 q.1 r.1 rfl rfl r.2]⟩
        rwa [hbitRow [r.1, q.1, p.1] 2 0 p.1 r.1 rfl rfl r.2] at h⟩
  · rintro ⟨hlen, hrefl, hsym, htrans⟩
    refine ⟨hlen, fun p _ hp => by rw [hbitRow [p] 0 0 p p rfl rfl hp]; exact hrefl ⟨p, hp⟩, fun p _ hp q _ hq => by
        rw [hbitRow [q, p] 1 0 p q rfl rfl hq, hbitRow [q, p] 0 1 q p rfl rfl hp]
        exact hsym ⟨p, hp⟩ ⟨q, hq⟩, fun p _ hp q _ hq r _ hr ⟨hpq, hqr⟩ => by
        rw [hbitRow [r, q, p] 2 1 p q rfl rfl hq] at hpq; rw [hbitRow [r, q, p] 1 0 q r rfl rfl hr] at hqr
        rw [hbitRow [r, q, p] 2 0 p r rfl rfl hr]
        exact htrans ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩ hpq hqr⟩
/-- Soundness & completeness of `coreStableMatProg` on `pairWord x y` given a valid equivalence
matrix `y` encoding partition `P`. -/
theorem evalB_coreStableMatProg {x y : Word} {t : HedonicTable}
    (hdec : decodeHedonicTable x = some t) (hwf : WellFormed t.toInstance) {P : CoalitionPartition t.numPlayers}
    (hyRow : ∀ p : Fin t.numPlayers, (y.drop (p.1 * t.numPlayers)).take t.numPlayers =
        (List.range t.numPlayers).map fun q =>
          if hq : q < t.numPlayers then decide (⟨q, hq⟩ ∈ P.part p) else false) :
    evalB (coreStableMatProg (.fst .id) (.snd .id)) (pairWord x y) [] = true ↔ IsCoreStableInst t.toInstance P := by
  obtain ⟨hsh, hnLe, hlLe, hwLe⟩ := decodeHedonicTable_wfShape hdec
  obtain ⟨_, hxForm, _, _⟩ := slice_slot_of_decode hdec
  have hN : ∀ env, evalW (htN (.fst .id)) (pairWord x y) env = List.replicate t.numPlayers true :=
    fun _ => by simp [htN, evalW, hxForm]
  have hL : ∀ env, evalW (htL (.fst .id)) (pairWord x y) env = List.replicate t.slotsPerPlayer true :=
    fun _ => by simp [htL, evalW, hxForm]
  have hW : ∀ env, evalW (htW (.fst .id)) (pairWord x y) env = List.replicate t.rankWidth true :=
    fun _ => by simp [htW, evalW, hxForm]
  have hxLen : x.length ≤ (pairWord x y).length := (by rw [pairWord_length]; omega); set z := pairWord x y
  have hrowMask : ∀ (q : Fin t.numPlayers),
      (maskToList t.numPlayers ((y.drop (q.1 * t.numPlayers)).take t.numPlayers)).toFinset = (P.part q).image Fin.val ∧
      ((y.drop (q.1 * t.numPlayers)).take t.numPlayers).length = t.numPlayers := by
    intro q; rw [hyRow q]; refine ⟨?_, by simp⟩
    ext k
    simp only [List.mem_toFinset, mem_maskToList, Finset.mem_image]; constructor
    · rintro ⟨hk, hbit⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some, hk, ↓reduceDIte, decide_eq_true_eq] at hbit
      exact ⟨⟨k, hk⟩, hbit, rfl⟩
    · rintro ⟨r, hr, rfl⟩; refine ⟨r.2, ?_⟩; simp [List.getD_eq_getElem?_getD, r.2, hr]
  have hpref : ∀ (p₀ s₀ q : ℕ) (hp₀ : p₀ < t.numPlayers) (hs₀ : s₀ < t.slotsPerPlayer) (hq : q < t.numPlayers),
      evalB (prefersSlotOverPartProg (.fst .id) (.snd .id)) z [q, s₀, p₀] = true ↔ Prefers t.toInstance ⟨q, hq⟩
          (listToFinsetFin t.numPlayers
            (maskToList t.numPlayers (t.slots.getD (p₀ * t.slotsPerPlayer + s₀) ⟨false, [], []⟩).mask))
          (P.part ⟨q, hq⟩) := by
    intro p₀ s₀ q hp₀ hs₀ hq; set m₀ := (t.slots.getD (p₀ * t.slotsPerPlayer + s₀) ⟨false, [], []⟩).mask
    have hm₀Len : m₀.length = t.numPlayers := (slot_lengths_of_wfShape hsh hp₀ hs₀).1
    have hImg₀ : (listToFinsetFin t.numPlayers (maskToList t.numPlayers m₀)).image Fin.val =
        (maskToList t.numPlayers m₀).toFinset :=
      image_val_listToFinsetFin fun r hr => (mem_maskToList _ _ _).mp hr |>.1
    unfold prefersSlotOverPartProg Prefers
    change evalB _ z [q, s₀, p₀] = true ↔ ∃ c ∈ listing t.toInstance q, c.1.toFinset =
        (listToFinsetFin t.numPlayers (maskToList t.numPlayers m₀)).image Fin.val ∧
        ∀ c' ∈ listing t.toInstance q, c'.1.toFinset = (P.part ⟨q, hq⟩).image Fin.val → c.2 < c'.2
    rw [hImg₀]
    simp only [evalB_existsIdx_iff, evalB_forAllIdx_iff, evalB_and_iff, evalB_impB_iff,
      evalB_eqWord_iff, evalB_ltLenP, hL, evalW, PolyNatExpr.eval, List.length_replicate,
      List.getD_cons_zero, decide_eq_true_eq]
    have hltSlot : ∀ (s₁ s₂ : ℕ) (hs₁ : s₁ < t.slotsPerPlayer) (hs₂ : s₂ < t.slotsPerPlayer),
        evalB (binLtProg (htW (.fst .id))
          (fun d => slotRankP (.fst .id) (.unaryExpr (.loopVar (2 + d))) (.unaryExpr (.loopVar (1 + d))))
          (fun d => slotRankP (.fst .id) (.unaryExpr (.loopVar (2 + d))) (.unaryExpr (.loopVar d))))
          z [s₂, s₁, q, s₀, p₀] =
        decide (bitsToNat (t.slots.getD (q * t.slotsPerPlayer + s₁) ⟨false, [], []⟩).rankBits <
                bitsToNat (t.slots.getD (q * t.slotsPerPlayer + s₂) ⟨false, [], []⟩).rankBits) :=
      fun s₁ s₂ hs₁ hs₂ => evalB_binLtProg (htW (.fst .id)) _ _ z [s₂, s₁, q, s₀, p₀]
        (t.slots.getD (q * t.slotsPerPlayer + s₁) ⟨false, [], []⟩).rankBits
        (t.slots.getD (q * t.slotsPerPlayer + s₂) ⟨false, [], []⟩).rankBits
        (fun _ => by simp [hW])
        (fun k => (eval_slotProgs_of_decode y hdec hq hs₁ [k, s₂, s₁, q, s₀, p₀] 3 2 rfl rfl).2.2)
        (fun k => (eval_slotProgs_of_decode y hdec hq hs₂ [k, s₂, s₁, q, s₀, p₀] 3 1 rfl rfl).2.2)
        (fun j k => (eval_slotProgs_of_decode y hdec hq hs₁ [j, k, s₂, s₁, q, s₀, p₀] 4 3 rfl rfl).2.2)
        (fun j k => (eval_slotProgs_of_decode y hdec hq hs₂ [j, k, s₂, s₁, q, s₀, p₀] 4 2 rfl rfl).2.2)
        (by rw [hW, List.length_replicate]; exact (slot_lengths_of_wfShape hsh hq hs₁).2)
        (by rw [hW, List.length_replicate]; exact (slot_lengths_of_wfShape hsh hq hs₂).2)
        (by rw [hW, List.length_replicate]; omega)
    constructor
    · rintro ⟨s₁, _, hs₁, hact1, hmask1, hall2⟩
      rw [(eval_slotProgs_of_decode y hdec hq hs₁ [s₁, q, s₀, p₀] 1 0 rfl rfl).1] at hact1
      rw [(eval_slotProgs_of_decode y hdec hq hs₁ [s₁, q, s₀, p₀] 1 0 rfl rfl).2.1,
          (eval_slotProgs_of_decode y hdec hp₀ hs₀ [s₁, q, s₀, p₀] 3 2 rfl rfl).2.1] at hmask1
      refine ⟨(maskToList t.numPlayers (t.slots.getD (q * t.slotsPerPlayer + s₁) ⟨false, [], []⟩).mask,
          bitsToNat (t.slots.getD (q * t.slotsPerPlayer + s₁) ⟨false, [], []⟩).rankBits),
        (mem_listing_toInstance_iff hq _).mpr ⟨s₁, hs₁, hact1, rfl⟩, by rw [hmask1], ?_⟩
      intro c' hc' hce'; obtain ⟨s₂, hs₂, hact2, rfl⟩ := (mem_listing_toInstance_iff hq c').mp hc'
      have hact2E := (eval_slotProgs_of_decode y hdec hq hs₂ [s₂, s₁, q, s₀, p₀] 2 0 rfl rfl).1
      have hmask2E := (eval_slotProgs_of_decode y hdec hq hs₂ [s₂, s₁, q, s₀, p₀] 2 0 rfl rfl).2.1
      have hrowEval : evalW (matRowP (.fst .id) (.snd .id) (.unaryExpr (.loopVar 2))) z
          [s₂, s₁, q, s₀, p₀] = (y.drop (q * t.numPlayers)).take t.numPlayers := by
        simp [matRowP, evalW, hN, PolyNatExpr.eval, z]
      have hEqM := (maskToList_toFinset_eq_iff (slot_lengths_of_wfShape hsh hq hs₂).1
        (hrowMask ⟨q, hq⟩).2).mp (hce'.trans (hrowMask ⟨q, hq⟩).1.symm)
      have hlt := hall2 s₂ (by omega) ⟨hs₂, hact2E ▸ hact2, by rw [hmask2E, hrowEval]; exact hEqM⟩
      rwa [hltSlot s₁ s₂ hs₁ hs₂, decide_eq_true_eq] at hlt
    · rintro ⟨c, hc, hce, hall⟩; obtain ⟨s₁, hs₁, hact1, rfl⟩ := (mem_listing_toInstance_iff hq c).mp hc
      refine ⟨s₁, by omega, hs₁, ?_, ?_, ?_⟩
      · rw [(eval_slotProgs_of_decode y hdec hq hs₁ [s₁, q, s₀, p₀] 1 0 rfl rfl).1]; exact hact1
      · rw [(eval_slotProgs_of_decode y hdec hq hs₁ [s₁, q, s₀, p₀] 1 0 rfl rfl).2.1,
            (eval_slotProgs_of_decode y hdec hp₀ hs₀ [s₁, q, s₀, p₀] 3 2 rfl rfl).2.1]
        exact (maskToList_toFinset_eq_iff (slot_lengths_of_wfShape hsh hq hs₁).1 hm₀Len).mp hce
      · intro s₂ _ ⟨hs₂, hact2E, hEqRow⟩
        rw [(eval_slotProgs_of_decode y hdec hq hs₂ [s₂, s₁, q, s₀, p₀] 2 0 rfl rfl).1] at hact2E
        rw [(eval_slotProgs_of_decode y hdec hq hs₂ [s₂, s₁, q, s₀, p₀] 2 0 rfl rfl).2.1] at hEqRow
        have hrowEval : evalW (matRowP (.fst .id) (.snd .id) (.unaryExpr (.loopVar 2))) z
            [s₂, s₁, q, s₀, p₀] = (y.drop (q * t.numPlayers)).take t.numPlayers := by
          simp [matRowP, evalW, hN, PolyNatExpr.eval, z]
        rw [hrowEval] at hEqRow; rw [hltSlot s₁ s₂ hs₁ hs₂, decide_eq_true_eq]
        exact hall _ ((mem_listing_toInstance_iff hq _).mpr ⟨s₂, hs₂, hact2E, rfl⟩)
          (by rw [hEqRow]; exact (hrowMask ⟨q, hq⟩).1)
  rw [isCoreStableInst_iff_listed_only hwf P]; unfold coreStableMatProg
  simp only [evalB_forAllIdx_iff, evalB_existsIdx_iff, evalB_impB_iff, evalB_and_iff,
    evalB_not_iff, evalB_ltLenP, evalB_bitAt_loopVar, hN, hL, evalW, PolyNatExpr.eval,
    List.length_replicate, List.getD_cons_zero, decide_eq_true_eq]
  constructor
  · intro hall p c hc; have hpLt : p.1 < t.numPlayers := p.2
    obtain ⟨s₀, hs₀, hact0, rfl⟩ := (mem_listing_toInstance_iff hpLt c).mp hc
    have hact0E := (eval_slotProgs_of_decode y hdec hpLt hs₀ [s₀, p.1] 1 0 rfl rfl).1
    obtain ⟨q, _, hq, hbit, hnotP⟩ := hall p.1 (by omega) hpLt s₀ (by omega) ⟨hs₀, hact0E ▸ hact0⟩
    rw [(eval_slotProgs_of_decode y hdec hpLt hs₀ [q, s₀, p.1] 2 1 rfl rfl).2.1] at hbit
    exact ⟨⟨q, hq⟩, (mem_maskToList _ _ _).mpr ⟨hq, hbit⟩, fun hpr => hnotP ((hpref p.1 s₀ q hpLt hs₀ hq).mpr hpr)⟩
  · intro hCore p₀ _ hp₀ s₀ _ ⟨hs₀, hact0E⟩
    rw [(eval_slotProgs_of_decode y hdec hp₀ hs₀ [s₀, p₀] 1 0 rfl rfl).1] at hact0E
    obtain ⟨q, hqm, hnotP⟩ := hCore ⟨p₀, hp₀⟩ _
      ((mem_listing_toInstance_iff hp₀ _).mpr ⟨s₀, hs₀, hact0E, rfl⟩)
    have hqLt : q.1 < t.numPlayers := q.2
    refine ⟨q.1, by omega, hqLt, ?_, fun htr => hnotP ((hpref p₀ s₀ q.1 hp₀ hs₀ hqLt).mp htr)⟩
    rw [(eval_slotProgs_of_decode y hdec hp₀ hs₀ [q.1, s₀, p₀] 2 1 rfl rfl).2.1]
    exact ((mem_maskToList _ _ _).mp hqm).2
/-- Shared helper for `NP` verifier soundness and completeness on `pairWord x y`. -/
private theorem evalB_hedonicCoreNPVerifierProg_iff (x : Word) :
    (∃ y : Word, y.length ≤ ({ coeff := 1, deg := 2 } : PolyBound).eval x.length ∧
      evalB hedonicCoreNPVerifierProg (pairWord x y) [] = true) ↔ (∃ t : HedonicTable, decodeHedonicTable x = some t ∧
      WellFormed t.toInstance ∧ HedonicCoreFeasible t.toInstance) := by
  constructor
  · rintro ⟨y, _, hRy⟩
    simp only [hedonicCoreNPVerifierProg, evalB_and_iff, evalB_validHedonicHeaderProg, evalW, fstWord_pairWord] at hRy
    obtain ⟨hSome, hwfB, hmatB, hcoreB⟩ := hRy; obtain ⟨t, hdec⟩ := Option.isSome_iff_exists.mp hSome
    have hwf : WellFormed t.toInstance := (evalB_wfHedonicProg hdec).mp hwfB
    obtain ⟨hyLen, hrefl, hsym, htrans⟩ := (evalB_validEquivMatProg hdec).mp hmatB
    let P : CoalitionPartition t.numPlayers := partitionOfEquivMat t.numPlayers y hrefl hsym htrans
    have hyRow : ∀ p : Fin t.numPlayers, (y.drop (p.1 * t.numPlayers)).take t.numPlayers =
          (List.range t.numPlayers).map fun q =>
            if hq : q < t.numPlayers then decide (⟨q, hq⟩ ∈ P.part p) else false := by
      intro p; have hmul : (p.1 + 1) * t.numPlayers ≤ t.numPlayers * t.numPlayers := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hlenDrop : ((y.drop (p.1 * t.numPlayers)).take t.numPlayers).length = t.numPlayers := by
        rw [List.length_take, List.length_drop, hyLen]; omega
      apply List.ext_getElem (by simp [hlenDrop]); intro q hq1 _
      have hq : q < t.numPlayers := (by omega); simp only [List.getElem_map, List.getElem_range, hq, ↓reduceDIte]
      have hmem := mem_part_partitionOfEquivMat t.numPlayers y hrefl hsym htrans p ⟨q, hq⟩
      have hget : ((y.drop (p.1 * t.numPlayers)).take t.numPlayers)[q] = y.getD (p.1 * t.numPlayers + q) false := by
        rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hget]; exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hmem.symm)
    exact ⟨t, hdec, hwf, P, (evalB_coreStableMatProg hdec hwf hyRow).mp hcoreB⟩
  · rintro ⟨t, hdec, hwf, P0, hCore⟩; let P : CoalitionPartition t.numPlayers := P0
    obtain ⟨_, hnLe, _, _⟩ := decodeHedonicTable_wfShape hdec; refine ⟨encodePartitionMat P, ?_, ?_⟩
    · rw [encodePartitionMat_length]; simp only [PolyBound.eval, one_mul, pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    · simp only [hedonicCoreNPVerifierProg, evalB_and_iff, evalB_validHedonicHeaderProg, evalW,
        fstWord_pairWord, hdec, Option.isSome_some, true_and]
      refine ⟨(evalB_wfHedonicProg hdec).mpr hwf, ?_,
        (evalB_coreStableMatProg hdec hwf fun p => encodePartitionMat_row P p.2).mpr hCore⟩
      rw [evalB_validEquivMatProg hdec]
      have hget : ∀ p q : Fin t.numPlayers,
          (encodePartitionMat P).getD (p.1 * t.numPlayers + q.1) false = decide (q ∈ P.part p) := by
        intro p q; have hrow := encodePartitionMat_row P p.2
        have h1 : (((encodePartitionMat P).drop (p.1 * t.numPlayers)).take t.numPlayers).getD q.1 false =
            (encodePartitionMat P).getD (p.1 * t.numPlayers + q.1) false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt q.2, List.getElem?_drop,
            ← List.getD_eq_getElem?_getD]
        rw [← h1, hrow]; simp [List.getD_eq_getElem?_getD, q.2]
      refine ⟨encodePartitionMat_length P, fun p => by rw [hget p p]; exact decide_eq_true (mem_part_self P p),
        fun p q => by
          rw [hget p q, hget q p]
          exact Bool.eq_iff_iff.mpr (by
            simp only [decide_eq_true_eq, ← part_eq_iff_mem_part]; exact eq_comm), fun p q r hpq hqr => by
          rw [hget p q, decide_eq_true_eq] at hpq; rw [hget q r, decide_eq_true_eq] at hqr
          rw [hget p r, decide_eq_true_eq]
          exact ((part_eq_iff_mem_part P q p).mpr hpq) ▸ hqr⟩
/-- **Discharges `atlas-lean` `hedonicCoreStablePartition_mem_NP` (`hedonicCoreExist_in_sigma1`):** CORE STABLE
PARTITION EXISTENCE in hedonic games (individually rational encoding) belongs to `NP = Σ₁ᴾ` (`InQuantSigma 1`),
witnessed by an `n²`-bit partition-equivalence matrix checked in polynomial time by `hedonicCoreNPVerifierProg`. -/
theorem hedonicCoreExist_in_sigma1 : InQuantSigma 1 HedonicCoreExistLang := by
  refine ⟨⟨1, 2⟩, fun z => evalB hedonicCoreNPVerifierProg z [],
    ⟨⟨hedonicCoreNPVerifierProg⟩, fun _ => rfl⟩, fun x => ?_⟩
  rw [hedonicCoreExistLang_iff, ← evalB_hedonicCoreNPVerifierProg_iff x]
/-- **Strict-Preference `NP` Membership (`strictHedonicCoreExist_in_sigma1`):** CORE STABLE PARTITION EXISTENCE
restricted to strictly ranked IR lists also belongs to `NP = Σ₁ᴾ` (`InQuantSigma 1`). -/
theorem strictHedonicCoreExist_in_sigma1 : InQuantSigma 1 StrictHedonicCoreExistLang := by
  refine ⟨⟨1, 2⟩, fun z => evalB strictHedonicCoreNPVerifierProg z [],
    ⟨⟨strictHedonicCoreNPVerifierProg⟩, fun _ => rfl⟩, fun x => ?_⟩
  rw [strictHedonicCoreExistLang_iff]; constructor
  · rintro ⟨t, hdec, ⟨hwf, hstr⟩, hFeas⟩
    obtain ⟨y, hyLe, hBase⟩ := (evalB_hedonicCoreNPVerifierProg_iff x).mpr ⟨t, hdec, hwf, hFeas⟩; refine ⟨y, hyLe, ?_⟩
    simp only [strictHedonicCoreNPVerifierProg, evalB_and_iff]; exact ⟨hBase, (evalB_strictRanksProg hdec).mpr hstr⟩
  · rintro ⟨y, hyLe, hRy⟩; simp only [strictHedonicCoreNPVerifierProg, evalB_and_iff] at hRy
    obtain ⟨t, hdec, hwf, hFeas⟩ := (evalB_hedonicCoreNPVerifierProg_iff x).mp ⟨y, hyLe, hRy.1⟩
    exact ⟨t, hdec, ⟨hwf, (evalB_strictRanksProg hdec).mp hRy.2⟩, hFeas⟩

/-! ## Section 4: Ballester (2004) Strict-Preference `3-SAT ≤_m^p HedonicCoreExist` Reduction
We formalize Coralio Ballester, *"NP-completeness in hedonic games"*, *Games and Economic Behavior*
**49**(1):1–30 (2004), `doi:10.1016/j.geb.2003.10.003`, proving that both `HedonicCoreExistLang`
and `StrictHedonicCoreExistLang` are `NP`-hard (`PolyTimeReducible (QBFkLang 1) _`), and hence
`NP`-complete (`Σ₁ᴾ`-complete via `wrathall76_qbfk_complete_for_all_k`).
Every valid `QBFkInst 1` (`3-SAT`) input `x` of length `X = |x|` (`m ≤ X` variables, `C ≤ X`
3-clauses, literal width `W_φ ≤ X`) is compiled into a **strict-preference** (`StrictWellFormed`,
zero rank ties) `HedonicTable` on `N = 9 * X + 2` players with `L = 6` slots/player and `W = 3`
rank bits, using 2-player symmetric variable gadgets `(t_v, f_v)` plus distinguisher `d_v`, a
2-player constant collector `C_const`, and 3-cycle clause gadgets `(u_{c,r}, a_{c,k})`.
Malformed inputs (`decodeQBFk 1 x = none`) map to a fixed 3-player strict empty-core cycle.
-/

/-! ### 4.1 Fixed 3-Player Strict Empty-Core Cycle (Fallback for Malformed Inputs) -/
/-- Builds a length-`N` Boolean bitmask from a predicate `f : ℕ → Bool`. -/
def mkMask (N : ℕ) (f : ℕ → Bool) : Word := (List.range N).map f
/-- Length of `mkMask N f`. -/
@[simp] theorem mkMask_length (N : ℕ) (f : ℕ → Bool) : (mkMask N f).length = N := by simp [mkMask]
/-- Membership characterization for `maskToList N (mkMask N f)`. -/
theorem mem_maskToList_mkMask (N : ℕ) (f : ℕ → Bool) (q : ℕ) : q ∈ maskToList N (mkMask N f) ↔ q < N ∧ f q = true := by
  rw [mem_maskToList]; refine and_congr_right fun hq => ?_; simp [mkMask, List.getD_eq_getElem?_getD, hq]
/-- Builds a single `IRSlot` of width `(N, W)` with activity flag `act`, mask predicate `f`, and
numeric rank `r`. -/
def mkIRSlot (N W : ℕ) (act : Bool) (f : ℕ → Bool) (r : ℕ) : IRSlot := ⟨act, mkMask N f, natToBits W r⟩
/-- Inactive padding `IRSlot` of width `(N, W)`. -/
def offIRSlot (N W : ℕ) : IRSlot := mkIRSlot N W false (fun _ => false) 0
/-- Bitmask predicate for a singleton `{a}`. -/
def maskSing (a q : ℕ) : Bool := decide (q = a)
/-- Bitmask predicate for a pair `{a, b}`. -/
def maskPair (a b q : ℕ) : Bool := decide (q = a ∨ q = b)
/-- Fixed 3-player strict-preference empty-core `HedonicTable` (`0: {0,1}≻{0,2}≻{0}`,
`1: {1,2}≻{1,0}≻{1}`, `2: {2,0}≻{2,1}≻{2}`). -/
def emptyCore3Table : HedonicTable where
  numPlayers := 3
  slotsPerPlayer := 3
  rankWidth := 2
  slots :=
    [ mkIRSlot 3 2 true (maskPair 0 1) 0, mkIRSlot 3 2 true (maskPair 0 2) 1, mkIRSlot 3 2 true (maskSing 0) 2,
      mkIRSlot 3 2 true (maskPair 1 2) 0, mkIRSlot 3 2 true (maskPair 1 0) 1, mkIRSlot 3 2 true (maskSing 1) 2,
      mkIRSlot 3 2 true (maskPair 2 0) 0, mkIRSlot 3 2 true (maskPair 2 1) 1, mkIRSlot 3 2 true (maskSing 2) 2 ]
/-- Encoded binary word of `emptyCore3Table`. -/
def emptyCore3Word : Word := encodeHedonicTable emptyCore3Table
/-- `emptyCore3Table` has well-formed table shape. -/
theorem emptyCore3Table_wfShape : emptyCore3Table.WFShape := by
  refine ⟨rfl, fun sl hsl => ?_⟩; simp only [emptyCore3Table, List.mem_cons, List.not_mem_nil, or_false] at hsl
  rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
/-- `emptyCore3Table.toInstance` has NO core-stable partition (strict 3-cycle). -/
theorem emptyCore3Table_not_coreFeasible : ¬ HedonicCoreFeasible emptyCore3Table.toInstance := by
  rintro ⟨P, hCore⟩
  have hdec3 : ∀ (f : Fin 3 → Finset (Fin 3)), (∀ i j : Fin 3, j ∈ f i → f j = f i) →
      ∃ S : Finset (Fin 3), S.Nonempty ∧ ∀ q ∈ S, Prefers emptyCore3Table.toInstance q S (f q) := by
    intro f hsym
    have hl0 : listing emptyCore3Table.toInstance 0 = [([0, 1], 0), ([0, 2], 1), ([0], 2)] := by decide
    have hl1 : listing emptyCore3Table.toInstance 1 = [([1, 2], 0), ([0, 1], 1), ([1], 2)] := by decide
    have hl2 : listing emptyCore3Table.toInstance 2 = [([0, 2], 0), ([1, 2], 1), ([2], 2)] := by decide
    have hv0 : (0 : Fin 3).1 = 0 := rfl; have hv1 : (1 : Fin 3).1 = 1 := rfl; have hv2 : (2 : Fin 3).1 = 2 := rfl
    have hEqIm : ∀ (i j : Fin 3) (A : Finset ℕ), (f i).image Fin.val = A → j.1 ∈ A → (f j).image Fin.val = A := by
      intro i j A hA hj
      have hjf : j ∈ f i := by
        rw [← hA] at hj; obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp hj; exact (Fin.ext hxj : x = j) ▸ hx
      rw [hsym i j hjf, hA]
    by_cases h01 : (f 0).image Fin.val = {0, 1}
    · have hf1 := hEqIm 0 1 {0, 1} h01 (by decide)
      have hf2a : (f 2).image Fin.val ≠ {0, 2} := fun h =>
        absurd (h01.symm.trans (hEqIm 2 0 {0, 2} h (by decide))) (by decide)
      have hf2b : (f 2).image Fin.val ≠ {1, 2} := fun h =>
        absurd (hf1.symm.trans (hEqIm 2 1 {1, 2} h (by decide))) (by decide)
      refine ⟨{1, 2}, Finset.insert_nonempty _ _, fun q hq => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl
      · refine ⟨([1, 2], 0), by rw [hv1, hl1]; simp, by decide, fun c' hc' hce' => ?_⟩
        rw [hv1, hl1] at hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl
        · exfalso; have hbad : ({0, 1} : Finset ℕ) = {1, 2} := hf1.symm.trans (hce'.symm.trans (by decide))
          exact absurd hbad (by decide)
        · omega
        · omega
      · refine ⟨([1, 2], 1), by rw [hv2, hl2]; simp, by decide, fun c' hc' hce' => ?_⟩
        rw [hv2, hl2] at hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl
        · exact absurd (hce'.symm.trans (by decide)) hf2a
        · exact absurd (hce'.symm.trans (by decide)) hf2b
        · omega
    · by_cases h02 : (f 0).image Fin.val = {0, 2}
      · have hf2 := hEqIm 0 2 {0, 2} h02 (by decide)
        have hf1a : (f 1).image Fin.val ≠ {1, 2} := fun h =>
          absurd (hf2.symm.trans (hEqIm 1 2 {1, 2} h (by decide))) (by decide)
        have hf1b : (f 1).image Fin.val ≠ {0, 1} := fun h =>
          absurd (h02.symm.trans (hEqIm 1 0 {0, 1} h (by decide))) (by decide)
        refine ⟨{0, 1}, Finset.insert_nonempty _ _, fun q hq => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl
        · refine ⟨([0, 1], 0), by rw [hv0, hl0]; simp, by decide, fun c' hc' hce' => ?_⟩
          rw [hv0, hl0] at hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl
          · exact absurd (hce'.symm.trans (by decide)) h01
          · omega
          · omega
        · refine ⟨([0, 1], 1), by rw [hv1, hl1]; simp, by decide, fun c' hc' hce' => ?_⟩
          rw [hv1, hl1] at hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl
          · exact absurd (hce'.symm.trans (by decide)) hf1a
          · exact absurd (hce'.symm.trans (by decide)) hf1b
          · omega
      · have hf2a : (f 2).image Fin.val ≠ {0, 2} := fun h => h02 (hEqIm 2 0 {0, 2} h (by decide))
        refine ⟨{2, 0}, Finset.insert_nonempty _ _, fun q hq => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl
        · refine ⟨([0, 2], 0), by rw [hv2, hl2]; simp, by decide, fun c' hc' hce' => ?_⟩
          rw [hv2, hl2] at hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl
          · exact absurd (hce'.symm.trans (by decide)) hf2a
          · omega
          · omega
        · refine ⟨([0, 2], 1), by rw [hv0, hl0]; simp, by decide, fun c' hc' hce' => ?_⟩
          rw [hv0, hl0] at hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl
          · exact absurd (hce'.symm.trans (by decide)) h01
          · exact absurd (hce'.symm.trans (by decide)) h02
          · omega
  obtain ⟨S, hSne, hSall⟩ := hdec3 (fun i => P.part i)
    (fun i j hj => (part_eq_iff_mem_part P j i).mpr hj)
  obtain ⟨q, hq, hnot⟩ := hCore S hSne; exact hnot (hSall q hq)
/-- `emptyCore3Word` is rejected by both `HedonicCoreExistLang` and `StrictHedonicCoreExistLang`. -/
theorem emptyCore3Word_not_in_langs : HedonicCoreExistLang emptyCore3Word = false ∧
    StrictHedonicCoreExistLang emptyCore3Word = false := by
  have hdec : decodeHedonicTable emptyCore3Word = some emptyCore3Table :=
    decodeHedonicTable_encodeHedonicTable emptyCore3Table_wfShape
  constructor
  · rw [Bool.eq_false_iff]; intro h; obtain ⟨t, ht, _, hFeas⟩ := (hedonicCoreExistLang_iff _).mp h
    rw [hdec] at ht; injection ht with ht'; subst ht'; exact emptyCore3Table_not_coreFeasible hFeas
  · rw [Bool.eq_false_iff]; intro h; obtain ⟨t, ht, _, hFeas⟩ := (strictHedonicCoreExistLang_iff _).mp h
    rw [hdec] at ht; injection ht with ht'; subst ht'; exact emptyCore3Table_not_coreFeasible hFeas

/-! ### 4.2 Ballester (2004) Strict-Preference 3-SAT Reduction Table -/
/-- Extracts the `r`-th literal (`r ∈ {0, 1, 2}`) of a 3-clause. -/
def clauseLit (cl : Clause3) : Fin 3 → Literal
  | ⟨0, _⟩ => cl.l₁
  | ⟨1, _⟩ => cl.l₂
  | ⟨2, _⟩ => cl.l₃
/-- Extracts the `r`-th literal of clause `c` in `φ.matrix` (defaulting to `⟨0, false⟩`). -/
def qbf1Lit (φ : QBFkInst 1) (c : ℕ) (r : Fin 3) : Literal :=
  clauseLit (φ.matrix.getD c ⟨⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩⟩) r
/-- Total number of players `N(X) = 9 * X + 2` in the Ballester (2004) reduction. -/
def ballesterN (X : ℕ) : ℕ := 9 * X + 2
private abbrev bML (X : ℕ) (f : ℕ → Bool) : List ℕ := maskToList (ballesterN X) (mkMask (ballesterN X) f)
/-- Variable-gadget `true` player `t_v = 3 * v`. -/
def bTv (v : ℕ) : ℕ := 3 * v
/-- Variable-gadget `false` player `f_v = 3 * v + 1`. -/
def bFv (v : ℕ) : ℕ := 3 * v + 1
/-- Variable-gadget distinguisher player `d_v = 3 * v + 2`. -/
def bDv (v : ℕ) : ℕ := 3 * v + 2
/-- Clause-literal player `u_{c,r} = 3 * X + 6 * c + r`. -/
def bU (X c r : ℕ) : ℕ := 3 * X + 6 * c + r
/-- Clause 3-cycle player `a_{c,k} = 3 * X + 6 * c + 3 + k`. -/
def bA (X c k : ℕ) : ℕ := 3 * X + 6 * c + 3 + k
/-- First constant collector player `z₀ = 9 * X`. -/
def bZ0 (X : ℕ) : ℕ := 9 * X
/-- Second constant collector player `z₁ = 9 * X + 1`. -/
def bZ1 (X : ℕ) : ℕ := 9 * X + 1
/-- Exhaustive 9-role case split for any player index `p < ballesterN X`. -/
private theorem ballester_cases (X : ℕ) {p : ℕ} (hp : p < ballesterN X) :
    (∃ v < X, p = bTv v) ∨ (∃ v < X, p = bFv v) ∨ (∃ v < X, p = bDv v) ∨ (∃ c < X, ∃ r : Fin 3, p = bU X c r.1) ∨
    (∃ c < X, p = bA X c 0) ∨ (∃ c < X, p = bA X c 1) ∨ (∃ c < X, p = bA X c 2) ∨ p = bZ0 X ∨ p = bZ1 X := by
  unfold ballesterN at hp; by_cases h1 : p < 3 * X
  · have hm : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hm with h0 | h1' | h2
    · exact Or.inl ⟨p / 3, by omega, by unfold bTv; omega⟩
    · exact Or.inr (Or.inl ⟨p / 3, by omega, by unfold bFv; omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p / 3, by omega, by unfold bDv; omega⟩))
  · by_cases h2 : p < 9 * X
    · set c := (p - 3 * X) / 6; set k := (p - 3 * X) % 6
      have hc : c < X := (by omega); by_cases hk : k < 3
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, ⟨k, hk⟩, by dsimp only; unfold bU; omega⟩)))
      · have hm : k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hm with h3 | h4 | h5
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, by unfold bA; omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, by unfold bA; omega⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, by unfold bA; omega⟩))))))
    · have hz : p = 9 * X ∨ p = 9 * X + 1 := by omega
      rcases hz with h0 | h1'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1')))))))
/-- Boolean predicate checking whether literal `(c, r)` is falsified by setting variable `v` to
`isA` (`isA = true` falsifies negative literals; `isA = false` falsifies positive literals). -/
def litFalsifiedBy (φ : QBFkInst 1) (v : ℕ) (isA : Bool) (c : ℕ) (r : Fin 3) : Bool :=
  decide (c < φ.matrix.length) && decide (v < φ.blockLens 0) &&
    decide ((qbf1Lit φ c r).varIdx = v) && decide ((qbf1Lit φ c r).pos = !isA)
/-- Boolean predicate checking whether literal `(c, r)` is an out-of-range positive literal. -/
def litFalsifiedConst (φ : QBFkInst 1) (c : ℕ) (r : Fin 3) : Bool :=
  decide (c < φ.matrix.length) && decide (φ.blockLens 0 ≤ (qbf1Lit φ c r).varIdx) && (qbf1Lit φ c r).pos
/-- Bitmask predicate for variable coalition `A_v` (`isA = true`) or `B_v` (`isA = false`). -/
def inVarBool (X : ℕ) (φ : QBFkInst 1) (v : ℕ) (isA : Bool) (q : ℕ) : Bool :=
  (decide (q = bTv v ∨ q = bFv v) || (isA && decide (q = bDv v))) ||
  (List.range X).any fun c => (decide (q = bU X c 0) && litFalsifiedBy φ v isA c ⟨0, by omega⟩) ||
    (decide (q = bU X c 1) && litFalsifiedBy φ v isA c ⟨1, by omega⟩) ||
    (decide (q = bU X c 2) && litFalsifiedBy φ v isA c ⟨2, by omega⟩)
/-- Bitmask predicate for constant collector coalition `C_const`. -/
def inCconstBool (X : ℕ) (φ : QBFkInst 1) (q : ℕ) : Bool := decide (q = bZ0 X ∨ q = bZ1 X) ||
  (List.range X).any fun c => (decide (q = bU X c 0) && litFalsifiedConst φ c ⟨0, by omega⟩) ||
    (decide (q = bU X c 1) && litFalsifiedConst φ c ⟨1, by omega⟩) ||
    (decide (q = bU X c 2) && litFalsifiedConst φ c ⟨2, by omega⟩)
/-- Whether literal player `u_{c,r}` has a falsifying capturing coalition. -/
def isLitCaptured (φ : QBFkInst 1) (c : ℕ) (r : Fin 3) : Bool := decide (c < φ.matrix.length) &&
    (decide ((qbf1Lit φ c r).varIdx < φ.blockLens 0) || (qbf1Lit φ c r).pos)
/-- Bitmask predicate for the capturing coalition `Cap(c, r)` of `u_{c,r}`. -/
def inCapBool (X : ℕ) (φ : QBFkInst 1) (c : ℕ) (r : Fin 3) (q : ℕ) : Bool := let l := qbf1Lit φ c r
  if l.varIdx < φ.blockLens 0 then inVarBool X φ l.varIdx (!l.pos) q else inCconstBool X φ q
/-- Exact 6-slot list for player `p < 9 * X + 2` in `ballesterTable X φ`. -/
def ballesterPlayerSlots (X : ℕ) (φ : QBFkInst 1) (p : ℕ) : List IRSlot :=
  let N := ballesterN X; let off := offIRSlot N 3
  let uSlots := fun c (r : Fin 3) =>
    if isLitCaptured φ c r then
      [ mkIRSlot N 3 true (inCapBool X φ c r) 0, mkIRSlot N 3 true (maskPair p (bA X c 0)) 1,
        mkIRSlot N 3 true (maskSing p) 2, off, off, off ]
    else
      [ mkIRSlot N 3 true (maskPair p (bA X c 0)) 0, mkIRSlot N 3 true (maskSing p) 1, off, off, off, off ]
  if p < 3 * X then
    let v := p / 3
    match p % 3 with
    | 0 => [ mkIRSlot N 3 true (inVarBool X φ v true) 0, mkIRSlot N 3 true (inVarBool X φ v false) 1,
             mkIRSlot N 3 true (maskSing p) 2, off, off, off ]
    | 1 => [ mkIRSlot N 3 true (inVarBool X φ v false) 0, mkIRSlot N 3 true (inVarBool X φ v true) 1,
             mkIRSlot N 3 true (maskSing p) 2, off, off, off ]
    | _ => [ mkIRSlot N 3 true (inVarBool X φ v true) 0, mkIRSlot N 3 true (maskSing p) 1, off, off, off, off ]
  else if p < 9 * X then
    let c := (p - 3 * X) / 6
    match (p - 3 * X) % 6 with
    | 0 => uSlots c ⟨0, by omega⟩
    | 1 => uSlots c ⟨1, by omega⟩
    | 2 => uSlots c ⟨2, by omega⟩
    | 3 => [ mkIRSlot N 3 true (maskPair (bU X c 0) p) 0, mkIRSlot N 3 true (maskPair (bU X c 1) p) 1,
        mkIRSlot N 3 true (maskPair (bU X c 2) p) 2, mkIRSlot N 3 true (maskPair p (bA X c 1)) 3,
        mkIRSlot N 3 true (maskPair p (bA X c 2)) 4, mkIRSlot N 3 true (maskSing p) 5 ]
    | 4 => [ mkIRSlot N 3 true (maskPair p (bA X c 2)) 0, mkIRSlot N 3 true (maskPair p (bA X c 0)) 1,
        mkIRSlot N 3 true (maskSing p) 2, off, off, off ]
    | _ => [ mkIRSlot N 3 true (maskPair p (bA X c 0)) 0, mkIRSlot N 3 true (maskPair p (bA X c 1)) 1,
        mkIRSlot N 3 true (maskSing p) 2, off, off, off ]
  else
    [ mkIRSlot N 3 true (inCconstBool X φ) 0, mkIRSlot N 3 true (maskSing p) 1, off, off, off, off ]
/-- Exact length `6` of `ballesterPlayerSlots X φ p`. -/
theorem ballesterPlayerSlots_length (X : ℕ) (φ : QBFkInst 1) (p : ℕ) : (ballesterPlayerSlots X φ p).length = 6 := by
  unfold ballesterPlayerSlots; dsimp only; by_cases h1 : p < 3 * X
  · simp only [h1, ↓reduceIte]; generalize p % 3 = m; rcases m with _ | _ | _ <;> rfl
  · by_cases h2 : p < 9 * X
    · simp only [h1, h2, ↓reduceIte]; generalize (p - 3 * X) % 6 = m
      rcases m with _ | _ | _ | _ | _ | _ <;> (try split_ifs) <;> rfl
    · simp only [h1, h2, ↓reduceIte]; rfl
/-- The strict-preference Ballester (2004) `HedonicTable` compiled from `φ : QBFkInst 1`. -/
def ballesterTable (X : ℕ) (φ : QBFkInst 1) : HedonicTable where
  numPlayers := ballesterN X
  slotsPerPlayer := 6
  rankWidth := 3
  slots := (List.range (ballesterN X)).flatMap (ballesterPlayerSlots X φ)
/-- `ballesterTable X φ` has well-formed table shape. -/
theorem ballesterTable_wfShape (X : ℕ) (φ : QBFkInst 1) : (ballesterTable X φ).WFShape := by
  have hmk : ∀ a f r, (mkIRSlot (ballesterN X) 3 a f r).mask.length = ballesterN X ∧
      (mkIRSlot (ballesterN X) 3 a f r).rankBits.length = 3 :=
    fun _ _ _ => ⟨mkMask_length _ _, by simp [mkIRSlot]⟩
  have hslotLen : ∀ p, ∀ sl ∈ ballesterPlayerSlots X φ p, sl.mask.length = ballesterN X ∧ sl.rankBits.length = 3 := by
    intro p sl hsl; unfold ballesterPlayerSlots at hsl; dsimp only at hsl; by_cases h1 : p < 3 * X
    · simp only [h1, ↓reduceIte] at hsl
      generalize p % 3 = m at hsl; rcases m with _ | _ | _ <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
         rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hmk _ _ _)
    · by_cases h2 : p < 9 * X
      · simp only [h1, h2, ↓reduceIte] at hsl
        generalize (p - 3 * X) % 6 = m at hsl
        rcases m with _ | _ | _ | _ | _ | _ <;> (try split_ifs at hsl) <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
           rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hmk _ _ _)
      · simp only [h1, h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hsl
        rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hmk _ _ _
  refine ⟨?_, ?_⟩
  · simp [ballesterTable, List.length_flatMap, List.map_const', ballesterPlayerSlots_length]
  · intro sl hsl; simp only [ballesterTable, List.mem_flatMap, List.mem_range] at hsl
    obtain ⟨p, _, hp⟩ := hsl; exact hslotLen p sl hp
private theorem flatMap_range_getD {α : Type*} (d : α) (n w : ℕ) (f : ℕ → List α)
    (hw : ∀ p < n, (f p).length = w) (p s : ℕ) (hp : p < n) (hs : s < w) :
    ((List.range n).flatMap f).getD (p * w + s) d = (f p).getD s d := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range n).flatMap f).length = n * w := by
      have hmap : (List.range n).map (fun i => (f i).length) = List.replicate n w := by
        apply List.ext_getElem (by simp); intro i hi _; simp [hw i (by simp at hi; omega)]
      rw [List.length_flatMap, hmap]; simp
    by_cases hpn : p < n
    · have hlt : p * w + s < n * w := by
        have h1 : (p + 1) * w ≤ n * w := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul, Nat.one_mul] at h1; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact ih (fun i hi => hw i (by omega)) p hpn
    · have hpeq : p = n := by omega
      subst hpeq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
/-- Exact listing of player `p < ballesterN X` directly from `ballesterPlayerSlots X φ p`. -/
theorem ballesterTable_listing (X : ℕ) (φ : QBFkInst 1) {p : ℕ} (hp : p < ballesterN X) :
    listing (ballesterTable X φ).toInstance p = (ballesterPlayerSlots X φ p).filterMap fun sl =>
        if sl.active then some (maskToList (ballesterN X) sl.mask, bitsToNat sl.rankBits)
        else none := by
  rw [(ballesterTable X φ).listing_toInstance hp]
  have h6 : (ballesterPlayerSlots X φ p).length = 6 := ballesterPlayerSlots_length X φ p
  have hmap : (List.range 6).map (fun s => (ballesterTable X φ).slots.getD (p * 6 + s) ⟨false, [], []⟩) =
      ballesterPlayerSlots X φ p := by
    apply List.ext_getElem (by simp [h6]); intro s hs _; simp only [List.length_map, List.length_range] at hs
    simp only [List.getElem_map, List.getElem_range]
    have := flatMap_range_getD ⟨false, [], []⟩ (ballesterN X) 6 (ballesterPlayerSlots X φ)
      (fun i _ => ballesterPlayerSlots_length X φ i) p s hp hs
    simpa [ballesterTable, List.getD_eq_getElem?_getD, h6, hs] using this
  rw [← hmap, List.filterMap_map]; rfl
private theorem bitsToNat_natToBits3 {r : ℕ} (hr : r < 8) : bitsToNat (natToBits 3 r) = r :=
  bitsToNat_natToBits_of_lt (by omega)
private theorem mem_toFinset_mkMask (N : ℕ) (f : ℕ → Bool) (q : ℕ) :
    q ∈ (maskToList N (mkMask N f)).toFinset ↔ q < N ∧ f q = true := by
  rw [List.mem_toFinset, mem_maskToList_mkMask]
private theorem toFinset_mkMask_ne (N : ℕ) {f₁ f₂ : ℕ → Bool} {q : ℕ} (hq : q < N) (hne : f₁ q ≠ f₂ q) :
    (maskToList N (mkMask N f₁)).toFinset ≠ (maskToList N (mkMask N f₂)).toFinset := by
  intro heq; have hiff := congrArg (fun S => q ∈ S) heq; simp only [mem_toFinset_mkMask, hq, true_and] at hiff
  cases h1 : f₁ q <;> cases h2 : f₂ q <;> simp [h1, h2] at hne hiff
private theorem toFinset_mkMask_sing {N p : ℕ} (hp : p < N) :
    (maskToList N (mkMask N (maskSing p))).toFinset = {p} := by
  ext q; simp only [mem_toFinset_mkMask, maskSing, decide_eq_true_eq, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hp, rfl⟩⟩
private theorem ballester_listing_tv (X : ℕ) (φ : QBFkInst 1) {v : ℕ} (hv : v < X) :
    listing (ballesterTable X φ).toInstance (bTv v) = [ (bML X (inVarBool X φ v true), 0),
        (bML X (inVarBool X φ v false), 1), (bML X (maskSing (bTv v)), 2) ] := by
  rw [ballesterTable_listing X φ (by unfold bTv ballesterN; omega)]
  have h1 : bTv v < 3 * X := by unfold bTv; omega
  have h2 : bTv v / 3 = v := by unfold bTv; omega
  have h3 : bTv v % 3 = 0 := by unfold bTv; omega
  simp [ballesterPlayerSlots, h1, h2, h3, mkIRSlot, offIRSlot, bitsToNat_natToBits3]
private theorem ballester_listing_fv (X : ℕ) (φ : QBFkInst 1) {v : ℕ} (hv : v < X) :
    listing (ballesterTable X φ).toInstance (bFv v) = [ (bML X (inVarBool X φ v false), 0),
        (bML X (inVarBool X φ v true), 1), (bML X (maskSing (bFv v)), 2) ] := by
  rw [ballesterTable_listing X φ (by unfold bFv ballesterN; omega)]
  have h1 : bFv v < 3 * X := by unfold bFv; omega
  have h2 : bFv v / 3 = v := by unfold bFv; omega
  have h3 : bFv v % 3 = 1 := by unfold bFv; omega
  simp [ballesterPlayerSlots, h1, h2, h3, mkIRSlot, offIRSlot, bitsToNat_natToBits3]
private theorem ballester_listing_dv (X : ℕ) (φ : QBFkInst 1) {v : ℕ} (hv : v < X) :
    listing (ballesterTable X φ).toInstance (bDv v) = [ (bML X (inVarBool X φ v true), 0),
        (bML X (maskSing (bDv v)), 1) ] := by
  rw [ballesterTable_listing X φ (by unfold bDv ballesterN; omega)]
  have h1 : bDv v < 3 * X := by unfold bDv; omega
  have h2 : bDv v / 3 = v := by unfold bDv; omega
  have h3 : bDv v % 3 = 2 := by unfold bDv; omega
  simp [ballesterPlayerSlots, h1, h2, h3, mkIRSlot, offIRSlot, bitsToNat_natToBits3]
private theorem ballester_listing_u (X : ℕ) (φ : QBFkInst 1) {c : ℕ} (hc : c < X) (r : Fin 3) :
    listing (ballesterTable X φ).toInstance (bU X c r.1) =
      if isLitCaptured φ c r then
        [ (bML X (inCapBool X φ c r), 0), (bML X (maskPair (bU X c r.1) (bA X c 0)), 1),
          (bML X (maskSing (bU X c r.1)), 2) ]
      else
        [ (bML X (maskPair (bU X c r.1) (bA X c 0)), 0), (bML X (maskSing (bU X c r.1)), 1) ] := by
  rw [ballesterTable_listing X φ (by unfold bU ballesterN; omega)]
  have h1 : ¬ bU X c r.1 < 3 * X := by unfold bU; omega
  have h2 : bU X c r.1 < 9 * X := by unfold bU; omega
  have h3 : (bU X c r.1 - 3 * X) / 6 = c := by unfold bU; omega
  have h4 : (bU X c r.1 - 3 * X) % 6 = r.1 := by unfold bU; omega
  fin_cases r <;>
    (simp only [ballesterPlayerSlots, h1, h2, h3, h4, ↓reduceIte]; split_ifs <;>
      simp [mkIRSlot, offIRSlot, bitsToNat_natToBits3])
private theorem ballester_listing_a0 (X : ℕ) (φ : QBFkInst 1) {c : ℕ} (hc : c < X) :
    listing (ballesterTable X φ).toInstance (bA X c 0) = [ (bML X (maskPair (bU X c 0) (bA X c 0)), 0),
        (bML X (maskPair (bU X c 1) (bA X c 0)), 1), (bML X (maskPair (bU X c 2) (bA X c 0)), 2),
        (bML X (maskPair (bA X c 0) (bA X c 1)), 3), (bML X (maskPair (bA X c 0) (bA X c 2)), 4),
        (bML X (maskSing (bA X c 0)), 5) ] := by
  rw [ballesterTable_listing X φ (by unfold bA ballesterN; omega)]
  have h1 : ¬ bA X c 0 < 3 * X := by unfold bA; omega
  have h2 : bA X c 0 < 9 * X := by unfold bA; omega
  have h3 : (bA X c 0 - 3 * X) / 6 = c := by unfold bA; omega
  have h4 : (bA X c 0 - 3 * X) % 6 = 3 := by unfold bA; omega
  simp [ballesterPlayerSlots, h1, h2, h3, h4, mkIRSlot, bitsToNat_natToBits3]
private theorem ballester_listing_a1 (X : ℕ) (φ : QBFkInst 1) {c : ℕ} (hc : c < X) :
    listing (ballesterTable X φ).toInstance (bA X c 1) = [ (bML X (maskPair (bA X c 1) (bA X c 2)), 0),
        (bML X (maskPair (bA X c 1) (bA X c 0)), 1), (bML X (maskSing (bA X c 1)), 2) ] := by
  rw [ballesterTable_listing X φ (by unfold bA ballesterN; omega)]
  have h1 : ¬ bA X c 1 < 3 * X := by unfold bA; omega
  have h2 : bA X c 1 < 9 * X := by unfold bA; omega
  have h3 : (bA X c 1 - 3 * X) / 6 = c := by unfold bA; omega
  have h4 : (bA X c 1 - 3 * X) % 6 = 4 := by unfold bA; omega
  simp [ballesterPlayerSlots, h1, h2, h3, h4, mkIRSlot, offIRSlot, bitsToNat_natToBits3]
private theorem ballester_listing_a2 (X : ℕ) (φ : QBFkInst 1) {c : ℕ} (hc : c < X) :
    listing (ballesterTable X φ).toInstance (bA X c 2) = [ (bML X (maskPair (bA X c 2) (bA X c 0)), 0),
        (bML X (maskPair (bA X c 2) (bA X c 1)), 1), (bML X (maskSing (bA X c 2)), 2) ] := by
  rw [ballesterTable_listing X φ (by unfold bA ballesterN; omega)]
  have h1 : ¬ bA X c 2 < 3 * X := by unfold bA; omega
  have h2 : bA X c 2 < 9 * X := by unfold bA; omega
  have h3 : (bA X c 2 - 3 * X) / 6 = c := by unfold bA; omega
  have h4 : (bA X c 2 - 3 * X) % 6 = 5 := by unfold bA; omega
  simp [ballesterPlayerSlots, h1, h2, h3, h4, mkIRSlot, offIRSlot, bitsToNat_natToBits3]
private theorem ballester_listing_z (X : ℕ) (φ : QBFkInst 1) {p : ℕ} (hp : p = bZ0 X ∨ p = bZ1 X) :
    listing (ballesterTable X φ).toInstance p = [ (bML X (inCconstBool X φ), 0), (bML X (maskSing p), 1) ] := by
  rw [ballesterTable_listing X φ (by unfold bZ0 bZ1 ballesterN at *; omega)]
  have h1 : ¬ p < 3 * X := by unfold bZ0 bZ1 at *; omega
  have h2 : ¬ p < 9 * X := by unfold bZ0 bZ1 at *; omega
  simp [ballesterPlayerSlots, h1, h2, mkIRSlot, offIRSlot, bitsToNat_natToBits3]
private theorem inVar_iff_u (X : ℕ) (φ : QBFkInst 1) {v c : ℕ} (isA : Bool) (hv : v < X) (hc : c < X) (r : Fin 3) :
    inVarBool X φ v isA (bU X c r.1) = true ↔ litFalsifiedBy φ v isA c r = true := by
  have hr := r.2
  simp only [inVarBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro (((h | h) | ⟨_, h⟩) | ⟨c', _, hl⟩)
    · unfold bU bTv at h; omega
    · unfold bU bFv at h; omega
    · unfold bU bDv at h; omega
    · rcases hl with (⟨he, hf⟩ | ⟨he, hf⟩) | ⟨he, hf⟩
      · have h1 : c' = c := by unfold bU at he; omega
        subst h1; have h2 : r = ⟨0, by omega⟩ := Fin.ext (by dsimp only; unfold bU at he; omega); rw [h2]; exact hf
      · have h1 : c' = c := by unfold bU at he; omega
        subst h1; have h2 : r = ⟨1, by omega⟩ := Fin.ext (by dsimp only; unfold bU at he; omega); rw [h2]; exact hf
      · have h1 : c' = c := by unfold bU at he; omega
        subst h1; have h2 : r = ⟨2, by omega⟩ := Fin.ext (by dsimp only; unfold bU at he; omega); rw [h2]; exact hf
  · intro hf; right; refine ⟨c, hc, ?_⟩; fin_cases r
    · left; left; exact ⟨rfl, hf⟩
    · left; right; exact ⟨rfl, hf⟩
    · right; exact ⟨rfl, hf⟩
private theorem inCconst_iff_u (X : ℕ) (φ : QBFkInst 1) {c : ℕ} (hc : c < X) (r : Fin 3) :
    inCconstBool X φ (bU X c r.1) = true ↔ litFalsifiedConst φ c r = true := by
  have hr := r.2
  simp only [inCconstBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro ((h | h) | ⟨c', _, hl⟩)
    · unfold bU bZ0 at h; omega
    · unfold bU bZ1 at h; omega
    · rcases hl with (⟨he, hf⟩ | ⟨he, hf⟩) | ⟨he, hf⟩
      · have h1 : c' = c := by unfold bU at he; omega
        subst h1; have h2 : r = ⟨0, by omega⟩ := Fin.ext (by dsimp only; unfold bU at he; omega); rw [h2]; exact hf
      · have h1 : c' = c := by unfold bU at he; omega
        subst h1; have h2 : r = ⟨1, by omega⟩ := Fin.ext (by dsimp only; unfold bU at he; omega); rw [h2]; exact hf
      · have h1 : c' = c := by unfold bU at he; omega
        subst h1; have h2 : r = ⟨2, by omega⟩ := Fin.ext (by dsimp only; unfold bU at he; omega); rw [h2]; exact hf
  · intro hf; right; refine ⟨c, hc, ?_⟩; fin_cases r
    · left; left; exact ⟨rfl, hf⟩
    · left; right; exact ⟨rfl, hf⟩
    · right; exact ⟨rfl, hf⟩
private theorem inVar_not_u (X : ℕ) (φ : QBFkInst 1) {v q : ℕ} (isA : Bool) (hno : ∀ c < X, ∀ r < 3, q ≠ bU X c r) :
    inVarBool X φ v isA q = (decide (q = bTv v ∨ q = bFv v) || (isA && decide (q = bDv v))) := by
  unfold inVarBool
  suffices h : ((List.range X).any fun c => _) = false by rw [h, Bool.or_false]
  rw [List.any_eq_false]; intro c hc; simp only [List.mem_range] at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; rintro ((⟨h0, _⟩ | ⟨h1, _⟩) | ⟨h2, _⟩)
  · exact hno c hc 0 (by omega) h0
  · exact hno c hc 1 (by omega) h1
  · exact hno c hc 2 (by omega) h2
private theorem inCconst_not_u (X : ℕ) (φ : QBFkInst 1) {q : ℕ} (hno : ∀ c < X, ∀ r < 3, q ≠ bU X c r) :
    inCconstBool X φ q = decide (q = bZ0 X ∨ q = bZ1 X) := by
  unfold inCconstBool
  suffices h : ((List.range X).any fun c => _) = false by rw [h, Bool.or_false]
  rw [List.any_eq_false]; intro c hc; simp only [List.mem_range] at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; rintro ((⟨h0, _⟩ | ⟨h1, _⟩) | ⟨h2, _⟩)
  · exact hno c hc 0 (by omega) h0
  · exact hno c hc 1 (by omega) h1
  · exact hno c hc 2 (by omega) h2
private theorem inCapBool_props (X : ℕ) (φ : QBFkInst 1) (hm : φ.blockLens 0 ≤ X)
    {c : ℕ} (hc : c < X) (r : Fin 3) (hcap : isLitCaptured φ c r = true) :
    inCapBool X φ c r (bU X c r.1) = true ∧ inCapBool X φ c r (bA X c 0) = false ∧
    ∃ a < ballesterN X, a ≠ bU X c r.1 ∧ inCapBool X φ c r a = true := by
  simp only [isLitCaptured, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcap
  obtain ⟨hcC, hlt | hpos⟩ := hcap
  · unfold inCapBool; simp only [hlt, ↓reduceIte]
    refine ⟨(inVar_iff_u X φ _ (by omega) hc r).mpr (by simp [litFalsifiedBy, hcC, hlt]),
      by rw [inVar_not_u X φ _ (fun c' _ r' hr' => by unfold bA bU; omega)]
         simp [bA, bTv, bFv, bDv]; exact ⟨⟨by omega, by omega⟩, fun _ => by omega⟩,
      ⟨bTv (qbf1Lit φ c r).varIdx, by unfold bTv ballesterN; omega, by unfold bTv bU; omega, by simp [inVarBool]⟩⟩
  · unfold inCapBool; by_cases hlt : (qbf1Lit φ c r).varIdx < φ.blockLens 0
    · simp only [hlt, ↓reduceIte]
      refine ⟨(inVar_iff_u X φ _ (by omega) hc r).mpr (by simp [litFalsifiedBy, hcC, hlt]),
        by rw [inVar_not_u X φ _ (fun c' _ r' hr' => by unfold bA bU; omega)]
           simp [bA, bTv, bFv, bDv]; exact ⟨⟨by omega, by omega⟩, fun _ => by omega⟩,
        ⟨bTv (qbf1Lit φ c r).varIdx, by unfold bTv ballesterN; omega, by unfold bTv bU; omega, by simp [inVarBool]⟩⟩
    · simp only [hlt, ↓reduceIte]
      refine ⟨(inCconst_iff_u X φ hc r).mpr (by simp [litFalsifiedConst, hcC, Nat.le_of_not_lt hlt, hpos]),
        by rw [inCconst_not_u X φ (fun c' _ r' hr' => by unfold bA bU; omega)]
           simp [bA, bZ0, bZ1]; exact ⟨by omega, by omega⟩,
        ⟨bZ0 X, by unfold bZ0 ballesterN; omega, by unfold bZ0 bU; omega, by simp [inCconstBool]⟩⟩
/-- **Strict Well-Formedness of `ballesterTable X φ`:** every player has well-formed,
duplicate-free, **strictly ranked** (zero ties) individually rational coalition listings. -/
theorem ballesterTable_strictWellFormed (X : ℕ) (φ : QBFkInst 1) (hm : φ.blockLens 0 ≤ X) :
    StrictWellFormed (ballesterTable X φ).toInstance := by
  have hlen : (ballesterTable X φ).toInstance.2.length = (ballesterTable X φ).toInstance.1 := by
    simp [HedonicTable.toInstance]
  have hper : ∀ p < ballesterN X,
      (∀ c ∈ listing (ballesterTable X φ).toInstance p, p ∈ c.1 ∧ ∀ q ∈ c.1, q < ballesterN X) ∧
      ((listing (ballesterTable X φ).toInstance p).map (fun c => c.1.toFinset)).Nodup ∧
      (∃ c ∈ listing (ballesterTable X φ).toInstance p,
          c.1.toFinset = {p} ∧ ∀ c' ∈ listing (ballesterTable X φ).toInstance p, c'.2 ≤ c.2) ∧
      ((listing (ballesterTable X φ).toInstance p).map Prod.snd).Nodup := by
    intro p hp
    have hmb : ∀ (f : ℕ → Bool), ∀ q ∈ bML X f,
        q < ballesterN X := fun f q hq => (mem_maskToList_mkMask _ _ _).mp hq |>.1
    have hne : ∀ {f₁ f₂ : ℕ → Bool} (q : ℕ), q < ballesterN X → f₁ q ≠ f₂ q → (bML X f₁).toFinset ≠
          (bML X f₂).toFinset :=
      fun q hq h => toFinset_mkMask_ne (ballesterN X) hq h
    have hmemM : ∀ (f : ℕ → Bool), f p = true → p ∈ bML X f ∧ ∀ q ∈ bML X f, q < ballesterN X :=
      fun f hf => ⟨(mem_maskToList_mkMask _ _ _).mpr ⟨hp, hf⟩, hmb f⟩
    have hSingMax : ∀ {L : List (List ℕ × ℕ)} (k : ℕ), (bML X (maskSing p), k) ∈ L →
        (∀ c' ∈ L, c'.2 ≤ k) → ∃ c ∈ L, c.1.toFinset = {p} ∧ ∀ c' ∈ L, c'.2 ≤ c.2 :=
      fun k hmem hmax => ⟨_, hmem, toFinset_mkMask_sing hp, hmax⟩
    rcases ballester_cases X hp with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ |
      ⟨c, hc, r, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | rfl | rfl
    · rw [ballester_listing_tv X φ hv]; refine ⟨?_, ?_, ?_, by simp⟩
      · intro cl hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl <;> exact hmemM _ (by simp [inVarBool, maskSing])
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hne (bDv v) (by unfold bDv ballesterN; omega)
            (by rw [inVar_not_u X φ false (fun _ _ _ _ => by unfold bDv bU; omega)]; simp [inVarBool, bDv, bTv, bFv]),
          hne (bFv v) (by unfold bFv ballesterN; omega) (by simp [inVarBool, maskSing, bFv, bTv])⟩,
          hne (bFv v) (by unfold bFv ballesterN; omega) (by simp [inVarBool, maskSing, bFv, bTv])⟩
      · exact hSingMax 2 (by simp) fun _ hc' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'; rcases hc' with rfl | rfl | rfl <;> omega
    · rw [ballester_listing_fv X φ hv]; refine ⟨?_, ?_, ?_, by simp⟩
      · intro cl hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl <;> exact hmemM _ (by simp [inVarBool, maskSing])
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hne (bDv v) (by unfold bDv ballesterN; omega)
            (by rw [inVar_not_u X φ false (fun _ _ _ _ => by unfold bDv bU; omega)]; simp [inVarBool, bDv, bTv, bFv]),
          hne (bTv v) (by unfold bTv ballesterN; omega) (by simp [inVarBool, maskSing, bFv, bTv])⟩,
          hne (bTv v) (by unfold bTv ballesterN; omega) (by simp [inVarBool, maskSing, bFv, bTv])⟩
      · exact hSingMax 2 (by simp) fun _ hc' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'; rcases hc' with rfl | rfl | rfl <;> omega
    · rw [ballester_listing_dv X φ hv]; refine ⟨?_, ?_, ?_, by simp⟩
      · intro cl hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl <;> exact hmemM _ (by simp [inVarBool, maskSing])
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
        exact hne (bTv v) (by unfold bTv ballesterN; omega) (by simp [inVarBool, maskSing, bDv, bTv])
      · exact hSingMax 1 (by simp) fun _ hc' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'; rcases hc' with rfl | rfl <;> omega
    · rw [ballester_listing_u X φ hc r]; by_cases hcap : isLitCaptured φ c r = true
      · simp only [hcap, ↓reduceIte]
        obtain ⟨hself, hna0, anc, hancLt, hancNe, hancIn⟩ := inCapBool_props X φ hm hc r hcap
        refine ⟨?_, ?_, ?_, by simp⟩
        · intro cl hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl; rcases hcl with rfl | rfl | rfl
          · exact hmemM _ hself
          · exact hmemM _ (by simp [maskPair])
          · exact hmemM _ (by simp [maskSing])
        · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hne (bA X c 0) (by unfold bA ballesterN; omega) (by rw [hna0]; simp [maskPair]),
            hne anc hancLt (by rw [hancIn]; simp [maskSing, hancNe])⟩,
            hne (bA X c 0) (by unfold bA ballesterN; omega) (by simp [maskPair, maskSing, bA, bU]; try omega)⟩
        · exact hSingMax 2 (by simp) fun _ hc' => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'; rcases hc' with rfl | rfl | rfl <;> omega
      · simp only [Bool.eq_false_iff.mpr hcap, Bool.false_eq_true, ↓reduceIte]; refine ⟨?_, ?_, ?_, by simp⟩
        · intro cl hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
          rcases hcl with rfl | rfl <;> exact hmemM _ (by simp [maskPair, maskSing])
        · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
          exact hne (bA X c 0) (by unfold bA ballesterN; omega) (by simp [maskPair, maskSing, bA, bU]; try omega)
        · exact hSingMax 1 (by simp) fun _ hc' => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'; rcases hc' with rfl | rfl <;> omega
    · rw [ballester_listing_a0 X φ hc]; refine ⟨?_, ?_, ?_, by simp⟩
      · intro cl hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hmemM _ (by simp [maskPair, maskSing])
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        have hu0L : bU X c 0 < ballesterN X := by unfold bU ballesterN; omega
        have hu1L : bU X c 1 < ballesterN X := by unfold bU ballesterN; omega
        have hu2L : bU X c 2 < ballesterN X := by unfold bU ballesterN; omega
        have ha1L : bA X c 1 < ballesterN X := by unfold bA ballesterN; omega
        have ha2L : bA X c 2 < ballesterN X := by unfold bA ballesterN; omega
        refine ⟨⟨hne _ hu0L ?_, hne _ hu0L ?_, hne _ hu0L ?_, hne _ hu0L ?_, hne _ hu0L ?_⟩,
          ⟨hne _ hu1L ?_, hne _ hu1L ?_, hne _ hu1L ?_, hne _ hu1L ?_⟩,
          ⟨hne _ hu2L ?_, hne _ hu2L ?_, hne _ hu2L ?_⟩, ⟨hne _ ha1L ?_, hne _ ha1L ?_⟩, hne _ ha2L ?_⟩ <;>
          (simp [maskPair, maskSing, bU, bA]; try omega)
      · exact hSingMax 5 (by simp) fun _ hc' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [ballester_listing_a1 X φ hc]; refine ⟨?_, ?_, ?_, by simp⟩
      · intro cl hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl <;> exact hmemM _ (by simp [maskPair, maskSing])
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hne (bA X c 2) (by unfold bA ballesterN; omega) ?_,
          hne (bA X c 2) (by unfold bA ballesterN; omega) ?_⟩,
          hne (bA X c 0) (by unfold bA ballesterN; omega) ?_⟩ <;> (simp [maskPair, maskSing, bA]; try omega)
      · exact hSingMax 2 (by simp) fun _ hc' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'; rcases hc' with rfl | rfl | rfl <;> omega
    · rw [ballester_listing_a2 X φ hc]; refine ⟨?_, ?_, ?_, by simp⟩
      · intro cl hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl <;> exact hmemM _ (by simp [maskPair, maskSing])
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hne (bA X c 0) (by unfold bA ballesterN; omega) ?_,
          hne (bA X c 0) (by unfold bA ballesterN; omega) ?_⟩,
          hne (bA X c 1) (by unfold bA ballesterN; omega) ?_⟩ <;> (simp [maskPair, maskSing, bA]; try omega)
      · exact hSingMax 2 (by simp) fun _ hc' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'; rcases hc' with rfl | rfl | rfl <;> omega
    · rw [ballester_listing_z X φ (Or.inl rfl)]; refine ⟨?_, ?_, ?_, by simp⟩
      · intro cl hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl <;> exact hmemM _ (by simp [inCconstBool, maskSing])
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
        exact hne (bZ1 X) (by unfold bZ1 ballesterN; omega) (by simp [inCconstBool, maskSing, bZ0, bZ1])
      · exact hSingMax 1 (by simp) fun _ hc' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'; rcases hc' with rfl | rfl <;> omega
    · rw [ballester_listing_z X φ (Or.inr rfl)]; refine ⟨?_, ?_, ?_, by simp⟩
      · intro cl hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl <;> exact hmemM _ (by simp [inCconstBool, maskSing])
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
        exact hne (bZ0 X) (by unfold bZ0 ballesterN; omega) (by simp [inCconstBool, maskSing, bZ0, bZ1])
      · exact hSingMax 1 (by simp) fun _ hc' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'; rcases hc' with rfl | rfl <;> omega
  exact ⟨⟨hlen, fun p hp => ⟨(hper p hp).1, (hper p hp).2.1, (hper p hp).2.2.1⟩⟩, fun p hp => (hper p hp).2.2.2⟩
private theorem not_prefers_of_rank0 {inst : HedonicCoreInstance} {p : Fin inst.1}
    {S Ppart : Finset (Fin inst.1)} (c0 : List ℕ × ℕ)
    (hc0 : c0 ∈ listing inst p.1) (hce0 : c0.1.toFinset = Ppart.image Fin.val) (hr0 : c0.2 = 0) :
    ¬ Prefers inst p S Ppart := by
  rintro ⟨c, _, _, hall⟩; have := hall c0 hc0 hce0; omega
private theorem not_prefers_of_rank_le {inst : HedonicCoreInstance} (hwf : WellFormed inst)
    {p : Fin inst.1} {S Ppart : Finset (Fin inst.1)} (cS cP : List ℕ × ℕ)
    (hcS : cS ∈ listing inst p.1) (hcP : cP ∈ listing inst p.1)
    (heS : cS.1.toFinset = S.image Fin.val) (heP : cP.1.toFinset = Ppart.image Fin.val)
    (hle : cP.2 ≤ cS.2) : ¬ Prefers inst p S Ppart := by
  rintro ⟨c, hc, hce, hall⟩
  have heq : c = cS := by
    have hnd := (hwf.2 p.1 p.2).2.1; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcS; rw [List.nodup_iff_injective_getElem] at hnd
    have hij : i = j := congrArg Fin.val (@hnd ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
      (by simpa using hce.trans heS.symm))
    subst hij; rfl
  subst heq; have := hall cP hcP heP; omega
private theorem prefers_of_rank0_ne {inst : HedonicCoreInstance}
    {p : Fin inst.1} {S Ppart : Finset (Fin inst.1)} (cS : List ℕ × ℕ)
    (hcS : cS ∈ listing inst p.1) (heS : cS.1.toFinset = S.image Fin.val)
    (hr0 : cS.2 = 0) (hne : Ppart.image Fin.val ≠ cS.1.toFinset)
    (hstr : ((listing inst p.1).map Prod.snd).Nodup) : Prefers inst p S Ppart := by
  refine ⟨cS, hcS, heS, fun c' hc' hce' => ?_⟩
  by_contra hle; push Not at hle
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcS
  rw [List.nodup_iff_injective_getElem] at hstr
  have hij : i = j := congrArg Fin.val (@hstr ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
    (by simp only [List.getElem_map]; omega))
  subst hij; exact hne hce'.symm
private theorem hpartEqOfMem {N : ℕ} (P : CoalitionPartition N) (x y : Fin N) (f : ℕ → Bool)
    (hEq : (P.part x).image Fin.val = (maskToList N (mkMask N f)).toFinset) (hfy : f y.1 = true) :
    P.part y = P.part x := by
  have hy : y.1 ∈ (P.part x).image Fin.val := by rw [hEq, mem_toFinset_mkMask]; exact ⟨y.2, hfy⟩
  obtain ⟨w, hw, hwy⟩ := Finset.mem_image.mp hy; exact (part_eq_iff_mem_part P y x).mpr ((Fin.ext hwy : w = y) ▸ hw)
/-- Backward direction of Ballester (2004): a core-stable partition extracts a satisfying
3-SAT assignment for `φ`. -/
private theorem ballesterTable_coreFeasible_mp (X : ℕ) (φ : QBFkInst 1)
    (hm : φ.blockLens 0 ≤ X) (hC : φ.matrix.length ≤ X) (hFeas : HedonicCoreFeasible (ballesterTable X φ).toInstance) :
    ∃ a : Word, a.length = φ.blockLens 0 ∧ evalCNF3 a φ.matrix = true := by
  let inst := (ballesterTable X φ).toInstance
  have hSWF : StrictWellFormed inst := ballesterTable_strictWellFormed X φ hm; obtain ⟨P, hCore⟩ := hFeas
  change CoalitionPartition (ballesterN X) at P
  have hCore' : ∀ S : Finset (Fin (ballesterN X)), S.Nonempty → ∃ p ∈ S, ¬ Prefers inst p S (P.part p) := hCore
  have hImgMask : ∀ (f : ℕ → Bool), (listToFinsetFin (ballesterN X) (maskToList (ballesterN X)
        (mkMask (ballesterN X) f))).image Fin.val =
        (bML X f).toFinset :=
    fun f => image_val_listToFinsetFin fun q hq => (mem_maskToList_mkMask _ _ _).mp hq |>.1
  have hmemS : ∀ (f : ℕ → Bool) (q : Fin (ballesterN X)), q ∈ listToFinsetFin (ballesterN X) (bML X f) ↔
        f q.1 = true := fun f q => by
    simp only [listToFinsetFin, Finset.mem_filter, Finset.mem_univ, true_and, mem_maskToList_mkMask]
    exact and_iff_right q.2
  have hVarPart : ∀ v (hv : v < X), (P.part ⟨bTv v, by unfold bTv ballesterN; omega⟩).image Fin.val =
        (bML X (inVarBool X φ v true)).toFinset ∨
      (P.part ⟨bTv v, by unfold bTv ballesterN; omega⟩).image Fin.val = (bML X (inVarBool X φ v false)).toFinset := by
    intro v hv; by_contra hne; push Not at hne; obtain ⟨hneA, hneB⟩ := hne
    set SA := listToFinsetFin (ballesterN X)
      (bML X (inVarBool X φ v true))
    obtain ⟨q, hq, hnot⟩ := hCore' SA ⟨⟨bTv v, by unfold bTv ballesterN; omega⟩, (hmemS _ _).mpr (by simp [inVarBool])⟩
    apply hnot; have hqin : inVarBool X φ v true q.1 = true := (hmemS _ q).mp hq
    have hneAq : (P.part q).image Fin.val ≠ (bML X (inVarBool X φ v true)).toFinset := fun hEq => hneA (by
        rw [hpartEqOfMem P q ⟨bTv v, by unfold bTv ballesterN; omega⟩ _ hEq (by simp [inVarBool]), hEq])
    simp only [inVarBool, Bool.or_eq_true, Bool.true_and, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hqin
    rcases hqin with ((hq0 | hq1) | hq2) | ⟨c, hc, hlit⟩
    · exact prefers_of_rank0_ne (bML X (inVarBool X φ v true), 0)
        (by rw [hq0, ballester_listing_tv X φ hv]; simp) (hImgMask _).symm rfl hneAq (hSWF.2 q.1 q.2)
    · refine ⟨(bML X (inVarBool X φ v true), 1),
        by rw [hq1, ballester_listing_fv X φ hv]; simp, (hImgMask _).symm, fun c' hc' hce' => ?_⟩
      rw [hq1, ballester_listing_fv X φ hv] at hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl
      · exact absurd (by
          rw [hpartEqOfMem P q ⟨bTv v, by unfold bTv ballesterN; omega⟩ _ hce'.symm (by simp [inVarBool])]
          exact hce'.symm) hneB
      · exact absurd hce'.symm hneAq
      · omega
    · exact prefers_of_rank0_ne (bML X (inVarBool X φ v true), 0)
        (by rw [hq2, ballester_listing_dv X φ hv]; simp) (hImgMask _).symm rfl hneAq (hSWF.2 q.1 q.2)
    · have hlitR : ∃ r : Fin 3, q.1 = bU X c r.1 ∧ litFalsifiedBy φ v true c r = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlit; rcases hlit with (⟨h0, hf0⟩ | ⟨h1, hf1⟩) | ⟨h2, hf2⟩
        · exact ⟨⟨0, by omega⟩, h0, hf0⟩
        · exact ⟨⟨1, by omega⟩, h1, hf1⟩
        · exact ⟨⟨2, by omega⟩, h2, hf2⟩
      obtain ⟨r, hqr, hfb⟩ := hlitR
      simp only [litFalsifiedBy, Bool.and_eq_true, decide_eq_true_eq, Bool.not_true] at hfb
      obtain ⟨⟨⟨hcC, hvm⟩, hvar⟩, hpos⟩ := hfb
      have hcap : isLitCaptured φ c r = true := by simp [isLitCaptured, hcC, hvar, hvm]
      have hcapEq : inCapBool X φ c r = inVarBool X φ v true := by funext w; simp [inCapBool, hvar, hvm, hpos]
      exact prefers_of_rank0_ne (bML X (inVarBool X φ v true), 0)
        (by rw [hqr, ballester_listing_u X φ hc r]; simp [hcap, hcapEq])
        (hImgMask _).symm rfl hneAq (hSWF.2 q.1 q.2)
  have hConstPart : (P.part ⟨bZ0 X, by unfold bZ0 ballesterN; omega⟩).image Fin.val =
      (bML X (inCconstBool X φ)).toFinset := by
    by_contra hneC
    set SC := listToFinsetFin (ballesterN X)
      (bML X (inCconstBool X φ))
    obtain ⟨q, hq, hnot⟩ := hCore' SC ⟨⟨bZ0 X, by unfold bZ0 ballesterN; omega⟩,
      (hmemS _ _).mpr (by simp [inCconstBool])⟩
    apply hnot; have hqin : inCconstBool X φ q.1 = true := (hmemS _ q).mp hq
    have hneCq : (P.part q).image Fin.val ≠ (bML X (inCconstBool X φ)).toFinset := fun hEq => hneC (by
        rw [hpartEqOfMem P q ⟨bZ0 X, by unfold bZ0 ballesterN; omega⟩ _ hEq (by simp [inCconstBool]), hEq])
    simp only [inCconstBool, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hqin
    rcases hqin with (hz0 | hz1) | ⟨c, hc, hlit⟩
    · exact prefers_of_rank0_ne (bML X (inCconstBool X φ), 0)
        (by rw [ballester_listing_z X φ (Or.inl hz0)]; simp) (hImgMask _).symm rfl hneCq (hSWF.2 q.1 q.2)
    · exact prefers_of_rank0_ne (bML X (inCconstBool X φ), 0)
        (by rw [ballester_listing_z X φ (Or.inr hz1)]; simp) (hImgMask _).symm rfl hneCq (hSWF.2 q.1 q.2)
    · have hlitR : ∃ r : Fin 3, q.1 = bU X c r.1 ∧ litFalsifiedConst φ c r = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlit; rcases hlit with (⟨h0, hf0⟩ | ⟨h1, hf1⟩) | ⟨h2, hf2⟩
        · exact ⟨⟨0, by omega⟩, h0, hf0⟩
        · exact ⟨⟨1, by omega⟩, h1, hf1⟩
        · exact ⟨⟨2, by omega⟩, h2, hf2⟩
      obtain ⟨r, hqr, hfc⟩ := hlitR; simp only [litFalsifiedConst, Bool.and_eq_true, decide_eq_true_eq] at hfc
      obtain ⟨⟨hcC, hge⟩, hpos⟩ := hfc
      have hcap : isLitCaptured φ c r = true := by simp [isLitCaptured, hcC, hpos]
      have hcapEq : inCapBool X φ c r = inCconstBool X φ := by funext w; simp [inCapBool, Nat.not_lt_of_ge hge]
      exact prefers_of_rank0_ne (bML X (inCconstBool X φ), 0)
        (by rw [hqr, ballester_listing_u X φ hc r]; simp [hcap, hcapEq])
        (hImgMask _).symm rfl hneCq (hSWF.2 q.1 q.2)
  let a : Word := (List.range (φ.blockLens 0)).map fun v =>
    if hv : v < X then
      decide ((P.part ⟨bTv v, by unfold bTv ballesterN; omega⟩).image Fin.val =
        (bML X (inVarBool X φ v true)).toFinset)
    else false
  refine ⟨a, by simp [a], ?_⟩; rw [evalCNF3, List.all_eq_true]; intro cl hcl
  obtain ⟨c, hcC, rfl⟩ := List.mem_iff_getElem.mp hcl
  have hcX : c < X := by omega
  have ha0Pair : ∃ r : Fin 3, (P.part ⟨bA X c 0, by unfold bA ballesterN; omega⟩).image Fin.val =
        (bML X (maskPair (bU X c r.1) (bA X c 0))).toFinset := by
    by_contra hnone; push Not at hnone
    set a0 : Fin (ballesterN X) := ⟨bA X c 0, by unfold bA ballesterN; omega⟩
    set a1 : Fin (ballesterN X) := ⟨bA X c 1, by unfold bA ballesterN; omega⟩
    set a2 : Fin (ballesterN X) := ⟨bA X c 2, by unfold bA ballesterN; omega⟩
    have hpairImg : ∀ x y : Fin (ballesterN X), ({x, y} : Finset (Fin (ballesterN X))).image Fin.val =
          (bML X (maskPair x.1 y.1)).toFinset := by
      intro x y; ext w
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        mem_toFinset_mkMask, maskPair, decide_eq_true_eq]
      constructor
      · rintro ⟨z, hz | hz, rfl⟩
        · exact ⟨z.2, Or.inl (congrArg Fin.val hz)⟩
        · exact ⟨z.2, Or.inr (congrArg Fin.val hz)⟩
      · rintro ⟨_, hw | hw⟩
        · exact ⟨x, Or.inl rfl, hw.symm⟩
        · exact ⟨y, Or.inr rfl, hw.symm⟩
    have hcomm : ∀ u v : ℕ, maskPair u v = maskPair v u := fun u v => by
      funext w; simp [maskPair, or_comm]
    by_cases h01 : (P.part a0).image Fin.val = (bML X (maskPair a0.1 a1.1)).toFinset
    · have hP1 := hpartEqOfMem P a0 a1 _ h01 (by simp [maskPair])
      have h1ne12 : (P.part a1).image Fin.val ≠ (bML X (maskPair a1.1 a2.1)).toFinset := by
        rw [hP1, h01]; exact toFinset_mkMask_ne (ballesterN X) (q := a0.1) a0.2 (by simp [maskPair, a0, a1, a2, bA])
      have h2ne20 : (P.part a2).image Fin.val ≠ (bML X (maskPair a2.1 a0.1)).toFinset := by
        intro h20
        have hEq : (bML X (maskPair a2.1 a0.1)).toFinset = (bML X (maskPair a0.1 a1.1)).toFinset := by
          rw [← h01, hpartEqOfMem P a2 a0 _ h20 (by simp [maskPair]), h20]
        exact toFinset_mkMask_ne (ballesterN X) (q := a2.1) a2.2 (by simp [maskPair, a0, a1, a2, bA]) hEq
      have h2ne21 : (P.part a2).image Fin.val ≠ (bML X (maskPair a2.1 a1.1)).toFinset := by
        intro h21
        have hEq : (bML X (maskPair a2.1 a1.1)).toFinset = (bML X (maskPair a0.1 a1.1)).toFinset := by
          rw [← h01, ← hP1, hpartEqOfMem P a2 a1 _ h21 (by simp [maskPair]), h21]
        exact toFinset_mkMask_ne (ballesterN X) (q := a2.1) a2.2 (by simp [maskPair, a0, a1, a2, bA]) hEq
      obtain ⟨q, hq, hnot⟩ := hCore' ({a1, a2} : Finset (Fin (ballesterN X))) (Finset.insert_nonempty _ _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq; apply hnot; rcases hq with rfl | rfl
      · exact prefers_of_rank0_ne (bML X (maskPair a1.1 a2.1), 0) (by rw [ballester_listing_a1 X φ hcX]; simp [a1, a2])
          (hpairImg a1 a2).symm rfl h1ne12 (hSWF.2 a1.1 a1.2)
      · refine ⟨(bML X (maskPair a2.1 a1.1), 1), by rw [ballester_listing_a2 X φ hcX]; simp [a1, a2],
          by dsimp only; rw [hcomm]; exact (hpairImg a1 a2).symm, fun c' hc' hce' => ?_⟩
        rw [ballester_listing_a2 X φ hcX] at hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl
        · exact absurd hce'.symm h2ne20
        · exact absurd hce'.symm h2ne21
        · omega
    · by_cases h02 : (P.part a0).image Fin.val = (bML X (maskPair a0.1 a2.1)).toFinset
      · have hP2 := hpartEqOfMem P a0 a2 _ h02 (by simp [maskPair])
        have h1ne12 : (P.part a1).image Fin.val ≠ (bML X (maskPair a1.1 a2.1)).toFinset := by
          intro h12
          have hEq : (bML X (maskPair a1.1 a2.1)).toFinset = (bML X (maskPair a0.1 a2.1)).toFinset := by
            rw [← h02, ← hP2, hpartEqOfMem P a1 a2 _ h12 (by simp [maskPair]), h12]
          exact toFinset_mkMask_ne (ballesterN X) (q := a1.1) a1.2 (by simp [maskPair, a0, a1, a2, bA]) hEq
        have h1ne10 : (P.part a1).image Fin.val ≠ (bML X (maskPair a1.1 a0.1)).toFinset := by
          intro h10
          have hEq : (bML X (maskPair a1.1 a0.1)).toFinset = (bML X (maskPair a0.1 a2.1)).toFinset := by
            rw [← h02, hpartEqOfMem P a1 a0 _ h10 (by simp [maskPair]), h10]
          exact toFinset_mkMask_ne (ballesterN X) (q := a1.1) a1.2 (by simp [maskPair, a0, a1, a2, bA]) hEq
        obtain ⟨q, hq, hnot⟩ := hCore' ({a0, a1} : Finset (Fin (ballesterN X))) (Finset.insert_nonempty _ _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq; apply hnot; rcases hq with rfl | rfl
        · refine ⟨(bML X (maskPair a0.1 a1.1), 3),
            by rw [ballester_listing_a0 X φ hcX]; simp [a0, a1], (hpairImg a0 a1).symm,
            fun c' hc' hce' => ?_⟩
          rw [ballester_listing_a0 X φ hcX] at hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hce'.symm (hnone ⟨0, by omega⟩)
          · exact absurd hce'.symm (hnone ⟨1, by omega⟩)
          · exact absurd hce'.symm (hnone ⟨2, by omega⟩)
          · exact absurd hce'.symm h01
          · omega
          · omega
        · refine ⟨(bML X (maskPair a1.1 a0.1), 1), by rw [ballester_listing_a1 X φ hcX]; simp [a0, a1],
            by dsimp only; rw [hcomm]; exact (hpairImg a0 a1).symm, fun c' hc' hce' => ?_⟩
          rw [ballester_listing_a1 X φ hcX] at hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl
          · exact absurd hce'.symm h1ne12
          · exact absurd hce'.symm h1ne10
          · omega
      · have h2ne20 : (P.part a2).image Fin.val ≠ (bML X (maskPair a2.1 a0.1)).toFinset :=
          fun h20 => h02 (by rw [hpartEqOfMem P a2 a0 _ h20 (by simp [maskPair]), h20, hcomm])
        obtain ⟨q, hq, hnot⟩ := hCore' ({a2, a0} : Finset (Fin (ballesterN X))) (Finset.insert_nonempty _ _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq; apply hnot; rcases hq with rfl | rfl
        · exact prefers_of_rank0_ne (bML X (maskPair a2.1 a0.1), 0)
            (by rw [ballester_listing_a2 X φ hcX]; simp [a0, a2])
            (hpairImg a2 a0).symm rfl h2ne20 (hSWF.2 a2.1 a2.2)
        · refine ⟨(bML X (maskPair a0.1 a2.1), 4), by rw [ballester_listing_a0 X φ hcX]; simp [a0, a2],
            by dsimp only; rw [hcomm]; exact (hpairImg a2 a0).symm, fun c' hc' hce' => ?_⟩
          rw [ballester_listing_a0 X φ hcX] at hc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hce'.symm (hnone ⟨0, by omega⟩)
          · exact absurd hce'.symm (hnone ⟨1, by omega⟩)
          · exact absurd hce'.symm (hnone ⟨2, by omega⟩)
          · exact absurd hce'.symm h01
          · exact absurd hce'.symm h02
          · omega
  obtain ⟨r, hrEq⟩ := ha0Pair
  have hPuEq : (P.part ⟨bU X c r.1, by unfold bU ballesterN; omega⟩).image Fin.val =
      (bML X (maskPair (bU X c r.1) (bA X c 0))).toFinset := by
    rw [hpartEqOfMem P ⟨bA X c 0, by unfold bA ballesterN; omega⟩
      ⟨bU X c r.1, by unfold bU ballesterN; omega⟩ _ hrEq (by simp [maskPair]), hrEq]
  have hlitEq : qbf1Lit φ c r = clauseLit φ.matrix[c] r := by
    simp [qbf1Lit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcC]
  have hevalTrue : evalLit a (qbf1Lit φ c r) = true := by
    set l := qbf1Lit φ c r; by_cases hvm : l.varIdx < φ.blockLens 0
    · have hvX : l.varIdx < X := by omega
      have hgetA : a.getD l.varIdx false =
          decide ((P.part ⟨bTv l.varIdx, by unfold bTv ballesterN; omega⟩).image Fin.val =
            (bML X (inVarBool X φ l.varIdx true)).toFinset) := by
        simp [a, List.getD_eq_getElem?_getD, hvm, hvX]
      rw [evalLit, hgetA]; cases hpos : l.pos
      · have hneA : (P.part ⟨bTv l.varIdx, by unfold bTv ballesterN; omega⟩).image Fin.val ≠
            (bML X (inVarBool X φ l.varIdx true)).toFinset := fun hPA => by
          have hPeq := hpartEqOfMem P ⟨bTv l.varIdx, by unfold bTv ballesterN; omega⟩
            ⟨bU X c r.1, by unfold bU ballesterN; omega⟩ _ hPA
            ((inVar_iff_u X φ true hvX hcX r).mpr (by simp [litFalsifiedBy, hcC, hvm, hpos, l]))
          rw [hPeq, hPA] at hPuEq
          exact toFinset_mkMask_ne (ballesterN X) (q := bA X c 0) (by unfold bA ballesterN; omega)
            (by rw [inVar_not_u X φ true (fun c' _ r' hr' => by unfold bA bU; omega)]
                simp [bA, bTv, bFv, bDv, maskPair]; omega) hPuEq
        simp [hneA]
      · have hneB : (P.part ⟨bTv l.varIdx, by unfold bTv ballesterN; omega⟩).image Fin.val ≠
            (bML X (inVarBool X φ l.varIdx false)).toFinset := fun hPB => by
          have hPeq := hpartEqOfMem P ⟨bTv l.varIdx, by unfold bTv ballesterN; omega⟩
            ⟨bU X c r.1, by unfold bU ballesterN; omega⟩ _ hPB
            ((inVar_iff_u X φ false hvX hcX r).mpr (by simp [litFalsifiedBy, hcC, hvm, hpos, l]))
          rw [hPeq, hPB] at hPuEq
          exact toFinset_mkMask_ne (ballesterN X) (q := bA X c 0) (by unfold bA ballesterN; omega)
            (by rw [inVar_not_u X φ false (fun c' _ r' hr' => by unfold bA bU; omega)]
                simp [bA, bTv, bFv, maskPair]; omega) hPuEq
        simp [(hVarPart l.varIdx hvX).resolve_right hneB]
    · have hgetF : a.getD l.varIdx false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [a]; omega)]; rfl
      rw [evalLit, hgetF]; cases hpos : l.pos
      · rfl
      · exfalso
        have hPeq := hpartEqOfMem P ⟨bZ0 X, by unfold bZ0 ballesterN; omega⟩
          ⟨bU X c r.1, by unfold bU ballesterN; omega⟩ _ hConstPart
          ((inCconst_iff_u X φ hcX r).mpr (by simp [litFalsifiedConst, hcC, Nat.le_of_not_lt hvm, hpos, l]))
        rw [hPeq, hConstPart] at hPuEq
        exact toFinset_mkMask_ne (ballesterN X) (q := bA X c 0) (by unfold bA ballesterN; omega)
          (by rw [inCconst_not_u X φ (fun c' _ r' hr' => by unfold bA bU; omega)]
              simp [bA, bZ0, bZ1, maskPair]; omega) hPuEq
  rw [hlitEq] at hevalTrue; fin_cases r <;> simp [evalClause3, clauseLit] at hevalTrue ⊢ <;> simp [hevalTrue]
/-- Collision-free algebraic coalition tag used to build the core-stable partition in the forward
direction of Ballester (2004). -/
private inductive BTag where
  | varC : ℕ → Bool → BTag
  | dvSing : ℕ → BTag
  | cconst : BTag
  | clPair : ℕ → BTag
  | clSing : ℕ → Fin 3 → BTag
  | clA12 : ℕ → BTag
  deriving DecidableEq
/-- Forward direction of Ballester (2004): a satisfying 3-SAT assignment induces a core-stable
partition of `(ballesterTable X φ).toInstance`. -/
private theorem ballesterTable_coreFeasible_mpr (X : ℕ) (φ : QBFkInst 1)
    (hm : φ.blockLens 0 ≤ X) {a : Word} (haLen : a.length = φ.blockLens 0) (haSat : evalCNF3 a φ.matrix = true) :
    HedonicCoreFeasible (ballesterTable X φ).toInstance := by
  let inst := (ballesterTable X φ).toInstance; have hWF : WellFormed inst := (ballesterTable_strictWellFormed X φ hm).1
  have hImgMask : ∀ (f : ℕ → Bool), (listToFinsetFin (ballesterN X) (maskToList (ballesterN X)
        (mkMask (ballesterN X) f))).image Fin.val =
        (bML X f).toFinset :=
    fun f => image_val_listToFinsetFin fun q hq => (mem_maskToList_mkMask _ _ _).mp hq |>.1
  let varTrue : ℕ → Bool := fun v => if v < φ.blockLens 0 then a.getD v false else true
  let litFree : ℕ → Fin 3 → Bool := fun c r =>
    if c < φ.matrix.length then evalLit a (qbf1Lit φ c r) else true
  let pickR : ℕ → Fin 3 := fun c =>
    if litFree c ⟨0, by omega⟩ then ⟨0, by omega⟩
    else if litFree c ⟨1, by omega⟩ then ⟨1, by omega⟩ else ⟨2, by omega⟩
  have hpickFree : ∀ c < X, litFree c (pickR c) = true := by
    intro c _; by_cases hcC : c < φ.matrix.length
    · have hcl : evalClause3 a φ.matrix[c] = true := List.all_eq_true.mp haSat _ (List.getElem_mem hcC)
      have h0 : qbf1Lit φ c ⟨0, by omega⟩ = φ.matrix[c].l₁ := by
        simp [qbf1Lit, clauseLit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcC]
      have h1 : qbf1Lit φ c ⟨1, by omega⟩ = φ.matrix[c].l₂ := by
        simp [qbf1Lit, clauseLit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcC]
      have h2 : qbf1Lit φ c ⟨2, by omega⟩ = φ.matrix[c].l₃ := by
        simp [qbf1Lit, clauseLit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcC]
      simp only [evalClause3, Bool.or_eq_true] at hcl; dsimp only [pickR]; split_ifs with e0 e1
      · exact e0
      · exact e1
      · simp only [litFree, hcC, ↓reduceIte, h0, h1, h2] at e0 e1 ⊢; tauto
    · simp [pickR, litFree, hcC]
  have hpickMin : ∀ c < X, ∀ r : Fin 3, r.1 < (pickR c).1 → litFree c r = false := by
    intro c _ r hr; dsimp only [pickR] at hr; by_cases h0 : litFree c ⟨0, by omega⟩ = true
    · simp only [h0, ↓reduceIte] at hr; exact absurd hr (Nat.not_lt_zero _)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hr; by_cases h1 : litFree c ⟨1, by omega⟩ = true
      · simp only [h1, ↓reduceIte] at hr; rw [show r = ⟨0, by omega⟩ from Fin.ext (by dsimp only at hr ⊢; omega)]
        exact Bool.eq_false_iff.mpr h0
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hr; fin_cases r
        · exact Bool.eq_false_iff.mpr h0
        · exact Bool.eq_false_iff.mpr h1
        · simp at hr
  let tag : Fin (ballesterN X) → BTag := fun p =>
    if p.1 < 3 * X then
      let v := p.1 / 3
      match p.1 % 3 with
      | 0 | 1 => .varC v (varTrue v)
      | _ => if varTrue v then .varC v true else .dvSing v
    else if p.1 < 9 * X then
      let c := (p.1 - 3 * X) / 6; let k := (p.1 - 3 * X) % 6
      if hk : k < 3 then
        let r : Fin 3 := ⟨k, hk⟩
        if litFree c r then if r = pickR c then .clPair c else .clSing c r
        else let l := qbf1Lit φ c r
          if l.varIdx < φ.blockLens 0 then .varC l.varIdx (!l.pos) else .cconst
      else if k = 3 then .clPair c else .clA12 c
    else .cconst
  let P : CoalitionPartition (ballesterN X) := partitionOfFn tag
  have htag_tv : ∀ (v : ℕ) (hv : v < X), tag ⟨bTv v, by unfold bTv ballesterN; omega⟩ = .varC v (varTrue v) :=
    fun v hv => by simp [tag, show bTv v < 3 * X by unfold bTv; omega,
      show bTv v / 3 = v by unfold bTv; omega, show bTv v % 3 = 0 by unfold bTv; omega]
  have htag_fv : ∀ (v : ℕ) (hv : v < X), tag ⟨bFv v, by unfold bFv ballesterN; omega⟩ = .varC v (varTrue v) :=
    fun v hv => by simp [tag, show bFv v < 3 * X by unfold bFv; omega,
      show bFv v / 3 = v by unfold bFv; omega, show bFv v % 3 = 1 by unfold bFv; omega]
  have htag_dv : ∀ (v : ℕ) (hv : v < X), tag ⟨bDv v, by unfold bDv ballesterN; omega⟩ =
        if varTrue v then .varC v true else .dvSing v :=
    fun v hv => by simp [tag, show bDv v < 3 * X by unfold bDv; omega,
      show bDv v / 3 = v by unfold bDv; omega, show bDv v % 3 = 2 by unfold bDv; omega]
  have htag_u : ∀ (c : ℕ) (hc : c < X) (r : Fin 3), tag ⟨bU X c r.1, by unfold bU ballesterN; omega⟩ =
        if litFree c r then if r = pickR c then .clPair c else .clSing c r
        else let l := qbf1Lit φ c r
          if l.varIdx < φ.blockLens 0 then .varC l.varIdx (!l.pos) else .cconst :=
    fun c hc r => by simp [tag, show ¬ bU X c r.1 < 3 * X by unfold bU; omega,
      show bU X c r.1 < 9 * X by unfold bU; omega, show (bU X c r.1 - 3 * X) / 6 = c by unfold bU; omega,
      show (bU X c r.1 - 3 * X) % 6 = r.1 by unfold bU; omega, r.2]
  have htag_a0 : ∀ (c : ℕ) (hc : c < X), tag ⟨bA X c 0, by unfold bA ballesterN; omega⟩ = .clPair c :=
    fun c hc => by simp [tag, show ¬ bA X c 0 < 3 * X by unfold bA; omega, show bA X c 0 < 9 * X by unfold bA; omega,
      show (bA X c 0 - 3 * X) / 6 = c by unfold bA; omega, show (bA X c 0 - 3 * X) % 6 = 3 by unfold bA; omega]
  have htag_a1 : ∀ (c : ℕ) (hc : c < X), tag ⟨bA X c 1, by unfold bA ballesterN; omega⟩ = .clA12 c :=
    fun c hc => by simp [tag, show ¬ bA X c 1 < 3 * X by unfold bA; omega, show bA X c 1 < 9 * X by unfold bA; omega,
      show (bA X c 1 - 3 * X) / 6 = c by unfold bA; omega, show (bA X c 1 - 3 * X) % 6 = 4 by unfold bA; omega]
  have htag_a2 : ∀ (c : ℕ) (hc : c < X), tag ⟨bA X c 2, by unfold bA ballesterN; omega⟩ = .clA12 c :=
    fun c hc => by simp [tag, show ¬ bA X c 2 < 3 * X by unfold bA; omega, show bA X c 2 < 9 * X by unfold bA; omega,
      show (bA X c 2 - 3 * X) / 6 = c by unfold bA; omega, show (bA X c 2 - 3 * X) % 6 = 5 by unfold bA; omega]
  have htag_z0 : tag ⟨bZ0 X, by unfold bZ0 ballesterN; omega⟩ = .cconst := by
    simp [tag, show ¬ bZ0 X < 3 * X by unfold bZ0; omega, show ¬ bZ0 X < 9 * X by unfold bZ0; omega]
  have htag_z1 : tag ⟨bZ1 X, by unfold bZ1 ballesterN; omega⟩ = .cconst := by
    simp [tag, show ¬ bZ1 X < 3 * X by unfold bZ1; omega, show ¬ bZ1 X < 9 * X by unfold bZ1; omega]
  have htagPart : ∀ (p : Fin (ballesterN X)) (f : ℕ → Bool), (∀ q : Fin (ballesterN X), tag q = tag p ↔ f q.1 = true) →
      (P.part p).image Fin.val = (bML X f).toFinset := by
    intro p f hiff; ext w; simp only [Finset.mem_image, P, mem_part_partitionOfFn, mem_toFinset_mkMask]
    exact ⟨by rintro ⟨q, hq, rfl⟩; exact ⟨q.2, (hiff q).mp hq.symm⟩,
      by rintro ⟨hw, hf⟩; exact ⟨⟨w, hw⟩, ((hiff ⟨w, hw⟩).mpr hf).symm, rfl⟩⟩
  have hpart_var : ∀ v (hv : v < X), (P.part ⟨bTv v, by unfold bTv ballesterN; omega⟩).image Fin.val =
        (bML X (inVarBool X φ v (varTrue v))).toFinset := by
    intro v hv; apply htagPart; intro q; rw [htag_tv v hv]; rcases q with ⟨qv, hq⟩
    rcases ballester_cases X hq with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ |
      ⟨c, hc, r, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | rfl | rfl
    · rw [htag_tv v' hv', inVar_not_u X φ _ (fun c _ r hr => by dsimp only; unfold bTv bU; omega)]
      simp only [BTag.varC.injEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; unfold bTv bFv bDv
      exact ⟨by rintro ⟨rfl, _⟩; left; left; rfl,
        by rintro ((h | h) | ⟨_, h⟩) <;> (try omega); exact ⟨by omega, by congr 1; omega⟩⟩
    · rw [htag_fv v' hv', inVar_not_u X φ _ (fun c _ r hr => by dsimp only; unfold bFv bU; omega)]
      simp only [BTag.varC.injEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; unfold bTv bFv bDv
      exact ⟨by rintro ⟨rfl, _⟩; left; right; rfl,
        by rintro ((h | h) | ⟨_, h⟩) <;> (try omega); exact ⟨by omega, by congr 1; omega⟩⟩
    · rw [htag_dv v' hv', inVar_not_u X φ _ (fun c _ r hr => by dsimp only; unfold bDv bU; omega)]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; unfold bTv bFv bDv; constructor
      · intro h; cases hv't : varTrue v' <;> simp [hv't] at h
        obtain ⟨rfl, hvt⟩ := h; right; exact ⟨hvt, rfl⟩
      · rintro ((h | h) | ⟨hvt, h⟩) <;> (try omega)
        have hvEq : v' = v := (by omega); subst hvEq; simp [hvt]
    · rw [htag_u c hc r, inVar_iff_u X φ _ hv hc r]; constructor
      · intro ht; by_cases hfr : litFree c r = true
        · simp only [hfr, ↓reduceIte] at ht; split_ifs at ht
        · simp only [hfr, Bool.false_eq_true, ↓reduceIte] at ht
          have hcC : c < φ.matrix.length := by by_contra hge; simp [litFree, hge] at hfr
          by_cases hvm : (qbf1Lit φ c r).varIdx < φ.blockLens 0
          · simp only [hvm, ↓reduceIte, BTag.varC.injEq] at ht; obtain ⟨hvar, hpos⟩ := ht
            have hvm' : v < φ.blockLens 0 := hvar ▸ hvm
            have hpEq : (qbf1Lit φ c r).pos = !(varTrue v) := by
              cases hp : (qbf1Lit φ c r).pos <;> simp [hp] at hpos ⊢ <;> simp [← hpos]
            simp [litFalsifiedBy, hcC, hvm', hvar, hpEq]
          · simp only [hvm, ↓reduceIte] at ht; cases ht
      · intro hfb; simp only [litFalsifiedBy, Bool.and_eq_true, decide_eq_true_eq] at hfb
        obtain ⟨⟨⟨hcC, hvm⟩, hvar⟩, hpos⟩ := hfb
        have hgetA : a.getD v false = varTrue v := by simp [varTrue, hvm]
        have hfr : litFree c r = false := by
          simp only [litFree, hcC, ↓reduceIte, evalLit, hvar, hgetA, hpos]; cases varTrue v <;> rfl
        simp [hfr, hvar, hvm, hpos]
    · rw [htag_a0 c hc, inVar_not_u X φ _ (fun c' _ r hr => by dsimp only; unfold bA bU; omega)]
      simp only [reduceCtorEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
      unfold bA bTv bFv bDv; rintro ((h | h) | ⟨_, h⟩) <;> omega
    · rw [htag_a1 c hc, inVar_not_u X φ _ (fun c' _ r hr => by dsimp only; unfold bA bU; omega)]
      simp only [reduceCtorEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
      unfold bA bTv bFv bDv; rintro ((h | h) | ⟨_, h⟩) <;> omega
    · rw [htag_a2 c hc, inVar_not_u X φ _ (fun c' _ r hr => by dsimp only; unfold bA bU; omega)]
      simp only [reduceCtorEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
      unfold bA bTv bFv bDv; rintro ((h | h) | ⟨_, h⟩) <;> omega
    · rw [htag_z0, inVar_not_u X φ _ (fun c' _ r hr => by dsimp only; unfold bZ0 bU; omega)]
      simp only [reduceCtorEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
      unfold bZ0 bTv bFv bDv; rintro ((h | h) | ⟨_, h⟩) <;> omega
    · rw [htag_z1, inVar_not_u X φ _ (fun c' _ r hr => by dsimp only; unfold bZ1 bU; omega)]
      simp only [reduceCtorEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, false_iff]
      unfold bZ1 bTv bFv bDv; rintro ((h | h) | ⟨_, h⟩) <;> omega
  have hpart_Cconst : (P.part ⟨bZ0 X, by unfold bZ0 ballesterN; omega⟩).image Fin.val =
        (bML X (inCconstBool X φ)).toFinset := by
    apply htagPart; intro q; rw [htag_z0]; rcases q with ⟨qv, hq⟩
    rcases ballester_cases X hq with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ |
      ⟨c, hc, r, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | rfl | rfl
    · rw [htag_tv v' hv', inCconst_not_u X φ (fun c _ r hr => by dsimp only; unfold bTv bU; omega)]
      simp only [reduceCtorEq, decide_eq_true_eq, false_iff]; unfold bTv bZ0 bZ1; omega
    · rw [htag_fv v' hv', inCconst_not_u X φ (fun c _ r hr => by dsimp only; unfold bFv bU; omega)]
      simp only [reduceCtorEq, decide_eq_true_eq, false_iff]; unfold bFv bZ0 bZ1; omega
    · rw [htag_dv v' hv', inCconst_not_u X φ (fun c _ r hr => by dsimp only; unfold bDv bU; omega)]
      simp only [decide_eq_true_eq]; unfold bDv bZ0 bZ1; cases varTrue v' <;> simp <;> omega
    · rw [htag_u c hc r, inCconst_iff_u X φ hc r]; constructor
      · intro ht; by_cases hfr : litFree c r = true
        · simp only [hfr, ↓reduceIte] at ht; split_ifs at ht
        · simp only [hfr, Bool.false_eq_true, ↓reduceIte] at ht
          have hcC : c < φ.matrix.length := by by_contra hge; simp [litFree, hge] at hfr
          have hgeM : φ.blockLens 0 ≤ (qbf1Lit φ c r).varIdx := by
            by_contra hlt; push Not at hlt; simp only [hlt, ↓reduceIte] at ht; cases ht
          have hgetF : a.getD (qbf1Lit φ c r).varIdx false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          have hpos : (qbf1Lit φ c r).pos = true := by
            simp only [litFree, hcC, ↓reduceIte, evalLit, hgetF] at hfr
            cases hp : (qbf1Lit φ c r).pos <;> simp [hp] at hfr ⊢
          simp [litFalsifiedConst, hcC, hgeM, hpos]
      · intro hfc; simp only [litFalsifiedConst, Bool.and_eq_true, decide_eq_true_eq] at hfc
        obtain ⟨⟨hcC, hgeM⟩, hpos⟩ := hfc
        have hgetF : a.getD (qbf1Lit φ c r).varIdx false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        have hfr : litFree c r = false := by simp only [litFree, hcC, ↓reduceIte, evalLit]; rw [hgetF, hpos]; rfl
        simp [hfr, Nat.not_lt_of_ge hgeM]
    · rw [htag_a0 c hc, inCconst_not_u X φ (fun c' _ r hr => by dsimp only; unfold bA bU; omega)]
      simp only [reduceCtorEq, decide_eq_true_eq, false_iff]; unfold bA bZ0 bZ1; omega
    · rw [htag_a1 c hc, inCconst_not_u X φ (fun c' _ r hr => by dsimp only; unfold bA bU; omega)]
      simp only [reduceCtorEq, decide_eq_true_eq, false_iff]; unfold bA bZ0 bZ1; omega
    · rw [htag_a2 c hc, inCconst_not_u X φ (fun c' _ r hr => by dsimp only; unfold bA bU; omega)]
      simp only [reduceCtorEq, decide_eq_true_eq, false_iff]; unfold bA bZ0 bZ1; omega
    · rw [htag_z0]; simp [inCconstBool]
    · rw [htag_z1]; simp [inCconstBool]
  have hpart_a0 : ∀ c (hc : c < X), (P.part ⟨bA X c 0, by unfold bA ballesterN; omega⟩).image Fin.val =
        (bML X (maskPair (bU X c (pickR c).1) (bA X c 0))).toFinset := by
    intro c hc; apply htagPart; intro q; rw [htag_a0 c hc]; rcases q with ⟨qv, hq⟩
    rcases ballester_cases X hq with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ |
      ⟨c', hc', r, rfl⟩ | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | rfl
    · rw [htag_tv v' hv']; simp only [reduceCtorEq, maskPair, decide_eq_true_eq, false_iff]; unfold bTv bU bA; omega
    · rw [htag_fv v' hv']; simp only [reduceCtorEq, maskPair, decide_eq_true_eq, false_iff]; unfold bFv bU bA; omega
    · rw [htag_dv v' hv']; simp only [maskPair, decide_eq_true_eq]; unfold bDv bU bA
      cases varTrue v' <;> simp <;> omega
    · rw [htag_u c' hc' r]; simp only [maskPair, decide_eq_true_eq]; constructor
      · intro ht; by_cases hfr : litFree c' r = true
        · simp only [hfr, ↓reduceIte] at ht; by_cases hrp : r = pickR c'
          · simp only [hrp, ↓reduceIte, BTag.clPair.injEq] at ht; subst c'; left; rw [hrp]
          · simp only [hrp, ↓reduceIte] at ht; cases ht
        · simp only [hfr, Bool.false_eq_true, ↓reduceIte] at ht; split_ifs at ht
      · unfold bU bA; rintro (he | he)
        · have hcEq : c' = c := by omega
          rcases hcEq with rfl; have hrEq : r = pickR c' := Fin.ext (by omega); rw [hrEq, hpickFree c' hc']; simp
        · omega
    · rw [htag_a0 c' hc']; simp only [BTag.clPair.injEq, maskPair, decide_eq_true_eq]
      unfold bU bA; exact ⟨fun h => Or.inr (by omega), by rintro (h | h) <;> omega⟩
    · rw [htag_a1 c' hc']; simp only [reduceCtorEq, maskPair, decide_eq_true_eq, false_iff]; unfold bU bA; omega
    · rw [htag_a2 c' hc']; simp only [reduceCtorEq, maskPair, decide_eq_true_eq, false_iff]; unfold bU bA; omega
    · rw [htag_z0]; simp only [reduceCtorEq, maskPair, decide_eq_true_eq, false_iff]; unfold bZ0 bU bA; omega
    · rw [htag_z1]; simp only [reduceCtorEq, maskPair, decide_eq_true_eq, false_iff]; unfold bZ1 bU bA; omega
  have hpart_a1 : ∀ c (hc : c < X), (P.part ⟨bA X c 1, by unfold bA ballesterN; omega⟩).image Fin.val =
        (bML X (maskPair (bA X c 1) (bA X c 2))).toFinset := by
    intro c hc; apply htagPart; intro q; rw [htag_a1 c hc]; rcases q with ⟨qv, hq⟩
    rcases ballester_cases X hq with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ |
      ⟨c', hc', r, rfl⟩ | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | rfl
    · rw [htag_tv v' hv']; simp only [reduceCtorEq, maskPair, decide_eq_true_eq, false_iff]; unfold bTv bA; omega
    · rw [htag_fv v' hv']; simp only [reduceCtorEq, maskPair, decide_eq_true_eq, false_iff]; unfold bFv bA; omega
    · rw [htag_dv v' hv']; simp only [maskPair, decide_eq_true_eq]; unfold bDv bA; cases varTrue v' <;> simp <;> omega
    · rw [htag_u c' hc' r]; simp only [maskPair, decide_eq_true_eq]; constructor
      · intro ht; split_ifs at ht
      · unfold bU bA; rintro (h | h) <;> omega
    · rw [htag_a0 c' hc']; simp only [reduceCtorEq, maskPair, decide_eq_true_eq, false_iff]; unfold bA; omega
    · rw [htag_a1 c' hc']; simp only [BTag.clA12.injEq, maskPair, decide_eq_true_eq]
      unfold bA; exact ⟨fun h => Or.inl (by omega), by rintro (h | h) <;> omega⟩
    · rw [htag_a2 c' hc']; simp only [BTag.clA12.injEq, maskPair, decide_eq_true_eq]
      unfold bA; exact ⟨fun h => Or.inr (by omega), by rintro (h | h) <;> omega⟩
    · rw [htag_z0]; simp only [reduceCtorEq, maskPair, decide_eq_true_eq, false_iff]; unfold bZ0 bA; omega
    · rw [htag_z1]; simp only [reduceCtorEq, maskPair, decide_eq_true_eq, false_iff]; unfold bZ1 bA; omega
  have hpart_fv : ∀ v (hv : v < X), P.part ⟨bFv v, by unfold bFv ballesterN; omega⟩ =
        P.part ⟨bTv v, by unfold bTv ballesterN; omega⟩ := fun v hv => by
    rw [part_eq_iff_mem_part]; simp [P, htag_tv v hv, htag_fv v hv]
  refine ⟨P, (isCoreStableInst_iff_listed_only hWF P).mpr ?_⟩
  have hnotPrefSing : ∀ (p : Fin (ballesterN X)) (c : List ℕ × ℕ), c ∈ listing inst p.1 → c.1.toFinset = {p.1} →
      (∃ cP ∈ listing inst p.1, cP.1.toFinset = (P.part p).image Fin.val) →
      ¬ Prefers inst p (listToFinsetFin (ballesterN X) c.1) (P.part p) := by
    intro p c hc hsing ⟨cP, hcP, heP⟩; obtain ⟨cMax, hcMax, hMaxSing, hMaxLe⟩ := (hWF.2 p.1 p.2).2.2
    have hcEq : c = cMax := by
      have hnd := (hWF.2 p.1 p.2).2.1; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcMax; rw [List.nodup_iff_injective_getElem] at hnd
      have hij : i = j := congrArg Fin.val (@hnd ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
        (by simpa using hsing.trans hMaxSing.symm))
      subst hij; rfl
    subst hcEq
    exact not_prefers_of_rank_le hWF c cP hc hcP
      (image_val_listToFinsetFin ((hWF.2 p.1 p.2).1 c hc).2).symm heP (hMaxLe cP hcP)
  have hrefuse_var : ∀ v (hv : v < X) (isA : Bool), ∃ q : Fin (ballesterN X), q.1 ∈ bML X (inVarBool X φ v isA) ∧
        ¬ Prefers inst q (listToFinsetFin (ballesterN X) (bML X (inVarBool X φ v isA))) (P.part q) := by
    intro v hv isA; cases hvt : varTrue v
    · exact ⟨⟨bFv v, by unfold bFv ballesterN; omega⟩,
        (mem_maskToList_mkMask _ _ _).mpr ⟨by unfold bFv ballesterN; omega, by simp [inVarBool]⟩, not_prefers_of_rank0
          (bML X (inVarBool X φ v false), 0)
          (by rw [ballester_listing_fv X φ hv]; simp)
          (by change _ = (P.part ⟨bFv v, by unfold bFv ballesterN; omega⟩).image Fin.val
              rw [hpart_fv v hv, hpart_var v hv, hvt]) rfl⟩
    · exact ⟨⟨bTv v, by unfold bTv ballesterN; omega⟩,
        (mem_maskToList_mkMask _ _ _).mpr ⟨by unfold bTv ballesterN; omega, by simp [inVarBool]⟩, not_prefers_of_rank0
          (bML X (inVarBool X φ v true), 0)
          (by rw [ballester_listing_tv X φ hv]; simp)
          (by change _ = (P.part ⟨bTv v, by unfold bTv ballesterN; omega⟩).image Fin.val; rw [hpart_var v hv, hvt]) rfl⟩
  have hrefuse_Cconst : ∃ q : Fin (ballesterN X), q.1 ∈ bML X (inCconstBool X φ) ∧
        ¬ Prefers inst q (listToFinsetFin (ballesterN X) (bML X (inCconstBool X φ))) (P.part q) :=
    ⟨⟨bZ0 X, by unfold bZ0 ballesterN; omega⟩,
      (mem_maskToList_mkMask _ _ _).mpr ⟨by unfold bZ0 ballesterN; omega, by simp [inCconstBool]⟩, not_prefers_of_rank0
        (bML X (inCconstBool X φ), 0)
        (by rw [ballester_listing_z X φ (Or.inl rfl)]; simp) hpart_Cconst.symm rfl⟩
  have hrefuse_uPair : ∀ c (hc : c < X) (r : Fin 3), ∃ q : Fin (ballesterN X),
        q.1 ∈ bML X (maskPair (bU X c r.1) (bA X c 0)) ∧
        ¬ Prefers inst q (listToFinsetFin (ballesterN X) (bML X (maskPair (bU X c r.1) (bA X c 0))))
          (P.part q) := by
    intro c hc r; by_cases hge : (pickR c).1 ≤ r.1
    · refine ⟨⟨bA X c 0, by unfold bA ballesterN; omega⟩,
        (mem_maskToList_mkMask _ _ _).mpr ⟨by unfold bA ballesterN; omega, by simp [maskPair]⟩, ?_⟩
      exact not_prefers_of_rank_le hWF (bML X (maskPair (bU X c r.1) (bA X c 0)), r.1)
        (bML X (maskPair (bU X c (pickR c).1) (bA X c 0)), (pickR c).1)
        (by fin_cases r <;> (rw [ballester_listing_a0 X φ hc]; simp))
        (by generalize pickR c = r0; fin_cases r0 <;> (rw [ballester_listing_a0 X φ hc]; simp))
        (hImgMask _).symm (hpart_a0 c hc).symm hge
    · have hfrF : litFree c r = false := hpickMin c hc r (by omega)
      have hcC : c < φ.matrix.length := by by_contra hnc; simp [litFree, hnc] at hfrF
      refine ⟨⟨bU X c r.1, by unfold bU ballesterN; omega⟩,
        (mem_maskToList_mkMask _ _ _).mpr ⟨by unfold bU ballesterN; omega, by simp [maskPair]⟩, ?_⟩
      set l := qbf1Lit φ c r; by_cases hvm : l.varIdx < φ.blockLens 0
      · have hvX : l.varIdx < X := by omega
        have hcap : isLitCaptured φ c r = true := by simp [isLitCaptured, hcC, hvm, l]
        have hvtEq : varTrue l.varIdx = !l.pos := by
          simp only [litFree, hcC, ↓reduceIte, evalLit] at hfrF; simp only [varTrue, hvm, ↓reduceIte]
          cases hg : a.getD l.varIdx false <;> cases hp : l.pos <;>
            (rw [hg, hp] at hfrF; simp at hfrF ⊢)
        have hPu : P.part ⟨bU X c r.1, by unfold bU ballesterN; omega⟩ =
            P.part ⟨bTv l.varIdx, by unfold bTv ballesterN; omega⟩ := by
          rw [part_eq_iff_mem_part]; simp [P, htag_u c hc r, htag_tv l.varIdx hvX, hfrF, hvm, hvtEq, l]
        have hcapEq : inCapBool X φ c r = inVarBool X φ l.varIdx (!l.pos) := by funext w; simp [inCapBool, hvm, l]
        exact not_prefers_of_rank0 (bML X (inCapBool X φ c r), 0) (by rw [ballester_listing_u X φ hc r]; simp [hcap])
          (by change _ = (P.part ⟨bU X c r.1, by unfold bU ballesterN; omega⟩).image Fin.val
              rw [hPu, hpart_var l.varIdx hvX, hvtEq, hcapEq]) rfl
      · have hgetF : a.getD l.varIdx false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        have hpos : l.pos = true := by
          simp only [litFree, hcC, ↓reduceIte, evalLit] at hfrF; rw [hgetF] at hfrF; cases hp : l.pos
          · rw [hp] at hfrF; simp at hfrF
          · rfl
        have hcap : isLitCaptured φ c r = true := by simp [isLitCaptured, hcC, hpos, l]
        have hPu : P.part ⟨bU X c r.1, by unfold bU ballesterN; omega⟩ =
            P.part ⟨bZ0 X, by unfold bZ0 ballesterN; omega⟩ := by
          rw [part_eq_iff_mem_part]; simp [P, htag_u c hc r, htag_z0, hfrF, hvm, l]
        have hcapEq : inCapBool X φ c r = inCconstBool X φ := by funext w; simp [inCapBool, hvm, l]
        exact not_prefers_of_rank0 (bML X (inCapBool X φ c r), 0) (by rw [ballester_listing_u X φ hc r]; simp [hcap])
          (by change _ = (P.part ⟨bU X c r.1, by unfold bU ballesterN; omega⟩).image Fin.val
              rw [hPu, hpart_Cconst, hcapEq]) rfl
  have hselfListed : ∀ p : Fin (ballesterN X), ∃ cP ∈ listing inst p.1, cP.1.toFinset = (P.part p).image Fin.val := by
    rintro ⟨pv, hp⟩
    rcases ballester_cases X hp with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ |
      ⟨c, hc, r, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | rfl | rfl
    · cases hvt : varTrue v
      · exact ⟨(bML X (inVarBool X φ v false), 1),
          by rw [ballester_listing_tv X φ hv]; simp, by dsimp only; rw [hpart_var v hv, hvt]⟩
      · exact ⟨(bML X (inVarBool X φ v true), 0),
          by rw [ballester_listing_tv X φ hv]; simp, by dsimp only; rw [hpart_var v hv, hvt]⟩
    · cases hvt : varTrue v
      · exact ⟨(bML X (inVarBool X φ v false), 0), by rw [ballester_listing_fv X φ hv]; simp,
          by dsimp only; rw [hpart_fv v hv, hpart_var v hv, hvt]⟩
      · exact ⟨(bML X (inVarBool X φ v true), 1), by rw [ballester_listing_fv X φ hv]; simp,
          by dsimp only; rw [hpart_fv v hv, hpart_var v hv, hvt]⟩
    · cases hvt : varTrue v
      · refine ⟨(bML X (maskSing (bDv v)), 1), by rw [ballester_listing_dv X φ hv]; simp,
          (htagPart ⟨bDv v, hp⟩ (maskSing (bDv v)) fun q => ?_).symm⟩
        simp only [htag_dv v hv, hvt, Bool.false_eq_true, ↓reduceIte]; rcases q with ⟨qv, hq⟩
        rcases ballester_cases X hq with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ |
          ⟨c', hc', r', rfl⟩ | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | rfl
        · rw [htag_tv v' hv']; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]; unfold bTv bDv; omega
        · rw [htag_fv v' hv']; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]; unfold bFv bDv; omega
        · rw [htag_dv v' hv']; simp only [maskSing, decide_eq_true_eq]; unfold bDv; constructor
          · intro h; cases hv't : varTrue v' <;> simp [hv't] at h; omega
          · intro h; have hvEq : v' = v := by omega
            subst hvEq; simp [hvt]
        · rw [htag_u c' hc' r']; simp only [maskSing, decide_eq_true_eq]; constructor
          · intro h; split_ifs at h
          · intro h; unfold bU bDv at h; omega
        · rw [htag_a0 c' hc']; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]; unfold bA bDv; omega
        · rw [htag_a1 c' hc']; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]; unfold bA bDv; omega
        · rw [htag_a2 c' hc']; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]; unfold bA bDv; omega
        · rw [htag_z0]; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]; unfold bZ0 bDv; omega
        · rw [htag_z1]; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]; unfold bZ1 bDv; omega
      · have hPd : P.part ⟨bDv v, hp⟩ = P.part ⟨bTv v, by unfold bTv ballesterN; omega⟩ := by
          rw [part_eq_iff_mem_part]; simp [P, htag_tv v hv, htag_dv v hv, hvt]
        exact ⟨(bML X (inVarBool X φ v true), 0),
          by rw [ballester_listing_dv X φ hv]; simp, by dsimp only; rw [hPd, hpart_var v hv, hvt]⟩
    · by_cases hfr : litFree c r = true
      · by_cases hrp : r = pickR c
        · have hPu : P.part ⟨bU X c r.1, hp⟩ = P.part ⟨bA X c 0, by unfold bA ballesterN; omega⟩ := by
            rw [part_eq_iff_mem_part]; simp only [P, mem_part_partitionOfFn]
            rw [htag_u c hc r, htag_a0 c hc, hfr]; simp [hrp]
          rw [hPu, hpart_a0 c hc, ← hrp]; by_cases hcap : isLitCaptured φ c r = true
          · exact ⟨(bML X (maskPair (bU X c r.1) (bA X c 0)), 1),
              by rw [ballester_listing_u X φ hc r]; simp [hcap], rfl⟩
          · exact ⟨(bML X (maskPair (bU X c r.1) (bA X c 0)), 0),
              by rw [ballester_listing_u X φ hc r]; simp [Bool.eq_false_iff.mpr hcap], rfl⟩
        · have hsingP : (P.part ⟨bU X c r.1, hp⟩).image Fin.val = (bML X (maskSing (bU X c r.1))).toFinset := by
            apply htagPart; intro q; simp only [htag_u c hc r, hfr, ↓reduceIte, hrp]; rcases q with ⟨qv, hq⟩
            rcases ballester_cases X hq with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ |
              ⟨c', hc', r', rfl⟩ | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | rfl
            · rw [htag_tv v' hv']; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]
              unfold bTv bU; omega
            · rw [htag_fv v' hv']; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]
              unfold bFv bU; omega
            · rw [htag_dv v' hv']; simp only [maskSing, decide_eq_true_eq]; unfold bDv bU
              cases varTrue v' <;> simp <;> omega
            · rw [htag_u c' hc' r']; simp only [maskSing, decide_eq_true_eq]; constructor
              · intro h; by_cases hfr' : litFree c' r' = true
                · simp only [hfr', ↓reduceIte] at h; by_cases hrp' : r' = pickR c'
                  · simp only [hrp', ↓reduceIte] at h; cases h
                  · simp only [hrp', ↓reduceIte, BTag.clSing.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
                · simp only [hfr', Bool.false_eq_true, ↓reduceIte] at h; split_ifs at h
              · unfold bU; intro he; have hcEq : c' = c := by omega
                subst hcEq; have hrEq : r' = r := Fin.ext (by omega); subst hrEq; simp [hfr, hrp]
            · rw [htag_a0 c' hc']; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]
              unfold bA bU; omega
            · rw [htag_a1 c' hc']; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]
              unfold bA bU; omega
            · rw [htag_a2 c' hc']; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]
              unfold bA bU; omega
            · rw [htag_z0]; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]; unfold bZ0 bU; omega
            · rw [htag_z1]; simp only [reduceCtorEq, maskSing, decide_eq_true_eq, false_iff]; unfold bZ1 bU; omega
          by_cases hcap : isLitCaptured φ c r = true
          · exact ⟨(bML X (maskSing (bU X c r.1)), 2), by rw [ballester_listing_u X φ hc r]; simp [hcap], hsingP.symm⟩
          · exact ⟨(bML X (maskSing (bU X c r.1)), 1),
              by rw [ballester_listing_u X φ hc r]; simp [Bool.eq_false_iff.mpr hcap], hsingP.symm⟩
      · have hfrF : litFree c r = false := Bool.eq_false_iff.mpr hfr
        have hcC : c < φ.matrix.length := by by_contra hnc; simp [litFree, hnc] at hfrF
        set l := qbf1Lit φ c r; by_cases hvm : l.varIdx < φ.blockLens 0
        · have hvX : l.varIdx < X := by omega
          have hcap : isLitCaptured φ c r = true := by simp [isLitCaptured, hcC, hvm, l]
          have hvtEq : varTrue l.varIdx = !l.pos := by
            simp only [litFree, hcC, ↓reduceIte, evalLit] at hfrF; simp only [varTrue, hvm, ↓reduceIte]
            cases hg : a.getD l.varIdx false <;> cases hp' : l.pos <;>
              (rw [hg, hp'] at hfrF; simp at hfrF ⊢)
          have hPu : P.part ⟨bU X c r.1, hp⟩ = P.part ⟨bTv l.varIdx, by unfold bTv ballesterN; omega⟩ := by
            rw [part_eq_iff_mem_part]; simp [P, htag_u c hc r, htag_tv l.varIdx hvX, hfrF, hvm, hvtEq, l]
          have hcapEq : inCapBool X φ c r = inVarBool X φ l.varIdx (!l.pos) := by funext w; simp [inCapBool, hvm, l]
          exact ⟨(bML X (inCapBool X φ c r), 0), by rw [ballester_listing_u X φ hc r]; simp [hcap],
            by rw [hPu, hpart_var l.varIdx hvX, hvtEq, hcapEq]⟩
        · have hgetF : a.getD l.varIdx false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          have hpos : l.pos = true := by
            simp only [litFree, hcC, ↓reduceIte, evalLit] at hfrF; rw [hgetF] at hfrF; cases hp' : l.pos
            · rw [hp'] at hfrF; simp at hfrF
            · rfl
          have hcap : isLitCaptured φ c r = true := by simp [isLitCaptured, hcC, hpos, l]
          have hPu : P.part ⟨bU X c r.1, hp⟩ = P.part ⟨bZ0 X, by unfold bZ0 ballesterN; omega⟩ := by
            rw [part_eq_iff_mem_part]; simp [P, htag_u c hc r, htag_z0, hfrF, hvm, l]
          have hcapEq : inCapBool X φ c r = inCconstBool X φ := by funext w; simp [inCapBool, hvm, l]
          exact ⟨(bML X (inCapBool X φ c r), 0), by rw [ballester_listing_u X φ hc r]; simp [hcap],
            by rw [hPu, hpart_Cconst, hcapEq]⟩
    · rw [hpart_a0 c hc]; generalize pickR c = r0; fin_cases r0
      · exact ⟨(bML X (maskPair (bU X c 0) (bA X c 0)), 0), by rw [ballester_listing_a0 X φ hc]; simp, rfl⟩
      · exact ⟨(bML X (maskPair (bU X c 1) (bA X c 0)), 1), by rw [ballester_listing_a0 X φ hc]; simp, rfl⟩
      · exact ⟨(bML X (maskPair (bU X c 2) (bA X c 0)), 2), by rw [ballester_listing_a0 X φ hc]; simp, rfl⟩
    · exact ⟨(bML X (maskPair (bA X c 1) (bA X c 2)), 0),
        by rw [ballester_listing_a1 X φ hc]; simp, (hpart_a1 c hc).symm⟩
    · have hPa2 : P.part ⟨bA X c 2, hp⟩ = P.part ⟨bA X c 1, by unfold bA ballesterN; omega⟩ := by
        rw [part_eq_iff_mem_part]; simp [P, htag_a1 c hc, htag_a2 c hc]
      have hcomm : maskPair (bA X c 2) (bA X c 1) = maskPair (bA X c 1) (bA X c 2) := by
        funext w; simp [maskPair, or_comm]
      exact ⟨(bML X (maskPair (bA X c 2) (bA X c 1)), 1), by rw [ballester_listing_a2 X φ hc]; simp,
        by dsimp only; rw [hPa2, hpart_a1 c hc, hcomm]⟩
    · exact ⟨(bML X (inCconstBool X φ), 0), by rw [ballester_listing_z X φ (Or.inl rfl)]; simp, hpart_Cconst.symm⟩
    · have hPz : P.part ⟨bZ1 X, hp⟩ = P.part ⟨bZ0 X, by unfold bZ0 ballesterN; omega⟩ := by
        rw [part_eq_iff_mem_part]; simp [P, htag_z0, htag_z1]
      exact ⟨(bML X (inCconstBool X φ), 0),
        by rw [ballester_listing_z X φ (Or.inr rfl)]; simp, by dsimp only; rw [hPz, hpart_Cconst]⟩
  have hRefSing : ∀ (p : ℕ) (hp : p < ballesterN X) (rk : ℕ), (bML X (maskSing p), rk) ∈ listing inst p →
      ∃ q : Fin (ballesterN X), q.1 ∈ bML X (maskSing p) ∧ ¬ Prefers inst q (listToFinsetFin (ballesterN X)
          (bML X (maskSing p))) (P.part q) :=
    fun p hp rk hmem => ⟨⟨p, hp⟩, (mem_maskToList_mkMask _ _ _).mpr ⟨hp, by simp [maskSing]⟩,
      hnotPrefSing ⟨p, hp⟩ _ hmem (toFinset_mkMask_sing hp) (hselfListed ⟨p, hp⟩)⟩
  have hRefA1 : ∀ c (hc : c < X) (f : ℕ → Bool), f (bA X c 1) = true → ∃ q : Fin (ballesterN X), q.1 ∈ bML X f ∧
        ¬ Prefers inst q (listToFinsetFin (ballesterN X) (bML X f)) (P.part q) :=
    fun c hc f hf => ⟨⟨bA X c 1, by unfold bA ballesterN; omega⟩,
      (mem_maskToList_mkMask _ _ _).mpr ⟨by unfold bA ballesterN; omega, hf⟩,
      not_prefers_of_rank0 (bML X (maskPair (bA X c 1) (bA X c 2)), 0)
        (by rw [ballester_listing_a1 X φ hc]; simp) (hpart_a1 c hc).symm rfl⟩
  suffices hall : ∀ (p : Fin (ballesterN X)), ∀ cl ∈ listing inst p.1, ∃ q : Fin (ballesterN X), q.1 ∈ cl.1 ∧
        ¬ Prefers inst q (listToFinsetFin (ballesterN X) cl.1) (P.part q) from hall
  rintro ⟨pv, hp⟩ cl hcl
  rcases ballester_cases X hp with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ |
    ⟨c, hc, r, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | rfl | rfl
  · rw [ballester_listing_tv X φ hv] at hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl
    · exact hrefuse_var v hv true
    · exact hrefuse_var v hv false
    · exact hRefSing _ hp 2 (by rw [ballester_listing_tv X φ hv]; simp)
  · rw [ballester_listing_fv X φ hv] at hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl
    · exact hrefuse_var v hv false
    · exact hrefuse_var v hv true
    · exact hRefSing _ hp 2 (by rw [ballester_listing_fv X φ hv]; simp)
  · rw [ballester_listing_dv X φ hv] at hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact hrefuse_var v hv true
    · exact hRefSing _ hp 1 (by rw [ballester_listing_dv X φ hv]; simp)
  · rw [ballester_listing_u X φ hc r] at hcl; by_cases hcap : isLitCaptured φ c r = true
    · simp only [hcap, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcl; rcases hcl with rfl | rfl | rfl
      · unfold inCapBool; by_cases hvm : (qbf1Lit φ c r).varIdx < φ.blockLens 0
        · simp only [hvm, ↓reduceIte]; exact hrefuse_var _ (by omega) _
        · simp only [hvm, ↓reduceIte]; exact hrefuse_Cconst
      · exact hrefuse_uPair c hc r
      · exact hRefSing _ hp 2 (by rw [ballester_listing_u X φ hc r]; simp [hcap])
    · simp only [Bool.eq_false_iff.mpr hcap, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl
      · exact hrefuse_uPair c hc r
      · exact hRefSing _ hp 1 (by rw [ballester_listing_u X φ hc r]; simp [Bool.eq_false_iff.mpr hcap])
  · rw [ballester_listing_a0 X φ hc] at hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hrefuse_uPair c hc ⟨0, by omega⟩
    · exact hrefuse_uPair c hc ⟨1, by omega⟩
    · exact hrefuse_uPair c hc ⟨2, by omega⟩
    · exact hRefA1 c hc _ (by simp [maskPair])
    · refine ⟨⟨bA X c 0, hp⟩, (mem_maskToList_mkMask _ _ _).mpr ⟨hp, by simp [maskPair]⟩, ?_⟩
      exact not_prefers_of_rank_le hWF (bML X (maskPair (bA X c 0) (bA X c 2)), 4)
        (bML X (maskPair (bU X c (pickR c).1) (bA X c 0)), (pickR c).1)
        (by rw [ballester_listing_a0 X φ hc]; simp)
        (by generalize pickR c = r0; fin_cases r0 <;> (rw [ballester_listing_a0 X φ hc]; simp))
        (hImgMask _).symm (hpart_a0 c hc).symm (Nat.le_of_lt (Nat.lt_trans (pickR c).2 (by omega)))
    · exact hRefSing _ hp 5 (by rw [ballester_listing_a0 X φ hc]; simp)
  · rw [ballester_listing_a1 X φ hc] at hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl
    · exact hRefA1 c hc _ (by simp [maskPair])
    · exact hRefA1 c hc _ (by simp [maskPair])
    · exact hRefSing _ hp 2 (by rw [ballester_listing_a1 X φ hc]; simp)
  · rw [ballester_listing_a2 X φ hc] at hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl
    · refine ⟨⟨bA X c 0, by unfold bA ballesterN; omega⟩,
        (mem_maskToList_mkMask _ _ _).mpr ⟨by unfold bA ballesterN; omega, by simp [maskPair]⟩, ?_⟩
      have hcomm : maskPair (bA X c 2) (bA X c 0) = maskPair (bA X c 0) (bA X c 2) := by
        funext w; simp [maskPair, or_comm]
      exact not_prefers_of_rank_le hWF (bML X (maskPair (bA X c 0) (bA X c 2)), 4)
        (bML X (maskPair (bU X c (pickR c).1) (bA X c 0)), (pickR c).1)
        (by rw [ballester_listing_a0 X φ hc]; simp)
        (by generalize pickR c = r0; fin_cases r0 <;> (rw [ballester_listing_a0 X φ hc]; simp))
        (by rw [hcomm]; exact (hImgMask _).symm) (hpart_a0 c hc).symm
        (Nat.le_of_lt (Nat.lt_trans (pickR c).2 (by omega)))
    · exact hRefA1 c hc _ (by simp [maskPair])
    · exact hRefSing _ hp 2 (by rw [ballester_listing_a2 X φ hc]; simp)
  · rw [ballester_listing_z X φ (Or.inl rfl)] at hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact hrefuse_Cconst
    · exact hRefSing _ hp 1 (by rw [ballester_listing_z X φ (Or.inl rfl)]; simp)
  · rw [ballester_listing_z X φ (Or.inr rfl)] at hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact hrefuse_Cconst
    · exact hRefSing _ hp 1 (by rw [ballester_listing_z X φ (Or.inr rfl)]; simp)
/-- **Exact Ballester (2004) Core-Stability Equivalence (`ballesterTable_coreFeasible_iff`):** for every `φ :
QBFkInst 1` with `φ.blockLens 0 ≤ X` and `φ.matrix.length ≤ X`, the strict-preference hedonic game `(ballesterTable
X φ).toInstance` admits a core-stable partition if and only if `evalQBFk 1 φ = true`. -/
theorem ballesterTable_coreFeasible_iff (X : ℕ) (φ : QBFkInst 1) (hm : φ.blockLens 0 ≤ X) (hC : φ.matrix.length ≤ X) :
    HedonicCoreFeasible (ballesterTable X φ).toInstance ↔ evalQBFk 1 φ = true := by
  rw [evalQBFk, evalQBFBlocksBool_eq_true_iff]
  simp only [evalQBFBlocksProp, List.nil_append, qbfkMatrixEval, ↓reduceIte]
  exact ⟨ballesterTable_coreFeasible_mp X φ hm hC,
    fun ⟨_, haLen, haSat⟩ => ballesterTable_coreFeasible_mpr X φ hm haLen haSat⟩

/-! ### 4.3 Concrete `WordProg` Transducer & Ballester (2004) `NP`-Completeness -/
private theorem eq_replicate_of_all_true {w : Word} (h : w.all (· == true) = true) :
    w = List.replicate w.length true := by
  apply List.ext_getElem (by simp); intro i hi _; have := List.all_eq_true.mp h w[i] (List.getElem_mem hi)
  simp only [beq_iff_eq] at this; simp [this]
private theorem getD_replicate_true (k a : ℕ) : (List.replicate k true).getD a false = decide (a < k) := by
  rw [List.getD_eq_getElem?_getD]; by_cases h : a < k
  · simp [h]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [h]
private theorem decodeLit_of_drop (W off : ℕ) (w : Word) (h : off + (W + 1) ≤ w.length) :
    decodeLit W ((w.drop off).take (W + 1)) = ⟨bitsToNat ((w.drop (off + 1)).take W), w.getD off false⟩ := by
  have hlt : off < w.length := by omega
  have hdrop : w.drop off = w[off] :: w.drop (off + 1) := List.drop_eq_getElem_cons hlt
  rw [hdrop, List.take_succ_cons, decodeLit, List.take_take, Nat.min_self,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
private theorem decodeMatrix_getD_lit (W : ℕ) : ∀ (C c : ℕ) (bodyW : Word),
    c < C → bodyW.length = C * (3 * (W + 1)) → ∀ r : Fin 3,
      clauseLit ((decodeMatrix W C bodyW).getD c ⟨⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩⟩) r =
        ⟨bitsToNat ((bodyW.drop (c * (3 * (W + 1)) + r.1 * (W + 1) + 1)).take W),
         bodyW.getD (c * (3 * (W + 1)) + r.1 * (W + 1)) false⟩
  | 0, _, _, hc, _, _ => by omega
  | C + 1, 0, bodyW, _, hlen, r => by
    simp only [decodeMatrix, List.getD_cons_zero, decodeClause3, Nat.zero_mul, Nat.zero_add]
    have hge : 3 * (W + 1) ≤ bodyW.length := by
      have h1 : 1 * (3 * (W + 1)) ≤ (C + 1) * (3 * (W + 1)) := Nat.mul_le_mul_right _ (by omega); omega
    fin_cases r
    · simp only [clauseLit, Nat.zero_mul, Nat.zero_add, List.take_take,
        Nat.min_eq_left (show W + 1 ≤ 3 * (W + 1) by omega)]
      simpa using decodeLit_of_drop W 0 bodyW (by omega)
    · simp only [clauseLit, Nat.one_mul, List.drop_take, List.take_take,
        show min (W + 1) (3 * (W + 1) - (W + 1)) = W + 1 by omega]
      exact decodeLit_of_drop W (W + 1) bodyW (by omega)
    · simp only [clauseLit, List.drop_take, List.take_take,
        show min (W + 1) (3 * (W + 1) - 2 * (W + 1)) = W + 1 by omega]
      exact decodeLit_of_drop W (2 * (W + 1)) bodyW (by omega)
  | C + 1, c + 1, bodyW, hc, hlen, r => by
    simp only [decodeMatrix, List.getD_cons_succ]
    have hdl : (bodyW.drop (3 * (W + 1))).length = C * (3 * (W + 1)) := by
      rw [List.length_drop, hlen, Nat.add_mul, Nat.one_mul]; omega
    have ih := decodeMatrix_getD_lit W C c (bodyW.drop (3 * (W + 1))) (by omega) hdl r
    rw [ih, List.drop_drop, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    have hoff : 3 * (W + 1) + (c * (3 * (W + 1)) + r.1 * (W + 1)) =
        (c + 1) * (3 * (W + 1)) + r.1 * (W + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hoff1 : 3 * (W + 1) + (c * (3 * (W + 1)) + r.1 * (W + 1) + 1) =
        (c + 1) * (3 * (W + 1)) + r.1 * (W + 1) + 1 := by omega
    rw [hoff, hoff1]
private theorem decodeMatrix_length (W : ℕ) : ∀ (C : ℕ) (bodyW : Word), (decodeMatrix W C bodyW).length = C
  | 0, _ => rfl
  | C + 1, bodyW => by simp [decodeMatrix, decodeMatrix_length W C]
private theorem decodeQBFk1_structure {x : Word} {φ : QBFkInst 1} (hdec : decodeQBFk 1 x = some φ) :
    fstWord (fstWord (fstWord x)) = List.replicate (φ.blockLens 0) true ∧
    sndWord (fstWord x) = List.replicate φ.litWidth true ∧ fstWord (sndWord x) = List.replicate φ.matrix.length true ∧
    φ.blockLens 0 ≤ x.length ∧ φ.matrix.length ≤ x.length ∧ φ.litWidth ≤ x.length ∧
    (sndWord (sndWord x)).length = φ.matrix.length * (3 * (φ.litWidth + 1)) ∧
    φ.matrix = decodeMatrix φ.litWidth φ.matrix.length (sndWord (sndWord x)) := by
  unfold decodeQBFk at hdec; cases hu : unpairWord x with
  | none => simp [hu] at hdec
  | some p0 =>
    rcases p0 with ⟨hdr, bodyPair⟩; simp only [hu] at hdec; cases hu1 : unpairWord hdr with
    | none => simp [hu1] at hdec
    | some p1 =>
      rcases p1 with ⟨blocksW, wU⟩; simp only [hu1] at hdec; cases hu2 : unpairWord bodyPair with
      | none => simp [hu2] at hdec
      | some p2 =>
        rcases p2 with ⟨cU, bodyW⟩; simp only [hu2] at hdec; split_ifs at hdec with hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; obtain ⟨⟨hwAll, hcAll⟩, hblen⟩ := hcond
        simp only [decodeBlockLens] at hdec; cases hu3 : unpairWord blocksW with
        | none => simp [hu3] at hdec
        | some p3 =>
          rcases p3 with ⟨mU, rest⟩; simp only [hu3] at hdec; split_ifs at hdec with hmAll; cases rest with
          | cons _ _ => simp [decodeBlockLens] at hdec
          | nil =>
            simp only [decodeBlockLens, Option.some.injEq] at hdec; subst hdec
            have h1 := congrArg List.length (unpairWord_sound hu)
            have h2 := congrArg List.length (unpairWord_sound hu1)
            have h3 := congrArg List.length (unpairWord_sound hu2)
            have h4 := congrArg List.length (unpairWord_sound hu3)
            simp only [pairWord_length, List.length_nil] at h1 h2 h3 h4
            have hmlen : (decodeMatrix wU.length cU.length bodyW).length = cU.length :=
              decodeMatrix_length wU.length cU.length bodyW
            simp only [fstWord, sndWord, hu, hu1, hu2, hu3, Fin.cases_zero, hmlen]
            exact ⟨eq_replicate_of_all_true hmAll, eq_replicate_of_all_true hwAll,
              eq_replicate_of_all_true hcAll, by omega, by omega, by omega, hblen, trivial⟩
private theorem evalB_validQBFk1Prog (x : Word) :
    evalB (validQBFkHeaderProg 1 .id) x [] = (decodeQBFk 1 x).isSome := by
  simp only [validQBFkHeaderProg, validBlocksProg, evalB, evalB_allTrueProg_eq, evalW, evalW_cons,
    List.length_replicate, List.length_cons, List.length_nil]
  unfold decodeQBFk; cases hu : unpairWord x with
  | none => simp [fstWord, sndWord, hu]
  | some p0 =>
    rcases p0 with ⟨hdr, bodyPair⟩; simp only [fstWord, sndWord, hu, Option.isSome_some, Bool.true_and]
    cases hu1 : unpairWord hdr with
    | none => simp
    | some p1 =>
      rcases p1 with ⟨blocksW, wU⟩; cases hu2 : unpairWord bodyPair with
      | none => simp
      | some p2 =>
        rcases p2 with ⟨cU, bodyW⟩; simp only [Option.isSome_some, Bool.true_and]
        have h3 : (0 + 1 + 1 + 1 : ℕ) = 3 := rfl; rw [h3]
        have heq : (decide (bodyW.length ≤ cU.length * (3 * (wU.length + 1))) &&
            decide (cU.length * (3 * (wU.length + 1)) ≤ bodyW.length)) =
            decide (bodyW.length = cU.length * (3 * (wU.length + 1))) := by
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [Bool.and_assoc, Bool.and_assoc, Bool.and_assoc, ← Bool.and_assoc (decide _), heq]
        cases hw : wU.all (· == true) <;> cases hc : cU.all (· == true) <;>
          cases hl : decide (bodyW.length = cU.length * (3 * (wU.length + 1)))
        all_goals simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, Option.isSome_none]
        simp only [decodeBlockLens]; cases hu3 : unpairWord blocksW with
        | none => simp
        | some p3 =>
          rcases p3 with ⟨mU, rest⟩; simp only [Option.isSome_some, Bool.true_and]
          cases hm : mU.all (· == true) <;> cases rest <;> simp [decodeBlockLens]
/-- `PolyNatExpr` for `ballesterN |x| = 9 * |x| + 2`. -/
def bNExpr : PolyNatExpr := .add (.mul (.const 9) .inputLen) (.const 2)
/-- `PolyNatExpr` for `slotBitWidth (ballesterN |x|) 3 = 9 * |x| + 6`. -/
def bSlotWExpr : PolyNatExpr := .add bNExpr (.const 4)
/-- `PolyNatExpr` for `3 * |x|`. -/
def b3XExpr : PolyNatExpr := .mul (.const 3) .inputLen
/-- `PolyNatExpr` for `9 * |x|`. -/
def b9XExpr : PolyNatExpr := .mul (.const 9) .inputLen
/-- `PolyNatExpr` for `bU |x| c r`. -/
def bUExpr (cE : PolyNatExpr) (r : ℕ) : PolyNatExpr := .add (.add b3XExpr (.mul (.const 6) cE)) (.const r)
/-- `PolyNatExpr` for `bA |x| c k`. -/
def bAExpr (cE : PolyNatExpr) (k : ℕ) : PolyNatExpr :=
  .add (.add (.add b3XExpr (.mul (.const 6) cE)) (.const 3)) (.const k)
/-- `WordProg` for unary `m = φ.blockLens 0` in a `QBF_1` word. -/
def qbf1MProg : WordProg := .fst (.fst (.fst .id))
/-- `WordProg` for unary `W_φ = φ.litWidth` in a `QBF_1` word. -/
def qbf1WProg : WordProg := .snd (.fst .id)
/-- `WordProg` for unary `C = φ.matrix.length` in a `QBF_1` word. -/
def qbf1CProg : WordProg := .fst (.snd .id)
/-- `WordProg` for the clause-matrix body word in a `QBF_1` word. -/
def qbf1BodyProg : WordProg := .snd (.snd .id)
/-- `WordProg` whose length is the bit offset `c * (3 * (W_φ + 1)) + r * (W_φ + 1)` of literal `(c, r)`. -/
def qbf1LitOffProg (cE : PolyNatExpr) (r : ℕ) : WordProg := let litW := .cons true qbf1WProg
  .append (.mulUnary (.unaryExpr cE) (.mulUnary (.const [true, true, true]) litW))
    (.mulUnary (.const (List.replicate r true)) litW)
/-- `BoolProg` reading the polarity bit `(qbf1Lit φ c r).pos`. -/
def qbf1LitPosP (cE : PolyNatExpr) (r : ℕ) : BoolProg := .bitAt qbf1BodyProg (qbf1LitOffProg cE r)
/-- `WordProg` extracting the `W_φ`-bit `varIdx` word of `(qbf1Lit φ c r)`. -/
def qbf1LitVarW (cE : PolyNatExpr) (r : ℕ) : WordProg :=
  .slice qbf1BodyProg (.cons true (qbf1LitOffProg cE r)) qbf1WProg
/-- `BoolProg` checking `(qbf1Lit φ c r).varIdx < φ.blockLens 0` via `bitAtBin` into unary `m`. -/
def qbf1LitVarLtMP (cE : PolyNatExpr) (r : ℕ) : BoolProg := .bitAtBin qbf1MProg (qbf1LitVarW cE r)
/-- `BoolProg` checking `(qbf1Lit φ c r).varIdx = v` via `a < v + 1 ∧ ¬ (a < v)`. -/
def qbf1LitVarEqP (cE : PolyNatExpr) (r : ℕ) (vE : PolyNatExpr) : BoolProg :=
  .and (.bitAtBin (.unaryExpr (.add vE (.const 1))) (qbf1LitVarW cE r))
    (.not (.bitAtBin (.unaryExpr vE) (qbf1LitVarW cE r)))
/-- `BoolProg` implementing `litFalsifiedBy φ v isA c r`. -/
def litFalsByP (vE cE : PolyNatExpr) (isA : Bool) (r : ℕ) : BoolProg :=
  .and (.and (.and (ltLenP (.unaryExpr cE) qbf1CProg) (ltLenP (.unaryExpr vE) qbf1MProg)) (qbf1LitVarEqP cE r vE))
    (if isA then .not (qbf1LitPosP cE r) else qbf1LitPosP cE r)
/-- `BoolProg` implementing `litFalsifiedConst φ c r`. -/
def litFalsConstP (cE : PolyNatExpr) (r : ℕ) : BoolProg :=
  .and (.and (ltLenP (.unaryExpr cE) qbf1CProg) (.not (qbf1LitVarLtMP cE r)))
    (qbf1LitPosP cE r)
/-- `BoolProg` implementing `inVarBool X φ v isA q`. -/
def inVarBitP (vE qE : PolyNatExpr) (isA : Bool) : BoolProg :=
  let base := .natCmp (.or (.or (.eq qE (.mul (.const 3) vE)) (.eq qE (.add (.mul (.const 3) vE) (.const 1))))
    (.and (.const isA) (.eq qE (.add (.mul (.const 3) vE) (.const 2)))))
  let vS := vE.shift 1; let qS := qE.shift 1; let c0 := PolyNatExpr.loopVar 0
  let uCheck := fun r => .and (.natCmp (.eq qS (bUExpr c0 r))) (litFalsByP vS c0 isA r)
  .or base (.existsIdx .inputLen (.or (.or (uCheck 0) (uCheck 1)) (uCheck 2)))
/-- `BoolProg` implementing `inCconstBool X φ q`. -/
def inCconstBitP (qE : PolyNatExpr) : BoolProg :=
  let base := .natCmp (.or (.eq qE b9XExpr) (.eq qE (.add b9XExpr (.const 1))))
  let qS := qE.shift 1; let c0 := PolyNatExpr.loopVar 0
  let uCheck := fun r => .and (.natCmp (.eq qS (bUExpr c0 r))) (litFalsConstP c0 r)
  .or base (.existsIdx .inputLen (.or (.or (uCheck 0) (uCheck 1)) (uCheck 2)))
/-- `BoolProg` implementing `isLitCaptured φ c r`. -/
def isLitCapP (cE : PolyNatExpr) (r : ℕ) : BoolProg :=
  .and (ltLenP (.unaryExpr cE) qbf1CProg) (.or (qbf1LitVarLtMP cE r) (qbf1LitPosP cE r))
/-- `BoolProg` conditional `if c then t else f`. -/
def iteB (c t f : BoolProg) : BoolProg := .or (.and c t) (.and (.not c) f)
/-- `BoolProg` implementing `inCapBool X φ c r q` (at `env = [q, p]`). -/
def inCapBitP (cE : PolyNatExpr) (r : ℕ) : BoolProg := let cS := cE.shift 1; iteB (qbf1LitVarLtMP cE r)
    (.existsIdx .inputLen (.and (qbf1LitVarEqP cS r (.loopVar 0))
      (iteB (qbf1LitPosP cS r) (inVarBitP (.loopVar 0) (.loopVar 1) false)
        (inVarBitP (.loopVar 0) (.loopVar 1) true))))
    (inCconstBitP (.loopVar 0))
/-- `WordProg` emitting a `ballesterN |x|`-bit mask from a `BoolProg` `bitP` (binding `q = loopVar 0`). -/
def mkMaskProg (bitP : BoolProg) : WordProg :=
  .flatMapFixed bNExpr (.const 1) (.ite bitP (.const [true]) (.const [false]))
/-- `WordProg` emitting `encodeIRSlot (mkIRSlot (ballesterN |x|) 3 act bitP r)`. -/
def mkSlotProg (act : Bool) (bitP : BoolProg) (r : ℕ) : WordProg :=
  .append (.const [act]) (.append (mkMaskProg bitP) (.const (natToBits 3 r)))
/-- `WordProg` emitting an inactive padding slot. -/
def offSlotProg : WordProg := mkSlotProg false (.const false) 0
/-- `WordProg` concatenating 6 player slots. -/
def slots6Prog (s0 s1 s2 s3 s4 s5 : WordProg) : WordProg :=
  .append s0 (.append s1 (.append s2 (.append s3 (.append s4 s5))))
/-- `BoolProg` for singleton bitmask `{aE}` (at `q = loopVar 0`). -/
def maskSingP (aE : PolyNatExpr) : BoolProg := .natCmp (.eq (.loopVar 0) aE)
/-- `BoolProg` for pair bitmask `{aE, bE}` (at `q = loopVar 0`). -/
def maskPairP (aE bE : PolyNatExpr) : BoolProg := .natCmp (.or (.eq (.loopVar 0) aE) (.eq (.loopVar 0) bE))
/-- `WordProg` emitting the 6 encoded slots for player `p = loopVar 0` in `ballesterTable |x| φ`. -/
def ballesterPlayerSlotsProg : WordProg := let p0 := PolyNatExpr.loopVar 0; let p1 := PolyNatExpr.loopVar 1
  let v1 := PolyNatExpr.div p1 (.const 3); let c0 := PolyNatExpr.div (.sub p0 b3XExpr) (.const 6)
  let k0 := PolyNatExpr.mod (.sub p0 b3XExpr) (.const 6); let c1 := PolyNatExpr.div (.sub p1 b3XExpr) (.const 6)
  let uSlots := fun r => .ite (isLitCapP c0 r)
      (slots6Prog (mkSlotProg true (inCapBitP c1 r) 0) (mkSlotProg true (maskPairP p1 (bAExpr c1 0)) 1)
        (mkSlotProg true (maskSingP p1) 2) offSlotProg offSlotProg offSlotProg)
      (slots6Prog (mkSlotProg true (maskPairP p1 (bAExpr c1 0)) 0)
        (mkSlotProg true (maskSingP p1) 1) offSlotProg offSlotProg offSlotProg offSlotProg)
  .ite (.natCmp (.lt p0 b3XExpr))
    (.ite (.natCmp (.eq (.mod p0 (.const 3)) (.const 0)))
      (slots6Prog (mkSlotProg true (inVarBitP v1 (.loopVar 0) true) 0)
        (mkSlotProg true (inVarBitP v1 (.loopVar 0) false) 1)
        (mkSlotProg true (maskSingP p1) 2) offSlotProg offSlotProg offSlotProg)
      (.ite (.natCmp (.eq (.mod p0 (.const 3)) (.const 1)))
        (slots6Prog (mkSlotProg true (inVarBitP v1 (.loopVar 0) false) 0)
          (mkSlotProg true (inVarBitP v1 (.loopVar 0) true) 1)
          (mkSlotProg true (maskSingP p1) 2) offSlotProg offSlotProg offSlotProg)
        (slots6Prog (mkSlotProg true (inVarBitP v1 (.loopVar 0) true) 0)
          (mkSlotProg true (maskSingP p1) 1) offSlotProg offSlotProg offSlotProg offSlotProg)))
    (.ite (.natCmp (.lt p0 b9XExpr)) (.ite (.natCmp (.eq k0 (.const 0))) (uSlots 0)
        (.ite (.natCmp (.eq k0 (.const 1))) (uSlots 1) (.ite (.natCmp (.eq k0 (.const 2))) (uSlots 2)
            (.ite (.natCmp (.eq k0 (.const 3))) (slots6Prog (mkSlotProg true (maskPairP (bUExpr c1 0) p1) 0)
                (mkSlotProg true (maskPairP (bUExpr c1 1) p1) 1)
                (mkSlotProg true (maskPairP (bUExpr c1 2) p1) 2)
                (mkSlotProg true (maskPairP p1 (bAExpr c1 1)) 3)
                (mkSlotProg true (maskPairP p1 (bAExpr c1 2)) 4)
                (mkSlotProg true (maskSingP p1) 5))
              (.ite (.natCmp (.eq k0 (.const 4))) (slots6Prog (mkSlotProg true (maskPairP p1 (bAExpr c1 2)) 0)
                  (mkSlotProg true (maskPairP p1 (bAExpr c1 0)) 1)
                  (mkSlotProg true (maskSingP p1) 2) offSlotProg offSlotProg offSlotProg)
                (slots6Prog (mkSlotProg true (maskPairP p1 (bAExpr c1 0)) 0)
                  (mkSlotProg true (maskPairP p1 (bAExpr c1 1)) 1)
                  (mkSlotProg true (maskSingP p1) 2) offSlotProg offSlotProg offSlotProg))))))
      (slots6Prog (mkSlotProg true (inCconstBitP (.loopVar 0)) 0)
        (mkSlotProg true (maskSingP p1) 1) offSlotProg offSlotProg offSlotProg offSlotProg))
/-- **Ballester (2004) Polynomial-Time `WordProg` Transducer (`ballesterReduceProg`):**
compiles every valid `QBF_1` (`3-SAT`) word `x` to `encodeHedonicTable (ballesterTable |x| φ)`
and every malformed word to `emptyCore3Word`. -/
def ballesterReduceProg : WordProg := .ite (validQBFkHeaderProg 1 .id)
    (.pair (.pair (.unaryExpr bNExpr) (.pair (.const (List.replicate 6 true)) (.const (List.replicate 3 true))))
      (.flatMapFixed bNExpr (.mul (.const 6) bSlotWExpr) ballesterPlayerSlotsProg))
    (.const emptyCore3Word)
private theorem evalW_mkMaskProg (bitP : BoolProg) (x : Word) (env : List ℕ) :
    evalW (mkMaskProg bitP) x env = mkMask (ballesterN x.length) (fun q => evalB bitP x (q :: env)) := by
  simp only [mkMaskProg, evalW, bNExpr, PolyNatExpr.eval, ballesterN, mkMask]
  induction (List.range (9 * x.length + 2)) with
  | nil => rfl
  | cons q qs ih => simp only [List.flatMap_cons, List.map_cons, ih]; cases evalB bitP x (q :: env) <;> rfl
private theorem evalW_mkSlotProg (act : Bool) (bitP : BoolProg) (r : ℕ) (x : Word) (env : List ℕ)
    (f : ℕ → Bool) (hf : ∀ q, evalB bitP x (q :: env) = f q) :
    evalW (mkSlotProg act bitP r) x env = encodeIRSlot (mkIRSlot (ballesterN x.length) 3 act f r) := by
  simp only [mkSlotProg, evalW, evalW_mkMaskProg, encodeIRSlot, mkIRSlot]
  have hfn : (fun q => evalB bitP x (q :: env)) = f := funext hf; rw [hfn]; simp
private theorem evalW_slots6Prog (p0 p1 p2 p3 p4 p5 : WordProg) (x : Word) (env : List ℕ) (s0 s1 s2 s3 s4 s5 : IRSlot)
    (h0 : evalW p0 x env = encodeIRSlot s0) (h1 : evalW p1 x env = encodeIRSlot s1)
    (h2 : evalW p2 x env = encodeIRSlot s2) (h3 : evalW p3 x env = encodeIRSlot s3)
    (h4 : evalW p4 x env = encodeIRSlot s4) (h5 : evalW p5 x env = encodeIRSlot s5) :
    evalW (slots6Prog p0 p1 p2 p3 p4 p5) x env = [s0, s1, s2, s3, s4, s5].flatMap encodeIRSlot := by
  simp [slots6Prog, evalW, h0, h1, h2, h3, h4, h5]
private theorem evalB_or_iff (p q : BoolProg) (z : Word) (env : List ℕ) :
    evalB (.or p q) z env = true ↔ evalB p z env = true ∨ evalB q z env = true := by
  simp only [BoolProg.or, evalB]; cases evalB p z env <;> cases evalB q z env <;> simp
private theorem evalB_iteB (c t f : BoolProg) (x : Word) (env : List ℕ) :
    evalB (iteB c t f) x env = if evalB c x env then evalB t x env else evalB f x env := by
  unfold iteB BoolProg.or; simp only [evalB]
  cases evalB c x env <;> cases evalB t x env <;> cases evalB f x env <;> rfl
private theorem evalB_maskPairP (aE bE : PolyNatExpr) (x : Word) (q p : ℕ) : evalB (maskPairP aE bE) x [q, p] =
      maskPair (aE.eval x.length [q, p]) (bE.eval x.length [q, p]) q := by
  rw [Bool.eq_iff_iff]; simp [maskPairP, maskPair, evalB, PolyNatBool.eval, PolyNatExpr.eval]
/-- Exact bit-for-bit correctness of `ballesterReduceProg` on every binary word `x`. -/
theorem evalW_ballesterReduceProg (x : Word) : evalW ballesterReduceProg x [] = match decodeQBFk 1 x with
      | none => emptyCore3Word
      | some φ => encodeHedonicTable (ballesterTable x.length φ) := by
  simp only [ballesterReduceProg, evalW, evalB_validQBFk1Prog]; cases hdec : decodeQBFk 1 x with
  | none => simp
  | some φ =>
    simp only [Option.isSome_some, ↓reduceIte]
    obtain ⟨hmU, hwU, hcU, hmLe, hCLe, _, hblen, hmat⟩ := decodeQBFk1_structure hdec
    have hM : ∀ env, evalW qbf1MProg x env = List.replicate (φ.blockLens 0) true := fun _ => hmU
    have hW : ∀ env, evalW qbf1WProg x env = List.replicate φ.litWidth true := fun _ => hwU
    have hC : ∀ env, evalW qbf1CProg x env = List.replicate φ.matrix.length true := fun _ => hcU
    have hOffLen : ∀ cE (r : ℕ) env, (evalW (qbf1LitOffProg cE r) x env).length =
          cE.eval x.length env * (3 * (φ.litWidth + 1)) + r * (φ.litWidth + 1) := by
      intro cE r env
      simp only [qbf1LitOffProg, evalW, evalW_cons, hW, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil]
    have hLitPos : ∀ cE (r : Fin 3) env, cE.eval x.length env < φ.matrix.length →
        evalB (qbf1LitPosP cE r.1) x env = (qbf1Lit φ (cE.eval x.length env) r).pos := by
      intro cE r env hc
      have hl := decodeMatrix_getD_lit φ.litWidth φ.matrix.length (cE.eval x.length env)
        (sndWord (sndWord x)) hc hblen r
      rw [← hmat] at hl; change qbf1Lit φ (cE.eval x.length env) r = _ at hl
      rw [hl]; simp only [qbf1LitPosP, BoolProg.bitAt, evalB, evalW, hOffLen, qbf1BodyProg]
      set off := cE.eval x.length env * (3 * (φ.litWidth + 1)) + r.1 * (φ.litWidth + 1)
      have hlt : off < (sndWord (sndWord x)).length := by
        rw [hblen]
        have h1 : (cE.eval x.length env + 1) * (3 * (φ.litWidth + 1)) ≤
            φ.matrix.length * (3 * (φ.litWidth + 1)) := Nat.mul_le_mul_right _ (by omega)
        have h2 : r.1 * (φ.litWidth + 1) + (φ.litWidth + 1) ≤ 3 * (φ.litWidth + 1) := by
          have := Nat.mul_le_mul_right (φ.litWidth + 1) (show r.1 + 1 ≤ 3 by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      simp only [List.length_cons, List.length_nil, Nat.zero_add,
        List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.take_zero,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      cases (sndWord (sndWord x))[off] <;> rfl
    have hLitVar : ∀ cE (r : Fin 3) env, cE.eval x.length env < φ.matrix.length →
        bitsToNat (evalW (qbf1LitVarW cE r.1) x env) = (qbf1Lit φ (cE.eval x.length env) r).varIdx := by
      intro cE r env hc
      have hl := decodeMatrix_getD_lit φ.litWidth φ.matrix.length (cE.eval x.length env)
        (sndWord (sndWord x)) hc hblen r
      rw [← hmat] at hl; change qbf1Lit φ (cE.eval x.length env) r = _ at hl
      rw [hl]; simp only [qbf1LitVarW, evalW, evalW_cons, hW, List.length_cons, List.length_replicate,
        hOffLen, qbf1BodyProg]
    have hLitLtM : ∀ cE (r : Fin 3) env, cE.eval x.length env < φ.matrix.length →
        evalB (qbf1LitVarLtMP cE r.1) x env = decide ((qbf1Lit φ (cE.eval x.length env) r).varIdx < φ.blockLens 0) := by
      intro cE r env hc; simp only [qbf1LitVarLtMP, evalB, hM, hLitVar cE r env hc, getD_replicate_true]
    have hLitEq : ∀ cE (r : Fin 3) vE env, cE.eval x.length env < φ.matrix.length →
        evalB (qbf1LitVarEqP cE r.1 vE) x env =
          decide ((qbf1Lit φ (cE.eval x.length env) r).varIdx = vE.eval x.length env) := by
      intro cE r vE env hc
      simp only [qbf1LitVarEqP, evalB, evalW, PolyNatExpr.eval, hLitVar cE r env hc, getD_replicate_true]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]; omega
    have hFalsBy : ∀ vE cE isA (r : Fin 3) env, evalB (litFalsByP vE cE isA r.1) x env =
          litFalsifiedBy φ (vE.eval x.length env) isA (cE.eval x.length env) r := by
      intro vE cE isA r env; by_cases hc : cE.eval x.length env < φ.matrix.length
      · cases isA <;> simp only [litFalsByP, litFalsifiedBy, ↓reduceIte, Bool.false_eq_true,
          evalB, evalB_ltLenP, evalW, hC, hM, List.length_replicate, hc, decide_true, Bool.true_and,
          hLitEq cE r vE env hc, hLitPos cE r env hc] <;>
          cases (qbf1Lit φ (cE.eval x.length env) r).pos <;> simp
      · simp [litFalsByP, litFalsifiedBy, evalB, evalB_ltLenP, evalW, hC, hc]
    have hFalsConst : ∀ cE (r : Fin 3) env,
        evalB (litFalsConstP cE r.1) x env = litFalsifiedConst φ (cE.eval x.length env) r := by
      intro cE r env
      simp only [litFalsConstP, litFalsifiedConst, evalB, evalB_ltLenP, evalW, hC, List.length_replicate]
      by_cases hc : cE.eval x.length env < φ.matrix.length
      · simp only [hc, decide_true, Bool.true_and, hLitLtM cE r env hc, hLitPos cE r env hc]
        by_cases hm : (qbf1Lit φ (cE.eval x.length env) r).varIdx < φ.blockLens 0
        · simp [hm, Nat.not_le_of_lt hm]
        · simp [hm, Nat.le_of_not_lt hm]
      · simp [hc]
    have hInVar : ∀ vE qE isA env,
        evalB (inVarBitP vE qE isA) x env = inVarBool x.length φ (vE.eval x.length env) isA (qE.eval x.length env) := by
      intro vE qE isA env; rw [Bool.eq_iff_iff]; unfold inVarBitP inVarBool
      have hf0 : ∀ c, evalB (litFalsByP (vE.shift 1) (.loopVar 0) isA 0) x (c :: env) =
          litFalsifiedBy φ (vE.eval x.length env) isA c ⟨0, by omega⟩ := fun c => by
        simpa [PolyNatExpr.eval] using hFalsBy (vE.shift 1) (.loopVar 0) isA ⟨0, by omega⟩ (c :: env)
      have hf1 : ∀ c, evalB (litFalsByP (vE.shift 1) (.loopVar 0) isA 1) x (c :: env) =
          litFalsifiedBy φ (vE.eval x.length env) isA c ⟨1, by omega⟩ := fun c => by
        simpa [PolyNatExpr.eval] using hFalsBy (vE.shift 1) (.loopVar 0) isA ⟨1, by omega⟩ (c :: env)
      have hf2 : ∀ c, evalB (litFalsByP (vE.shift 1) (.loopVar 0) isA 2) x (c :: env) =
          litFalsifiedBy φ (vE.eval x.length env) isA c ⟨2, by omega⟩ := fun c => by
        simpa [PolyNatExpr.eval] using hFalsBy (vE.shift 1) (.loopVar 0) isA ⟨2, by omega⟩ (c :: env)
      simp only [evalB_or_iff, evalB_and_iff, evalB_existsIdx_iff, evalB_natCmp_iff,
        PolyNatBool.eval, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
      simp only [PolyNatExpr.eval, PolyNatExpr.eval_shift_one, bUExpr, b3XExpr, hf0, hf1, hf2, List.getD_cons_zero]
      unfold bTv bFv bDv bU; rfl
    have hInCconst : ∀ qE env, evalB (inCconstBitP qE) x env = inCconstBool x.length φ (qE.eval x.length env) := by
      intro qE env; rw [Bool.eq_iff_iff]; unfold inCconstBitP inCconstBool
      have hf0 : ∀ c, evalB (litFalsConstP (.loopVar 0) 0) x (c :: env) =
          litFalsifiedConst φ c ⟨0, by omega⟩ := fun c => by
        simpa [PolyNatExpr.eval] using hFalsConst (.loopVar 0) ⟨0, by omega⟩ (c :: env)
      have hf1 : ∀ c, evalB (litFalsConstP (.loopVar 0) 1) x (c :: env) =
          litFalsifiedConst φ c ⟨1, by omega⟩ := fun c => by
        simpa [PolyNatExpr.eval] using hFalsConst (.loopVar 0) ⟨1, by omega⟩ (c :: env)
      have hf2 : ∀ c, evalB (litFalsConstP (.loopVar 0) 2) x (c :: env) =
          litFalsifiedConst φ c ⟨2, by omega⟩ := fun c => by
        simpa [PolyNatExpr.eval] using hFalsConst (.loopVar 0) ⟨2, by omega⟩ (c :: env)
      simp only [evalB_or_iff, evalB_and_iff, evalB_existsIdx_iff, evalB_natCmp_iff,
        PolyNatBool.eval, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
      simp only [PolyNatExpr.eval, PolyNatExpr.eval_shift_one, bUExpr, b3XExpr, b9XExpr,
        hf0, hf1, hf2, List.getD_cons_zero]
      unfold bZ0 bZ1 bU; rfl
    have hIsCap : ∀ cE (r : Fin 3) env, evalB (isLitCapP cE r.1) x env = isLitCaptured φ (cE.eval x.length env) r := by
      intro cE r env
      simp only [isLitCapP, isLitCaptured, evalB, evalB_ltLenP, evalW, hC, List.length_replicate, BoolProg.or]
      by_cases hc : cE.eval x.length env < φ.matrix.length
      · simp only [hc, decide_true, Bool.true_and, hLitLtM cE r env hc, hLitPos cE r env hc]
        cases decide ((qbf1Lit φ (cE.eval x.length env) r).varIdx < φ.blockLens 0) <;>
          cases (qbf1Lit φ (cE.eval x.length env) r).pos <;> rfl
      · simp [hc]
    have hInCap : ∀ cE (r : Fin 3) q p, cE.eval x.length [q, p] < φ.matrix.length →
        evalB (inCapBitP cE r.1) x [q, p] = inCapBool x.length φ (cE.eval x.length [q, p]) r q := by
      intro cE r q p hc; unfold inCapBitP inCapBool; rw [evalB_iteB, hLitLtM cE r [q, p] hc]
      by_cases hm : (qbf1Lit φ (cE.eval x.length [q, p]) r).varIdx < φ.blockLens 0
      · simp only [hm, decide_true, ↓reduceIte]; rw [Bool.eq_iff_iff, evalB_existsIdx_iff]
        have hltX : (qbf1Lit φ (cE.eval x.length [q, p]) r).varIdx < x.length := (by omega); constructor
        · rintro ⟨v, _, hv⟩
          rw [evalB_and_iff, hLitEq (cE.shift 1) r (.loopVar 0) (v :: [q, p]) (by simpa using hc),
            PolyNatExpr.eval_shift_one, evalB_iteB,
            hLitPos (cE.shift 1) r (v :: [q, p]) (by simpa using hc), PolyNatExpr.eval_shift_one,
            hInVar (.loopVar 0) (.loopVar 1) false, hInVar (.loopVar 0) (.loopVar 1) true] at hv
          simp only [PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq] at hv
          obtain ⟨hveq, hbody⟩ := hv; rw [← hveq] at hbody
          cases hp : (qbf1Lit φ (cE.eval x.length [q, p]) r).pos <;> simpa [hp] using hbody
        · intro hval; refine ⟨(qbf1Lit φ (cE.eval x.length [q, p]) r).varIdx, hltX, ?_⟩
          rw [evalB_and_iff, hLitEq (cE.shift 1) r (.loopVar 0) _ (by simpa using hc),
            PolyNatExpr.eval_shift_one, evalB_iteB,
            hLitPos (cE.shift 1) r _ (by simpa using hc), PolyNatExpr.eval_shift_one,
            hInVar (.loopVar 0) (.loopVar 1) false, hInVar (.loopVar 0) (.loopVar 1) true]
          simp only [PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, decide_true, true_and]
          cases hp : (qbf1Lit φ (cE.eval x.length [q, p]) r).pos <;> simpa [hp] using hval
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, hInCconst, PolyNatExpr.eval, List.getD_cons_zero]
    have hoffSlot : ∀ p, evalW offSlotProg x [p] = encodeIRSlot (offIRSlot (ballesterN x.length) 3) :=
      fun p => evalW_mkSlotProg false (.const false) 0 x [p] (fun _ => false) (fun _ => rfl)
    have hSingS : ∀ p r, evalW (mkSlotProg true (maskSingP (.loopVar 1)) r) x [p] =
        encodeIRSlot (mkIRSlot (ballesterN x.length) 3 true (maskSing p) r) := fun p r =>
      evalW_mkSlotProg _ _ _ _ _ _ fun _ => by simp [maskSingP, maskSing, evalB, PolyNatBool.eval, PolyNatExpr.eval]
    have hVarS : ∀ p isA r, evalW (mkSlotProg true 
        (inVarBitP (.div (.loopVar 1) (.const 3)) (.loopVar 0) isA) r) x [p] =
        encodeIRSlot (mkIRSlot (ballesterN x.length) 3 true (inVarBool x.length φ (p / 3) isA) r) :=
      fun p isA r => evalW_mkSlotProg _ _ _ _ _ _ fun _ => by simp [hInVar, PolyNatExpr.eval]
    have hPairA : ∀ p k r, evalW (mkSlotProg true (maskPairP (.loopVar 1)
          (bAExpr (.div (.sub (.loopVar 1) b3XExpr) (.const 6)) k)) r) x [p] =
        encodeIRSlot (mkIRSlot (ballesterN x.length) 3 true (maskPair p (bA x.length ((p - 3 * x.length) / 6) k)) r) :=
      fun p k r => evalW_mkSlotProg _ _ _ _ _ _ fun _ => by
        simp [evalB_maskPairP, bAExpr, b3XExpr, bA, PolyNatExpr.eval]
    have hPairU : ∀ p u r, evalW (mkSlotProg true (maskPairP
          (bUExpr (.div (.sub (.loopVar 1) b3XExpr) (.const 6)) u) (.loopVar 1)) r) x [p] =
        encodeIRSlot (mkIRSlot (ballesterN x.length) 3 true (maskPair (bU x.length ((p - 3 * x.length) / 6) u) p) r) :=
      fun p u r => evalW_mkSlotProg _ _ _ _ _ _ fun _ => by
        simp [evalB_maskPairP, bUExpr, b3XExpr, bU, PolyNatExpr.eval]
    have hPS : ∀ p, evalW ballesterPlayerSlotsProg x [p] =
        (ballesterPlayerSlots x.length φ p).flatMap encodeIRSlot := by
      intro p; unfold ballesterPlayerSlotsProg ballesterPlayerSlots; dsimp only
      simp only [evalW, evalB, PolyNatBool.eval, PolyNatExpr.eval, b3XExpr, b9XExpr, List.getD_cons_zero]
      by_cases h1 : p < 3 * x.length
      · simp only [h1, decide_true, ↓reduceIte]
        have hm3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
        rcases hm3 with hm | hm | hm <;> simp only [hm, decide_true, ↓reduceIte, Nat.reduceEqDiff,
          decide_false, Bool.false_eq_true]
        · exact evalW_slots6Prog _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hVarS p true 0) (hVarS p false 1) (hSingS p 2) (hoffSlot p) (hoffSlot p) (hoffSlot p)
        · exact evalW_slots6Prog _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hVarS p false 0) (hVarS p true 1) (hSingS p 2) (hoffSlot p) (hoffSlot p) (hoffSlot p)
        · exact evalW_slots6Prog _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hVarS p true 0) (hSingS p 1) (hoffSlot p) (hoffSlot p) (hoffSlot p) (hoffSlot p)
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; by_cases h2 : p < 9 * x.length
        · simp only [h2, decide_true, ↓reduceIte]
          have hUcase : ∀ r : Fin 3, evalW (.ite (isLitCapP (.div (.sub (.loopVar 0) b3XExpr) (.const 6)) r.1)
                (slots6Prog (mkSlotProg true (inCapBitP (.div (.sub (.loopVar 1) b3XExpr) (.const 6)) r.1) 0)
                  (mkSlotProg true (maskPairP (.loopVar 1) (bAExpr (.div (.sub (.loopVar 1) b3XExpr) (.const 6)) 0)) 1)
                  (mkSlotProg true (maskSingP (.loopVar 1)) 2) offSlotProg offSlotProg offSlotProg)
                (slots6Prog
                  (mkSlotProg true (maskPairP (.loopVar 1) (bAExpr (.div (.sub (.loopVar 1) b3XExpr) (.const 6)) 0)) 0)
                  (mkSlotProg true (maskSingP (.loopVar 1)) 1) offSlotProg offSlotProg offSlotProg offSlotProg)) x [p] =
              (if isLitCaptured φ ((p - 3 * x.length) / 6) r then
                [ mkIRSlot (ballesterN x.length) 3 true (inCapBool x.length φ ((p - 3 * x.length) / 6) r) 0,
                  mkIRSlot (ballesterN x.length) 3 true (maskPair p (bA x.length ((p - 3 * x.length) / 6) 0)) 1,
                  mkIRSlot (ballesterN x.length) 3 true (maskSing p) 2,
                  offIRSlot (ballesterN x.length) 3, offIRSlot (ballesterN x.length) 3,
                  offIRSlot (ballesterN x.length) 3 ]
              else
                [ mkIRSlot (ballesterN x.length) 3 true (maskPair p (bA x.length ((p - 3 * x.length) / 6) 0)) 0,
                  mkIRSlot (ballesterN x.length) 3 true (maskSing p) 1,
                  offIRSlot (ballesterN x.length) 3, offIRSlot (ballesterN x.length) 3,
                  offIRSlot (ballesterN x.length) 3, offIRSlot (ballesterN x.length) 3 ]).flatMap encodeIRSlot := by
            intro r; rw [evalW, hIsCap (.div (.sub (.loopVar 0) b3XExpr) (.const 6)) r [p]]
            simp only [PolyNatExpr.eval, b3XExpr, List.getD_cons_zero]
            by_cases hcap : isLitCaptured φ ((p - 3 * x.length) / 6) r = true
            · have hcC : (p - 3 * x.length) / 6 < φ.matrix.length := by
                simp only [isLitCaptured, Bool.and_eq_true, decide_eq_true_eq] at hcap; exact hcap.1
              simp only [hcap, ↓reduceIte]
              exact evalW_slots6Prog _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (evalW_mkSlotProg _ _ _ _ _ _ fun q => hInCap (.div (.sub (.loopVar 1) b3XExpr) (.const 6)) r q p hcC)
                (hPairA p 0 1) (hSingS p 2) (hoffSlot p) (hoffSlot p) (hoffSlot p)
            · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
              exact evalW_slots6Prog _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (hPairA p 0 0) (hSingS p 1) (hoffSlot p) (hoffSlot p) (hoffSlot p) (hoffSlot p)
          have hm6 : (p - 3 * x.length) % 6 = 0 ∨ (p - 3 * x.length) % 6 = 1 ∨
              (p - 3 * x.length) % 6 = 2 ∨ (p - 3 * x.length) % 6 = 3 ∨
              (p - 3 * x.length) % 6 = 4 ∨ (p - 3 * x.length) % 6 = 5 := by omega
          rcases hm6 with hm | hm | hm | hm | hm | hm <;>
            simp only [hm, decide_true, ↓reduceIte, Nat.reduceEqDiff, decide_false, Bool.false_eq_true]
          · exact hUcase ⟨0, by omega⟩
          · exact hUcase ⟨1, by omega⟩
          · exact hUcase ⟨2, by omega⟩
          · exact evalW_slots6Prog _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (hPairU p 0 0) (hPairU p 1 1) (hPairU p 2 2) (hPairA p 1 3) (hPairA p 2 4) (hSingS p 5)
          · exact evalW_slots6Prog _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (hPairA p 2 0) (hPairA p 0 1) (hSingS p 2) (hoffSlot p) (hoffSlot p) (hoffSlot p)
          · exact evalW_slots6Prog _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (hPairA p 0 0) (hPairA p 1 1) (hSingS p 2) (hoffSlot p) (hoffSlot p) (hoffSlot p)
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact evalW_slots6Prog _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (evalW_mkSlotProg _ _ _ _ _ _ fun _ => by simp [hInCconst, PolyNatExpr.eval])
            (hSingS p 1) (hoffSlot p) (hoffSlot p) (hoffSlot p) (hoffSlot p)
    have hPSlen : ∀ p ∈ List.range (ballesterN x.length),
        ((ballesterPlayerSlots x.length φ p).flatMap encodeIRSlot).length =
          6 * slotBitWidth (ballesterN x.length) 3 := by
      intro p hp; have hwf := ballesterTable_wfShape x.length φ
      have hgen : ∀ xs : List IRSlot, (∀ s ∈ xs, (encodeIRSlot s).length = slotBitWidth (ballesterN x.length) 3) →
          (xs.flatMap encodeIRSlot).length = xs.length * slotBitWidth (ballesterN x.length) 3 := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons,
            hxs a (List.mem_cons_self ..), ih fun d hd => hxs d (List.mem_cons_of_mem _ hd)]; ring
      rw [hgen _ (fun s hs => by
        have hsr := hwf.2 s (by simp only [ballesterTable, List.mem_flatMap]; exact ⟨p, hp, hs⟩)
        simp only [encodeIRSlot, slotBitWidth, ballesterTable, List.length_cons,
          List.length_append, hsr.1, hsr.2]; omega), ballesterPlayerSlots_length]
    simp only [encodeHedonicTable, ballesterTable, evalW_pair, evalW, bNExpr, bSlotWExpr,
      PolyNatExpr.eval, ballesterN, List.flatMap_assoc]
    congr 1
    refine List.flatMap_congr fun p hp => ?_; rw [hPS p]
    refine fixWidth_eq_of_length ?_; rw [hPSlen p hp]; unfold slotBitWidth ballesterN; ring
/-- **Ballester (2004) Polynomial-Time Many-One Reduction to Strict-Preference Core Existence
(`qbf1_polyManyOneRed_strictHedonicCoreExist`):** `QBF_1` (`3-SAT`) reduces via `ballesterReduceProg`
to `StrictHedonicCoreExistLang`. -/
theorem qbf1_polyManyOneRed_strictHedonicCoreExist : PolyTimeReducible (QBFkLang 1) StrictHedonicCoreExistLang := by
  refine ⟨⟨ballesterReduceProg⟩, fun x => ?_⟩
  change QBFkLang 1 x = StrictHedonicCoreExistLang (evalW ballesterReduceProg x []); rw [evalW_ballesterReduceProg x]
  unfold QBFkLang; cases hdec : decodeQBFk 1 x with
  | none => exact emptyCore3Word_not_in_langs.2.symm
  | some φ =>
    obtain ⟨_, _, _, hmLe, hCLe, _, _, _⟩ := decodeQBFk1_structure hdec
    rw [Bool.eq_iff_iff, strictHedonicCoreExistLang_iff]; constructor
    · intro hsat
      exact ⟨ballesterTable x.length φ, decodeHedonicTable_encodeHedonicTable (ballesterTable_wfShape x.length φ),
        ballesterTable_strictWellFormed x.length φ hmLe,
        (ballesterTable_coreFeasible_iff x.length φ hmLe hCLe).mpr hsat⟩
    · rintro ⟨t, ht, _, hFeas⟩; rw [decodeHedonicTable_encodeHedonicTable (ballesterTable_wfShape x.length φ)] at ht
      injection ht with ht'; subst ht'
      exact (ballesterTable_coreFeasible_iff x.length φ hmLe hCLe).mp hFeas
/-- **Ballester (2004) Polynomial-Time Many-One Reduction to General IR Core Existence
(`qbf1_polyManyOneRed_hedonicCoreExist`):** `QBF_1` (`3-SAT`) reduces via `ballesterReduceProg` to
`HedonicCoreExistLang` (discharging the `satDec_polyManyOneRed_hedonicCoreStablePartition`
specification of `atlas-lean` `HedonicCoreStablePartitionWanted.lean`). -/
theorem qbf1_polyManyOneRed_hedonicCoreExist : PolyTimeReducible (QBFkLang 1) HedonicCoreExistLang := by
  refine ⟨⟨ballesterReduceProg⟩, fun x => ?_⟩
  change QBFkLang 1 x = HedonicCoreExistLang (evalW ballesterReduceProg x []); rw [evalW_ballesterReduceProg x]
  unfold QBFkLang; cases hdec : decodeQBFk 1 x with
  | none => exact emptyCore3Word_not_in_langs.1.symm
  | some φ =>
    obtain ⟨_, _, _, hmLe, hCLe, _, _, _⟩ := decodeQBFk1_structure hdec; rw [Bool.eq_iff_iff, hedonicCoreExistLang_iff]
    constructor
    · intro hsat
      exact ⟨ballesterTable x.length φ, decodeHedonicTable_encodeHedonicTable (ballesterTable_wfShape x.length φ),
        (ballesterTable_strictWellFormed x.length φ hmLe).1,
        (ballesterTable_coreFeasible_iff x.length φ hmLe hCLe).mpr hsat⟩
    · rintro ⟨t, ht, _, hFeas⟩; rw [decodeHedonicTable_encodeHedonicTable (ballesterTable_wfShape x.length φ)] at ht
      injection ht with ht'; subst ht'
      exact (ballesterTable_coreFeasible_iff x.length φ hmLe hCLe).mp hFeas
/-- **Ballester (2004) `NP`-Completeness Theorem (`ballester04_hedonic_core_np_complete`):** both
`HedonicCoreExistLang` (general individually rational hedonic games) and `StrictHedonicCoreExistLang`
(strict-preference hedonic games, zero rank ties) are `≤_m^p`-complete for `Σ₁ᴾ = NP`. -/
theorem ballester04_hedonic_core_np_complete : (InQuantSigma 1 HedonicCoreExistLang ∧
      ∀ L : Lang, InQuantSigma 1 L → PolyTimeReducible L HedonicCoreExistLang) ∧
    (InQuantSigma 1 StrictHedonicCoreExistLang ∧
      ∀ L : Lang, InQuantSigma 1 L → PolyTimeReducible L StrictHedonicCoreExistLang) := by
  have hQ1 := (wrathall76_qbfk_complete_for_all_k 1 (Nat.le_refl 1)).1.2
  exact ⟨⟨hedonicCoreExist_in_sigma1,
      fun L hL => polyTimeReducible_trans (hQ1 L hL) qbf1_polyManyOneRed_hedonicCoreExist⟩,
    ⟨strictHedonicCoreExist_in_sigma1,
      fun L hL => polyTimeReducible_trans (hQ1 L hL) qbf1_polyManyOneRed_strictHedonicCoreExist⟩⟩
/-- **Module 2 Synthesis (`hedonic_core_np_complete_synthesis`):**
bundles the exact `atlas-lean` `HedonicCoreInstance` ↔ `HedonicGame` equivalence, strict-vs.-weak
variable-gadget separation (1-player failure under strict preferences vs. 2-player symmetric strict
gadget), concrete `NP` (`Σ₁ᴾ`) membership, Ballester (2004) `3-SAT ≤_m^p` reductions, and full
`NP`-completeness for both general and strict-preference hedonic core existence. -/
theorem hedonic_core_np_complete_synthesis : (type_of% @wellFormed_toHedonicGame_core_iff) ∧
    (type_of% @onePlayer_gadget_fails_strict_prefs) ∧ (type_of% onePlayer_gadget_works_weak_ties) ∧
    (type_of% twoPlayer_gadget_strict_prefs_both_core) ∧ (type_of% hedonicCoreExist_in_sigma1) ∧
    (type_of% strictHedonicCoreExist_in_sigma1) ∧ (type_of% qbf1_polyManyOneRed_hedonicCoreExist) ∧
    (type_of% qbf1_polyManyOneRed_strictHedonicCoreExist) ∧ (type_of% ballester04_hedonic_core_np_complete) :=
  ⟨@wellFormed_toHedonicGame_core_iff, @onePlayer_gadget_fails_strict_prefs, onePlayer_gadget_works_weak_ties,
   twoPlayer_gadget_strict_prefs_both_core, hedonicCoreExist_in_sigma1,
   strictHedonicCoreExist_in_sigma1, qbf1_polyManyOneRed_hedonicCoreExist,
   qbf1_polyManyOneRed_strictHedonicCoreExist, ballester04_hedonic_core_np_complete⟩
end PNP.HedonicCoreNPCompleteReductionCore
