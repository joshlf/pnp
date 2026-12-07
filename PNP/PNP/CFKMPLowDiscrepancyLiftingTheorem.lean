/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CFKMPTwoSidedDensityRestoreCore

/-!
# Deterministic Query-to-Communication Lifting with the Inner-Product Gadget

This module proves a deterministic query-to-communication lifting theorem for every search
problem `S ⊆ {0,1}^n × α` composed with the inner product gadget `IP_b`, following the
two-sided density-restoration simulation of Chattopadhyay, Filmus, Koroth, Meir, and Pitassi
(*SIAM J. Comput.* 50(1):171–210, 2021), together with an exact lifting bound for parity.

1. **Block queries (`query_block`).** A decision tree can query a block `I` of coordinates one at
   a time and continue with a tree chosen for each answer.
2. **Simulation invariant (`SimInv`).** The current rectangle `R × O` has both sides nonempty and
   blockwise dense on the free coordinates, realizes the queried values outside them, each side
   is fixed outside its own ambient set, and integer deficits bound the size losses.
3. **Restoration cascade (`cascade`).** The side that just lost density passes to its good half;
   if it is still not dense, its maximally violated block set `I` is fixed at a good point, `z_I`
   is queried, the other side is filtered to the consistent slice, and the roles swap. Each query
   of `|I|` coordinates lowers the total deficit by at least `q |I|` with `q = b - d - 3`
   (`restore_deficit`).
4. **Protocol simulation (`simulate`).** Each protocol bit costs at most two units of deficit; at
   a leaf the hitting lemma shows the rectangle realizes every input consistent with the queries,
   so the leaf's answer is correct for all of them.
5. **Main theorems.** With `2^b 2^{2m} 2^{n+1} ≤ 2^{2d}`, `8n ≤ 2^m`, and `q + d + 3 = b`, a
   cost-`c` protocol for `S ∘ IP_b^n` gives a decision tree with `q · depth ≤ 2c`
   (`ip_lifting_rel`). For block length `b ≥ 2n + 4m + 16` this reads
   `D^{dt}(S) · b ≤ 8 · D^{cc}(S ∘ IP_b^n)` (`ip_lifting_linear_gadget`), and with the simulation
   upper bound `D^{cc}(S ∘ IP_b^n) = Θ(D^{dt}(S) · b)` (`ip_lifting_two_sided`). Function versions
   follow (`ip_lifting_fn`).
6. **Parity.** Monochromatic rectangles of `XOR_n ∘ IP_b^n` have at most `2^{bn}` entries by the
   block Lindsey bound, so every protocol for it sends at least `b · n` bits, for every `b ≥ 0`
   (`parity_ip_cc_lower_bound`).

**Scope.** The hitting lemma of the gadget module works at logarithmic block length
`b = O(log n)`, as in the paper. The simulation proved here needs linear block length
`b ≥ 2n + 4m + 16`: after a restoration step the filtered side may carry density slack up to
`2^{|I|+1}`, and the good-filter bound used to restore it absorbs that slack only when `2d - b`
exceeds `n`. Reaching the logarithmic regime of the paper requires a sharper restoration
argument that is not formalized here.

## References

- Arkadev Chattopadhyay, Yuval Filmus, Sajin Koroth, Or Meir, and Toniann Pitassi (2021),
  *Query-to-communication lifting using low-discrepancy gadgets*, *SIAM J. Comput.*
  50(1):171–210, `doi:10.1137/19m1310153`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2459, `doi:10.1137/16M1082007`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CFKMPLowDiscrepancyLiftingTheorem

open Finset
open PNP.LowDiscrepancyGadgetCore
open PNP.CFKMPTwoSidedDensityRestoreCore
open PNP.DeterministicQueryLiftingCore

variable {n b : ℕ}

/-! ## Section 1: Decision trees that are correct below a partial assignment -/

/-- The decision tree `T` answers the search problem `Rel` correctly on every input `z` that agrees
with `ρ` outside the free coordinates `J`. -/
def CorrectOn {α : Type} (Rel : (Fin n → Bool) → α → Prop) (T : QueryDT n α)
    (ρ : Fin n → Bool) (J : Finset (Fin n)) : Prop :=
  ∀ z : Fin n → Bool, (∀ i ∉ J, z i = ρ i) → Rel z (T.eval z)

/-- **Querying a block of coordinates.** If for every way `τ` of filling in the coordinates `I`
there is a tree correct below `τ` on `J \ I` of weighted depth at most `W`, then querying `I` one
coordinate at a time yields a tree correct below `ρ` on `J` of weighted depth at most
`q |I| + W`. -/
theorem query_block {α : Type} (Rel : (Fin n → Bool) → α → Prop) (q W : ℕ) :
    ∀ (I J : Finset (Fin n)) (ρ : Fin n → Bool), I ⊆ J →
      (∀ τ : Fin n → Bool, (∀ i ∉ I, τ i = ρ i) →
        ∃ T : QueryDT n α, CorrectOn Rel T τ (J \ I) ∧ q * dtDepth T ≤ W) →
      ∃ T : QueryDT n α, CorrectOn Rel T ρ J ∧ q * dtDepth T ≤ q * I.card + W := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro J ρ _ h
    obtain ⟨T, hT, hd⟩ := h ρ (fun _ _ => rfl)
    refine ⟨T, ?_, by simpa using hd⟩
    simpa using hT
  | insert a I₀ ha ih =>
    intro J ρ hIJ h
    have hT : ∀ v : Bool, ∃ T : QueryDT n α,
        CorrectOn Rel T (Function.update ρ a v) (J.erase a) ∧ q * dtDepth T ≤ q * I₀.card + W := by
      intro v
      apply ih (J.erase a) (Function.update ρ a v)
      · intro i hi
        exact Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hi), hIJ (Finset.mem_insert_of_mem hi)⟩
      · intro τ hτ
        obtain ⟨T, hT, hd⟩ := h τ (fun i hi => by
          have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a I₀)
          have hiI : i ∉ I₀ := fun h => hi (Finset.mem_insert_of_mem h)
          rw [hτ i hiI, Function.update_of_ne hia])
        refine ⟨T, ?_, hd⟩
        have hJ : J.erase a \ I₀ = J \ insert a I₀ := by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          tauto
        rw [hJ]
        exact hT
    choose T hT hd using hT
    refine ⟨.branch a T, ?_, ?_⟩
    · intro z hz
      show Rel z ((T (z a)).eval z)
      apply hT (z a) z
      intro i hi
      by_cases hia : i = a
      · subst hia
        simp
      · rw [Function.update_of_ne hia]
        exact hz i (fun h => hi (Finset.mem_erase.mpr ⟨hia, h⟩))
    · simp only [dtDepth]
      rw [Finset.card_insert_of_notMem ha]
      have h0 := hd false
      have h1 := hd true
      rcases le_total (dtDepth (T false)) (dtDepth (T true)) with hle | hle
      · rw [max_eq_right hle, Nat.mul_succ, Nat.mul_succ]
        omega
      · rw [max_eq_left hle, Nat.mul_succ, Nat.mul_succ]
        omega

/-! ## Section 2: The simulation invariant -/

/-- The simulation invariant for a rectangle `R × O` (one side `R` possibly carrying density
slack `cR`, the other side `O` exactly dense):
* both sides are nonempty and blockwise `d`-dense on the free coordinates `J`;
* every pair of the rectangle realizes the partial assignment `ρ` outside `J`;
* each side is fixed outside its own ambient set (`UR`, `UO`), which contains `J`;
* the deficits `DR`, `DO` bound the size loss relative to the ambient sets. -/
structure SimInv (n b d cR : ℕ) (R O : Finset (Fin n → Fin b → Bool)) (J UR UO : Finset (Fin n))
    (ρ : Fin n → Bool) (DR DO : ℕ) : Prop where
  Rne : R.Nonempty
  One : O.Nonempty
  Rdense : DenseOn J d cR R
  Odense : DenseOn J d 1 O
  cons : ∀ x ∈ R, ∀ y ∈ O, ∀ i ∉ J, ip (x i) (y i) = ρ i
  JR : J ⊆ UR
  JO : J ⊆ UO
  agR : AgreeOutside UR R
  agO : AgreeOutside UO O
  szR : 2 ^ (b * UR.card) ≤ R.card * 2 ^ DR
  szO : 2 ^ (b * UO.card) ≤ O.card * 2 ^ DO

/-- Exactly dense invariants are symmetric in the two sides. -/
theorem SimInv.swap {d : ℕ} {R O : Finset (Fin n → Fin b → Bool)} {J UR UO : Finset (Fin n)}
    {ρ : Fin n → Bool} {DR DO : ℕ} (h : SimInv n b d 1 R O J UR UO ρ DR DO) :
    SimInv n b d 1 O R J UO UR ρ DO DR where
  Rne := h.One
  One := h.Rne
  Rdense := h.Odense
  Odense := h.Rdense
  cons := fun y hy x hx i hi => by rw [ip_comm]; exact h.cons x hx y hy i hi
  JR := h.JO
  JO := h.JR
  agR := h.agO
  agO := h.agR
  szR := h.szO
  szO := h.szR

/-! ## Section 3: Deficit arithmetic for one restoration step -/

/-- The size accounting of a restoration step on the side `R`: passing to the good part `Rg`
(losing at most one bit) and then to a heavy fiber on `I` fixes `|I|` blocks, and the deficit
drops by at least `(b - d) |I| - 1`. -/
theorem restore_deficit {d DR : ℕ} {R Rg : Finset (Fin n → Fin b → Bool)} {I UR : Finset (Fin n)}
    (x₀ : Fin n → Fin b → Bool) (hIU : I ⊆ UR) (hsz : 2 ^ (b * UR.card) ≤ R.card * 2 ^ DR)
    (hRg : R.card ≤ 2 * Rg.card) (hheavy : Rg.card < fibc I Rg x₀ * 2 ^ (d * I.card))
    (hag : AgreeOutside (UR \ I) (fiberOn I Rg x₀)) :
    b * I.card ≤ DR + 1 + d * I.card ∧
      2 ^ (b * (UR \ I).card) ≤ (fiberOn I Rg x₀).card * 2 ^ (DR + 1 + d * I.card - b * I.card) := by
  have hcard : (UR \ I).card = UR.card - I.card := Finset.card_sdiff_of_subset hIU
  have hIle : I.card ≤ UR.card := Finset.card_le_card hIU
  have hupper := card_le_of_agreeOutside hag
  rw [hcard] at hupper ⊢
  have hsplit : b * (UR.card - I.card) + b * I.card = b * UR.card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hIle]
  have hF : fibc I Rg x₀ = (fiberOn I Rg x₀).card := rfl
  rw [hF] at hheavy
  have hchain : 2 ^ (b * UR.card) < (fiberOn I Rg x₀).card * 2 ^ (DR + 1 + d * I.card) := by
    calc 2 ^ (b * UR.card) ≤ R.card * 2 ^ DR := hsz
      _ ≤ 2 * Rg.card * 2 ^ DR := Nat.mul_le_mul_right _ hRg
      _ < 2 * ((fiberOn I Rg x₀).card * 2 ^ (d * I.card)) * 2 ^ DR := by
          apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
          omega
      _ = (fiberOn I Rg x₀).card * 2 ^ (DR + 1 + d * I.card) := by
          rw [pow_add, pow_add, pow_one]
          ring
  have hfirst : b * I.card ≤ DR + 1 + d * I.card := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (fiberOn I Rg x₀).card * 2 ^ (DR + 1 + d * I.card) ≤
        2 ^ (b * (UR.card - I.card)) * 2 ^ (b * I.card) := by
      apply Nat.mul_le_mul hupper
      exact Nat.pow_le_pow_right (by norm_num) hlt.le
    rw [← pow_add, hsplit] at h1
    omega
  refine ⟨hfirst, ?_⟩
  have hexp : DR + 1 + d * I.card - b * I.card + b * I.card = DR + 1 + d * I.card := by omega
  have h2 : 2 ^ (b * (UR.card - I.card)) * 2 ^ (b * I.card) ≤
      (fiberOn I Rg x₀).card * 2 ^ (DR + 1 + d * I.card - b * I.card) * 2 ^ (b * I.card) := by
    rw [← pow_add, hsplit, mul_assoc, ← pow_add, hexp]
    exact hchain.le
  exact Nat.le_of_mul_le_mul_right h2 (by positivity)

/-! ## Section 4: The restoration cascade -/

/-- **Restoration cascade.** Start from a rectangle whose side `R` has slack at most `2^{n+1}`
and whose side `O` is exactly dense. Repeatedly (i) pass to the good half of the side being
restored, (ii) if it is still not dense, fix its maximally violated block set `I`, query `z_I`,
and filter the other side to the pairs consistent with `z_I`, then swap roles. Every query of
`|I|` coordinates lowers the total deficit by at least `q |I|`, so whenever settled rectangles
can be finished with weighted depth `DR' + DO' + E`, the cascade finishes with weighted depth
`DR + DO + 1 + E`. -/
theorem cascade {α : Type} (Rel : (Fin n → Bool) → α → Prop) (d m q E : ℕ)
    (hpar : 2 ^ b * (2 ^ m) ^ 2 * 2 ^ (n + 1) ≤ (2 ^ d) ^ 2) (hm : 8 * n ≤ 2 ^ m)
    (hq : q + d + 3 = b) :
    ∀ (k cR : ℕ) (R O : Finset (Fin n → Fin b → Bool)) (J UR UO : Finset (Fin n))
      (ρ : Fin n → Bool) (DR DO : ℕ),
      J.card ≤ k → cR ≤ 2 ^ (n + 1) → SimInv n b d cR R O J UR UO ρ DR DO →
      (∀ (R' O' : Finset (Fin n → Fin b → Bool)) (J' UR' UO' : Finset (Fin n))
          (ρ' : Fin n → Bool) (DR' DO' : ℕ), R' ⊆ R → O' ⊆ O →
          SimInv n b d 1 R' O' J' UR' UO' ρ' DR' DO' →
          ∃ T : QueryDT n α, CorrectOn Rel T ρ' J' ∧ q * dtDepth T ≤ DR' + DO' + E) →
      ∃ T : QueryDT n α, CorrectOn Rel T ρ J ∧ q * dtDepth T ≤ DR + DO + 1 + E := by
  intro k
  induction k with
  | zero =>
    intro cR R O J UR UO ρ DR DO hJ _ hinv hcont
    have hJe : J = ∅ := Finset.card_eq_zero.mp (by omega)
    have hRd : DenseOn J d 1 R := by
      intro S hS x hx
      rw [hJe, Finset.subset_empty] at hS
      subst hS
      simp [fibc_empty]
    have hset : SimInv n b d 1 R O J UR UO ρ DR DO :=
      { hinv with Rdense := hRd }
    obtain ⟨T, hT, hd⟩ := hcont R O J UR UO ρ DR DO subset_rfl subset_rfl hset
    exact ⟨T, hT, by omega⟩
  | succ k ih =>
    intro cR R O J UR UO ρ DR DO hJ hcR hinv hcont
    have hJn : J.card ≤ n := by
      have := Finset.card_le_univ J
      simpa using this
    have hparR : 2 ^ b * (2 ^ m) ^ 2 * cR ≤ (2 ^ d) ^ 2 :=
      le_trans (Nat.mul_le_mul_left _ hcR) hpar
    obtain ⟨Rg, hRgR, hRgne, hRg2, hgood, hcase⟩ :=
      restore_step J d m cR R O hinv.Rne hinv.One hinv.Rdense hinv.Odense hparR (by omega)
    rcases hcase with hdense | ⟨I, hIJ, hIne, x₀, hx₀, hheavy, hR'dense⟩
    · -- The good part is already exactly dense: the rectangle is settled.
      have hset : SimInv n b d 1 Rg O J UR UO ρ (DR + 1) DO :=
        { Rne := hRgne
          One := hinv.One
          Rdense := hdense
          Odense := hinv.Odense
          cons := fun x hx y hy i hi => hinv.cons x (hRgR hx) y hy i hi
          JR := hinv.JR
          JO := hinv.JO
          agR := agreeOutside_subset hinv.agR hRgR
          agO := hinv.agO
          szR := by
            calc 2 ^ (b * UR.card) ≤ R.card * 2 ^ DR := hinv.szR
              _ ≤ 2 * Rg.card * 2 ^ DR := Nat.mul_le_mul_right _ hRg2
              _ = Rg.card * 2 ^ (DR + 1) := by rw [pow_succ]; ring
          szO := hinv.szO }
      obtain ⟨T, hT, hd⟩ := hcont Rg O J UR UO ρ (DR + 1) DO hRgR subset_rfl hset
      exact ⟨T, hT, by omega⟩
    · -- Fix the maximally violated block set `I`, query it, and recurse with roles swapped.
      set s := I.card with hs
      have hs1 : 1 ≤ s := Finset.card_pos.mpr hIne
      have hsn : s ≤ n := by
        have := Finset.card_le_univ I
        simpa using this
      have hIU : I ⊆ UR := hIJ.trans hinv.JR
      have hagF : AgreeOutside (UR \ I) (fiberOn I Rg x₀) :=
        agreeOutside_fiberOn (agreeOutside_subset hinv.agR hRgR) x₀
      obtain ⟨hdef, hszR'⟩ := restore_deficit x₀ hIU hinv.szR hRg2 hheavy hagF
      rw [← hs] at hdef hszR'
      set DR' := DR + 1 + d * s - b * s with hDR'
      have hJI : (J \ I).card ≤ k := by
        rw [Finset.card_sdiff_of_subset hIJ]
        omega
      have hx₀F : x₀ ∈ fiberOn I Rg x₀ := self_mem_fiberOn I hx₀
      have hW : ∀ τ : Fin n → Bool, (∀ i ∉ I, τ i = ρ i) →
          ∃ T : QueryDT n α, CorrectOn Rel T τ (J \ I) ∧
            q * dtDepth T ≤ (DO + s + 1) + DR' + 1 + E := by
        intro τ hτ
        set O' := sliceOn I τ O x₀ with hO'
        have hhit : O.card ≤ 2 ^ (s + 1) * O'.card :=
          good_hits J I hIJ O x₀ (hgood x₀ hx₀) τ
        have hO'sub : O' ⊆ O := sliceOn_subset I τ O x₀
        have hO'ne : O'.Nonempty := by
          rw [← Finset.card_pos]
          have h1 := hinv.One.card_pos
          by_contra h0
          have : O'.card = 0 := by omega
          rw [this, mul_zero] at hhit
          omega
        have hnew : SimInv n b d (2 ^ (s + 1)) O' (fiberOn I Rg x₀) (J \ I) UO (UR \ I) τ
            (DO + s + 1) DR' :=
          { Rne := hO'ne
            One := ⟨x₀, hx₀F⟩
            Rdense := by
              have h := denseOn_of_subset
                (denseOn_anti (J' := J \ I) hinv.Odense Finset.sdiff_subset) hO'sub hhit
              simpa using h
            Odense := hR'dense
            cons := by
              intro y hy x hx i hi
              have hxRg : x ∈ Rg := fiberOn_subset I Rg x₀ hx
              have hxI : ∀ j ∈ I, x j = x₀ j := ((mem_fiberOn I Rg x₀ x).mp hx).2
              by_cases hiI : i ∈ I
              · rw [ip_comm, hxI i hiI]
                exact ((mem_sliceOn I τ O x₀ y).mp hy).2 i hiI
              · have hiJ : i ∉ J := fun h => hi (Finset.mem_sdiff.mpr ⟨h, hiI⟩)
                rw [ip_comm, hinv.cons x (hRgR hxRg) y (hO'sub hy) i hiJ, hτ i hiI]
            JR := Finset.sdiff_subset.trans hinv.JO
            JO := Finset.sdiff_subset_sdiff hinv.JR le_rfl
            agR := agreeOutside_subset hinv.agO hO'sub
            agO := hagF
            szR := by
              calc 2 ^ (b * UO.card) ≤ O.card * 2 ^ DO := hinv.szO
                _ ≤ 2 ^ (s + 1) * O'.card * 2 ^ DO := Nat.mul_le_mul_right _ hhit
                _ = O'.card * 2 ^ (DO + s + 1) := by
                    rw [show DO + s + 1 = DO + (s + 1) by ring, pow_add]
                    ring
            szO := hszR' }
        have hcont' : ∀ (O'' R'' : Finset (Fin n → Fin b → Bool)) (J'' UO'' UR'' : Finset (Fin n))
            (ρ'' : Fin n → Bool) (DO'' DR'' : ℕ), O'' ⊆ O' → R'' ⊆ fiberOn I Rg x₀ →
            SimInv n b d 1 O'' R'' J'' UO'' UR'' ρ'' DO'' DR'' →
            ∃ T : QueryDT n α, CorrectOn Rel T ρ'' J'' ∧ q * dtDepth T ≤ DO'' + DR'' + E := by
          intro O'' R'' J'' UO'' UR'' ρ'' DO'' DR'' hO'' hR'' hinv''
          obtain ⟨T, hT, hd⟩ := hcont R'' O'' J'' UR'' UO'' ρ'' DR'' DO''
            ((hR''.trans (fiberOn_subset I Rg x₀)).trans hRgR) (hO''.trans hO'sub) hinv''.swap
          exact ⟨T, hT, by omega⟩
        have hslack : 2 ^ (s + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact ih (2 ^ (s + 1)) O' (fiberOn I Rg x₀) (J \ I) UO (UR \ I) τ (DO + s + 1) DR'
          hJI hslack hnew hcont'
      obtain ⟨T, hT, hd⟩ := query_block Rel q _ I J ρ hIJ hW
      refine ⟨T, hT, ?_⟩
      have hqs : q * s + d * s + 3 * s = b * s := by rw [← hq]; ring
      generalize q * s = Qs at hd hqs
      generalize d * s = Ds at hdef hqs hDR'
      generalize b * s = Bs at hdef hqs hDR'
      omega

/-! ## Section 5: Simulating a protocol -/

/-- **Protocol simulation.** If a protocol `P` solves the lifted search problem on a settled
rectangle `A × B` below `ρ`, there is a decision tree correct below `ρ` on the free coordinates,
of weighted depth at most `DA + DB + 2 · cost(P)`. -/
theorem simulate {α : Type} (Rel : (Fin n → Bool) → α → Prop) (d m q : ℕ)
    (hpar : 2 ^ b * (2 ^ m) ^ 2 * 2 ^ (n + 1) ≤ (2 ^ d) ^ 2) (hm : 8 * n ≤ 2 ^ m)
    (hq : q + d + 3 = b) :
    ∀ (P : DetCommProtocol (Fin n → Fin b → Bool) (Fin n → Fin b → Bool) α)
      (A B : Finset (Fin n → Fin b → Bool)) (J UA UB : Finset (Fin n)) (ρ : Fin n → Bool)
      (DA DB : ℕ), SimInv n b d 1 A B J UA UB ρ DA DB →
      (∀ x ∈ A, ∀ y ∈ B, Rel (liftIP x y) (P.eval x y)) →
      ∃ T : QueryDT n α, CorrectOn Rel T ρ J ∧ q * dtDepth T ≤ DA + DB + 2 * P.ccCost
  | .leaf o, A, B, J, UA, UB, ρ, DA, DB, hinv, hP => by
    refine ⟨.leaf o, ?_, by simp [dtDepth]⟩
    intro z hz
    have hJn : J.card ≤ n := by
      have := Finset.card_le_univ J
      simpa using this
    have hpar1 : b + 2 * m ≤ 2 * d := by
      have h1 : 2 ^ (b + 2 * m) ≤ 2 ^ (2 * d) := by
        calc 2 ^ (b + 2 * m) = 2 ^ b * (2 ^ m) ^ 2 * 1 := by ring
          _ ≤ 2 ^ b * (2 ^ m) ^ 2 * 2 ^ (n + 1) :=
              Nat.mul_le_mul_left _ (Nat.one_le_two_pow)
          _ ≤ (2 ^ d) ^ 2 := hpar
          _ = 2 ^ (2 * d) := by ring
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
    obtain ⟨x, hx, y, hy, hxy⟩ := ip_dense_pair_hits_all J z A B d m hinv.Rdense hinv.Odense
      hpar1 (by omega) hinv.Rne hinv.One
    have hlift : liftIP x y = z := by
      funext i
      by_cases hi : i ∈ J
      · exact hxy i hi
      · rw [liftIP, hinv.cons x hx y hy i hi, hz i hi]
    have := hP x hx y hy
    rw [hlift] at this
    exact this
  | .alice f l r, A, B, J, UA, UB, ρ, DA, DB, hinv, hP => by
    have hsplit : (A.filter fun x => f x = true).card + (A.filter fun x => ¬ f x = true).card =
        A.card := Finset.card_filter_add_card_filter_not _
    have hcost : max l.ccCost r.ccCost + 1 = (DetCommProtocol.alice f l r).ccCost := rfl
    by_cases hbig : A.card ≤ 2 * (A.filter fun x => f x = true).card
    · set Ac := A.filter fun x => f x = true
      have hAcA : Ac ⊆ A := Finset.filter_subset _ _
      have hinv2 : SimInv n b d 2 Ac B J UA UB ρ (DA + 1) DB :=
        { Rne := by
            rw [← Finset.card_pos]
            have := hinv.Rne.card_pos
            omega
          One := hinv.One
          Rdense := by simpa using denseOn_of_subset hinv.Rdense hAcA hbig
          Odense := hinv.Odense
          cons := fun x hx y hy i hi => hinv.cons x (hAcA hx) y hy i hi
          JR := hinv.JR
          JO := hinv.JO
          agR := agreeOutside_subset hinv.agR hAcA
          agO := hinv.agO
          szR := by
            calc 2 ^ (b * UA.card) ≤ A.card * 2 ^ DA := hinv.szR
              _ ≤ 2 * Ac.card * 2 ^ DA := Nat.mul_le_mul_right _ hbig
              _ = Ac.card * 2 ^ (DA + 1) := by rw [pow_succ]; ring
          szO := hinv.szO }
      obtain ⟨T, hT, hd⟩ := cascade Rel d m q (2 * r.ccCost) hpar hm hq J.card 2 Ac B J UA UB ρ
        (DA + 1) DB le_rfl (by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) hinv2
        (fun R' O' J' UR' UO' ρ' DR' DO' hR' hO' hinv' => by
          refine simulate Rel d m q hpar hm hq r R' O' J' UR' UO' ρ' DR' DO' hinv' ?_
          intro x hx y hy
          have hxA := hR' hx
          have hfx : f x = true := (Finset.mem_filter.mp hxA).2
          have := hP x (hAcA hxA) y (hO' hy)
          simpa [DetCommProtocol.eval, hfx] using this)
      refine ⟨T, hT, ?_⟩
      have : r.ccCost ≤ max l.ccCost r.ccCost := le_max_right _ _
      omega
    · set Ac := A.filter fun x => ¬ f x = true
      have hAcA : Ac ⊆ A := Finset.filter_subset _ _
      have hbig' : A.card ≤ 2 * Ac.card := by omega
      have hinv2 : SimInv n b d 2 Ac B J UA UB ρ (DA + 1) DB :=
        { Rne := by
            rw [← Finset.card_pos]
            have := hinv.Rne.card_pos
            omega
          One := hinv.One
          Rdense := by simpa using denseOn_of_subset hinv.Rdense hAcA hbig'
          Odense := hinv.Odense
          cons := fun x hx y hy i hi => hinv.cons x (hAcA hx) y hy i hi
          JR := hinv.JR
          JO := hinv.JO
          agR := agreeOutside_subset hinv.agR hAcA
          agO := hinv.agO
          szR := by
            calc 2 ^ (b * UA.card) ≤ A.card * 2 ^ DA := hinv.szR
              _ ≤ 2 * Ac.card * 2 ^ DA := Nat.mul_le_mul_right _ hbig'
              _ = Ac.card * 2 ^ (DA + 1) := by rw [pow_succ]; ring
          szO := hinv.szO }
      obtain ⟨T, hT, hd⟩ := cascade Rel d m q (2 * l.ccCost) hpar hm hq J.card 2 Ac B J UA UB ρ
        (DA + 1) DB le_rfl (by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) hinv2
        (fun R' O' J' UR' UO' ρ' DR' DO' hR' hO' hinv' => by
          refine simulate Rel d m q hpar hm hq l R' O' J' UR' UO' ρ' DR' DO' hinv' ?_
          intro x hx y hy
          have hxA := hR' hx
          have hfx : ¬ f x = true := (Finset.mem_filter.mp hxA).2
          have := hP x (hAcA hxA) y (hO' hy)
          simpa [DetCommProtocol.eval, hfx] using this)
      refine ⟨T, hT, ?_⟩
      have : l.ccCost ≤ max l.ccCost r.ccCost := le_max_left _ _
      omega
  | .bob g l r, A, B, J, UA, UB, ρ, DA, DB, hinv, hP => by
    have hsplit : (B.filter fun y => g y = true).card + (B.filter fun y => ¬ g y = true).card =
        B.card := Finset.card_filter_add_card_filter_not _
    have hcost : max l.ccCost r.ccCost + 1 = (DetCommProtocol.bob g l r).ccCost := rfl
    have hsw := hinv.swap
    by_cases hbig : B.card ≤ 2 * (B.filter fun y => g y = true).card
    · set Bc := B.filter fun y => g y = true
      have hBcB : Bc ⊆ B := Finset.filter_subset _ _
      have hinv2 : SimInv n b d 2 Bc A J UB UA ρ (DB + 1) DA :=
        { Rne := by
            rw [← Finset.card_pos]
            have := hinv.One.card_pos
            omega
          One := hinv.Rne
          Rdense := by simpa using denseOn_of_subset hinv.Odense hBcB hbig
          Odense := hinv.Rdense
          cons := fun y hy x hx i hi => hsw.cons y (hBcB hy) x hx i hi
          JR := hinv.JO
          JO := hinv.JR
          agR := agreeOutside_subset hinv.agO hBcB
          agO := hinv.agR
          szR := by
            calc 2 ^ (b * UB.card) ≤ B.card * 2 ^ DB := hinv.szO
              _ ≤ 2 * Bc.card * 2 ^ DB := Nat.mul_le_mul_right _ hbig
              _ = Bc.card * 2 ^ (DB + 1) := by rw [pow_succ]; ring
          szO := hinv.szR }
      obtain ⟨T, hT, hd⟩ := cascade Rel d m q (2 * r.ccCost) hpar hm hq J.card 2 Bc A J UB UA ρ
        (DB + 1) DA le_rfl (by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) hinv2
        (fun R' O' J' UR' UO' ρ' DR' DO' hR' hO' hinv' => by
          obtain ⟨T, hT, hd⟩ := simulate Rel d m q hpar hm hq r O' R' J' UO' UR' ρ' DO' DR'
            hinv'.swap (by
              intro x hx y hy
              have hyB := hR' hy
              have hgy : g y = true := (Finset.mem_filter.mp hyB).2
              have := hP x (hO' hx) y (hBcB hyB)
              simpa [DetCommProtocol.eval, hgy] using this)
          exact ⟨T, hT, by omega⟩)
      refine ⟨T, hT, ?_⟩
      have : r.ccCost ≤ max l.ccCost r.ccCost := le_max_right _ _
      omega
    · set Bc := B.filter fun y => ¬ g y = true
      have hBcB : Bc ⊆ B := Finset.filter_subset _ _
      have hbig' : B.card ≤ 2 * Bc.card := by omega
      have hinv2 : SimInv n b d 2 Bc A J UB UA ρ (DB + 1) DA :=
        { Rne := by
            rw [← Finset.card_pos]
            have := hinv.One.card_pos
            omega
          One := hinv.Rne
          Rdense := by simpa using denseOn_of_subset hinv.Odense hBcB hbig'
          Odense := hinv.Rdense
          cons := fun y hy x hx i hi => hsw.cons y (hBcB hy) x hx i hi
          JR := hinv.JO
          JO := hinv.JR
          agR := agreeOutside_subset hinv.agO hBcB
          agO := hinv.agR
          szR := by
            calc 2 ^ (b * UB.card) ≤ B.card * 2 ^ DB := hinv.szO
              _ ≤ 2 * Bc.card * 2 ^ DB := Nat.mul_le_mul_right _ hbig'
              _ = Bc.card * 2 ^ (DB + 1) := by rw [pow_succ]; ring
          szO := hinv.szR }
      obtain ⟨T, hT, hd⟩ := cascade Rel d m q (2 * l.ccCost) hpar hm hq J.card 2 Bc A J UB UA ρ
        (DB + 1) DA le_rfl (by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) hinv2
        (fun R' O' J' UR' UO' ρ' DR' DO' hR' hO' hinv' => by
          obtain ⟨T, hT, hd⟩ := simulate Rel d m q hpar hm hq l O' R' J' UO' UR' ρ' DO' DR'
            hinv'.swap (by
              intro x hx y hy
              have hyB := hR' hy
              have hgy : ¬ g y = true := (Finset.mem_filter.mp hyB).2
              have := hP x (hO' hx) y (hBcB hyB)
              simpa [DetCommProtocol.eval, hgy] using this)
          exact ⟨T, hT, by omega⟩)
      refine ⟨T, hT, ?_⟩
      have : l.ccCost ≤ max l.ccCost r.ccCost := le_max_left _ _
      omega

/-! ## Section 6: The root rectangle and the lifting theorem -/

/-- The full cube `({0,1}^b)^n` has `2^{bn}` points. -/
theorem card_univ_blocks : (univ : Finset (Fin n → Fin b → Bool)).card = 2 ^ (b * n) := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul]

/-- The root rectangle `({0,1}^b)^n × ({0,1}^b)^n` with every coordinate free satisfies the
simulation invariant with zero deficits, provided `d ≤ b`. -/
theorem root_inv (d : ℕ) (hdb : d ≤ b) :
    SimInv n b d 1 (univ : Finset (Fin n → Fin b → Bool)) univ univ univ univ (fun _ => false)
      0 0 := by
  have hdense : DenseOn (univ : Finset (Fin n)) d 1 (univ : Finset (Fin n → Fin b → Bool)) := by
    intro S _ x _
    have hag : AgreeOutside (univ \ S) (fiberOn S (univ : Finset (Fin n → Fin b → Bool)) x) := by
      intro x' hx' x'' hx'' i hi
      have hiS : i ∈ S := by
        by_contra h
        exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩)
      rw [((mem_fiberOn S univ x x').mp hx').2 i hiS, ((mem_fiberOn S univ x x'').mp hx'').2 i hiS]
    have hle := card_le_of_agreeOutside hag
    have hcS : (univ \ S).card = n - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hSn : S.card ≤ n := by
      have := Finset.card_le_univ S
      simpa using this
    rw [hcS] at hle
    rw [one_mul, card_univ_blocks]
    calc fibc S univ x * 2 ^ (d * S.card) ≤ 2 ^ (b * (n - S.card)) * 2 ^ (b * S.card) :=
          Nat.mul_le_mul hle (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hdb))
      _ = 2 ^ (b * n) := by
          rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hSn]
  have hne : (univ : Finset (Fin n → Fin b → Bool)).Nonempty := Finset.univ_nonempty
  have hsz : 2 ^ (b * (univ : Finset (Fin n)).card) ≤
      (univ : Finset (Fin n → Fin b → Bool)).card * 2 ^ 0 := by
    rw [card_univ_blocks, Finset.card_univ, Fintype.card_fin, pow_zero, mul_one]
  exact
    { Rne := hne
      One := hne
      Rdense := hdense
      Odense := hdense
      cons := fun _ _ _ _ i hi => absurd (Finset.mem_univ i) hi
      JR := subset_rfl
      JO := subset_rfl
      agR := fun _ _ _ _ i hi => absurd (Finset.mem_univ i) hi
      agO := fun _ _ _ _ i hi => absurd (Finset.mem_univ i) hi
      szR := hsz
      szO := hsz }

/-- **Deterministic lifting with the inner-product gadget (explicit parameters).** Suppose the
per-block parameters satisfy `2^b · 2^{2m} · 2^{n+1} ≤ 2^{2d}`, `8 n ≤ 2^m`, and
`q + d + 3 = b`. If the lifted search problem `S ∘ IP_b^n` has a deterministic protocol of cost
`c`, then `S` has a decision tree of depth at most `2c / q`. -/
theorem ip_lifting_rel {α : Type} (Rel : (Fin n → Bool) → α → Prop) (d m q c : ℕ)
    (hpar : 2 ^ b * (2 ^ m) ^ 2 * 2 ^ (n + 1) ≤ (2 ^ d) ^ 2) (hm : 8 * n ≤ 2 ^ m)
    (hq : q + d + 3 = b) (h : HasRelCCCost (liftedIPRel (b := b) Rel) c) :
    ∃ T : QueryDT n α, dtSolvesRel T Rel ∧ q * dtDepth T ≤ 2 * c := by
  obtain ⟨P, hcost, hsolve⟩ := h
  obtain ⟨T, hT, hd⟩ := simulate Rel d m q hpar hm hq P univ univ univ univ univ
    (fun _ => false) 0 0 (root_inv d (by omega)) (fun x _ y _ => hsolve x y)
  refine ⟨T, fun z => hT z (fun i hi => absurd (Finset.mem_univ i) hi), ?_⟩
  omega

/-- **Deterministic lifting with a linear-size inner-product gadget.** If `8 n ≤ 2^m` and the
block length satisfies `b ≥ 2n + 4m + 16`, then every cost-`c` protocol for `S ∘ IP_b^n` yields a
decision tree for `S` with `b · depth ≤ 8 c`, i.e. `D^{dt}(S) · b ≤ 8 · D^{cc}(S ∘ IP_b^n)`. -/
theorem ip_lifting_linear_gadget {α : Type} (Rel : (Fin n → Bool) → α → Prop) (m c : ℕ)
    (hm : 8 * n ≤ 2 ^ m) (hb : 2 * n + 4 * m + 16 ≤ b)
    (h : HasRelCCCost (liftedIPRel (b := b) Rel) c) :
    ∃ T : QueryDT n α, dtSolvesRel T Rel ∧ b * dtDepth T ≤ 8 * c := by
  obtain ⟨d, hd⟩ : ∃ d, d = (b + n + 2 * m + 2) / 2 := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = b - d - 3 := ⟨_, rfl⟩
  have hq : q + d + 3 = b := by omega
  have hpar : 2 ^ b * (2 ^ m) ^ 2 * 2 ^ (n + 1) ≤ (2 ^ d) ^ 2 := by
    have e1 : 2 ^ b * (2 ^ m) ^ 2 * 2 ^ (n + 1) = 2 ^ (b + 2 * m + n + 1) := by ring
    have e2 : (2 ^ d) ^ 2 = 2 ^ (2 * d) := by ring
    rw [e1, e2]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨T, hT, hdT⟩ := ip_lifting_rel Rel d m q c hpar hm hq h
  refine ⟨T, hT, ?_⟩
  have h4 : b ≤ 4 * q := by omega
  calc b * dtDepth T ≤ 4 * q * dtDepth T := Nat.mul_le_mul_right _ h4
    _ = 4 * (q * dtDepth T) := by ring
    _ ≤ 4 * (2 * c) := Nat.mul_le_mul_left _ hdT
    _ = 8 * c := by ring

/-- The lifting theorem phrased with `HasRelDTDepth`: `D^{dt}(S) ≤ 8c / b`. -/
theorem ip_lifting_rel_depth {α : Type} (Rel : (Fin n → Bool) → α → Prop) (m c : ℕ)
    (hm : 8 * n ≤ 2 ^ m) (hb : 2 * n + 4 * m + 16 ≤ b)
    (h : HasRelCCCost (liftedIPRel (b := b) Rel) c) : HasRelDTDepth Rel (8 * c / b) := by
  obtain ⟨T, hT, hd⟩ := ip_lifting_linear_gadget Rel m c hm hb h
  refine ⟨T, ?_, hT⟩
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
  exact hd

/-- **Two-sided characterization.** For block length `b ≥ 2n + 4m + 16` with `8n ≤ 2^m`, the
deterministic communication complexity of `S ∘ IP_b^n` is `Θ(D^{dt}(S) · b)`: a depth-`t`
decision tree gives a protocol of cost `t (b + 1)`, and a cost-`c` protocol gives a decision tree
of depth `t` with `t b ≤ 8c`. -/
theorem ip_lifting_two_sided {α : Type} (Rel : (Fin n → Bool) → α → Prop) (m : ℕ)
    (hm : 8 * n ≤ 2 ^ m) (hb : 2 * n + 4 * m + 16 ≤ b) :
    (∀ t, HasRelDTDepth Rel t → HasRelCCCost (liftedIPRel (b := b) Rel) (t * (b + 1))) ∧
    (∀ c, HasRelCCCost (liftedIPRel (b := b) Rel) c →
      ∃ T : QueryDT n α, dtSolvesRel T Rel ∧ b * dtDepth T ≤ 8 * c) :=
  ⟨fun t ht => liftedIPRel_cc_upper_bound Rel t ht,
    fun c hc => ip_lifting_linear_gadget Rel m c hm hb hc⟩

/-- **Lifting for Boolean (or any-valued) functions.** If `f ∘ IP_b^n` has a cost-`c` protocol,
then `f` has a decision tree `T` with `b · depth(T) ≤ 8c`. -/
theorem ip_lifting_fn {α : Type} (f : (Fin n → Bool) → α) (m c : ℕ)
    (hm : 8 * n ≤ 2 ^ m) (hb : 2 * n + 4 * m + 16 ≤ b)
    (h : HasCCCost (liftedIPFn (b := b) f) c) :
    ∃ T : QueryDT n α, dtComputeFn T f ∧ b * dtDepth T ≤ 8 * c := by
  obtain ⟨P, hcost, hcomp⟩ := h
  have hrel : HasRelCCCost (liftedIPRel (b := b) (fun z a => f z = a)) c :=
    ⟨P, hcost, fun x y => (hcomp x y).symm⟩
  obtain ⟨T, hT, hd⟩ := ip_lifting_linear_gadget (fun z a => f z = a) m c hm hb hrel
  exact ⟨T, fun z => (hT z).symm, hd⟩

/-! ## Section 7: Exact lifting for parity via discrepancy -/

/-- Parity of a Boolean string, as the inner product with the all-ones string. -/
def parityFn (z : Fin n → Bool) : Bool := ip z (fun _ => true)

/-- Against the all-true bit the one-bit character is the sign: `(-1)^{a ∧ 1} = (-1)^a`. -/
theorem chiBit_true (a : Bool) : chiBit a true = sgn a := by
  cases a <;> rfl

/-- The sign of lifted parity is the full blockwise character:
`(-1)^{XOR_n(IP_b^n(x, y))} = χ_{[n]}(x, y)`. -/
theorem sgn_parity_liftIP (x y : Fin n → Fin b → Bool) :
    sgn (parityFn (liftIP x y)) = chiS univ x y := by
  unfold parityFn
  rw [← chi_eq_sgn_ip]
  unfold chi chiS liftIP
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [chiBit_true, ← chi_eq_sgn_ip]

/-- On the full block set, the fiber of a point is the point itself. -/
theorem fibc_univ_self (A : Finset (Fin n → Fin b → Bool)) (x : Fin n → Fin b → Bool)
    (hx : x ∈ A) : fibc univ A x = 1 := by
  rw [fibc, Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext x'
  rw [mem_fiberOn, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    funext i
    exact h i (Finset.mem_univ i)
  · rintro rfl
    exact ⟨hx, fun _ _ => rfl⟩

/-- **Monochromatic rectangles of lifted parity are small.** If a protocol computes
`XOR_n ∘ IP_b^n` on a rectangle `A × B`, then `|A| |B| ≤ (#leaves) · 2^{bn}`. -/
theorem parity_rect_bound :
    ∀ (P : DetCommProtocol (Fin n → Fin b → Bool) (Fin n → Fin b → Bool) Bool)
      (A B : Finset (Fin n → Fin b → Bool)),
      (∀ x ∈ A, ∀ y ∈ B, P.eval x y = parityFn (liftIP x y)) →
      (A.card : ℝ) * B.card ≤ P.leafCount * (2 : ℝ) ^ (b * n)
  | .leaf o, A, B, hP => by
    have hcorr : corr univ A B = sgn o * (A.card * B.card) := by
      unfold corr
      have : ∀ x ∈ A, ∀ y ∈ B, chiS univ x y = sgn o := by
        intro x hx y hy
        rw [← sgn_parity_liftIP, ← hP x hx y hy]
        rfl
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => this x hx y hy]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    have hA1 : ∑ x ∈ A, (fibc univ A x : ℝ) = A.card := by
      calc ∑ x ∈ A, (fibc univ A x : ℝ) = ∑ _x ∈ A, (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => by rw [fibc_univ_self A x hx, Nat.cast_one]
        _ = A.card := by simp
    have hB1 : ∑ y ∈ B, (fibc univ B y : ℝ) = B.card := by
      calc ∑ y ∈ B, (fibc univ B y : ℝ) = ∑ _y ∈ B, (1 : ℝ) :=
            Finset.sum_congr rfl fun y hy => by rw [fibc_univ_self B y hy, Nat.cast_one]
        _ = B.card := by simp
    have hL := block_lindsey_sq (ι := Fin b) univ A B
    rw [hA1, hB1, Fintype.card_fin, Finset.card_univ, Fintype.card_fin, ← pow_mul] at hL
    have hsq : (sgn o) ^ 2 = 1 := by rw [sq, sgn_sq]
    have hcorr2 : (∑ x ∈ A, ∑ y ∈ B, chiS univ x y) ^ 2 = ((A.card : ℝ) * B.card) ^ 2 := by
      have h := hcorr
      unfold corr at h
      rw [h, mul_pow, hsq, one_mul]
    rw [hcorr2] at hL
    have hP0 : (0 : ℝ) ≤ (A.card : ℝ) * B.card := by positivity
    simp only [DetCommProtocol.leafCount, Nat.cast_one, one_mul]
    by_cases hz : (A.card : ℝ) * B.card = 0
    · rw [hz]
      positivity
    · have hpos : 0 < (A.card : ℝ) * B.card := lt_of_le_of_ne hP0 (Ne.symm hz)
      have h2 : ((A.card : ℝ) * B.card) * ((A.card : ℝ) * B.card) ≤
          (2 : ℝ) ^ (b * n) * ((A.card : ℝ) * B.card) := by nlinarith [hL]
      exact le_of_mul_le_mul_right h2 hpos
  | .alice f l r, A, B, hP => by
    have hsplit : (A.filter fun x => f x = true).card + (A.filter fun x => ¬ f x = true).card =
        A.card := Finset.card_filter_add_card_filter_not _
    have h1 := parity_rect_bound r (A.filter fun x => f x = true) B (by
      intro x hx y hy
      have hfx := (Finset.mem_filter.mp hx).2
      have := hP x (Finset.mem_filter.mp hx).1 y hy
      simpa [DetCommProtocol.eval, hfx] using this)
    have h0 := parity_rect_bound l (A.filter fun x => ¬ f x = true) B (by
      intro x hx y hy
      have hfx := (Finset.mem_filter.mp hx).2
      have := hP x (Finset.mem_filter.mp hx).1 y hy
      simpa [DetCommProtocol.eval, hfx] using this)
    have hs : (A.card : ℝ) = (A.filter fun x => f x = true).card +
        (A.filter fun x => ¬ f x = true).card := by exact_mod_cast hsplit.symm
    simp only [DetCommProtocol.leafCount, Nat.cast_add]
    rw [hs]
    nlinarith
  | .bob g l r, A, B, hP => by
    have hsplit : (B.filter fun y => g y = true).card + (B.filter fun y => ¬ g y = true).card =
        B.card := Finset.card_filter_add_card_filter_not _
    have h1 := parity_rect_bound r A (B.filter fun y => g y = true) (by
      intro x hx y hy
      have hgy := (Finset.mem_filter.mp hy).2
      have := hP x hx y (Finset.mem_filter.mp hy).1
      simpa [DetCommProtocol.eval, hgy] using this)
    have h0 := parity_rect_bound l A (B.filter fun y => ¬ g y = true) (by
      intro x hx y hy
      have hgy := (Finset.mem_filter.mp hy).2
      have := hP x hx y (Finset.mem_filter.mp hy).1
      simpa [DetCommProtocol.eval, hgy] using this)
    have hs : (B.card : ℝ) = (B.filter fun y => g y = true).card +
        (B.filter fun y => ¬ g y = true).card := by exact_mod_cast hsplit.symm
    simp only [DetCommProtocol.leafCount, Nat.cast_add]
    rw [hs]
    nlinarith

/-- **Exact lifting for parity at every block length.** Every deterministic protocol computing
`XOR_n ∘ IP_b^n` communicates at least `n · b` bits. Since `D^{dt}(XOR_n) = n`, this is the
lifting bound `D^{cc}(XOR_n ∘ IP_b^n) ≥ D^{dt}(XOR_n) · b` with constant `1`, for every `b`. -/
theorem parity_ip_cc_lower_bound (c : ℕ) (h : HasCCCost (liftedIPFn (b := b) (parityFn (n := n))) c) :
    b * n ≤ c := by
  obtain ⟨P, hcost, hcomp⟩ := h
  have hrect := parity_rect_bound P univ univ (fun x _ y _ => hcomp x y)
  rw [card_univ_blocks] at hrect
  have hleaf : (P.leafCount : ℝ) ≤ 2 ^ c := by
    have := (DetCommProtocol.leafCount_le_two_pow_ccCost P).trans
      (Nat.pow_le_pow_right (by norm_num) hcost)
    exact_mod_cast this
  push_cast at hrect
  have hpos : (0 : ℝ) < 2 ^ (b * n) := by positivity
  have h2 : (2 : ℝ) ^ (b * n) * 2 ^ (b * n) ≤ 2 ^ c * 2 ^ (b * n) :=
    hrect.trans (mul_le_mul_of_nonneg_right hleaf hpos.le)
  have h3 : (2 : ℝ) ^ (b * n) ≤ 2 ^ c := le_of_mul_le_mul_right h2 hpos
  have h4 : 2 ^ (b * n) ≤ 2 ^ c := by exact_mod_cast h3
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h4

end PNP.CFKMPLowDiscrepancyLiftingTheorem
