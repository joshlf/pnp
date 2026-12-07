/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AH92ExtendedLowHierarchyCore
import PNP.AH92AbsoluteSparseEL2LowerBoundCore

/-!
# Allender–Hemachandra (1992): Relativized Lower Bounds for the Low Hierarchy and Sharpness

This module proves the relativized lower bounds for Schöning's low hierarchy from Eric Allender
and Lane A. Hemachandra, *"Lower bounds for the low hierarchy"*, *Journal of the ACM*
**39**(1):234–251 (January 1992), `doi:10.1145/147508.147546`, together with sharpness theorems
for the absolute lower bound of the preceding module.

## Main Components

1. **The unary slice language (Section 1).** `unarySlice A = U(A) = {1^n | A ∩ {0,1}^n ≠ ∅}`,
   the prober `sliceProber`, `unarySlice_inNP`, the density promise `DensityPromise`, and
   `unarySlice_inRP` / `unarySlice_inBPP` under the promise.
2. **Counting unqueried strings (Section 2).** `unqueriedCount`, `unqueriedCount_ge`, and
   `unqueriedCount_exact`.
3. **Flagship Theorem 2A (Section 3).** The promise oracle `aRp` and
   `ah92_rel_bpp_inter_np_not_L1`: some oracle `A` and language `L` satisfy `L ∈ RP^A`,
   `L ∈ BPP^A`, `L ∈ NP^A`, and `L ∉ co-NP^A`, hence `L ∉ L_1^A`.
4. **Flagship Theorem 2B (Section 4).** The sparse oracle `aTally` and
   `ah92_rel_tally_inter_np_not_L1`: the tally set `U(A)` lies in `NP^A` but not in `L_1^A`.
5. **General containments (Section 5).** `inRP_sub_inNP` and `inRP_sub_inBPP` (two-fold
   amplification), so `RP^A ⊆ BPP^A ∩ NP^A` for every `A` (`ah92_rel_rp_not_L1`).
6. **Flagship Theorem 3, sharpness (Section 6).** `sat_query_invariance_sharpness`: with the
   `NP^S`-complete set `univNPRel S` in place of the fixed `SAT`, every set would satisfy
   `Σ_2^{P,S} ⊆ NP^{S ⊕ univNPRel S}`; and `rp_density_half_sharpness`: the exact query
   threshold for the `RP` density `1/2`.
7. **Kernel-checked witnesses (Section 7).** Concrete `n = 3` fooling witnesses for the
   single-word and the dense flip, verified by `decide`.

## Scope Notes

- **Reading of the relativized bounds.** The upper bounds `BPP ∩ NP ⊆ L_2` and
  `TALLY ∩ NP ⊆ L_2` for Schöning's low hierarchy relativize. The formal content here is the
  existence of oracles relative to which the corresponding statements with `L_1` fail; the
  conclusion that no relativizing argument can improve `L_2` to `L_1` is the standard reading
  of such oracles and is not itself a formal statement.
- **Density promise.** The promise oracle keeps every slice empty or of density at least
  `3/4` rather than `1/2`, so that the single prober witnesses membership in `RP^A` (threshold
  `1/2`) and in `BPP^A` (threshold `2/3`) at once. The role of the threshold `1/2` is isolated
  in `rp_density_half_sharpness`.
- **First level.** Non-membership in `L_1^A` is derived from non-membership in `co-NP^A`
  through `inLowRel_one_sub`; the exact characterization `L_1^A = NP^A ∩ co-NP^A` is
  `inLowRel_one_iff`.
-/

set_option autoImplicit false

namespace PNP.AH92

/-! ## Section 1: The Unary Slice Language `U(A)` and Its Prober -/

/-- Test language `U(A) := {1^n | ∃ w ∈ {0,1}^n, A w = true}`: the unary lengths at which `A`
has a nonempty slice. -/
def unarySlice (A : Lang) : Lang :=
  fun x => x.all id && (allWords x.length).any A

/-- Membership in `U(A)`. -/
theorem unarySlice_iff (A : Lang) (x : Word) :
    unarySlice A x = true ↔
      x.all id = true ∧ ∃ w : Word, w.length = x.length ∧ A w = true := by
  unfold unarySlice
  rw [Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  simp only [List.any_eq_true, mem_allWords]

/-- `U(A)` is a tally set for every oracle `A`. -/
theorem unarySlice_isTally (A : Lang) : IsTally (unarySlice A) := by
  intro w hw b hb
  have h := ((unarySlice_iff A w).mp hw).1
  simpa using List.all_eq_true.mp h b hb

/-- On the unary word `1^n`, the complement of `U(A)` holds iff the length-`n` slice of `A` is
empty. -/
theorem compLang_unarySlice_unary (A : Lang) (n : Nat) :
    compLang (unarySlice A) (unary n) = true ↔ ∀ w : Word, w.length = n → A w = false := by
  unfold compLang
  rw [Bool.not_eq_true', ← Bool.not_eq_true, unarySlice_iff]
  simp

/-- Number of members of `A` of length exactly `n`. -/
def sliceCount (A : Lang) (n : Nat) : Nat := (allWords n).countP A

/-- The slice count vanishes iff the slice is empty. -/
theorem sliceCount_eq_zero (A : Lang) (n : Nat) :
    sliceCount A n = 0 ↔ ∀ w : Word, w.length = n → A w = false := by
  unfold sliceCount
  rw [List.countP_eq_zero]
  simp only [mem_allWords, Bool.not_eq_true]

/-- Prober for `U(A)`: on `pairWord x r`, accept iff `x` is unary and the tail of `r` is a
member of `A` of length `|x|`. It serves simultaneously as an `NP^A` verifier and as an
`RP^A`/`BPP^A` machine with `|x| + 1` random bits. -/
def sliceProber : OracleProg :=
  andP (.comp (.prim .isUnary) fstP)
    (andP (lenEqP (.comp (.prim .tail) sndP) fstP) (.comp .query (.comp (.prim .tail) sndP)))

/-- Acceptance of the prober. -/
theorem accepts_sliceProber (A : Oracle) (x r : Word) :
    accepts sliceProber A (pairWord x r) =
      (x.all id && (decide (r.tail.length = x.length) && A r.tail)) := by
  simp [sliceProber]

/-- **`U(A) ∈ NP^A` for every oracle `A`.** -/
theorem unarySlice_inNP (A : Lang) : InNP A (unarySlice A) := by
  refine inNP_iff.mpr ⟨sliceProber, PolyBound.lin, fun x => ?_⟩
  rw [unarySlice_iff]
  simp only [accepts_sliceProber, PolyBound.eval_lin, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, w, hw, hA⟩
    exact ⟨false :: w, by simp [hw], hu, by simpa using hw, by simpa using hA⟩
  · rintro ⟨w, _, hu, hw, hA⟩
    exact ⟨hu, w.tail, hw, hA⟩

/-- Counting over words of length `n + 1` a predicate of the tail doubles the count over words
of length `n`. -/
theorem countP_tail_allWords (f : Word → Bool) (n : Nat) :
    (allWords (n + 1)).countP (fun r => f r.tail) = 2 * (allWords n).countP f := by
  simp only [allWords, List.countP_append, List.countP_map]
  have h : ∀ b : Bool, ((fun r : Word => f r.tail) ∘ List.cons b) = f := fun b => rfl
  rw [h false, h true]
  omega

/-- On a unary input `1^n`, the prober accepts exactly `2 * |A ∩ {0,1}^n|` of its `2 ^ (n + 1)`
random strings. -/
theorem acceptCount_sliceProber_unary (A : Oracle) (n : Nat) :
    acceptCount sliceProber A (unary n) (n + 1) = 2 * sliceCount A n := by
  unfold acceptCount sliceCount
  have h1 : (allWords (n + 1)).countP (fun r => accepts sliceProber A (pairWord (unary n) r)) =
      (allWords (n + 1)).countP (fun r => (fun v : Word => decide (v.length = n) && A v) r.tail) :=
    List.countP_congr (fun r _ => by simp [accepts_sliceProber])
  rw [h1, countP_tail_allWords (fun v : Word => decide (v.length = n) && A v) n]
  congr 1
  exact List.countP_congr (fun v hv => by simp [mem_allWords.mp hv])

/-- On a non-unary input the prober accepts no random string. -/
theorem acceptCount_sliceProber_nonunary (A : Oracle) {x : Word} (hx : ¬ x.all id = true)
    (m : Nat) : acceptCount sliceProber A x m = 0 := by
  unfold acceptCount
  rw [List.countP_eq_zero]
  intro r _
  simp [accepts_sliceProber, hx]

/-- Density promise on an oracle: every slice is either empty or contains at least three
quarters of all words of its length. -/
def DensityPromise (A : Lang) : Prop :=
  ∀ n : Nat, sliceCount A n = 0 ∨ 3 * 2 ^ n ≤ 4 * sliceCount A n

/-- Under the density promise, the prober places `U(A)` in `RP^A`. -/
theorem unarySlice_inRP {A : Lang} (hA : DensityPromise A) : InRP A (unarySlice A) := by
  refine ⟨sliceProber, clock sliceProber, PolyBound.lin, clockedBy_clock _, fun x => ?_⟩
  simp only [PolyBound.eval_lin]
  by_cases hu : x.all id = true
  · have hx := eq_unary_of_all hu
    rw [hx]
    simp only [unary_length]
    rw [acceptCount_sliceProber_unary]
    constructor
    · intro hmem
      obtain ⟨_, w, hw, hAw⟩ := (unarySlice_iff A _).mp hmem
      simp only [unary_length] at hw
      rcases hA x.length with h0 | hd
      · have := (sliceCount_eq_zero A x.length).mp h0 w hw
        rw [hAw] at this
        exact Bool.noConfusion this
      · rw [Nat.pow_succ]
        omega
    · intro hnon
      rcases hA x.length with h0 | hd
      · rw [h0]
      · exfalso
        have hne : sliceCount A x.length ≠ 0 := by
          have := Nat.one_le_two_pow (n := x.length)
          omega
        apply hne
        rw [sliceCount_eq_zero]
        intro w hw
        by_contra hAw
        have hmem : unarySlice A (unary x.length) = true :=
          (unarySlice_iff A _).mpr ⟨unary_all _, w, by simpa using hw, by simpa using hAw⟩
        rw [hnon] at hmem
        exact Bool.noConfusion hmem
  · have hf : unarySlice A x = false := by
      by_contra hne
      exact hu ((unarySlice_iff A x).mp (by simpa using hne)).1
    rw [hf, acceptCount_sliceProber_nonunary A hu]
    simp

/-- Under the density promise, the prober places `U(A)` in `BPP^A`. -/
theorem unarySlice_inBPP {A : Lang} (hA : DensityPromise A) : InBPP A (unarySlice A) := by
  refine ⟨sliceProber, clock sliceProber, PolyBound.lin, clockedBy_clock _, fun x => ?_⟩
  simp only [PolyBound.eval_lin]
  by_cases hu : x.all id = true
  · have hx := eq_unary_of_all hu
    rw [hx]
    simp only [unary_length]
    rw [acceptCount_sliceProber_unary]
    constructor
    · intro hmem
      obtain ⟨_, w, hw, hAw⟩ := (unarySlice_iff A _).mp hmem
      simp only [unary_length] at hw
      rcases hA x.length with h0 | hd
      · have := (sliceCount_eq_zero A x.length).mp h0 w hw
        rw [hAw] at this
        exact Bool.noConfusion this
      · rw [Nat.pow_succ]
        omega
    · intro hnon
      rcases hA x.length with h0 | hd
      · rw [h0]
        simp
      · exfalso
        have hne : sliceCount A x.length ≠ 0 := by
          have := Nat.one_le_two_pow (n := x.length)
          omega
        apply hne
        rw [sliceCount_eq_zero]
        intro w hw
        by_contra hAw
        have hmem : unarySlice A (unary x.length) = true :=
          (unarySlice_iff A _).mpr ⟨unary_all _, w, by simpa using hw, by simpa using hAw⟩
        rw [hnon] at hmem
        exact Bool.noConfusion hmem
  · have hf : unarySlice A x = false := by
      by_contra hne
      exact hu ((unarySlice_iff A x).mp (by simpa using hne)).1
    rw [hf, acceptCount_sliceProber_nonunary A hu]
    simp

/-! ## Section 2: Counting Unqueried Strings -/

/-- Number of words of length `n` that are not among the queried words `Q`. -/
def unqueriedCount (n : Nat) (Q : List Word) : Nat :=
  (allWords n).countP (fun v => decide (v ∉ Q))

/-- Number of words of length `n` that are among the queried words `Q`. -/
def queriedCount (n : Nat) (Q : List Word) : Nat :=
  (allWords n).countP (fun v => decide (v ∈ Q))

/-- Queried and unqueried words of length `n` partition `{0,1}^n`. -/
theorem unqueriedCount_add_queriedCount (n : Nat) (Q : List Word) :
    unqueriedCount n Q + queriedCount n Q = 2 ^ n := by
  unfold unqueriedCount queriedCount
  have h := List.length_eq_countP_add_countP (fun v : Word => decide (v ∈ Q)) (l := allWords n)
  rw [allWords_length] at h
  have h2 : (allWords n).countP (fun a => decide ¬ decide (a ∈ Q) = true) =
      (allWords n).countP (fun v => decide (v ∉ Q)) :=
    List.countP_congr (fun v _ => by simp)
  omega

/-- At most `|Q|` words of length `n` are queried. -/
theorem queriedCount_le (n : Nat) (Q : List Word) : queriedCount n Q ≤ Q.length := by
  unfold queriedCount
  rw [List.countP_eq_length_filter]
  have hnd : ((allWords n).filter (fun v => decide (v ∈ Q))).Nodup := (allWords_nodup n).filter _
  exact (hnd.subperm (fun v hv => by simpa using (List.mem_filter.mp hv).2)).length_le

/-- At least `2 ^ n - |Q|` words of length `n` remain unqueried. -/
theorem unqueriedCount_ge (n : Nat) (Q : List Word) : 2 ^ n ≤ unqueriedCount n Q + Q.length := by
  have h1 := unqueriedCount_add_queriedCount n Q
  have h2 := queriedCount_le n Q
  omega

/-- If the queried words are distinct words of length `n`, exactly `2 ^ n - |Q|` words of
length `n` remain unqueried. -/
theorem unqueriedCount_exact {n : Nat} {Q : List Word} (hnd : Q.Nodup)
    (hlen : ∀ v ∈ Q, v.length = n) : unqueriedCount n Q + Q.length = 2 ^ n := by
  have h1 := unqueriedCount_add_queriedCount n Q
  have h2 : queriedCount n Q = Q.length := by
    unfold queriedCount
    rw [List.countP_eq_length_filter]
    refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ((allWords_nodup n).filter _)
      hnd).mpr (fun v => ?_))
    simp only [List.mem_filter, mem_allWords, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hlen v h, h⟩⟩
  omega

/-! ## Section 3: Flagship Theorem 2A — `BPP^A ∩ NP^A ⊄ L_1^A` -/

/-- Dense stage policy against `co-NP^B` verifiers: if the `e`-th verifier has an accepted
witness on `1^{n_e}`, add every word of length `n_e` that the run on the first accepted witness
does not query; otherwise add nothing. -/
def rpAdd (e : Nat) (B : Oracle) : Oracle := fun v =>
  match findWitness (machineAt e).1 (machineAt e).2 (directCtx.wrap B) (unary (diagLen e)) with
  | none => false
  | some w => decide (v ∉ selQueries directCtx (machineAt e).1 B
      (pairWord (unary (diagLen e)) w))

/-- The dense stage policy adds nothing when the witness search fails. -/
theorem rpAdd_none {e : Nat} {B : Oracle}
    (h : findWitness (machineAt e).1 (machineAt e).2 (directCtx.wrap B) (unary (diagLen e)) =
      none) (v : Word) : rpAdd e B v = false := by
  unfold rpAdd
  rw [h]

/-- The dense stage policy adds exactly the unqueried words when the witness search
succeeds. -/
theorem rpAdd_some {e : Nat} {B : Oracle} {w : Word}
    (h : findWitness (machineAt e).1 (machineAt e).2 (directCtx.wrap B) (unary (diagLen e)) =
      some w) (v : Word) :
    rpAdd e B v = decide (v ∉ selQueries directCtx (machineAt e).1 B
      (pairWord (unary (diagLen e)) w)) := by
  unfold rpAdd
  rw [h]

/-- The dense stage policy is fooling for the direct context. -/
theorem rpAdd_fooling : Fooling directCtx rpAdd := by
  intro e B
  constructor
  · intro hnone v _
    exact rpAdd_none hnone v
  · intro w hw
    obtain ⟨hwl, _⟩ := findWitness_some hw
    have hcard := selQueries_card_lt directCtx e B (w := w) (by simpa using hwl)
    obtain ⟨v₀, hv₀, hnot⟩ := exists_unqueried (n := diagLen e)
      (Q := selQueries directCtx (machineAt e).1 B (pairWord (unary (diagLen e)) w)) (by omega)
    refine ⟨⟨v₀, mem_allWords.mp hv₀, ?_⟩, fun v hv => ?_⟩
    · rw [rpAdd_some hw]
      simp [hnot]
    · rw [rpAdd_some hw]
      simp [hv]

/-- **The promise oracle `A_rp`.** A computable stage construction whose every slice is either
empty or contains at least three quarters of all words of its length. -/
def aRp : Oracle := diagOracle rpAdd

/-- `A_rp` satisfies the density promise: each slice is empty or has density at least `3/4`
(in particular at least the `RP` threshold `1/2` and the `BPP` threshold `2/3`). -/
theorem aRp_densityPromise : DensityPromise aRp := by
  intro n
  by_cases hex : ∃ e : Nat, n = diagLen e
  · obtain ⟨e, rfl⟩ := hex
    have hat : ∀ v : Word, v.length = diagLen e →
        aRp v = rpAdd e (stageOracle diagLen rpAdd e) v :=
      fun v hv => limitOracle_at_len diagLen_lt rpAdd hv
    cases hfw : findWitness (machineAt e).1 (machineAt e).2
        (directCtx.wrap (stageOracle diagLen rpAdd e)) (unary (diagLen e)) with
    | none =>
      left
      rw [sliceCount_eq_zero]
      intro v hv
      rw [hat v hv]
      exact rpAdd_none hfw v
    | some w =>
      right
      obtain ⟨hwl, _⟩ := findWitness_some hfw
      have hcard := selQueries_card_lt directCtx e (stageOracle diagLen rpAdd e) (w := w)
        (by simpa using hwl)
      have hge := unqueriedCount_ge (diagLen e) (selQueries directCtx (machineAt e).1
        (stageOracle diagLen rpAdd e) (pairWord (unary (diagLen e)) w))
      have hcount : sliceCount aRp (diagLen e) = unqueriedCount (diagLen e)
          (selQueries directCtx (machineAt e).1 (stageOracle diagLen rpAdd e)
            (pairWord (unary (diagLen e)) w)) := by
        unfold sliceCount unqueriedCount
        refine List.countP_congr (fun v hv => ?_)
        rw [hat v (mem_allWords.mp hv), rpAdd_some hfw]
      rw [hcount]
      omega
  · left
    rw [sliceCount_eq_zero]
    intro v hv
    by_contra hne
    have ht : aRp v = true := by simpa using hne
    obtain ⟨e, _, he⟩ := stageOracle_length diagLen rpAdd (v := v) ht
    exact hex ⟨e, by rw [← hv, he]⟩

/-- **The fooling step.** `U(A_rp) ∉ co-NP^{A_rp}`: every `NP^A` verifier for the complement
errs on `1^n` at its own diagonalization length `n`. -/
theorem aRp_unarySlice_not_coNP : ¬ InCoNP aRp (unarySlice aRp) := by
  intro h
  obtain ⟨p, q, hp⟩ := inNP_iff.mp h
  obtain ⟨n, hn⟩ := diag_fools directCtx rpAdd rpAdd_fooling p q
  have h1 := hp (unary n)
  rw [compLang_unarySlice_unary, unary_length] at h1
  exact hn h1

/-- **Flagship Theorem 2A (`RP^A ⊆ BPP^A ∩ NP^A ⊄ L_1^A`).** There are an oracle `A` and a
language `L` with `L ∈ RP^A`, `L ∈ BPP^A`, and `L ∈ NP^A`, yet `L ∉ co-NP^A` and hence
`L ∉ L_1^A`. Consequently the upper bound `BPP ∩ NP ⊆ L_2` for Schöning's low hierarchy cannot
be improved to `L_1` by any relativizing argument. -/
theorem ah92_rel_bpp_inter_np_not_L1 :
    ∃ (A : Oracle) (L : Lang), InRP A L ∧ InBPP A L ∧ InNP A L ∧ ¬ InCoNP A L ∧
      ¬ InLowRel A 1 L :=
  ⟨aRp, unarySlice aRp, unarySlice_inRP aRp_densityPromise, unarySlice_inBPP aRp_densityPromise,
    unarySlice_inNP aRp, aRp_unarySlice_not_coNP,
    fun h => aRp_unarySlice_not_coNP (inLowRel_one_sub h).2⟩

/-! ## Section 4: Flagship Theorem 2B — `TALLY ∩ NP^A ⊄ L_1^A` -/

/-- **The sparse oracle `A_tally`.** The single-word diagonal oracle against `co-NP^A`
verifiers: at most one word per length. -/
def aTally : Oracle := diagOracle (singleAdd directCtx)

/-- `A_tally` has at most one word of each length. -/
theorem aTally_slice_le_one (m : Nat) : ((allWords m).filter aTally).length ≤ 1 :=
  diagSingle_slice_le_one directCtx m

/-- `A_tally` is sparse. -/
theorem aTally_isSparse : IsSparse aTally := isSparse_of_slices aTally_slice_le_one

/-- `U(A_tally) ∉ co-NP^{A_tally}`. -/
theorem aTally_unarySlice_not_coNP : ¬ InCoNP aTally (unarySlice aTally) := by
  intro h
  obtain ⟨p, q, hp⟩ := inNP_iff.mp h
  obtain ⟨n, hn⟩ := diag_fools directCtx (singleAdd directCtx) (singleAdd_fooling _) p q
  have h1 := hp (unary n)
  rw [compLang_unarySlice_unary, unary_length] at h1
  exact hn h1

/-- **Flagship Theorem 2B (`TALLY ∩ NP^A ⊄ L_1^A`).** There is an oracle `A` — which can even
be taken sparse — such that the tally set `U(A)` lies in `NP^A` but not in `L_1^A`. Hence
`TALLY ∩ NP ⊆ L_2` cannot be improved to `L_1` by any relativizing argument. -/
theorem ah92_rel_tally_inter_np_not_L1 :
    ∃ A : Oracle, IsSparse A ∧ IsTally (unarySlice A) ∧ InNP A (unarySlice A) ∧
      ¬ InCoNP A (unarySlice A) ∧ ¬ InLowRel A 1 (unarySlice A) :=
  ⟨aTally, aTally_isSparse, unarySlice_isTally aTally, unarySlice_inNP aTally,
    aTally_unarySlice_not_coNP, fun h => aTally_unarySlice_not_coNP (inLowRel_one_sub h).2⟩

/-! ## Section 5: General Containments `RP^A ⊆ NP^A` and `RP^A ⊆ BPP^A` -/

/-- **`RP^A ⊆ NP^A`.** A random string accepted by a one-sided-error machine is an `NP`
witness. -/
theorem inRP_sub_inNP {A : Oracle} {L : Lang} (h : InRP A L) : InNP A L := by
  obtain ⟨p, _, q, _, hp⟩ := h
  refine inNP_iff.mpr ⟨andP (lenEqP sndP (.comp (.prim (.pad q)) fstP)) p, q, fun x => ?_⟩
  simp only [accepts_andP, accepts_lenEqP, runProg_comp_val, runProg_prim_val, PrimOp.eval,
    sndWord_pairWord, fstWord_pairWord, unary_length, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hx
    have h1 := (hp x).1 hx
    have hpos : 0 < acceptCount p A x (q.eval x.length) := by
      have := Nat.one_le_two_pow (n := q.eval x.length)
      omega
    obtain ⟨r, hr, hacc⟩ := List.countP_pos_iff.mp hpos
    exact ⟨r, Nat.le_of_eq (mem_allWords.mp hr), mem_allWords.mp hr, hacc⟩
  · rintro ⟨w, _, hw, hacc⟩
    by_contra hne
    have hf : L x = false := by simpa using hne
    exact List.countP_eq_zero.mp ((hp x).2 hf) w (mem_allWords.mpr hw) hacc

/-- Words of length `m + k` are exactly the concatenations of a word of length `m` with a word
of length `k`, in canonical order. -/
theorem allWords_add (m k : Nat) :
    allWords (m + k) = (allWords m).flatMap (fun a => (allWords k).map (fun b => a ++ b)) := by
  induction m with
  | zero => simp [allWords]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [allWords, ih, List.flatMap_append, List.flatMap_map, List.map_flatMap,
      List.map_map]
    rfl

/-- A sum of a two-valued summand splits by counting. -/
theorem sum_map_ite_countP (g : Word → Bool) (N c : Nat) : ∀ l : List Word,
    (l.map (fun a => if g a = true then N else c)).sum =
      l.countP g * N + l.countP (fun a => !g a) * c
  | [] => by simp
  | a :: l => by
    have ih := sum_map_ite_countP g N c l
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.countP_cons]
    by_cases h : g a = true
    · simp only [h, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      ring
    · have h' : g a = false := by simpa using h
      simp only [h', Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      ring

/-- **Two-sample counting.** Among the words `r` of length `m + m`, the number for which `g`
holds on the first half or on the second half is `c * 2 ^ m + (2 ^ m - c) * c`, where `c` is the
number of words of length `m` satisfying `g`. -/
theorem countP_take_drop_allWords (g : Word → Bool) (m : Nat) :
    (allWords (m + m)).countP (fun r => g (r.take m) || g (r.drop m)) =
      (allWords m).countP g * 2 ^ m +
        (allWords m).countP (fun a => !g a) * (allWords m).countP g := by
  rw [allWords_add, List.countP_flatMap, ← sum_map_ite_countP]
  congr 1
  refine List.map_congr_left (fun a ha => ?_)
  have hl := mem_allWords.mp ha
  simp only [Function.comp_apply, List.countP_map]
  by_cases hga : g a = true
  · simp only [hga, ↓reduceIte]
    rw [← allWords_length m]
    exact List.countP_eq_length.mpr (fun b _ => by simp [List.take_left' hl, hga])
  · have hga' : g a = false := by simpa using hga
    simp only [hga', Bool.false_eq_true, ↓reduceIte]
    exact List.countP_congr (fun b _ => by simp [List.take_left' hl, List.drop_left' hl, hga'])

/-- Two-fold amplification of a probabilistic machine with `q.eval |x|` random bits: split the
random string at position `q.eval |x|` and accept iff the machine accepts with either part. -/
def twiceP (q : PolyBound) (p : OracleProg) : OracleProg :=
  orP (.comp p (.pair fstP (.comp (.prim .takeLen) (.pair (.comp (.prim (.pad q)) fstP) sndP))))
    (.comp p (.pair fstP (.comp (.prim .dropLen) (.pair (.comp (.prim (.pad q)) fstP) sndP))))

/-- Acceptance of the amplified machine. -/
theorem accepts_twiceP (q : PolyBound) (p : OracleProg) (A : Oracle) (x r : Word) :
    accepts (twiceP q p) A (pairWord x r) =
      (accepts p A (pairWord x (r.take (q.eval x.length))) ||
        accepts p A (pairWord x (r.drop (q.eval x.length)))) := by
  simp [twiceP]

/-- **`RP^A ⊆ BPP^A`.** Two independent runs of a one-sided-error machine accept members with
probability at least `3/4 ≥ 2/3` and non-members never. -/
theorem inRP_sub_inBPP {A : Oracle} {L : Lang} (h : InRP A L) : InBPP A L := by
  obtain ⟨p, _, q, _, hp⟩ := h
  refine ⟨twiceP q p, clock (twiceP q p), (PolyBound.const 2).mul q, clockedBy_clock _,
    fun x => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : Nat, m = q.eval x.length := ⟨_, rfl⟩
  have hq : ((PolyBound.const 2).mul q).eval x.length = m + m := by
    rw [PolyBound.eval_mul, PolyBound.eval_const, hm]
    omega
  have hpx := hp x
  rw [← hm] at hpx
  obtain ⟨hyes, hno⟩ := hpx
  have hcount : acceptCount (twiceP q p) A x (m + m) =
      acceptCount p A x m * 2 ^ m +
        (allWords m).countP (fun a => !accepts p A (pairWord x a)) * acceptCount p A x m := by
    unfold acceptCount
    rw [← countP_take_drop_allWords (fun a => accepts p A (pairWord x a)) m]
    exact List.countP_congr (fun r _ => by rw [accepts_twiceP, hm])
  have hpart : acceptCount p A x m +
      (allWords m).countP (fun a => !accepts p A (pairWord x a)) = 2 ^ m := by
    have h1 := List.length_eq_countP_add_countP (fun a : Word => accepts p A (pairWord x a))
      (l := allWords m)
    rw [allWords_length] at h1
    have h2 : (allWords m).countP (fun a => decide ¬ accepts p A (pairWord x a) = true) =
        (allWords m).countP (fun a => !accepts p A (pairWord x a)) :=
      List.countP_congr (fun v _ => by simp)
    unfold acceptCount
    omega
  rw [hq, hcount, Nat.pow_add]
  generalize acceptCount p A x m = c at hyes hno hpart ⊢
  generalize (allWords m).countP (fun a => !accepts p A (pairWord x a)) = d at hpart ⊢
  constructor
  · intro hx
    have h1 := hyes hx
    have hdc : d ≤ c := by omega
    have h2 := Nat.mul_le_mul_left d hdc
    rw [← hpart]
    nlinarith
  · intro hx
    rw [hno hx]
    simp

/-- **`RP^A ⊆ BPP^A ∩ NP^A` for every oracle `A`.** -/
theorem inRP_sub_inBPP_inter_inNP {A : Oracle} {L : Lang} (h : InRP A L) :
    InBPP A L ∧ InNP A L :=
  ⟨inRP_sub_inBPP h, inRP_sub_inNP h⟩

/-- **`RP^A ⊆ BPP^A ∩ NP^A`, yet `RP^A ⊄ L_1^A` for some `A`.** -/
theorem ah92_rel_rp_not_L1 :
    (∀ (A : Oracle) (L : Lang), InRP A L → InBPP A L ∧ InNP A L) ∧
      ∃ (A : Oracle) (L : Lang), InRP A L ∧ ¬ InLowRel A 1 L :=
  ⟨fun _ _ h => inRP_sub_inBPP_inter_inNP h, aRp, unarySlice aRp,
    unarySlice_inRP aRp_densityPromise, fun h => aRp_unarySlice_not_coNP (inLowRel_one_sub h).2⟩

/-! ## Section 6: Flagship Theorem 3 — Sharpness -/

/-- Queries to the `SAT` half of `S ⊕ SAT` are answered independently of `S`. -/
theorem join_univNP_right_independent (S S' : Oracle) (v : Word) :
    join S univNP (true :: v) = join S' univNP (true :: v) := rfl

/-- In the context `B ↦ B ⊕ U`, a query to the right half refers to no word of `B`, and a query
to the left half refers to exactly the queried word. -/
theorem joinCtx_sel (U : Oracle) (v : Word) :
    (joinCtx U).sel (true :: v) = none ∧ (joinCtx U).sel (false :: v) = some v :=
  ⟨rfl, rfl⟩

/-- With any `≤_m^p`-hard set `K` for `NP^S` on the right of the join, `coUnarySlice S` is
decidable in polynomial time relative to `S ⊕ K`. -/
theorem coUnarySlice_inP_of_hard {S K : Lang}
    (hK : ∀ L : Lang, InNP S L → PolyManyOneRed L K) : InP (join S K) (coUnarySlice S) := by
  have h1 : InNP S (compLang (coUnarySlice S)) :=
    (inSigmaP_one_iff S _).mp (coUnarySlice_in_PiP1 S)
  have h2 := inP_compl (inP_of_manyOne (hK _ h1))
  rw [compLang_compLang] at h2
  exact inP_trans (inP_join_right S K) h2

/-- **The oracle-dependent variant trivializes.** If `SAT` is replaced by the `NP^S`-complete set
`univNPRel S`, then `Σ_2^{P,S} ⊆ NP^{S ⊕ univNPRel S}` holds for every set `S` whatsoever. -/
theorem sigma2_sub_np_join_univNPRel (S : Lang) {L : Lang} (h : InSigmaP 2 S L) :
    InNP (join S (univNPRel S)) L := by
  obtain ⟨B, hB, hL⟩ := h
  have hB' : InP (join S (univNPRel S)) B :=
    inP_trans (inP_join_right S (univNPRel S))
      (inP_of_manyOne (univNPRel_hard S ((inSigmaP_one_iff S B).mp hB)))
  exact inNP_of_inP_oracle hB' hL

/-- **Fixed-Oracle-Independence Sharpness.** The join `S ⊕ SAT` with the *fixed* set `SAT` is
the exact pivot of the absolute lower bound:
1. `univNPRel S` is `≤_m^p`-complete for `NP^S`, for every `S`;
2. with `univNPRel S` in place of `SAT`, `coUnarySlice S` lies in `P^{S ⊕ univNPRel S}` and in
   `NP^{S ⊕ univNPRel S}`, and indeed all of `Σ_2^{P,S}` lies in `NP^{S ⊕ univNPRel S}`, for
   every `S`;
3. with the fixed `SAT`, `coUnarySlice S_diag ∉ NP^{S_diag ⊕ SAT}`;
4. the `SAT` half of `S ⊕ SAT` is answered independently of `S`;
5. consequently `univNPRel S_diag` is not polynomial-time Turing reducible to
   `S_diag ⊕ SAT`. -/
theorem sat_query_invariance_sharpness :
    (∀ S : Lang, InNP S (univNPRel S) ∧
      ∀ L : Lang, InNP S L → PolyManyOneRed L (univNPRel S)) ∧
    (∀ S : Lang, InP (join S (univNPRel S)) (coUnarySlice S) ∧
      InNP (join S (univNPRel S)) (coUnarySlice S) ∧
      ∀ L : Lang, InSigmaP 2 S L → InNP (join S (univNPRel S)) L) ∧
    ¬ InNP (join sDiag univNP) (coUnarySlice sDiag) ∧
    (∀ (S S' : Oracle) (v : Word), join S univNP (true :: v) = join S' univNP (true :: v)) ∧
    ¬ InP (join sDiag univNP) (univNPRel sDiag) := by
  refine ⟨fun S => ⟨univNPRel_inNP S, fun _ h => univNPRel_hard S h⟩,
    fun S => ⟨coUnarySlice_inP_of_hard (fun _ h => univNPRel_hard S h),
      inP_sub_inNP (coUnarySlice_inP_of_hard (fun _ h => univNPRel_hard S h)),
      fun _ h => sigma2_sub_np_join_univNPRel S h⟩,
    coUnarySlice_sDiag_not_inNP, join_univNP_right_independent, fun h => ?_⟩
  exact coUnarySlice_sDiag_not_inNP (inNP_of_inP_oracle
    (inP_join (inP_join_left sDiag univNP) h)
    (inP_sub_inNP (coUnarySlice_inP_of_hard (fun _ h => univNPRel_hard sDiag h))))

/-- **Density Threshold Sharpness.** At most `2 ^ (n - 1)` queried strings always leave at least
`2 ^ (n - 1)` unqueried strings of length `n` — the `RP` density threshold `1/2` — whereas
`2 ^ (n - 1) + 1` distinct queries of length `n` leave fewer than `2 ^ (n - 1)`. -/
theorem rp_density_half_sharpness :
    (∀ (n : Nat) (Q : List Word), 0 < n → Q.length ≤ 2 ^ (n - 1) →
      2 ^ (n - 1) ≤ unqueriedCount n Q) ∧
    (∀ n : Nat, 0 < n → ∃ Q : List Word, Q.length = 2 ^ (n - 1) + 1 ∧
      unqueriedCount n Q < 2 ^ (n - 1)) := by
  constructor
  · intro n Q hn hQ
    have h1 := unqueriedCount_ge n Q
    have h2 := Nat.two_pow_pred_add_two_pow_pred hn
    omega
  · intro n hn
    have h2 := Nat.two_pow_pred_add_two_pow_pred hn
    have h3 := Nat.one_le_two_pow (n := n - 1)
    have hlen : ((allWords n).take (2 ^ (n - 1) + 1)).length = 2 ^ (n - 1) + 1 := by
      rw [List.length_take, allWords_length]
      omega
    refine ⟨(allWords n).take (2 ^ (n - 1) + 1), hlen, ?_⟩
    have h4 := unqueriedCount_exact (n := n) (Q := (allWords n).take (2 ^ (n - 1) + 1))
      (List.Nodup.sublist (List.take_sublist _ _) (allWords_nodup n))
      (fun v hv => mem_allWords.mp (List.mem_of_mem_take hv))
    omega

/-! ## Section 7: Kernel-Checked `n = 3` Witnesses -/

/-- Three queried words of length `3`. -/
def q3 : List Word := [[false, false, false], [false, false, true], [false, true, false]]

/-- A concrete oracle program asking exactly the three queries `q3` on every input. -/
def probe3 : OracleProg :=
  .pair (.comp .query (constP [false, false, false]))
    (.pair (.comp .query (constP [false, false, true]))
      (.comp .query (constP [false, true, false])))

/-- The query trace of `probe3` is `q3`, on every oracle and input. -/
theorem probe3_queries (A : Oracle) (x : Word) : (runProg probe3 A x).queries = q3 := rfl

/-- The oracle containing exactly the word `w`. -/
def singletonOracle (w : Word) : Oracle := fun v => decide (v = w)

/-- **Sparse single-string fooling witness at `n = 3`.** With `q = 3 < 2 ^ 3 = 8` queried
strings, the first unqueried string is `w* = 011`; adding only `w*` yields a set with exactly one
word of length `3`, flips `coUnarySlice` at `1^3` from `true` to `false`, and leaves the run of
`probe3` unchanged. -/
theorem n3_sparse_fooling_witness :
    q3.length = 3 ∧ q3.length < 2 ^ 3 ∧
    firstUnqueried 3 q3 = some [false, true, true] ∧
    ((allWords 3).filter (singletonOracle [false, true, true])).length = 1 ∧
    coUnarySlice emptyOracle (unary 3) = true ∧
    coUnarySlice (singletonOracle [false, true, true]) (unary 3) = false ∧
    (∀ x : Word, runProg probe3 (singletonOracle [false, true, true]) x =
      runProg probe3 emptyOracle x) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun x => ?_⟩
  refine runProg_oracle_congr probe3 emptyOracle (singletonOracle [false, true, true]) x ?_
  rw [probe3_queries]
  decide

/-- **`RP` unqueried-complement flip witness at `n = 3`.** With `3` queried strings, `5 ≥ 4` of
the `8` strings of length `3` are unqueried, so the flipped slice meets the `RP` density
threshold `1/2`; flipping all unqueried strings changes `U(A)` at `1^3` from `false` to `true`
and leaves the run of `probe3` unchanged. With `2 ^ 2 + 1 = 5` queries only `3 < 4` strings
remain, and with a single query `7` of `8` strings remain, meeting the `3/4` promise. -/
theorem n3_rp_flip_witness :
    unqueriedCount 3 q3 = 5 ∧ 2 ^ 3 ≤ 2 * unqueriedCount 3 q3 ∧
    sliceCount (fun v => decide (v ∉ q3)) 3 = 5 ∧
    unarySlice emptyOracle (unary 3) = false ∧
    unarySlice (fun v => decide (v ∉ q3)) (unary 3) = true ∧
    (∀ x : Word, runProg probe3 (fun v => decide (v ∉ q3)) x = runProg probe3 emptyOracle x) ∧
    unqueriedCount 3 ((allWords 3).take 5) = 3 ∧
    unqueriedCount 3 [[false, false, false]] = 7 ∧ 3 * 2 ^ 3 ≤ 4 * 7 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun x => ?_, by decide,
    by decide, by decide⟩
  refine runProg_oracle_congr probe3 emptyOracle (fun v => decide (v ∉ q3)) x ?_
  rw [probe3_queries]
  decide

/-- **Flagship Theorem 3 (sharpness summary).** The fixed-oracle pivot, the density threshold,
and the kernel-checked `n = 3` witnesses, combined. -/
theorem ah92_sharpness_summary :
    (∀ S : Lang, InNP (join S (univNPRel S)) (coUnarySlice S)) ∧
    ¬ InNP (join sDiag univNP) (coUnarySlice sDiag) ∧
    (∀ (n : Nat) (Q : List Word), 0 < n → Q.length ≤ 2 ^ (n - 1) →
      2 ^ (n - 1) ≤ unqueriedCount n Q) ∧
    (∀ n : Nat, 0 < n → ∃ Q : List Word, Q.length = 2 ^ (n - 1) + 1 ∧
      unqueriedCount n Q < 2 ^ (n - 1)) ∧
    firstUnqueried 3 q3 = some [false, true, true] ∧ unqueriedCount 3 q3 = 5 :=
  ⟨fun S => (sat_query_invariance_sharpness.2.1 S).2.1, coUnarySlice_sDiag_not_inNP,
    rp_density_half_sharpness.1, rp_density_half_sharpness.2, n3_sparse_fooling_witness.2.2.1,
    n3_rp_flip_witness.1⟩

end PNP.AH92
