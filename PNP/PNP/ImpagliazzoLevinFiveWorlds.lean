import PNP.ImpagliazzoFiveWorldsCore

/-!
# Impagliazzo–Levin (1990) Hard `DistNP` from OWFs and Impagliazzo's (1995) Five Worlds

This module establishes the average-case hardness half of Impagliazzo's (1995) Five Worlds
landscape over the distributional complexity framework (`InAvgP`, `InHeurP`, `InHeurBPP`,
`ExistsOWF`, `ExistsPKC`) defined in `PNP.ImpagliazzoFiveWorldsCore`:

1. **Impagliazzo–Levin (`1990`) Uniform Worst-Case / `DistNP` Hard-on-Average Reduction:**
   From any `ExistsOWF` (`g : Word → Word`), the uniform padded `NP` problem
   `(ilLang G, uniformSampler)` is constructed and proven not to lie in `InHeurBPP` (nor
   `InHeurP` or `InAvgP`): any polynomial-time randomized heuristic `alg` with inverse-polynomial
   error rate `1 / m` yields a uniform `PPTAlg` `ilInvAlg` inverting `G.g` with probability
   `≥ 1 / poly(n)`, contradicting `IsOWF G.g` (`existsOWF_implies_distNP_not_in_heurBPP`,
   `existsOWF_implies_distNP_not_in_heurP`).

2. **Impagliazzo (`1995`) Five Worlds Partition (`Algorithmica`, `Heuristica`, `Pessiland`,
   `Minicrypt`, `Cryptomania`):**
   Formalizes the five mutually exclusive and exhaustive complexity worlds and derives the
   unconditional collapse and exclusion theorems (`inP_satWord_implies_algorithmica`,
   `owf_excludes_algorithmica_and_heuristica`, `pessiland_characterization`,
   `five_worlds_partition_universe`).

Literature context:
* Impagliazzo (1995), *A personal view of average-case complexity*, SCT 1995, pp. 134–147.
* Impagliazzo & Levin (1990), *No better ways to generate hard NP instances than picking
  uniformly at random*, FOCS 1990.
* Impagliazzo & Luby (1989), *One-way functions are essential for complexity based cryptography*,
  FOCS 1989.
* Håstad, Impagliazzo, Levin & Luby (1999), *A pseudorandom generator from any one-way function*,
  SICOMP 1999 (Leftover Hash Lemma).
* Constructive Lean 4 average-case Kolmogorov/MCSP foundations appear in `cslib-frontier`
  (`Computability/Kolmogorov/AverageCase.lean`, `Computability/MCSP/ZeroErrorAverageCase.lean`).
-/

namespace PNP.ImpagliazzoLevinFiveWorlds

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn CorePolyWitness
  corePolyTimeFn_iff_bmPolyTimeFn
  core_id core_const core_consBit core_tailW core_fst core_snd
  core_fst_of core_snd_of core_pair core_append core_eq core_iteBool core_comp)
open PNP.ImpagliazzoFiveWorldsCore

/-! ## Section 1: Prefix-Invariant `GF(2)` Hashing, Bucketing, and Isolation -/

private theorem list_take_append_eq {α : Type} {a b : List α} {k : Nat} (h : a.length = k) :
    (a ++ b).take k = a := by
  subst h; simp

private theorem list_drop_append_eq {α : Type} {a b : List α} {k : Nat} (h : a.length = k) :
    (a ++ b).drop k = b := by
  subst h; simp

private theorem log2_le_self : ∀ m : Nat, Nat.log2 m ≤ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      rcases lt_or_ge m 2 with h | h
      · have h0 : Nat.log2 m = 0 := by
          rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> decide
        omega
      · have hh : 2 ≤ m := h
        rw [Nat.log2_def]
        simp only [hh, ↓reduceIte]
        have hih := ih (m / 2) (by omega)
        omega

private theorem log2_succ_le : ∀ x : Nat, Nat.log2 (x + 1) ≤ x
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      have hh : 2 ≤ k + 2 + 1 := by omega
      rw [Nat.log2_def]
      simp only [hh, ↓reduceIte]
      have hle := log2_le_self ((k + 2 + 1) / 2)
      omega

/-- `gf2Hash d t (k₁ ++ k₂) x = gf2Hash d t k₁ x` whenever `k₁.length = t * (d + 1)`. -/
theorem gf2Hash_append_left (d t : Nat) (k₁ k₂ x : Word) (hk : k₁.length = t * (d + 1)) :
    gf2Hash d t (k₁ ++ k₂) x = gf2Hash d t k₁ x := by
  induction t generalizing k₁ with
  | zero => rfl
  | succ t ih =>
      have hle : d + 1 ≤ k₁.length := by rw [hk, Nat.succ_mul]; omega
      simp only [gf2Hash]
      rw [List.take_append_of_le_length hle, List.drop_append_of_le_length hle]
      congr 1
      apply ih
      rw [List.length_drop, hk, Nat.succ_mul]
      omega

/-- `gf2Hash d t (key.take (t * (d + 1))) x = gf2Hash d t key x` when `t * (d + 1) ≤ key.length`. -/
theorem gf2Hash_take_prefix (d t : Nat) (key x : Word) (hk : t * (d + 1) ≤ key.length) :
    gf2Hash d t (key.take (t * (d + 1))) x = gf2Hash d t key x := by
  have hlen : (key.take (t * (d + 1))).length = t * (d + 1) := by
    rw [List.length_take]; omega
  conv_rhs => rw [← List.take_append_drop (t * (d + 1)) key]
  exact (gf2Hash_append_left d t (key.take (t * (d + 1))) (key.drop (t * (d + 1))) x hlen).symm

/-- `natToWord k 0` is the all-`false` word of length `k`. -/
theorem natToWord_zero (k : Nat) : natToWord k 0 = List.replicate k false := by
  have hrep : ∀ n : Nat, List.replicate (n + 1) false = List.replicate n false ++ [false] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ihn =>
        change false :: List.replicate (n + 1) false = false :: (List.replicate n false ++ [false])
        rw [ihn]
  induction k with
  | zero => rfl
  | succ k ih =>
      change natToWord k (0 / 2) ++ [decide (0 % 2 = 1)] = List.replicate (k + 1) false
      rw [Nat.zero_div, ih, show decide (0 % 2 = 1) = false by decide, ← hrep k]

/-- Preimage fiber of `y` inside `wordsOfLen n` under padded `owfPadG G n (G.g ·)`. -/
def preFiber (G : OWFData) (n : Nat) (y : Word) : List Word :=
  (wordsOfLen n).filter fun x => decide (owfPadG G n (G.g x) = y)

/-- `preFiber G n y` is duplicate-free. -/
theorem preFiber_nodup (G : OWFData) (n : Nat) (y : Word) : (preFiber G n y).Nodup :=
  (wordsOfLen_nodup n).filter _

/-- Every `x ∈ preFiber G n y` has length `n` and `owfPadG G n (G.g x) = y`. -/
theorem mem_preFiber_iff (G : OWFData) (n : Nat) (y x : Word) :
    x ∈ preFiber G n y ↔ x.length = n ∧ owfPadG G n (G.g x) = y := by
  simp only [preFiber, List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq]

/-- Bucket list of `x ∈ wordsOfLen n` whose padded preimage fiber size lies in `[2^c, 2^(c+1))`. -/
def ilBucket (G : OWFData) (n c : Nat) : List Word :=
  (wordsOfLen n).filter fun x =>
    decide (Nat.log2 (preFiber G n (owfPadG G n (G.g x))).length = c)

private theorem log2_two_pow_eq (n : Nat) : Nat.log2 (2 ^ n) = n := by
  have hb := pow_log2_bounds (2 ^ n)
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have h1 : 2 ^ Nat.log2 (2 ^ n) ≤ 2 ^ n := hb.1 hpos
  have h2 : 2 ^ n < 2 ^ (Nat.log2 (2 ^ n) + 1) := hb.2
  have hl1 : Nat.log2 (2 ^ n) ≤ n := (Nat.pow_le_pow_iff_right (by decide)).mp h1
  have hl2 : n < Nat.log2 (2 ^ n) + 1 := (Nat.pow_lt_pow_iff_right (by decide)).mp h2
  omega

/-- Every `x ∈ wordsOfLen n` satisfies `Nat.log2 (preFiber G n (owfPadG G n (G.g x))).length ≤ n`. -/
theorem preFiber_log2_le (G : OWFData) {n : Nat} {x : Word} (_hx : x.length = n) :
    Nat.log2 (preFiber G n (owfPadG G n (G.g x))).length ≤ n := by
  have hle : (preFiber G n (owfPadG G n (G.g x))).length ≤ 2 ^ n := by
    calc (preFiber G n (owfPadG G n (G.g x))).length
        ≤ (wordsOfLen n).length := List.length_filter_le _ _
      _ = 2 ^ n := wordsOfLen_length n
  exact (nat_log2_le_of_le hle).trans_eq (log2_two_pow_eq n)

/-- Deduped list of padded OWF outputs appearing in bucket `ilBucket G n c`. -/
def ilBucketImages (G : OWFData) (n c : Nat) : List Word :=
  ((ilBucket G n c).map fun x => owfPadG G n (G.g x)).dedup

/-- `ilBucketImages G n c` is duplicate-free. -/
theorem ilBucketImages_nodup (G : OWFData) (n c : Nat) :
    (ilBucketImages G n c).Nodup :=
  List.nodup_dedup _

private theorem count_filter_sum_partition {α : Type} (xs : List α) (f : α → Nat)
    (m : Nat) (hf : ∀ x ∈ xs, f x < m) :
    xs.length = ((List.range m).map fun c => (xs.filter fun x => decide (f x = c)).length).sum := by
  induction xs with
  | nil =>
      simp only [List.length_nil, List.filter_nil]
      clear hf
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, List.map_nil, List.sum_nil, ← ih]
          simp
  | cons a as ih =>
      have hfa : f a < m := hf a (List.mem_cons_self ..)
      have ihas := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
      have hstep : ∀ (cs : List Nat),
          (cs.map (fun c => ((a :: as).filter fun x => decide (f x = c)).length)).sum =
          (cs.map (fun c => (as.filter fun x => decide (f x = c)).length)).sum +
            (cs.map (fun c => if f a = c then 1 else 0)).sum := by
        intro cs
        induction cs with
        | nil => simp
        | cons c cs ihc =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              List.map_cons, List.sum_cons, ihc]
            simp only [List.filter_cons]
            by_cases hc : f a = c
            · simp only [hc, decide_true, ↓reduceIte, List.length_cons]; omega
            · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      have hind : ((List.range m).map (fun c => if f a = c then 1 else 0)).sum = 1 := by
        have hswap : (List.range m).map (fun c => if f a = c then 1 else 0) =
            (List.range m).map (fun c => if c = f a then 1 else 0) :=
          List.map_congr_left fun c _ => by
            by_cases h : f a = c
            · simp [h]
            · simp [h, Ne.symm h]
        rw [hswap]
        exact fw_sum_indicator_eq (List.range m) (f a) List.nodup_range (List.mem_range.mpr hfa)
      rw [hstep (List.range m), hind, ← ihas, List.length_cons]

private theorem exists_bucket_sum_ge {α : Type} (xs : List α) (f : α → Nat) (N T : Nat)
    (hT : 1 ≤ T) (hsum : T ≤ (xs.map f).sum) (hlen : xs.length ≤ N) :
    ∃ x ∈ xs, T ≤ N * f x := by
  by_cases hem : xs = []
  · subst hem; simp at hsum; omega
  · have hmax : ∃ x ∈ xs, (xs.map f).sum ≤ xs.length * f x := by
      clear hsum hlen hT
      induction xs with
      | nil => exact absurd rfl hem
      | cons a as ih =>
          cases as with
          | nil => exact ⟨a, List.mem_cons_self .., by simp⟩
          | cons b bs =>
              have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
              obtain ⟨m, hm_mem, hm_le⟩ := ih hne
              by_cases hfa : f a ≤ f m
              · refine ⟨m, List.mem_cons_of_mem a hm_mem, ?_⟩
                simp only [List.map_cons, List.sum_cons, List.length_cons] at hm_le ⊢
                nlinarith
              · refine ⟨a, List.mem_cons_self .., ?_⟩
                simp only [List.map_cons, List.sum_cons, List.length_cons] at hm_le ⊢
                have : f m ≤ f a := by omega
                nlinarith [show (b :: bs).length * f m ≤ (b :: bs).length * f a from
                  Nat.mul_le_mul_left _ this]
    obtain ⟨x, hx, hle⟩ := hmax
    exact ⟨x, hx, hsum.trans (hle.trans (Nat.mul_le_mul_right _ hlen))⟩

/-- Pigeonhole bucket theorem for `OWFData`: at any `n`, there exists a density parameter
`cStar ≤ n` such that `ilBucketImages G n cStar` is duplicate-free, every `y ∈ Y` has length
`owfOutLen G n`, fiber bounds `2^cStar ≤ |preFiber G n y| < 2^(cStar+1)`, and
`2 ^ (n - cStar) ≤ 2 * (n + 1) * |Y|`. -/
theorem ilBucket_pigeonhole (G : OWFData) (n : Nat) :
    ∃ cStar : Nat, cStar ≤ n ∧
      let Y := ilBucketImages G n cStar
      Y.Nodup ∧
      (∀ y ∈ Y, y.length = owfOutLen G n ∧
        2 ^ cStar ≤ (preFiber G n y).length ∧
        (preFiber G n y).length < 2 ^ (cStar + 1)) ∧
      2 ^ (n - cStar) ≤ 2 * (n + 1) * Y.length := by
  let f : Word → Nat := fun x => Nat.log2 (preFiber G n (owfPadG G n (G.g x))).length
  have hpart := count_filter_sum_partition (wordsOfLen n) f (n + 1) fun x hx =>
    Nat.lt_succ_of_le (preFiber_log2_le G ((mem_wordsOfLen_iff n x).mp hx))
  rw [wordsOfLen_length] at hpart
  obtain ⟨cStar, hcMem, hcGe⟩ := exists_bucket_sum_ge (List.range (n + 1))
    (fun c => (ilBucket G n c).length) (n + 1) (2 ^ n) (Nat.one_le_pow n 2 (by decide))
    (by simpa [ilBucket, f] using hpart.le) (by simp)
  have hcLe : cStar ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hcMem)
  let Y := ilBucketImages G n cStar
  have hYprop : ∀ y ∈ Y, y.length = owfOutLen G n ∧
      2 ^ cStar ≤ (preFiber G n y).length ∧ (preFiber G n y).length < 2 ^ (cStar + 1) := by
    intro y hy
    have hy' : y ∈ (ilBucket G n cStar).map (fun x => owfPadG G n (G.g x)) :=
      List.mem_dedup.mp hy
    rcases List.mem_map.mp hy' with ⟨x, hx, rfl⟩
    simp only [ilBucket, List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq] at hx
    have hxg : (G.g x).length < owfOutLen G n := hx.1 ▸ owfData_g_len_lt G x
    have hpos : 0 < (preFiber G n (owfPadG G n (G.g x))).length :=
      List.length_pos_iff_ne_nil.mpr (List.ne_nil_of_mem
        ((mem_preFiber_iff G n _ x).mpr ⟨hx.1, rfl⟩))
    have hlog := pow_log2_bounds (preFiber G n (owfPadG G n (G.g x))).length
    refine ⟨owfPadG_len G hxg, ?_, ?_⟩
    · rw [← hx.2]; exact hlog.1 hpos
    · rw [← hx.2]; exact hlog.2
  have hnodup_sub_le : ∀ (xs ys : List Word), xs.Nodup → xs ⊆ ys → xs.length ≤ ys.length := by
    intro xs ys hnd hsub
    induction xs generalizing ys with
    | nil => simp
    | cons a as ih =>
        have ha : a ∈ ys := hsub (List.mem_cons_self ..)
        have hnd_as : as.Nodup := (List.nodup_cons.mp hnd).2
        have ha_nin : a ∉ as := (List.nodup_cons.mp hnd).1
        have hsub' : as ⊆ ys.erase a := fun z hz =>
          (List.mem_erase_of_ne (show z ≠ a from fun hza => ha_nin (by subst hza; exact hz))).mpr
            (hsub (List.mem_cons_of_mem a hz))
        have hle := ih (ys.erase a) hnd_as hsub'
        have her : (ys.erase a).length + 1 = ys.length := by
          rw [List.length_erase_of_mem ha]
          have hpos : 0 < ys.length := List.length_pos_iff_ne_nil.mpr (List.ne_nil_of_mem ha)
          omega
        simp only [List.length_cons]; omega
  have hcover : (ilBucket G n cStar).length ≤ (2 ^ (cStar + 1)) * Y.length := by
    have hsub : ilBucket G n cStar ⊆ Y.flatMap (fun y => preFiber G n y) := by
      intro x hx
      refine List.mem_flatMap.mpr ⟨owfPadG G n (G.g x), ?_, ?_⟩
      · exact List.mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · simp only [ilBucket, List.mem_filter, mem_wordsOfLen_iff, decide_eq_true_eq] at hx
        exact (mem_preFiber_iff G n _ x).mpr ⟨hx.1, rfl⟩
    have hnodup : (ilBucket G n cStar).Nodup := (wordsOfLen_nodup n).filter _
    have hle1 : (ilBucket G n cStar).length ≤ (Y.flatMap (fun y => preFiber G n y)).length :=
      hnodup_sub_le _ _ hnodup hsub
    have hle2 : (Y.flatMap (fun y => preFiber G n y)).length ≤
        (Y.map fun _ => 2 ^ (cStar + 1)).sum := by
      rw [List.length_flatMap]
      exact fw_sum_le Y _ _ fun y hy => Nat.le_of_lt (hYprop y hy).2.2
    rw [fw_sum_map_const, Nat.mul_comm] at hle2
    exact hle1.trans hle2
  have hmul : 2 ^ n ≤ (n + 1) * (2 ^ (cStar + 1) * Y.length) :=
    hcGe.trans (Nat.mul_le_mul_left _ hcover)
  have hpow : 2 ^ n = 2 ^ cStar * 2 ^ (n - cStar) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hcLe]
  rw [hpow, Nat.pow_succ] at hmul
  have hre : (n + 1) * (2 ^ cStar * 2 * Y.length) =
      2 ^ cStar * (2 * (n + 1) * Y.length) := by ring
  rw [hre] at hmul
  exact ⟨cStar, hcLe, ilBucketImages_nodup G n cStar, hYprop,
    Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos cStar)⟩

/-- Good isolation event for padded image `y₀` under key triple `(kG, kH, tail₁)`. -/
def ilGoodTriple (G : OWFData) (n cStar : Nat) (y₀ kG kH tail₁ : Word) : Prop :=
  let tG := n - cStar
  let tH := cStar + 4 * ilL n
  ∃ x' ∈ preFiber G n y₀, gf2Hash n tH kH x' = tail₁ ∧
    ∀ x₁ ∈ wordsOfLen n, x₁ ≠ x' →
      ¬ (gf2Hash (owfOutLen G n) tG kG (owfPadG G n (G.g x₁)) =
          gf2Hash (owfOutLen G n) tG kG y₀ ∧
        gf2Hash n tH kH x₁ = tail₁)

private noncomputable instance instDecidableIlGoodTriple (G : OWFData) (n cStar : Nat)
    (y₀ kG kH tail₁ : Word) : Decidable (ilGoodTriple G n cStar y₀ kG kH tail₁) :=
  Classical.propDecidable _

private theorem list_nodup_at_most_one_hit {α : Type} [DecidableEq α]
    (xs : List α) (hNodup : xs.Nodup) (x₀ : α) (P : α → Prop) [DecidablePred P]
    (huniq : ∀ x ∈ xs, P x → x = x₀) :
    (xs.map fun x => if P x then (1 : Int) else 0).sum ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha_nin : a ∉ as := (List.nodup_cons.mp hNodup).1
      have hsub := ih (List.nodup_cons.mp hNodup).2 fun x hx hpx =>
        huniq x (List.mem_cons_of_mem a hx) hpx
      by_cases hpa : P a
      · have hax : a = x₀ := huniq a (List.mem_cons_self ..) hpa
        have hzero : ∀ x ∈ as, P x → False := fun x hx hpx =>
          ha_nin ((hax ▸ huniq x (List.mem_cons_of_mem a hx) hpx) ▸ hx)
        have hsum0 : ∀ bs : List α, (∀ x ∈ bs, P x → False) →
            (bs.map fun x => if P x then (1 : Int) else 0).sum = 0 := by
          intro bs hbs
          induction bs with
          | nil => simp
          | cons b bs ihb =>
              have hpb : ¬ P b := fun hp => hbs b (List.mem_cons_self ..) hp
              simp [hpb, ihb (fun x hx => hbs x (List.mem_cons_of_mem b hx))]
        simp [hpa, hsum0 as hzero]
      · simp [hpa, hsub]

private theorem list_sum_int_ge_one_of_exists {α : Type} (xs : List α) (P : α → Prop)
    [DecidablePred P] (hex : ∃ x ∈ xs, P x) :
    (1 : Int) ≤ (xs.map fun x => if P x then (1 : Int) else 0).sum := by
  have h0 : ∀ ys : List α, 0 ≤ (ys.map fun x => if P x then (1 : Int) else 0).sum := fun ys =>
    List.sum_nonneg fun v hv => by
      rcases List.mem_map.mp hv with ⟨y, _, rfl⟩
      split_ifs <;> omega
  rcases hex with ⟨w, hw, hpw⟩
  induction xs with
  | nil => cases hw
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      cases List.mem_cons.mp hw with
      | inl hwa => subst hwa; simp [hpw, h0 as]
      | inr hwas =>
          have h1 := ih hwas
          split_ifs <;> omega

private theorem goodTriple_pointwise_lb (G : OWFData) (n cStar : Nat) (y₀ kG kH tail₁ : Word) :
    let d := owfOutLen G n
    let tG := n - cStar
    let tH := cStar + 4 * ilL n
    let Sy := preFiber G n y₀
    (Sy.map fun x' => if gf2Hash n tH kH x' = tail₁ then (1 : Int) else 0).sum -
      (Sy.map fun x' =>
        ((wordsOfLen n).map fun x₁ =>
          if x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
              gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
              gf2Hash n tH kH x₁ = tail₁
          then (1 : Int) else 0).sum).sum ≤
      if ilGoodTriple G n cStar y₀ kG kH tail₁ then 1 else 0 := by
  intro d tG tH Sy
  by_cases hG : ilGoodTriple G n cStar y₀ kG kH tail₁
  · simp only [hG, ↓reduceIte]
    obtain ⟨x₀, _, _, hx₀U⟩ := hG
    have h1 : (Sy.map fun x' => if gf2Hash n tH kH x' = tail₁ then (1 : Int) else 0).sum ≤ 1 := by
      refine list_nodup_at_most_one_hit Sy (preFiber_nodup G n y₀) x₀
        (fun x' => gf2Hash n tH kH x' = tail₁) fun x' hx' hxh => ?_
      by_contra hne
      have hx'mem : x' ∈ wordsOfLen n :=
        (mem_wordsOfLen_iff n x').mpr ((mem_preFiber_iff G n y₀ x').mp hx').1
      have hx'y : owfPadG G n (G.g x') = y₀ := ((mem_preFiber_iff G n y₀ x').mp hx').2
      exact hx₀U x' hx'mem hne ⟨congrArg _ hx'y, hxh⟩
    have h2 : 0 ≤ (Sy.map fun x' =>
        ((wordsOfLen n).map fun x₁ =>
          if x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
              gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
              gf2Hash n tH kH x₁ = tail₁
          then (1 : Int) else 0).sum).sum := by
      refine List.sum_nonneg fun s hs => ?_
      rcases List.mem_map.mp hs with ⟨x', _, rfl⟩
      refine List.sum_nonneg fun v hv => ?_
      rcases List.mem_map.mp hv with ⟨x₁, _, rfl⟩
      split_ifs <;> omega
    omega
  · simp only [hG, ↓reduceIte]
    have hsub : ∀ ys : List Word, (∀ x' ∈ ys, x' ∈ Sy) →
        (ys.map fun x' => if gf2Hash n tH kH x' = tail₁ then (1 : Int) else 0).sum ≤
        (ys.map fun x' =>
          ((wordsOfLen n).map fun x₁ =>
            if x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
                gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
                gf2Hash n tH kH x₁ = tail₁
            then (1 : Int) else 0).sum).sum := by
      intro ys hys
      induction ys with
      | nil => simp
      | cons x' xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hih := ih fun y hy => hys y (List.mem_cons_of_mem x' hy)
          by_cases hxh : gf2Hash n tH kH x' = tail₁
          · have hx'Sy : x' ∈ Sy := hys x' (List.mem_cons_self ..)
            have hex : ∃ x₁ ∈ wordsOfLen n, x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
                gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
                gf2Hash n tH kH x₁ = tail₁ := by
              have hfail : ¬ ∀ x₁ ∈ wordsOfLen n, x₁ ≠ x' →
                  ¬ (gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
                    gf2Hash n tH kH x₁ = tail₁) := fun hh =>
                hG ⟨x', hx'Sy, hxh, hh⟩
              push Not at hfail
              rcases hfail with ⟨x₁, hx₁mem, hx₁ne, hg, hh⟩
              exact ⟨x₁, hx₁mem, hx₁ne, hxh, hg, hh⟩
            have hge1 := list_sum_int_ge_one_of_exists (wordsOfLen n) _ hex
            simp only [hxh, ↓reduceIte] at hge1 ⊢
            exact add_le_add hge1 hih
          · have hnonneg : (0 : Int) ≤ ((wordsOfLen n).map fun x₁ =>
                if x₁ ≠ x' ∧ False ∧
                    gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
                    gf2Hash n tH kH x₁ = tail₁
                then (1 : Int) else 0).sum :=
              List.sum_nonneg fun v hv => by
                rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
                split_ifs <;> omega
            simp only [hxh, ↓reduceIte]
            exact add_le_add hnonneg hih
    have hterm := hsub Sy fun _ hx => hx
    omega

/-- Total number of `(kG, kH, tail₁)` triples satisfying `ilGoodTriple G n cStar y₀ kG kH tail₁`. -/
noncomputable def ilGoodHitCount (G : OWFData) (n cStar : Nat) (y₀ : Word) : Nat :=
  let d := owfOutLen G n
  let tG := n - cStar
  let tH := cStar + 4 * ilL n
  let KG := wordsOfLen (tG * (d + 1))
  let KH := wordsOfLen (tH * (n + 1))
  let ZH := wordsOfLen tH
  (KG.map fun kG => (KH.map fun kH =>
    (ZH.filter fun tail₁ => decide (ilGoodTriple G n cStar y₀ kG kH tail₁)).length).sum).sum

private theorem fw_sum_int_sub {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring

private theorem fw_sum_int_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (List.mem_cons_self ..))
        (ih fun y hy => h y (List.mem_cons_of_mem a hy))

private theorem fw_sum_nat_of_constant {α : Type} (xs : List α) (c : Nat) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = c) : (xs.map f).sum = xs.length * c := by
  have hmap : xs.map f = xs.map fun _ => c := List.map_congr_left h
  rw [hmap, fw_sum_map_const, Nat.mul_comm]

private theorem fw_sum_int_cast {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map fun x => (f x : Int)).sum = ((xs.map f).sum : Int) := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Int.natCast_add]

private theorem fw_sum_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

private theorem fw_sum_int_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

private theorem list_nodup_sub_le (xs ys : List Word) (hnd : xs.Nodup) (hsub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
      have ha : a ∈ ys := hsub (List.mem_cons_self ..)
      have hnd_as : as.Nodup := (List.nodup_cons.mp hnd).2
      have ha_nin : a ∉ as := (List.nodup_cons.mp hnd).1
      have hsub' : as ⊆ ys.erase a := fun z hz =>
        (List.mem_erase_of_ne (show z ≠ a from fun hza => ha_nin (by subst hza; exact hz))).mpr
          (hsub (List.mem_cons_of_mem a hz))
      have hle := ih (ys.erase a) hnd_as hsub'
      have her : (ys.erase a).length + 1 = ys.length := by
        rw [List.length_erase_of_mem ha]
        have hpos : 0 < ys.length := List.length_pos_iff_ne_nil.mpr (List.ne_nil_of_mem ha)
        omega
      simp only [List.length_cons]; omega

private theorem ilHit_sumB_le (G : OWFData) (n cStar : Nat) (y₀ : Word)
    (hc : cStar ≤ n) (hyLen : y₀.length = owfOutLen G n)
    (hSyUb : (preFiber G n y₀).length < 2 ^ (cStar + 1)) :
    let d := owfOutLen G n
    let tG := n - cStar
    let tH := cStar + 4 * ilL n
    let Sy := preFiber G n y₀
    let KG := wordsOfLen (tG * (d + 1))
    let KH := wordsOfLen (tH * (n + 1))
    let ZH := wordsOfLen tH
    (KG.map fun kG => (KH.map fun kH => (ZH.map fun tail₁ =>
      (Sy.map fun x' => ((wordsOfLen n).map fun x₁ =>
        if x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
            gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
            gf2Hash n tH kH x₁ = tail₁
        then 1 else 0).sum).sum).sum).sum).sum * 2 ^ (4 * ilL n) ≤
      3 * (Sy.length * 2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1))) := by
  intro d tG tH Sy KG KH ZH
  have hZswap : ∀ kG kH, (ZH.map fun tail₁ =>
      (Sy.map fun x' => ((wordsOfLen n).map fun x₁ =>
        if x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
            gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
            gf2Hash n tH kH x₁ = tail₁
        then 1 else 0).sum).sum).sum =
      (Sy.map fun x' => ((wordsOfLen n).map fun x₁ =>
        if x₁ ≠ x' ∧
            gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
            gf2Hash n tH kH x₁ = gf2Hash n tH kH x'
        then 1 else 0).sum).sum := by
    intro kG kH
    rw [fw_sum_comm ZH Sy]
    refine congrArg List.sum (List.map_congr_left fun x' _ => ?_)
    rw [fw_sum_comm ZH (wordsOfLen n)]
    refine congrArg List.sum (List.map_congr_left fun x₁ _ => ?_)
    by_cases hcond : x₁ ≠ x' ∧
        gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
        gf2Hash n tH kH x₁ = gf2Hash n tH kH x'
    · have hmap : (ZH.map fun tail₁ =>
          if x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
              gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
              gf2Hash n tH kH x₁ = tail₁
          then 1 else 0) =
          (ZH.map fun tail₁ => if tail₁ = gf2Hash n tH kH x' then 1 else 0) := by
        refine List.map_congr_left fun tail₁ _ => ?_
        by_cases ht : tail₁ = gf2Hash n tH kH x'
        · subst ht; simp [hcond]
        · simp [ht, Ne.symm ht]
      rw [hmap]
      simp only [eq_true hcond, ↓reduceIte]
      exact fw_sum_indicator_eq ZH (gf2Hash n tH kH x') (wordsOfLen_nodup tH)
        ((mem_wordsOfLen_iff tH _).mpr (gf2Hash_length n tH kH x'))
    · have hzero : (ZH.map fun tail₁ =>
          if x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
              gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
              gf2Hash n tH kH x₁ = tail₁
          then 1 else 0) = (ZH.map fun _ => 0) := by
        refine List.map_congr_left fun tail₁ _ => ?_
        have hnot : ¬ (x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
            gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
            gf2Hash n tH kH x₁ = tail₁) := fun hh =>
          hcond ⟨hh.1, hh.2.2.1, hh.2.2.2.trans hh.2.1.symm⟩
        simp [hnot]
      rw [hzero, fw_sum_map_const, Nat.mul_zero]
      simp only [eq_false hcond, ↓reduceIte]
  have hreord : (KG.map fun kG => (KH.map fun kH => (ZH.map fun tail₁ =>
      (Sy.map fun x' => ((wordsOfLen n).map fun x₁ =>
        if x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
            gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
            gf2Hash n tH kH x₁ = tail₁
        then 1 else 0).sum).sum).sum).sum).sum =
      (Sy.map fun x' => ((wordsOfLen n).map fun x₁ =>
        if x₁ = x' then 0 else
          (KG.filter fun kG =>
            decide (gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀)).length *
          (KH.filter fun kH =>
            decide (gf2Hash n tH kH x₁ = gf2Hash n tH kH x')).length).sum).sum := by
    have h1 : (KG.map fun kG => (KH.map fun kH => (ZH.map fun tail₁ =>
        (Sy.map fun x' => ((wordsOfLen n).map fun x₁ =>
          if x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
              gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
              gf2Hash n tH kH x₁ = tail₁
          then 1 else 0).sum).sum).sum).sum).sum =
        (KG.map fun kG => (KH.map fun kH =>
          (Sy.map fun x' => ((wordsOfLen n).map fun x₁ =>
            if x₁ ≠ x' ∧
                gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
                gf2Hash n tH kH x₁ = gf2Hash n tH kH x'
            then 1 else 0).sum).sum).sum).sum := by
      refine congrArg List.sum (List.map_congr_left fun kG _ => ?_)
      refine congrArg List.sum (List.map_congr_left fun kH _ => hZswap kG kH)
    rw [h1]
    simp_rw [fw_sum_comm KH Sy]
    rw [fw_sum_comm KG Sy]
    refine congrArg List.sum (List.map_congr_left fun x' _ => ?_)
    simp_rw [fw_sum_comm KH (wordsOfLen n)]
    rw [fw_sum_comm KG (wordsOfLen n)]
    refine congrArg List.sum (List.map_congr_left fun x₁ _ => ?_)
    rw [fw_sum_comm KG KH]
    by_cases hxeq : x₁ = x'
    · subst hxeq
      have hz1 : ∀ kH ∈ KH, (KG.map fun kG =>
          if x₁ ≠ x₁ ∧ gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
              gf2Hash n tH kH x₁ = gf2Hash n tH kH x₁ then 1 else 0).sum = 0 := fun kH _ => by
        have hm : (KG.map fun kG =>
            if x₁ ≠ x₁ ∧ gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
                gf2Hash n tH kH x₁ = gf2Hash n tH kH x₁ then 1 else 0) = KG.map fun _ => 0 :=
          List.map_congr_left fun _ _ => by simp
        rw [hm, fw_sum_map_const, Nat.mul_zero]
      rw [fw_sum_nat_of_constant KH 0 _ hz1, Nat.mul_zero]
      simp
    · simp only [hxeq, ↓reduceIte]
      have hfac : ∀ kH ∈ KH,
          (KG.map fun kG =>
            if x₁ ≠ x' ∧
                gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
                gf2Hash n tH kH x₁ = gf2Hash n tH kH x'
            then 1 else 0).sum =
          (KG.filter fun kG =>
            decide (gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀)).length *
          (if gf2Hash n tH kH x₁ = gf2Hash n tH kH x' then 1 else 0) := by
        intro kH _
        by_cases hH : gf2Hash n tH kH x₁ = gf2Hash n tH kH x'
        · simp only [hH, ↓reduceIte, Nat.mul_one]
          rw [fw_filter_len_eq_sum]
          refine congrArg List.sum (List.map_congr_left fun kG _ => ?_)
          simp only [eq_true hxeq, true_and, and_true]
        · simp only [hH, ↓reduceIte, Nat.mul_zero]
          have hm : (KG.map fun kG =>
              if x₁ ≠ x' ∧
                  gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
                  False
              then 1 else 0) = KG.map fun _ => 0 :=
            List.map_congr_left fun _ _ => by simp only [and_false, ↓reduceIte]
          rw [hm, fw_sum_map_const, Nat.mul_zero]
      rw [congrArg List.sum (List.map_congr_left hfac)]
      rw [← fw_mul_sum, ← fw_filter_len_eq_sum]
  have hxpair : ∀ x' ∈ Sy, ((wordsOfLen n).map fun x₁ =>
      if x₁ = x' then 0 else
        (KG.filter fun kG =>
          decide (gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀)).length *
        (KH.filter fun kH =>
          decide (gf2Hash n tH kH x₁ = gf2Hash n tH kH x')).length).sum ≤
      Sy.length * (2 ^ (tG * (d + 1)) * 2 ^ (tH * n)) +
        2 ^ n * (2 ^ (tG * d) * 2 ^ (tH * n)) := by
    intro x' hx'
    have hx'len : x'.length = n := ((mem_preFiber_iff G n y₀ x').mp hx').1
    have hsplit : ((wordsOfLen n).map fun x₁ =>
        if x₁ = x' then 0 else
          (KG.filter fun kG =>
            decide (gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀)).length *
          (KH.filter fun kH =>
            decide (gf2Hash n tH kH x₁ = gf2Hash n tH kH x')).length).sum ≤
        ((wordsOfLen n).map fun x₁ => if x₁ ∈ Sy ∧ x₁ ≠ x' then
          2 ^ (tG * (d + 1)) * 2 ^ (tH * n) else 0).sum +
        ((wordsOfLen n).map fun x₁ => if x₁ ∉ Sy ∧ x₁ ≠ x' then
          2 ^ (tG * d) * 2 ^ (tH * n) else 0).sum := by
      rw [← fw_sum_map_add]
      refine fw_sum_le (wordsOfLen n) _ _ fun x₁ hx₁ => ?_
      have hx₁len : x₁.length = n := (mem_wordsOfLen_iff n x₁).mp hx₁
      by_cases hxeq : x₁ = x'
      · simp [hxeq]
      · have hKH := gf2Hash_two_universal n tH x₁ x' hx₁len hx'len hxeq
        have hKH' : (KH.filter fun kH => decide (gf2Hash n tH kH x₁ = gf2Hash n tH kH x')).length =
            2 ^ (tH * n) := hKH
        simp only [hxeq, ite_false]
        by_cases hin : x₁ ∈ Sy
        · simp only [hin, hxeq, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            not_true_eq_false, false_and, Nat.add_zero]
          have hKGle : (KG.filter fun kG =>
              decide (gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀)).length ≤
              2 ^ (tG * (d + 1)) := by
            calc _ ≤ KG.length := List.length_filter_le _ _
              _ = 2 ^ (tG * (d + 1)) := wordsOfLen_length _
          rw [hKH']
          exact Nat.mul_le_mul_right _ hKGle
        · simp only [hin, hxeq, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            false_and, Nat.zero_add]
          have hy₁ne : owfPadG G n (G.g x₁) ≠ y₀ := fun heq =>
            hin ((mem_preFiber_iff G n y₀ x₁).mpr ⟨hx₁len, heq⟩)
          have hx₁g : (G.g x₁).length < owfOutLen G n := hx₁len ▸ owfData_g_len_lt G x₁
          have hy₁len : (owfPadG G n (G.g x₁)).length = d := owfPadG_len G hx₁g
          have hKG := gf2Hash_two_universal d tG (owfPadG G n (G.g x₁)) y₀ hy₁len hyLen hy₁ne
          rw [hKG, hKH']
    have hA_bd : ((wordsOfLen n).map fun x₁ =>
        if x₁ ∈ Sy ∧ x₁ ≠ x' then 2 ^ (tG * (d + 1)) * 2 ^ (tH * n) else 0).sum ≤
        Sy.length * (2 ^ (tG * (d + 1)) * 2 ^ (tH * n)) := by
      have hsub : ((wordsOfLen n).map fun x₁ =>
          if x₁ ∈ Sy ∧ x₁ ≠ x' then 2 ^ (tG * (d + 1)) * 2 ^ (tH * n) else 0).sum =
          ((wordsOfLen n).filter fun x₁ => decide (x₁ ∈ Sy ∧ x₁ ≠ x')).length *
            (2 ^ (tG * (d + 1)) * 2 ^ (tH * n)) := by
        rw [fw_filter_len_eq_sum]
        have hm := Nat.mul_comm ((wordsOfLen n).map fun x₁ =>
          if x₁ ∈ Sy ∧ x₁ ≠ x' then 1 else 0).sum (2 ^ (tG * (d + 1)) * 2 ^ (tH * n))
        rw [hm, fw_mul_sum]
        refine congrArg List.sum (List.map_congr_left fun x₁ _ => ?_)
        by_cases h1 : x₁ ∈ Sy ∧ x₁ ≠ x' <;> simp [h1]
      rw [hsub]
      refine Nat.mul_le_mul_right _ ?_
      exact list_nodup_sub_le _ Sy ((wordsOfLen_nodup n).filter _) fun z hz => by
        simp only [List.mem_filter, decide_eq_true_eq] at hz; exact hz.2.1
    have hB_bd : ((wordsOfLen n).map fun x₁ =>
        if x₁ ∉ Sy ∧ x₁ ≠ x' then 2 ^ (tG * d) * 2 ^ (tH * n) else 0).sum ≤
        2 ^ n * (2 ^ (tG * d) * 2 ^ (tH * n)) := by
      calc _ ≤ ((wordsOfLen n).map fun _ => 2 ^ (tG * d) * 2 ^ (tH * n)).sum := by
              refine fw_sum_le (wordsOfLen n) _ _ fun x₁ _ => by split_ifs <;> omega
        _ = 2 ^ n * (2 ^ (tG * d) * 2 ^ (tH * n)) := by
              rw [fw_sum_map_const, wordsOfLen_length, Nat.mul_comm]
    exact hsplit.trans (Nat.add_le_add hA_bd hB_bd)
  rw [hreord]
  have hSumB : (Sy.map fun x' => ((wordsOfLen n).map fun x₁ =>
      if x₁ = x' then 0 else
        (KG.filter fun kG =>
          decide (gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀)).length *
        (KH.filter fun kH =>
          decide (gf2Hash n tH kH x₁ = gf2Hash n tH kH x')).length).sum).sum ≤
      Sy.length * (Sy.length * (2 ^ (tG * (d + 1)) * 2 ^ (tH * n)) +
        2 ^ n * (2 ^ (tG * d) * 2 ^ (tH * n))) := by
    have hle := fw_sum_le Sy _ (fun _ => Sy.length * (2 ^ (tG * (d + 1)) * 2 ^ (tH * n)) +
        2 ^ n * (2 ^ (tG * d) * 2 ^ (tH * n))) hxpair
    rw [fw_sum_map_const] at hle
    exact hle
  have hp1 : 2 ^ (tH * (n + 1)) = 2 ^ tH * 2 ^ (tH * n) := by
    rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
  have hp2 : 2 ^ tH = 2 ^ cStar * 2 ^ (4 * ilL n) := by dsimp only [tH]; rw [Nat.pow_add]
  have hp3 : 2 ^ (tG * (d + 1)) = 2 ^ tG * 2 ^ (tG * d) := by
    rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
  have hp4 : 2 ^ tG * 2 ^ tH = 2 ^ n * 2 ^ (4 * ilL n) := by
    have hexp : tG + tH = n + 4 * ilL n := by dsimp only [tG, tH]; clear * - hc; omega
    rw [← Nat.pow_add, ← Nat.pow_add, hexp]
  have hT1 : Sy.length * (2 ^ (tG * (d + 1)) * 2 ^ (tH * n)) * 2 ^ (4 * ilL n) ≤
      2 * (2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1))) := by
    calc Sy.length * (2 ^ (tG * (d + 1)) * 2 ^ (tH * n)) * 2 ^ (4 * ilL n)
        ≤ 2 ^ (cStar + 1) * (2 ^ (tG * (d + 1)) * 2 ^ (tH * n)) * 2 ^ (4 * ilL n) := by gcongr
      _ = 2 * (2 ^ (tG * (d + 1)) * (2 ^ cStar * 2 ^ (4 * ilL n) * 2 ^ (tH * n))) := by
          clear * -; rw [Nat.pow_succ]; ring
      _ = 2 * (2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1))) := by rw [hp1, hp2]
  have hT2 : 2 ^ n * (2 ^ (tG * d) * 2 ^ (tH * n)) * 2 ^ (4 * ilL n) =
      2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1)) := by
    calc 2 ^ n * (2 ^ (tG * d) * 2 ^ (tH * n)) * 2 ^ (4 * ilL n)
        = (2 ^ n * 2 ^ (4 * ilL n)) * (2 ^ (tG * d) * 2 ^ (tH * n)) := by clear * -; ring
      _ = (2 ^ tG * 2 ^ tH) * (2 ^ (tG * d) * 2 ^ (tH * n)) := by rw [hp4]
      _ = 2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1)) := by rw [hp1, hp3]; ring
  calc _ ≤ Sy.length * (Sy.length * (2 ^ (tG * (d + 1)) * 2 ^ (tH * n)) +
        2 ^ n * (2 ^ (tG * d) * 2 ^ (tH * n))) * 2 ^ (4 * ilL n) := Nat.mul_le_mul_right _ hSumB
    _ = Sy.length * (Sy.length * (2 ^ (tG * (d + 1)) * 2 ^ (tH * n)) * 2 ^ (4 * ilL n) +
        2 ^ n * (2 ^ (tG * d) * 2 ^ (tH * n)) * 2 ^ (4 * ilL n)) := by ring
    _ ≤ Sy.length * (2 * (2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1))) +
        2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1))) := Nat.mul_le_mul_left _ (Nat.add_le_add hT1 hT2.le)
    _ = 3 * (Sy.length * 2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1))) := by ring

/-- Lower bound on `ilGoodHitCount` using `gf2Hash_two_universal` and union bound:
whenever `cStar ≤ n`, `y₀.length = owfOutLen G n`, and `|preFiber G n y₀| < 2 ^ (cStar + 1)`,
at least half of expected `|preFiber G n y₀| * |K_G| * |K_H|` triples isolate cleanly. -/
theorem ilHit_count_lb (G : OWFData) (n cStar : Nat) (y₀ : Word)
    (hc : cStar ≤ n) (hyLen : y₀.length = owfOutLen G n)
    (hSyUb : (preFiber G n y₀).length < 2 ^ (cStar + 1)) :
    (preFiber G n y₀).length * 2 ^ ((n - cStar) * (owfOutLen G n + 1)) *
        2 ^ ((cStar + 4 * ilL n) * (n + 1)) ≤
      2 * ilGoodHitCount G n cStar y₀ := by
  set d := owfOutLen G n
  set tG := n - cStar
  set tH := cStar + 4 * ilL n
  set Sy := preFiber G n y₀
  set KG := wordsOfLen (tG * (d + 1))
  set KH := wordsOfLen (tH * (n + 1))
  set ZH := wordsOfLen tH
  have hpt := fun kG kH tail₁ => goodTriple_pointwise_lb G n cStar y₀ kG kH tail₁
  let A (kG kH tail₁ : Word) : Nat :=
    (Sy.map fun x' => if gf2Hash n tH kH x' = tail₁ then 1 else 0).sum
  let B (kG kH tail₁ : Word) : Nat :=
    (Sy.map fun x' => ((wordsOfLen n).map fun x₁ =>
      if x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
          gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
          gf2Hash n tH kH x₁ = tail₁
      then 1 else 0).sum).sum
  let C (kG kH tail₁ : Word) : Nat :=
    if ilGoodTriple G n cStar y₀ kG kH tail₁ then 1 else 0
  have hptInt : ∀ kG kH tail₁, (A kG kH tail₁ : Int) - (B kG kH tail₁ : Int) ≤ C kG kH tail₁ := by
    intro kG kH tail₁
    have hp := hpt kG kH tail₁
    have hA : (Sy.map fun x' => if gf2Hash n tH kH x' = tail₁ then (1 : Int) else 0).sum =
        (A kG kH tail₁ : Int) := by
      dsimp only [A]; rw [← fw_sum_int_cast]
      refine congrArg List.sum (List.map_congr_left fun x' _ => ?_)
      split_ifs <;> rfl
    have hB : (Sy.map fun x' => ((wordsOfLen n).map fun x₁ =>
        if x₁ ≠ x' ∧ gf2Hash n tH kH x' = tail₁ ∧
            gf2Hash d tG kG (owfPadG G n (G.g x₁)) = gf2Hash d tG kG y₀ ∧
            gf2Hash n tH kH x₁ = tail₁
        then (1 : Int) else 0).sum).sum = (B kG kH tail₁ : Int) := by
      dsimp only [B]; rw [← fw_sum_int_cast]
      refine congrArg List.sum (List.map_congr_left fun x' _ => ?_)
      rw [← fw_sum_int_cast]
      refine congrArg List.sum (List.map_congr_left fun x₁ _ => ?_)
      split_ifs <;> rfl
    have hC : (if ilGoodTriple G n cStar y₀ kG kH tail₁ then (1 : Int) else 0) =
        (C kG kH tail₁ : Int) := by
      dsimp only [C]; split_ifs <;> rfl
    rw [← hA, ← hB, ← hC]; exact hp
  have hsumAB_le_C :
      (KG.map fun kG => (KH.map fun kH => (ZH.map fun tail₁ => A kG kH tail₁).sum).sum).sum ≤
      (KG.map fun kG => (KH.map fun kH => (ZH.map fun tail₁ => B kG kH tail₁).sum).sum).sum +
      ilGoodHitCount G n cStar y₀ := by
    have hsum1 : ∀ kG kH,
        (ZH.map fun tail₁ => (A kG kH tail₁ : Int)).sum -
        (ZH.map fun tail₁ => (B kG kH tail₁ : Int)).sum ≤
        (ZH.map fun tail₁ => (C kG kH tail₁ : Int)).sum := by
      intro kG kH
      rw [← fw_sum_int_sub]
      exact fw_sum_int_le ZH _ _ fun tail₁ _ => hptInt kG kH tail₁
    have hsum2 : ∀ kG,
        (KH.map fun kH => (ZH.map fun tail₁ => (A kG kH tail₁ : Int)).sum).sum -
        (KH.map fun kH => (ZH.map fun tail₁ => (B kG kH tail₁ : Int)).sum).sum ≤
        (KH.map fun kH => (ZH.map fun tail₁ => (C kG kH tail₁ : Int)).sum).sum := by
      intro kG
      rw [← fw_sum_int_sub]
      exact fw_sum_int_le KH _ _ fun kH _ => hsum1 kG kH
    have hsum3 :
        (KG.map fun kG => (KH.map fun kH =>
          (ZH.map fun tail₁ => (A kG kH tail₁ : Int)).sum).sum).sum -
        (KG.map fun kG => (KH.map fun kH =>
          (ZH.map fun tail₁ => (B kG kH tail₁ : Int)).sum).sum).sum ≤
        (KG.map fun kG => (KH.map fun kH =>
          (ZH.map fun tail₁ => (C kG kH tail₁ : Int)).sum).sum).sum := by
      rw [← fw_sum_int_sub]
      exact fw_sum_int_le KG _ _ fun kG _ => hsum2 kG
    have hcC : (KG.map fun kG => (KH.map fun kH =>
        (ZH.map fun tail₁ => (C kG kH tail₁ : Int)).sum).sum).sum =
        (ilGoodHitCount G n cStar y₀ : Int) := by
      dsimp only [ilGoodHitCount]
      rw [← fw_sum_int_cast]
      refine congrArg List.sum (List.map_congr_left fun kG _ => ?_)
      rw [← fw_sum_int_cast]
      refine congrArg List.sum (List.map_congr_left fun kH _ => ?_)
      rw [fw_sum_int_cast, Nat.cast_inj]
      rw [fw_filter_len_eq_sum]
    have hcA : (KG.map fun kG => (KH.map fun kH =>
        (ZH.map fun tail₁ => (A kG kH tail₁ : Int)).sum).sum).sum =
        ((KG.map fun kG => (KH.map fun kH =>
          (ZH.map fun tail₁ => A kG kH tail₁).sum).sum).sum : Int) := by
      rw [← fw_sum_int_cast]
      refine congrArg List.sum (List.map_congr_left fun kG _ => ?_)
      rw [← fw_sum_int_cast]
      refine congrArg List.sum (List.map_congr_left fun kH _ => fw_sum_int_cast ZH _)
    have hcB : (KG.map fun kG => (KH.map fun kH =>
        (ZH.map fun tail₁ => (B kG kH tail₁ : Int)).sum).sum).sum =
        ((KG.map fun kG => (KH.map fun kH =>
          (ZH.map fun tail₁ => B kG kH tail₁).sum).sum).sum : Int) := by
      rw [← fw_sum_int_cast]
      refine congrArg List.sum (List.map_congr_left fun kG _ => ?_)
      rw [← fw_sum_int_cast]
      refine congrArg List.sum (List.map_congr_left fun kH _ => fw_sum_int_cast ZH _)
    rw [hcA, hcB, hcC] at hsum3
    omega
  have hsumA_eq :
      (KG.map fun kG => (KH.map fun kH => (ZH.map fun tail₁ => A kG kH tail₁).sum).sum).sum =
      Sy.length * 2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1)) := by
    have hinner : ∀ kG kH, (ZH.map fun tail₁ => A kG kH tail₁).sum = Sy.length := by
      intro kG kH
      dsimp only [A]
      rw [fw_sum_comm ZH Sy]
      have h1 : ∀ x' ∈ Sy,
          (ZH.map fun tail₁ => if gf2Hash n tH kH x' = tail₁ then 1 else 0).sum = 1 := by
        intro x' _
        have hswap : (ZH.map fun tail₁ => if gf2Hash n tH kH x' = tail₁ then 1 else 0) =
            (ZH.map fun tail₁ => if tail₁ = gf2Hash n tH kH x' then 1 else 0) :=
          List.map_congr_left fun tail₁ _ => by
            by_cases h : gf2Hash n tH kH x' = tail₁
            · simp [h]
            · simp [h, Ne.symm h]
        rw [hswap]
        exact fw_sum_indicator_eq ZH (gf2Hash n tH kH x') (wordsOfLen_nodup tH)
          ((mem_wordsOfLen_iff tH _).mpr (gf2Hash_length n tH kH x'))
      rw [fw_sum_nat_of_constant Sy 1 _ h1, Nat.mul_one]
    rw [fw_sum_nat_of_constant KG (KH.length * Sy.length) _ fun kG _ =>
      fw_sum_nat_of_constant KH Sy.length _ fun kH _ => hinner kG kH]
    rw [wordsOfLen_length, wordsOfLen_length]
    ring
  have hsumB_le := ilHit_sumB_le G n cStar y₀ hc hyLen hSyUb
  have h16 : 6 ≤ 2 ^ (4 * ilL n) := by
    have hlt : 16 ≤ 2 ^ ilL n := by have h := (ilL_bounds n).1; omega
    have hpow : 2 ^ ilL n ≤ (2 ^ ilL n) ^ 4 := by
      have hp : 1 ≤ (2 ^ ilL n) ^ 3 := Nat.pow_pos (Nat.pow_pos (by decide))
      calc 2 ^ ilL n = 2 ^ ilL n * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ ilL n * (2 ^ ilL n) ^ 3 := Nat.mul_le_mul_left _ hp
        _ = (2 ^ ilL n) ^ 4 := by rw [← Nat.pow_succ']
    have hmul : (2 ^ ilL n) ^ 4 = 2 ^ (4 * ilL n) := by
      rw [← Nat.pow_mul]; congr 1; ring
    omega
  rw [hsumA_eq] at hsumAB_le_C
  set tot := Sy.length * 2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1))
  set Bsum := (KG.map fun kG => (KH.map fun kH => (ZH.map fun tail₁ => B kG kH tail₁).sum).sum).sum
  have h2B : 2 * Bsum ≤ tot := by
    have h6B : 6 * Bsum ≤ Bsum * 2 ^ (4 * ilL n) := by
      rw [Nat.mul_comm 6 Bsum]; exact Nat.mul_le_mul_left _ h16
    have hle : 6 * Bsum ≤ 3 * tot := h6B.trans hsumB_le
    omega
  omega

/-- Discrete Cauchy–Schwarz hash error bound over product space `Pairs × Ω`:
for `b ∈ {0, 1}`, bounds `((2 ^ t) * ∑ hashCount * b - |S| * ∑ b)^2 ≤ |Pairs| * |Ω| * 2^t * |S| * ∑ b`. -/
theorem ilErr_cs_bound {Ω : Type} (d t : Nat) (S : List Word) (omegaList : List Ω)
    (b : Word × Word → Ω → Bool)
    (hNodup : S.Nodup) (hLen : ∀ x ∈ S, x.length = d) :
    let K := wordsOfLen (t * (d + 1))
    let Z := wordsOfLen t
    let pairs := K.flatMap fun key => Z.map fun z => (key, z)
    let tot : Nat := (pairs.map fun p => (omegaList.map fun ω => if b p ω then (1 : Nat) else 0).sum).sum
    let weighted := (pairs.map fun p =>
      (omegaList.map fun ω => if b p ω then hashCount d t S p.1 p.2 else 0).sum).sum
    ((2 ^ t : Int) * weighted - S.length * tot) ^ 2 ≤
      (pairs.length * omegaList.length : Int) * 2 ^ t * S.length * tot := by
  intro K Z pairs tot weighted
  have hvar := gf2Hash_l2_variance_bound d t S hNodup hLen
  let full := pairs.flatMap fun p => omegaList.map fun ω => (p, ω)
  let f : (Word × Word) × Ω → Int := fun q =>
    (2 ^ t : Int) * hashCount d t S q.1.1 q.1.2 - S.length
  let g : (Word × Word) × Ω → Int := fun q => if b q.1 q.2 then 1 else 0
  have hcs := weighted_cauchy_schwarz_sq full f g
  have hf2 : (full.map fun q => f q ^ 2).sum ≤
      (pairs.length * omegaList.length : Int) * 2 ^ t * S.length := by
    have hfull : (full.map fun q => f q ^ 2).sum =
        (omegaList.length : Int) *
          (pairs.map fun p => ((2 ^ t : Int) * hashCount d t S p.1 p.2 - S.length) ^ 2).sum := by
      dsimp only [full, f]
      rw [fw_sum_int_flatMap]
      have hcon : ∀ p ∈ pairs,
          ((omegaList.map fun ω => ((2 ^ t : Int) * hashCount d t S p.1 p.2 - S.length) ^ 2).sum) =
          (omegaList.length : Int) * ((2 ^ t : Int) * hashCount d t S p.1 p.2 - S.length) ^ 2 := by
        intro p _
        clear hcs hvar
        induction omegaList with
        | nil => simp
        | cons _ os ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
            Nat.cast_one]; rw [ih]; ring
      have hcon2 : (pairs.map fun p =>
          ((omegaList.map fun ω => (p, ω)).map fun q =>
            ((2 ^ t : Int) * hashCount d t S q.1.1 q.1.2 - S.length) ^ 2).sum).sum =
          (pairs.map fun p => (omegaList.length : Int) *
            ((2 ^ t : Int) * hashCount d t S p.1 p.2 - S.length) ^ 2).sum := by
        refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
        rw [List.map_map]; exact hcon p hp
      rw [hcon2]
      clear hcs hvar hcon hcon2
      induction pairs with
      | nil => simp
      | cons p ps ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
    rw [hfull]
    have hM : ((2 ^ (t * (d + 1)) * 2 ^ t : Nat) : Int) = (pairs.length : Int) := by
      have hp : pairs.length = 2 ^ (t * (d + 1)) * 2 ^ t := by
        dsimp only [pairs, K, Z]
        rw [List.length_flatMap, fw_sum_nat_of_constant (wordsOfLen (t * (d + 1))) (2 ^ t)
          (fun key => (Z.map fun z => (key, z)).length) fun _ _ => by rw [List.length_map, wordsOfLen_length],
          wordsOfLen_length]
      rw [hp]
    have hvr : ((pairs.map fun p =>
          ((2 ^ t : Int) * hashCount d t S p.1 p.2 - S.length) ^ 2).sum) ≤
        (pairs.length : Int) * 2 ^ t * S.length := by
      simpa only [← hM] using hvar.2
    have hnonneg : (0 : Int) ≤ omegaList.length := Int.natCast_nonneg _
    calc (omegaList.length : Int) *
          (pairs.map fun p => ((2 ^ t : Int) * hashCount d t S p.1 p.2 - S.length) ^ 2).sum
        ≤ (omegaList.length : Int) * ((pairs.length : Int) * 2 ^ t * S.length) :=
          mul_le_mul_of_nonneg_left hvr hnonneg
      _ = (pairs.length * omegaList.length : Int) * 2 ^ t * S.length := by ring
  have hg2 : (full.map fun q => g q ^ 2).sum = (tot : Int) := by
    have heq : (full.map fun q => g q ^ 2) =
        full.map fun q => ((if b q.1 q.2 then (1 : Nat) else 0 : Nat) : Int) := by
      refine List.map_congr_left fun q _ => ?_
      dsimp only [g]
      by_cases hb : b q.1 q.2 <;> simp [hb]
    rw [heq, fw_sum_int_cast]
    congr 1
    dsimp only [full, tot]
    rw [fw_sum_flatMap]
    have hm : ∀ p : Word × Word,
        ((omegaList.map fun ω => (p, ω)).map fun q =>
          if b q.1 q.2 then (1 : Nat) else 0) =
        omegaList.map fun ω => if b p ω then (1 : Nat) else 0 := fun p => List.map_map
    exact congrArg List.sum (List.map_congr_left fun p _ => congrArg List.sum (hm p))
  have hfg : (full.map fun q => f q * g q).sum = (2 ^ t : Int) * weighted - S.length * tot := by
    dsimp only [full, f, g, weighted, tot]
    rw [fw_sum_int_flatMap]
    have hstep : ∀ p ∈ pairs,
        ((omegaList.map fun ω => (p, ω)).map fun q =>
          ((2 ^ t : Int) * hashCount d t S q.1.1 q.1.2 - S.length) *
            (if b q.1 q.2 then (1 : Int) else 0)).sum =
        (2 ^ t : Int) * ((omegaList.map fun ω =>
          if b p ω then hashCount d t S p.1 p.2 else 0).sum : Int) -
          (S.length : Int) * ((omegaList.map fun ω => if b p ω then (1 : Nat) else 0).sum : Int) := by
      intro p _
      rw [List.map_map]
      clear hcs hf2 hg2 hvar
      induction omegaList with
      | nil => simp
      | cons ω os ih =>
          simp only [List.map_cons, Function.comp_apply, List.sum_cons] at ih ⊢
          rw [ih]
          by_cases hb : b p ω
          · simp [hb]; ring
          · simp [hb]
    rw [congrArg List.sum (List.map_congr_left hstep), fw_sum_int_sub]
    have hl : (pairs.map fun p =>
        (2 ^ t : Int) * ((omegaList.map fun ω =>
          if b p ω then hashCount d t S p.1 p.2 else 0).sum : Int)).sum =
        (2 ^ t : Int) * ((pairs.map fun p =>
          (omegaList.map fun ω => if b p ω then hashCount d t S p.1 p.2 else 0).sum).sum : Int) := by
      rw [← fw_sum_int_cast]
      clear hcs hf2 hg2 hvar hstep
      induction pairs with
      | nil => simp
      | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hr : (pairs.map fun p =>
        (S.length : Int) * ((omegaList.map fun ω => if b p ω then (1 : Nat) else 0).sum : Int)).sum =
        (S.length : Int) * ((pairs.map fun p =>
          (omegaList.map fun ω => if b p ω then (1 : Nat) else 0).sum).sum : Int) := by
      rw [← fw_sum_int_cast]
      clear hcs hf2 hg2 hvar hstep hl
      induction pairs with
      | nil => simp
      | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hl, hr]
  rw [hfg, hg2] at hcs
  have hnonneg_t : (0 : Int) ≤ tot := Int.natCast_nonneg tot
  exact hcs.trans (mul_le_mul_of_nonneg_right hf2 hnonneg_t)

/-! ## Section 2: Impagliazzo–Levin `CorePolyTimeFn` Inverter Construction -/

private def unaryPow2Mul : Nat → Word → Word
  | 0, w => w
  | k + 1, w => unaryPow2Mul k w ++ unaryPow2Mul k w

private theorem unaryPow2Mul_len (k : Nat) (w : Word) :
    (unaryPow2Mul k w).length = 2 ^ k * w.length := by
  induction k with
  | zero => simp [unaryPow2Mul]
  | succ k ih => simp only [unaryPow2Mul, List.length_append, ih, Nat.pow_succ]; ring

private theorem unaryPow2Mul_allTrue (k : Nat) {w : Word} (hw : ∀ b ∈ w, b = true) :
    ∀ b ∈ unaryPow2Mul k w, b = true := by
  induction k with
  | zero => exact hw
  | succ k ih =>
      intro b hb
      rcases List.mem_append.mp hb with hb | hb <;> exact ih b hb

private theorem core_unaryPow2Mul (k : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => unaryPow2Mul k (f u)) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact core_append ih ih

private def unaryMul (a b : Word) : Word :=
  List.foldl (fun st _ => st ++ b) [] (List.range a.length)

private theorem unaryMul_len (a b : Word) : (unaryMul a b).length = a.length * b.length := by
  have hgen : ∀ n : Nat, (List.foldl (fun st (_ : Nat) => st ++ b) [] (List.range n)).length =
      n * b.length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.length_append, ih, Nat.succ_mul]
  exact hgen a.length

private theorem unaryMul_allTrue (a : Word) {b : Word} (hb : ∀ x ∈ b, x = true) :
    ∀ x ∈ unaryMul a b, x = true := by
  have hgen : ∀ n : Nat,
      ∀ x ∈ List.foldl (fun st (_ : Nat) => st ++ b) [] (List.range n), x = true := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        intro x hx
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih x hx
        · exact hb x hx
  exact hgen a.length

private theorem core_unaryMul {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => unaryMul (aFn u) (bFn u)) := by
  rcases ha with ⟨wa⟩; rcases hb with ⟨wb⟩
  let P (u : Word) (k : Nat) (st : Word) : Prop :=
    st.length = k * (bFn u).length ∧ k ≤ (aFn u).length
  have hfold := core_boundedIndexFold (budgetFn := aFn) (initFn := fun _ => [])
    (stepFn := fun u _ st => st ++ bFn u) ⟨wa⟩ (core_const [])
    (core_append (core_snd_of core_snd) (core_comp ⟨wb⟩ core_fst))
    P (wa.coeff * wb.coeff + 1) (wa.deg + wb.deg)
    (fun _ => ⟨by simp, Nat.zero_le _⟩)
    (fun u k st hk ⟨hst, _⟩ => ⟨by rw [List.length_append, hst]; ring, hk⟩)
    (fun u k st ⟨hst, hkle⟩ => by
      have ha1 := corePolyWitness_len_pow wa (le_refl wa.deg) u
      have hb1 := corePolyWitness_len_pow wb (le_refl wb.deg) u
      have h1 : k * (bFn u).length ≤
          (wa.coeff * (u.length + 1) ^ wa.deg) * (wb.coeff * (u.length + 1) ^ wb.deg) :=
        Nat.mul_le_mul (hkle.trans ha1) hb1
      calc st.length = k * (bFn u).length := hst
        _ ≤ (wa.coeff * wb.coeff) * (u.length + 1) ^ (wa.deg + wb.deg) := by
            rw [Nat.pow_add]; linarith
        _ ≤ (wa.coeff * wb.coeff + 1) * (u.length + 1) ^ (wa.deg + wb.deg) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _))
  exact hfold.of_eq fun _ => rfl

private def unaryPowConst : Nat → Word → Word
  | 0, _ => [true]
  | k + 1, w => unaryMul w (unaryPowConst k w)

private theorem unaryPowConst_len (k : Nat) (w : Word) :
    (unaryPowConst k w).length = w.length ^ k := by
  induction k with
  | zero => simp [unaryPowConst]
  | succ k ih =>
      simp only [unaryPowConst, unaryMul_len, ih, Nat.pow_succ]
      ring

private theorem unaryPowConst_allTrue (k : Nat) {w : Word} (_hw : ∀ x ∈ w, x = true) :
    ∀ x ∈ unaryPowConst k w, x = true := by
  induction k with
  | zero => intro x hx; simp only [unaryPowConst, List.mem_singleton] at hx; exact hx
  | succ k ih => exact unaryMul_allTrue w ih

private theorem core_unaryPowConst (k : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => unaryPowConst k (f u)) := by
  induction k with
  | zero => exact core_const [true]
  | succ k ih => exact core_unaryMul hf ih

private theorem replicate_allTrue (m : Nat) :
    ∀ b ∈ List.replicate m true, b = true := fun _ hb => (List.mem_replicate.mp hb).2

private theorem replicate_eq_of_allTrue {w : Word} (h : ∀ b ∈ w, b = true) :
    w = List.replicate w.length true :=
  List.eq_replicate_iff.mpr ⟨rfl, h⟩

/-- Heuristic inverse-error parameter `ilInvM n = 2 ^ 44 * (n + 2) ^ 14` used by the
Impagliazzo–Levin inverter on OWF input length `n`. -/
def ilInvM (n : Nat) : Nat :=
  2 ^ 44 * (n + 2) ^ 14

/-- Randomness length used by the heuristic `alg` when invoked by the Impagliazzo–Levin inverter. -/
def ilInvRhoLen (G : OWFData) (rhoC rhoK n : Nat) : Nat :=
  rhoC * (ilInLen G n + ilInvM n + 1) ^ rhoK

/-- Total coin bits consumed by the Impagliazzo–Levin inverter at OWF input length `n`. -/
def ilInvUsedCoinLen (G : OWFData) (rhoC rhoK n : Nat) : Nat :=
  ilBW n + ilLenKG G n + ilMaxT n + ilLenKH n + ilMaxT n + ilInvRhoLen G rhoC rhoK n

private theorem core_ilInvM {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (ilInvM (nFn u).length) true) := by
  let baseFn : Word → Word := fun u => List.replicate ((nFn u).length + 2) true
  have hbase : CorePolyTimeFn baseFn :=
    (core_append (core_const [true, true]) (core_unaryId hn)).of_eq fun u => by
      dsimp only [baseFn]
      have hall : ∀ b ∈ [true, true] ++ List.replicate (nFn u).length true, b = true := by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · simp at hb; exact hb
        · exact replicate_allTrue _ b hb
      rw [replicate_eq_of_allTrue hall, List.length_append, List.length_replicate]
      simp only [List.length_cons, List.length_nil]
      exact congrArg (fun m => List.replicate m true) (by omega)
  have hpow := core_unaryPow2Mul 44 (core_unaryPowConst 14 hbase)
  exact hpow.of_eq fun u => by
    have hall := unaryPow2Mul_allTrue 44
      (unaryPowConst_allTrue 14 (replicate_allTrue ((nFn u).length + 2)))
    rw [replicate_eq_of_allTrue hall, unaryPow2Mul_len, unaryPowConst_len, List.length_replicate]
    rfl

private theorem core_ilInvRhoLen (G : OWFData) (rhoC rhoK : Nat) {nFn : Word → Word}
    (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (ilInvRhoLen G rhoC rhoK (nFn u).length) true) := by
  let sumFn : Word → Word := fun u =>
    List.replicate (ilInLen G (nFn u).length) true ++
      (List.replicate (ilInvM (nFn u).length) true ++ [true])
  have hsum : CorePolyTimeFn sumFn :=
    core_append (core_ilInLen G hn) (core_append (core_ilInvM hn) (core_const [true]))
  have hmul := core_unaryMul (core_const (List.replicate rhoC true)) (core_unaryPowConst rhoK hsum)
  exact hmul.of_eq fun u => by
    have hsumT : ∀ b ∈ sumFn u, b = true := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact replicate_allTrue _ b hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact replicate_allTrue _ b hb
        · simp at hb; exact hb
    have hpowT := unaryPowConst_allTrue rhoK hsumT
    have hall := unaryMul_allTrue (List.replicate rhoC true) hpowT
    rw [replicate_eq_of_allTrue hall, unaryMul_len, List.length_replicate, unaryPowConst_len]
    dsimp only [sumFn, ilInvRhoLen]
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    ring_nf

/-- Single-iteration update of the Impagliazzo–Levin inverter bit-recovery loop:
runs `alg` on `(1^{ilInvM n}, cW ++ ctr ++ kG ++ u ++ kH ++ tail, rhoAlg)` and appends the
recovered bit to `xAcc` while incrementing `ctr` via `incBE`. -/
def ilInvStep (G : OWFData) (rhoC rhoK : Nat) (alg : Word → Word) (u _kWord st : Word) : Word :=
  let nWord := fstWord (fstWord u)
  let yWord := sndWord (fstWord u)
  let coins := sndWord u
  let n := nWord.length
  let bwW := List.replicate (ilBW n) true
  let kgW := List.replicate (ilLenKG G n) true
  let mtW := List.replicate (ilMaxT n) true
  let khW := List.replicate (ilLenKH n) true
  let rhoW := List.replicate (ilInvRhoLen G rhoC rhoK n) true
  let cW := takeUnary bwW coins; let r1 := dropUnary bwW coins
  let kG := takeUnary kgW r1; let r2 := dropUnary kgW r1
  let padU := takeUnary mtW r2; let r3 := dropUnary mtW r2
  let kH := takeUnary khW r3; let r4 := dropUnary khW r3
  let tail := takeUnary mtW r4; let r5 := dropUnary mtW r4
  let rhoAlg := takeUnary rhoW r5
  let cNat := List.replicate (wordToNat cW) true
  let tG := dropUnary cNat nWord
  let zG := gf2Hash (owfOutLen G n) tG.length kG (owfPadG G n yWord)
  let uWord := zG ++ dropUnary tG padU
  let mW := List.replicate (ilInvM n) true
  let ctr := fstWord st
  let xAcc := sndWord st
  let inst := cW ++ ctr ++ kG ++ uWord ++ kH ++ tail
  let out := alg (pairWord (pairWord mW inst) rhoAlg)
  let bit := decide (out = [true])
  pairWord (incBE ctr) (xAcc ++ [bit])

private theorem ilBW_pow_le (n : Nat) : 2 ^ ilBW n ≤ 2 * n + 2 := by
  dsimp only [ilBW]
  rw [Nat.pow_succ]
  have h := (pow_log2_bounds (n + 1)).1 (Nat.succ_pos n)
  omega

private theorem core_ilInvStep_bit_eq (a : Word) : [a == [true]] = [decide (a = [true])] := by
  by_cases h : a = [true] <;> simp [h]

private def ilInvStepTG (u : Word) : Word :=
  let nWord := fstWord (fstWord u)
  let coins := sndWord u
  let n := nWord.length
  let cW := takeUnary (List.replicate (ilBW n) true) coins
  dropUnary (List.replicate (wordToNat cW) true) nWord

private theorem core_ilInvStepTG :
    CorePolyTimeFn (fun p => ilInvStepTG (fstWord p)) := by
  have hU : CorePolyTimeFn (fun p => fstWord p) := core_fst
  have hnW : CorePolyTimeFn (fun p => fstWord (fstWord (fstWord p))) :=
    core_fst_of (core_fst_of hU)
  have hcoins : CorePolyTimeFn (fun p => sndWord (fstWord p)) := core_snd_of hU
  have hcW := core_takeUnary (core_ilBW hnW) hcoins
  have hcNat : CorePolyTimeFn (fun p =>
      List.replicate (wordToNat (takeUnary (List.replicate (ilBW (fstWord (fstWord (fstWord p))).length) true)
        (sndWord (fstWord p)))) true) := by
    refine core_wordToNatBounded hcW hnW fun p => ?_
    have hlen : (takeUnary (List.replicate (ilBW (fstWord (fstWord (fstWord p))).length) true)
        (sndWord (fstWord p))).length ≤ ilBW (fstWord (fstWord (fstWord p))).length := by
      rw [takeUnary_eq, List.length_take, List.length_replicate]
      exact Nat.min_le_left _ _
    have hlt := wordToNat_lt_pow (takeUnary (List.replicate (ilBW (fstWord (fstWord (fstWord p))).length) true)
      (sndWord (fstWord p)))
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlen
    have hbd := ilBW_pow_le (fstWord (fstWord (fstWord p))).length
    omega
  exact (core_dropUnary hcNat hnW).of_eq fun _ => rfl

private def ilInvStepUWord (G : OWFData) (u : Word) : Word :=
  let nWord := fstWord (fstWord u)
  let yWord := sndWord (fstWord u)
  let coins := sndWord u
  let n := nWord.length
  let bwW := List.replicate (ilBW n) true
  let kgW := List.replicate (ilLenKG G n) true
  let mtW := List.replicate (ilMaxT n) true
  let r1 := dropUnary bwW coins
  let kG := takeUnary kgW r1; let r2 := dropUnary kgW r1
  let padU := takeUnary mtW r2
  let tG := ilInvStepTG u
  let zG := gf2Hash (owfOutLen G n) tG.length kG (owfPadG G n yWord)
  zG ++ dropUnary tG padU

private theorem core_ilInvStepUWord (G : OWFData) :
    CorePolyTimeFn (fun p => ilInvStepUWord G (fstWord p)) := by
  have hU : CorePolyTimeFn (fun p => fstWord p) := core_fst
  have hnW : CorePolyTimeFn (fun p => fstWord (fstWord (fstWord p))) :=
    core_fst_of (core_fst_of hU)
  have hyW : CorePolyTimeFn (fun p => sndWord (fstWord (fstWord p))) :=
    core_snd_of (core_fst_of hU)
  have hcoins : CorePolyTimeFn (fun p => sndWord (fstWord p)) := core_snd_of hU
  have hbwW := core_ilBW hnW
  have hkgW := core_ilLenKG G hnW
  have hmtW := core_ilMaxT hnW
  have hr1 := core_dropUnary hbwW hcoins
  have hkG := core_takeUnary hkgW hr1
  have hr2 := core_dropUnary hkgW hr1
  have hpadU := core_takeUnary hmtW hr2
  have htG := core_ilInvStepTG
  have hPadG := core_owfPadG G hnW hyW
  have hOutLen := core_owfOutLen G hnW
  have hzG := core_gf2Hash hOutLen htG hkG hPadG
  refine (core_append hzG (core_dropUnary htG hpadU)).of_eq fun p => ?_
  dsimp only [ilInvStepUWord]
  rw [List.length_replicate]

private def ilInvStepR3 (G : OWFData) (u : Word) : Word :=
  let n := (fstWord (fstWord u)).length
  let coins := sndWord u
  let r1 := dropUnary (List.replicate (ilBW n) true) coins
  let r2 := dropUnary (List.replicate (ilLenKG G n) true) r1
  dropUnary (List.replicate (ilMaxT n) true) r2

private theorem core_ilInvStepR3 (G : OWFData) :
    CorePolyTimeFn (fun p => ilInvStepR3 G (fstWord p)) := by
  have hnW : CorePolyTimeFn (fun p => fstWord (fstWord (fstWord p))) :=
    core_fst_of (core_fst_of core_fst)
  have hcoins : CorePolyTimeFn (fun p => sndWord (fstWord p)) := core_snd_of core_fst
  have hr1 := core_dropUnary (core_ilBW hnW) hcoins
  have hr2 := core_dropUnary (core_ilLenKG G hnW) hr1
  exact (core_dropUnary (core_ilMaxT hnW) hr2).of_eq fun _ => rfl

private def ilInvStepTailRho (G : OWFData) (rhoC rhoK : Nat) (u : Word) : Word × Word × Word :=
  let n := (fstWord (fstWord u)).length
  let r3 := ilInvStepR3 G u
  let khW := List.replicate (ilLenKH n) true
  let mtW := List.replicate (ilMaxT n) true
  let rhoW := List.replicate (ilInvRhoLen G rhoC rhoK n) true
  let kH := takeUnary khW r3; let r4 := dropUnary khW r3
  let tail := takeUnary mtW r4; let r5 := dropUnary mtW r4
  (kH, tail, takeUnary rhoW r5)

private theorem core_ilInvStepKH (G : OWFData) (rhoC rhoK : Nat) :
    CorePolyTimeFn (fun p => (ilInvStepTailRho G rhoC rhoK (fstWord p)).1) := by
  have hnW : CorePolyTimeFn (fun p => fstWord (fstWord (fstWord p))) :=
    core_fst_of (core_fst_of core_fst)
  exact (core_takeUnary (core_ilLenKH hnW) (core_ilInvStepR3 G)).of_eq fun _ => rfl

private theorem core_ilInvStepTail (G : OWFData) (rhoC rhoK : Nat) :
    CorePolyTimeFn (fun p => (ilInvStepTailRho G rhoC rhoK (fstWord p)).2.1) := by
  have hnW : CorePolyTimeFn (fun p => fstWord (fstWord (fstWord p))) :=
    core_fst_of (core_fst_of core_fst)
  have hr4 := core_dropUnary (core_ilLenKH hnW) (core_ilInvStepR3 G)
  exact (core_takeUnary (core_ilMaxT hnW) hr4).of_eq fun _ => rfl

private theorem core_ilInvStepRho (G : OWFData) (rhoC rhoK : Nat) :
    CorePolyTimeFn (fun p => (ilInvStepTailRho G rhoC rhoK (fstWord p)).2.2) := by
  have hnW : CorePolyTimeFn (fun p => fstWord (fstWord (fstWord p))) :=
    core_fst_of (core_fst_of core_fst)
  have hr4 := core_dropUnary (core_ilLenKH hnW) (core_ilInvStepR3 G)
  have hr5 := core_dropUnary (core_ilMaxT hnW) hr4
  exact (core_takeUnary (core_ilInvRhoLen G rhoC rhoK hnW) hr5).of_eq fun _ => rfl

private def ilInvStepInput (G : OWFData) (rhoC rhoK : Nat) (u st : Word) : Word :=
  let nWord := fstWord (fstWord u)
  let coins := sndWord u
  let n := nWord.length
  let bwW := List.replicate (ilBW n) true
  let kgW := List.replicate (ilLenKG G n) true
  let cW := takeUnary bwW coins; let r1 := dropUnary bwW coins
  let kG := takeUnary kgW r1
  let tr := ilInvStepTailRho G rhoC rhoK u
  let uWord := ilInvStepUWord G u
  let mW := List.replicate (ilInvM n) true
  let ctr := fstWord st
  let inst := cW ++ ctr ++ kG ++ uWord ++ tr.1 ++ tr.2.1
  pairWord (pairWord mW inst) tr.2.2

private theorem core_ilInvStepInput (G : OWFData) (rhoC rhoK : Nat) :
    CorePolyTimeFn (fun p => ilInvStepInput G rhoC rhoK (fstWord p) (sndWord (sndWord p))) := by
  have hU : CorePolyTimeFn (fun p => fstWord p) := core_fst
  have hnW : CorePolyTimeFn (fun p => fstWord (fstWord (fstWord p))) :=
    core_fst_of (core_fst_of hU)
  have hcoins : CorePolyTimeFn (fun p => sndWord (fstWord p)) := core_snd_of hU
  have hst : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hcW := core_takeUnary (core_ilBW hnW) hcoins
  have hkG := core_takeUnary (core_ilLenKG G hnW) (core_dropUnary (core_ilBW hnW) hcoins)
  have hkH := core_ilInvStepKH G rhoC rhoK
  have htail := core_ilInvStepTail G rhoC rhoK
  have hrhoAlg := core_ilInvStepRho G rhoC rhoK
  have huWord := core_ilInvStepUWord G
  have hmW := core_ilInvM hnW
  have hctr := core_fst_of hst
  have hinst := core_append (core_append (core_append (core_append (core_append hcW hctr) hkG)
    huWord) hkH) htail
  refine (core_pair (core_pair hmW hinst) hrhoAlg).of_eq fun p => ?_
  dsimp only [ilInvStepInput]

private theorem core_ilInvStep (G : OWFData) (rhoC rhoK : Nat) (alg : Word → Word)
    (halg : BMPolyTimeFn alg) :
    CorePolyTimeFn fun p => ilInvStep G rhoC rhoK alg (fstWord p) (fstWord (sndWord p))
      (sndWord (sndWord p)) := by
  have hst : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hctr := core_fst_of hst
  have hxAcc := core_snd_of hst
  have halgCore : CorePolyTimeFn alg := (corePolyTimeFn_iff_bmPolyTimeFn alg).mpr halg
  have hout := core_comp halgCore (core_ilInvStepInput G rhoC rhoK)
  have hbit := (core_eq hout (core_const [true])).of_eq fun p =>
    core_ilInvStep_bit_eq (alg (ilInvStepInput G rhoC rhoK (fstWord p) (sndWord (sndWord p))))
  refine (core_pair (core_incBE hctr) (core_append hxAcc hbit)).of_eq fun p => ?_
  dsimp only [ilInvStep, ilInvStepInput, ilInvStepTailRho, ilInvStepR3, ilInvStepUWord, ilInvStepTG]
  rfl

/-- Polynomial-time executable function backing `ilInvAlg`. -/
def ilInvRun (G : OWFData) (rhoC rhoK : Nat) (alg : Word → Word) (u : Word) : Word :=
  let n := (fstWord (fstWord u)).length
  sndWord (List.foldl (fun st k => ilInvStep G rhoC rhoK alg u (List.replicate k true) st)
    (pairWord (List.replicate (ilBW n) false) []) (List.range n))

private theorem core_ilInvRun (G : OWFData) (rhoC rhoK : Nat) (alg : Word → Word)
    (halg : BMPolyTimeFn alg) :
    CorePolyTimeFn (ilInvRun G rhoC rhoK alg) := by
  have hbud : CorePolyTimeFn (fun u => fstWord (fstWord u)) := core_fst_of core_fst
  have hinit : CorePolyTimeFn (fun u =>
      pairWord (List.replicate (ilBW (fstWord (fstWord u)).length) false) []) :=
    core_pair ((core_zeroRep (core_ilBW hbud)).of_eq fun u => by simp) (core_const [])
  have hstep := core_ilInvStep G rhoC rhoK alg halg
  let P (u : Word) (k : Nat) (st : Word) : Prop :=
    ∃ xAcc : Word, st = pairWord (natToWord (ilBW (fstWord (fstWord u)).length) k) xAcc ∧
      xAcc.length = k ∧ k ≤ (fstWord (fstWord u)).length
  have hfold := core_boundedIndexFold hbud hinit hstep P 4 1
    (fun u => ⟨[], by simp [natToWord_zero], rfl, Nat.zero_le _⟩)
    (fun u k st hk ⟨xAcc, hst, hxlen, _⟩ => by
      refine ⟨sndWord (ilInvStep G rhoC rhoK alg u (List.replicate k true) st), ?_, ?_, hk⟩
      · dsimp only [ilInvStep]
        rw [hst, fstWord_pairWord, sndWord_pairWord, incBE_natToWord, sndWord_pairWord]
      · dsimp only [ilInvStep]
        rw [hst, sndWord_pairWord, sndWord_pairWord, List.length_append, List.length_singleton, hxlen])
    (fun u k st ⟨xAcc, hst, hxlen, hkle⟩ => by
      have hbw : ilBW (fstWord (fstWord u)).length ≤ (fstWord (fstWord u)).length + 1 := by
        dsimp only [ilBW]; have h := log2_succ_le (fstWord (fstWord u)).length; omega
      have hu1 : (fstWord (fstWord u)).length ≤ u.length :=
        (fstWord_length_le _).trans (fstWord_length_le u)
      have hsl : st.length = 2 * ilBW (fstWord (fstWord u)).length + xAcc.length + 1 := by
        rw [hst, pairWord_length, natToWord_length]
      rw [Nat.pow_one]
      omega)
  exact (core_snd_of hfold).of_eq fun _ => rfl

private theorem ilInLen_poly_bound (G : OWFData) (n : Nat) :
    ilInLen G n ≤ (32 * max G.wg.coeff 1 + 128) * (n + 1) ^ (max G.wg.deg 1 + 1) := by
  have hbw : ilBW n ≤ n + 1 := by dsimp only [ilBW]; have h := log2_succ_le n; omega
  have hL : ilL n ≤ n + 5 := by
    dsimp only [ilL]
    have h := log2_succ_le (n + 1)
    have heq : n + 2 = (n + 1) + 1 := by omega
    rw [heq]; omega
  have hmt : ilMaxT n ≤ 20 * (n + 1) := by dsimp only [ilMaxT]; omega
  have hout : owfOutLen G n + 1 ≤ (max G.wg.coeff 1 + 2) * (n + 1) ^ G.wg.deg := by
    dsimp only [owfOutLen]
    have h1 : 1 ≤ (n + 1) ^ G.wg.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  have h1 : (n + 1) ^ 1 ≤ (n + 1) ^ (max G.wg.deg 1 + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ (max G.wg.deg 1 + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hkG : ilLenKG G n ≤ 20 * (max G.wg.coeff 1 + 2) * (n + 1) ^ (max G.wg.deg 1 + 1) := by
    dsimp only [ilLenKG]
    have hpow : (n + 1) * (n + 1) ^ G.wg.deg ≤ (n + 1) ^ (max G.wg.deg 1 + 1) := by
      rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    calc ilMaxT n * (owfOutLen G n + 1)
        ≤ (20 * (n + 1)) * ((max G.wg.coeff 1 + 2) * (n + 1) ^ G.wg.deg) :=
          Nat.mul_le_mul hmt hout
      _ = 20 * (max G.wg.coeff 1 + 2) * ((n + 1) * (n + 1) ^ G.wg.deg) := by ring
      _ ≤ 20 * (max G.wg.coeff 1 + 2) * (n + 1) ^ (max G.wg.deg 1 + 1) :=
          Nat.mul_le_mul_left _ hpow
  have hkH : ilLenKH n ≤ 20 * (n + 1) ^ 2 := by
    dsimp only [ilLenKH]
    calc ilMaxT n * (n + 1) ≤ (20 * (n + 1)) * (n + 1) := Nat.mul_le_mul_right _ hmt
      _ = 20 * (n + 1) ^ 2 := by ring
  dsimp only [ilInLen]
  nlinarith

private theorem ilInvUsedCoinLen_poly_bound (G : OWFData) (rhoC rhoK : Nat) :
    ∃ cC kC : Nat, ∀ n : Nat, ilInvUsedCoinLen G rhoC rhoK n ≤ cC * (n + 1) ^ kC := by
  let Cin := 32 * max G.wg.coeff 1 + 128
  let Kin := max G.wg.deg 1 + 1
  let D := max Kin 14
  let B := Cin + 2 ^ 58 + 1
  refine ⟨Cin + rhoC * B ^ rhoK, max Kin (D * rhoK), fun n => ?_⟩
  have hin : ilInLen G n ≤ Cin * (n + 1) ^ Kin := ilInLen_poly_bound G n
  have hM : ilInvM n ≤ 2 ^ 58 * (n + 1) ^ 14 := by
    dsimp only [ilInvM]
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    calc 2 ^ 44 * (n + 2) ^ 14
        ≤ 2 ^ 44 * (2 * (n + 1)) ^ 14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 14)
      _ = 2 ^ 58 * (n + 1) ^ 14 := by rw [Nat.mul_pow]; ring
  have hsum : ilInLen G n + ilInvM n + 1 ≤ B * (n + 1) ^ D := by
    have hp1 : (n + 1) ^ Kin ≤ (n + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hp2 : (n + 1) ^ 14 ≤ (n + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hp3 : 1 ≤ (n + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [B]
    nlinarith
  have hrho : ilInvRhoLen G rhoC rhoK n ≤ (rhoC * B ^ rhoK) * (n + 1) ^ (D * rhoK) := by
    dsimp only [ilInvRhoLen]
    calc rhoC * (ilInLen G n + ilInvM n + 1) ^ rhoK
        ≤ rhoC * (B * (n + 1) ^ D) ^ rhoK :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum rhoK)
      _ = (rhoC * B ^ rhoK) * (n + 1) ^ (D * rhoK) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  have hpre : ilBW n + ilLenKG G n + ilMaxT n + ilLenKH n + ilMaxT n ≤ ilInLen G n := by
    dsimp only [ilInLen]; omega
  have hpA : (n + 1) ^ Kin ≤ (n + 1) ^ max Kin (D * rhoK) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hpB : (n + 1) ^ (D * rhoK) ≤ (n + 1) ^ max Kin (D * rhoK) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  dsimp only [ilInvUsedCoinLen]
  calc ilBW n + ilLenKG G n + ilMaxT n + ilLenKH n + ilMaxT n + ilInvRhoLen G rhoC rhoK n
      ≤ ilInLen G n + ilInvRhoLen G rhoC rhoK n := Nat.add_le_add_right hpre _
    _ ≤ Cin * (n + 1) ^ Kin + rhoC * B ^ rhoK * (n + 1) ^ (D * rhoK) := Nat.add_le_add hin hrho
    _ ≤ Cin * (n + 1) ^ max Kin (D * rhoK) + rhoC * B ^ rhoK * (n + 1) ^ max Kin (D * rhoK) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hpA) (Nat.mul_le_mul_left _ hpB)
    _ = (Cin + rhoC * B ^ rhoK) * (n + 1) ^ max Kin (D * rhoK) := by ring

/-- Uniform `PPTAlg` inverter constructed from a `InHeurBPP` solver `alg` for `(ilLang G, uniformSampler)`. -/
noncomputable def ilInvAlg (G : OWFData) (rhoC rhoK : Nat) (alg : Word → Word)
    (halg : BMPolyTimeFn alg) : PPTAlg where
  coinC := (ilInvUsedCoinLen_poly_bound G rhoC rhoK).choose
  coinK := (ilInvUsedCoinLen_poly_bound G rhoC rhoK).choose_spec.choose
  run := ilInvRun G rhoC rhoK alg
  runPoly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_ilInvRun G rhoC rhoK alg halg)

private theorem ilInvAlg_coinLen_ge (G : OWFData) (rhoC rhoK : Nat) (alg : Word → Word)
    (halg : BMPolyTimeFn alg) (n : Nat) :
    ilInvUsedCoinLen G rhoC rhoK n ≤ (ilInvAlg G rhoC rhoK alg halg).coinLen n :=
  (ilInvUsedCoinLen_poly_bound G rhoC rhoK).choose_spec.choose_spec n

private theorem ilInvStep_eq (G : OWFData) (rhoC rhoK : Nat) (alg : Word → Word)
    (n : Nat) (y cW kG padU kH tail rhoAlg extra xAcc : Word) (k : Nat)
    (hcW : cW.length = ilBW n) (hkG : kG.length = ilLenKG G n)
    (hpad : padU.length = ilMaxT n) (hkH : kH.length = ilLenKH n)
    (htail : tail.length = ilMaxT n) (hrho : rhoAlg.length = ilInvRhoLen G rhoC rhoK n) :
    let u := pairWord (pairWord (List.replicate n true) y)
      (cW ++ kG ++ padU ++ kH ++ tail ++ rhoAlg ++ extra)
    let c := min (wordToNat cW) n
    let uWord := gf2Hash (owfOutLen G n) (n - c) kG (owfPadG G n y) ++ padU.drop (n - c)
    let inst := cW ++ natToWord (ilBW n) k ++ kG ++ uWord ++ kH ++ tail
    let bit := decide (alg (pairWord (pairWord (List.replicate (ilInvM n) true) inst) rhoAlg) = [true])
    ilInvStep G rhoC rhoK alg u (List.replicate k true)
      (pairWord (natToWord (ilBW n) k) xAcc) =
      pairWord (natToWord (ilBW n) (k + 1)) (xAcc ++ [bit]) := by
  intro u c uWord inst bit
  dsimp only [ilInvStep]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, List.length_replicate]
  simp only [takeUnary_eq, dropUnary_eq, List.length_replicate, List.append_assoc]
  rw [list_take_append_eq hcW, list_drop_append_eq hcW]
  rw [list_take_append_eq hkG, list_drop_append_eq hkG]
  rw [list_take_append_eq hpad, list_drop_append_eq hpad]
  rw [list_take_append_eq hkH, list_drop_append_eq hkH]
  rw [list_take_append_eq htail, list_drop_append_eq htail]
  rw [list_take_append_eq hrho]
  have htGlen : ((List.replicate n true).drop (wordToNat cW)).length = n - c := by
    rw [List.length_drop, List.length_replicate]; omega
  rw [htGlen, incBE_natToWord]
  dsimp only [bit, inst, uWord]
  simp only [List.append_assoc]

private theorem ilInvAlg_eval_spec (G : OWFData) (rhoC rhoK : Nat) (alg : Word → Word)
    (halg : BMPolyTimeFn alg) (n : Nat) (y cW kG padU kH tail rhoAlg extra : Word)
    (hcW : cW.length = ilBW n) (hkG : kG.length = ilLenKG G n)
    (hpad : padU.length = ilMaxT n) (hkH : kH.length = ilLenKH n)
    (htail : tail.length = ilMaxT n) (hrho : rhoAlg.length = ilInvRhoLen G rhoC rhoK n) :
    let c := min (wordToNat cW) n
    let uWord := gf2Hash (owfOutLen G n) (n - c) kG (owfPadG G n y) ++ padU.drop (n - c)
    (ilInvAlg G rhoC rhoK alg halg).eval n y
      (cW ++ kG ++ padU ++ kH ++ tail ++ rhoAlg ++ extra) =
      (List.range n).map fun k =>
        let inst := cW ++ natToWord (ilBW n) k ++ kG ++ uWord ++ kH ++ tail
        decide (alg (pairWord (pairWord (List.replicate (ilInvM n) true) inst) rhoAlg) = [true]) := by
  intro c uWord
  dsimp only [PPTAlg.eval, ilInvAlg, ilInvRun]
  rw [fstWord_pairWord, fstWord_pairWord, List.length_replicate]
  let bitFn : Nat → Bool := fun k =>
    let inst := cW ++ natToWord (ilBW n) k ++ kG ++ uWord ++ kH ++ tail
    decide (alg (pairWord (pairWord (List.replicate (ilInvM n) true) inst) rhoAlg) = [true])
  have hfold : ∀ m : Nat,
      List.foldl (fun st k => ilInvStep G rhoC rhoK alg
        (pairWord (pairWord (List.replicate n true) y)
          (cW ++ kG ++ padU ++ kH ++ tail ++ rhoAlg ++ extra)) (List.replicate k true) st)
        (pairWord (List.replicate (ilBW n) false) []) (List.range m) =
      pairWord (natToWord (ilBW n) m) ((List.range m).map bitFn) := by
    intro m
    induction m with
    | zero => simp [natToWord_zero]
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_append, List.map_cons, List.map_nil, ih]
        exact ilInvStep_eq G rhoC rhoK alg n y cW kG padU kH tail rhoAlg extra
          ((List.range m).map bitFn) m hcW hkG hpad hkH htail hrho
  rw [hfold n, sndWord_pairWord]

private theorem ilCheck_concat (G : OWFData) (n : Nat) (cW iW kG u kH tail x : Word)
    (hcW : cW.length = ilBW n) (hiW : iW.length = ilBW n) (hkG : kG.length = ilLenKG G n)
    (hu : u.length = ilMaxT n) (hkH : kH.length = ilLenKH n) (htail : tail.length = ilMaxT n) :
    let inst := cW ++ iW ++ kG ++ u ++ kH ++ tail
    inst.length = ilInLen G n ∧
    ilCheck G inst x =
      let c := min (wordToNat cW) n
      let tG := n - c
      let tH := c + 4 * ilL n
      (gf2Hash (owfOutLen G n) tG kG (owfPadG G n (G.g x)) == u.take tG) &&
      (gf2Hash n tH kH x == tail.take tH) &&
      x.getD (wordToNat iW) false := by
  intro inst
  have hlen : inst.length = ilInLen G n := by
    dsimp only [inst, ilInLen]; simp only [List.length_append, hcW, hiW, hkG, hu, hkH, htail]; omega
  refine ⟨hlen, ?_⟩
  dsimp only [ilCheck]
  have hn : ilMaxN G inst.length = n := hlen ▸ ilMaxN_ilInLen_eq G n
  rw [hn]
  dsimp only [inst]
  simp only [List.append_assoc]
  rw [list_take_append_eq hcW, list_drop_append_eq hcW]
  rw [list_take_append_eq hiW, list_drop_append_eq hiW]
  rw [list_take_append_eq hkG, list_drop_append_eq hkG]
  rw [list_take_append_eq hu, list_drop_append_eq hu]
  rw [list_take_append_eq hkH, list_drop_append_eq hkH]

private theorem map_range_getD_eq (w : Word) :
    (List.range w.length).map (fun i => w.getD i false) = w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton xs b ih =>
      rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
        List.map_cons, List.map_nil]
      congr 1
      · refine (List.map_congr_left fun i hi => ?_).trans ih
        have hilt : i < xs.length := List.mem_range.mp hi
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
      · simp [List.getD_eq_getElem?_getD]

private theorem ilInv_succeeds_of_goodTriple_and_no_err (G : OWFData) (rhoC rhoK : Nat)
    (alg : Word → Word) (halg : BMPolyTimeFn alg) (n cStar : Nat) (hc : cStar ≤ n)
    (y₀ x₀ kG kG_pad u₂ kH kH_pad tail₁ tail₂ rhoAlg extra padU₁ : Word)
    (_hyLen : y₀.length = owfOutLen G n)
    (hx₀ : x₀ ∈ preFiber G n y₀)
    (hkG : kG.length = (n - cStar) * (owfOutLen G n + 1))
    (hkGp : kG_pad.length = (ilMaxT n - (n - cStar)) * (owfOutLen G n + 1))
    (hpad1 : padU₁.length = n - cStar)
    (hu2 : u₂.length = cStar + 4 * ilL n)
    (hkH : kH.length = (cStar + 4 * ilL n) * (n + 1))
    (hkHp : kH_pad.length = (ilMaxT n - (cStar + 4 * ilL n)) * (n + 1))
    (htail1 : tail₁.length = cStar + 4 * ilL n)
    (htail2 : tail₂.length = ilMaxT n - (cStar + 4 * ilL n))
    (hrho : rhoAlg.length = ilInvRhoLen G rhoC rhoK n)
    (hgood : ilGoodTriple G n cStar y₀ kG kH tail₁)
    (hnoerr : ∀ i : Nat, i < n →
      let cW₀ := natToWord (ilBW n) cStar
      let iW := natToWord (ilBW n) i
      let kGfull := kG ++ kG_pad
      let zG := gf2Hash (owfOutLen G n) (n - cStar) kG y₀
      let u := zG ++ u₂
      let kHfull := kH ++ kH_pad
      let tail := tail₁ ++ tail₂
      let inst := cW₀ ++ iW ++ kGfull ++ u ++ kHfull ++ tail
      alg (pairWord (pairWord (List.replicate (ilInvM n) true) inst) rhoAlg) = [ilLang G inst]) :
    let cW₀ := natToWord (ilBW n) cStar
    let kGfull := kG ++ kG_pad
    let padU := padU₁ ++ u₂
    let kHfull := kH ++ kH_pad
    let tail := tail₁ ++ tail₂
    let coins := cW₀ ++ kGfull ++ padU ++ kHfull ++ tail ++ rhoAlg ++ extra
    G.g ((ilInvAlg G rhoC rhoK alg halg).eval n (G.g x₀) coins) = G.g x₀ := by
  intro cW₀ kGfull padU kHfull tail coins
  have hcWlen : cW₀.length = ilBW n := natToWord_length (ilBW n) cStar
  have hcStar_lt : cStar < 2 ^ ilBW n :=
    Nat.lt_of_le_of_lt (Nat.le_trans hc (Nat.le_succ n)) (ilBW_bounds n).1
  have hword_c : wordToNat cW₀ = cStar := wordToNat_natToWord (ilBW n) cStar hcStar_lt
  have hkGfull_len : kGfull.length = ilLenKG G n := by
    dsimp only [kGfull, ilLenKG]
    rw [List.length_append, hkG, hkGp, ← Nat.add_mul, Nat.add_sub_of_le (by dsimp only [ilMaxT]; omega)]
  have hpad_len : padU.length = ilMaxT n := by
    dsimp only [padU, ilMaxT]; rw [List.length_append, hpad1, hu2]; omega
  have hkHfull_len : kHfull.length = ilLenKH n := by
    dsimp only [kHfull, ilLenKH]
    rw [List.length_append, hkH, hkHp, ← Nat.add_mul, Nat.add_sub_of_le (by dsimp only [ilMaxT]; omega)]
  have htail_len : tail.length = ilMaxT n := by
    dsimp only [tail, ilMaxT] at htail2 ⊢; rw [List.length_append, htail1, htail2]; clear * - hc; omega
  have heval := ilInvAlg_eval_spec G rhoC rhoK alg halg n (G.g x₀) cW₀ kGfull padU kHfull tail
    rhoAlg extra hcWlen hkGfull_len hpad_len hkHfull_len htail_len hrho
  have hcmin : min (wordToNat cW₀) n = cStar := by rw [hword_c]; omega
  have hx₀y : owfPadG G n (G.g x₀) = y₀ := ((mem_preFiber_iff G n y₀ x₀).mp hx₀).2
  have hgfG : gf2Hash (owfOutLen G n) (n - cStar) kGfull y₀ =
      gf2Hash (owfOutLen G n) (n - cStar) kG y₀ :=
    gf2Hash_append_left (owfOutLen G n) (n - cStar) kG kG_pad y₀ hkG
  have hdropPad : padU.drop (n - cStar) = u₂ := list_drop_append_eq hpad1
  rcases hgood with ⟨x', hx', hx'H, hx'U⟩
  have hx'len : x'.length = n := ((mem_preFiber_iff G n y₀ x').mp hx').1
  have hx'y : owfPadG G n (G.g x') = y₀ := ((mem_preFiber_iff G n y₀ x').mp hx').2
  have hbits : (ilInvAlg G rhoC rhoK alg halg).eval n (G.g x₀) coins = x' := by
    dsimp only [coins]
    rw [heval]
    have hcon : (List.range n).map (fun k =>
        decide (alg (pairWord (pairWord (List.replicate (ilInvM n) true)
          (cW₀ ++ natToWord (ilBW n) k ++ kGfull ++
            (gf2Hash (owfOutLen G n) (n - min (wordToNat cW₀) n) kGfull (owfPadG G n (G.g x₀)) ++
              padU.drop (n - min (wordToNat cW₀) n)) ++ kHfull ++ tail)) rhoAlg) = [true])) =
        (List.range x'.length).map (fun k => x'.getD k false) := by
      rw [hx'len]
      refine List.map_congr_left fun k hk => ?_
      have hklt : k < n := List.mem_range.mp hk
      rw [hcmin, hx₀y, hgfG, hdropPad, hnoerr k hklt]
      set iW := natToWord (ilBW n) k
      set zG := gf2Hash (owfOutLen G n) (n - cStar) kG y₀
      set u := zG ++ u₂
      set inst := cW₀ ++ iW ++ kGfull ++ u ++ kHfull ++ tail
      have hiWlen : iW.length = ilBW n := natToWord_length (ilBW n) k
      have hu_len : u.length = ilMaxT n := by
        dsimp only [u, ilMaxT]; rw [List.length_append, gf2Hash_length, hu2]; omega
      have hchk := fun x => ilCheck_concat G n cW₀ iW kGfull u kHfull tail x
        hcWlen hiWlen hkGfull_len hu_len hkHfull_len htail_len
      have hinst_len : inst.length = ilInLen G n := (hchk x').1
      have hmn : ilMaxN G inst.length = n := hinst_len ▸ ilMaxN_ilInLen_eq G n
      have hmn' : ilMaxN G (ilInLen G n) = n := hinst_len ▸ hmn
      have hlang_un : ilLang G inst = (wordsOfLen n).any (ilCheck G inst) := by
        dsimp only [ilLang]
        rw [hinst_len, hmn']
        simp
      have hlang_iff : ilLang G inst = true ↔ x'.getD k false = true := by
        rw [hlang_un, List.any_eq_true]
        constructor
        · rintro ⟨x₁, hx₁m, hx₁c⟩
          rw [(hchk x₁).2, hcmin] at hx₁c
          simp only [Bool.and_eq_true, beq_iff_eq] at hx₁c
          have htakeU : u.take (n - cStar) = zG := list_take_append_eq (gf2Hash_length _ _ _ _)
          have htakeT : tail.take (cStar + 4 * ilL n) = tail₁ := list_take_append_eq htail1
          have hgfG₁ : gf2Hash (owfOutLen G n) (n - cStar) kGfull (owfPadG G n (G.g x₁)) =
              gf2Hash (owfOutLen G n) (n - cStar) kG (owfPadG G n (G.g x₁)) :=
            gf2Hash_append_left (owfOutLen G n) (n - cStar) kG kG_pad _ hkG
          have hgfH₁ : gf2Hash n (cStar + 4 * ilL n) kHfull x₁ =
              gf2Hash n (cStar + 4 * ilL n) kH x₁ :=
            gf2Hash_append_left n (cStar + 4 * ilL n) kH kH_pad _ hkH
          have heq_x : x₁ = x' := by
            by_contra hne
            exact hx'U x₁ hx₁m hne
              ⟨by rw [← hgfG₁, hx₁c.1.1, htakeU], by rw [← hgfH₁, hx₁c.1.2, htakeT]⟩
          subst heq_x
          have hkl : wordToNat iW = k :=
            wordToNat_natToWord (ilBW n) k (Nat.lt_trans hklt (Nat.lt_trans (Nat.lt_succ_self n) (ilBW_bounds n).1))
          rw [← hkl]
          exact hx₁c.2
        · intro hget
          refine ⟨x', (mem_wordsOfLen_iff n x').mpr hx'len, ?_⟩
          rw [(hchk x').2, hcmin]
          have htakeU : u.take (n - cStar) = zG := list_take_append_eq (gf2Hash_length _ _ _ _)
          have htakeT : tail.take (cStar + 4 * ilL n) = tail₁ := list_take_append_eq htail1
          have hgfH' : gf2Hash n (cStar + 4 * ilL n) kHfull x' = tail₁ := by
            rw [gf2Hash_append_left n (cStar + 4 * ilL n) kH kH_pad _ hkH, hx'H]
          have hkl : wordToNat iW = k :=
            wordToNat_natToWord (ilBW n) k (Nat.lt_trans hklt (Nat.lt_trans (Nat.lt_succ_self n) (ilBW_bounds n).1))
          simp only [hx'y, hgfG, htakeU, hgfH', htakeT, hkl, beq_self_eq_true, Bool.true_and]
          simpa [List.getD_eq_getElem?_getD] using hget
      cases hbl : ilLang G inst <;> cases hgx : x'.getD k false <;> simp_all
    rw [hcon, map_range_getD_eq x']
  rw [hbits]
  have hx₀len : x₀.length = n := ((mem_preFiber_iff G n y₀ x₀).mp hx₀).1
  exact owfPadG_inj G (hx'len ▸ owfData_g_len_lt G x') (hx₀len ▸ owfData_g_len_lt G x₀)
    (hx'y.trans hx₀y.symm)

/-! ## Section 3: Impagliazzo–Levin Contradiction `ExistsOWF → DistNP ⊈ HeurBPP` -/

private theorem sum_wordsOfLen_ge_single (a : Nat) (w₀ : Word) (hw : w₀.length = a)
    (f : Word → Nat) : f w₀ ≤ ((wordsOfLen a).map f).sum := by
  have hmem : w₀ ∈ wordsOfLen a := (mem_wordsOfLen_iff a w₀).mpr hw
  have hsub : ∀ xs : List Word, w₀ ∈ xs → f w₀ ≤ (xs.map f).sum := by
    intro xs hxs
    induction xs with
    | nil => cases hxs
    | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons]
        cases List.mem_cons.mp hxs with
        | inl h => subst h; omega
        | inr h => have := ih h; omega
  exact hsub (wordsOfLen a) hmem

private theorem sum_fibers_le (G : OWFData) (n : Nat) (Y : List Word) (hNodup : Y.Nodup)
    (Φ : Word → Nat) :
    (Y.map fun y => ((preFiber G n y).map Φ).sum).sum ≤ ((wordsOfLen n).map Φ).sum := by
  have hdisj : ∀ (ys : List Word), ys.Nodup →
      (ys.map fun y => ((preFiber G n y).map Φ).sum).sum =
      ((wordsOfLen n).map fun x => if owfPadG G n (G.g x) ∈ ys then Φ x else 0).sum := by
    intro ys hyd
    induction ys with
    | nil => simp
    | cons y ys ih =>
        have h1 := ih (List.nodup_cons.mp hyd).2
        have hy_nin : y ∉ ys := (List.nodup_cons.mp hyd).1
        simp only [List.map_cons, List.sum_cons, h1]
        have hfib : ((preFiber G n y).map Φ).sum =
            ((wordsOfLen n).map fun x => if owfPadG G n (G.g x) = y then Φ x else 0).sum := by
          dsimp only [preFiber]
          clear h1 hy_nin hyd ih
          induction (wordsOfLen n) with
          | nil => simp
          | cons a as iha =>
              by_cases ha : owfPadG G n (G.g a) = y
              · simp [ha, iha]
              · simp [ha, iha]
        rw [hfib, ← fw_sum_map_add]
        refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
        by_cases heq : owfPadG G n (G.g x) = y
        · simp [heq, hy_nin]
        · by_cases hin : owfPadG G n (G.g x) ∈ ys <;> simp [heq, hin]
  rw [hdisj Y hNodup]
  exact fw_sum_le (wordsOfLen n) _ _ fun x _ => by split_ifs <;> omega

private theorem filter_union_bound {α : Type} (xs : List α) (P Q : α → Prop)
    (E : Nat → α → Prop) [DecidablePred P] [DecidablePred Q] [∀ i, DecidablePred (E i)]
    (n : Nat) (himp : ∀ x ∈ xs, Q x → (∀ i < n, ¬ E i x) → P x) :
    ((xs.filter fun x => decide (Q x)).length : Int) -
      (((List.range n).map fun i => (xs.filter fun x => decide (E i x)).length).sum : Int) ≤
    ((xs.filter fun x => decide (P x)).length : Int) := by
  have hpoint : ∀ x ∈ xs,
      (if Q x then (1 : Int) else 0) -
        ((List.range n).map fun i => if E i x then (1 : Int) else 0).sum ≤
      if P x then 1 else 0 := by
    intro x hx
    have hnonneg : (0 : Int) ≤ ((List.range n).map fun i => if E i x then (1 : Int) else 0).sum :=
      List.sum_nonneg fun v hv => by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; split_ifs <;> omega
    by_cases hP : P x
    · simp only [hP, ↓reduceIte]; split_ifs <;> omega
    · by_cases hQ : Q x
      · have hex : ∃ i ∈ List.range n, E i x := by
          by_contra hno
          apply hP
          exact himp x hx hQ fun i hi hE => hno ⟨i, List.mem_range.mpr hi, hE⟩
        have hge := list_sum_int_ge_one_of_exists (List.range n) (fun i => E i x) hex
        simp only [hP, hQ, ↓reduceIte]
        omega
      · simp only [hP, hQ, ↓reduceIte]
        omega
  have hsum : (xs.map fun x => (if Q x then (1 : Int) else 0) -
      ((List.range n).map fun i => if E i x then (1 : Int) else 0).sum).sum ≤
      (xs.map fun x => if P x then (1 : Int) else 0).sum :=
    fw_sum_int_le xs _ _ hpoint
  rw [fw_sum_int_sub] at hsum
  have hcQ : (xs.map fun x => if Q x then (1 : Int) else 0).sum =
      ((xs.filter fun x => decide (Q x)).length : Int) := by
    rw [fw_filter_len_eq_sum, ← fw_sum_int_cast]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    split_ifs <;> rfl
  have hcP : (xs.map fun x => if P x then (1 : Int) else 0).sum =
      ((xs.filter fun x => decide (P x)).length : Int) := by
    rw [fw_filter_len_eq_sum, ← fw_sum_int_cast]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    split_ifs <;> rfl
  have hcE : (xs.map fun x => ((List.range n).map fun i => if E i x then (1 : Int) else 0).sum).sum =
      (((List.range n).map fun i => (xs.filter fun x => decide (E i x)).length).sum : Int) := by
    have hnat : (xs.map fun x => ((List.range n).map fun i => if E i x then 1 else 0).sum).sum =
        ((List.range n).map fun i => (xs.filter fun x => decide (E i x)).length).sum := by
      rw [fw_sum_comm xs (List.range n)]
      refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
      rw [fw_filter_len_eq_sum]
    rw [← hnat, ← fw_sum_int_cast]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [← fw_sum_int_cast]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    split_ifs <;> rfl
  rw [hcQ, hcP, hcE] at hsum
  exact hsum

private theorem il_error_total_le_inHeur (G : OWFData) (n cStar rhoC rhoK i : Nat)
    (hc : cStar ≤ n) (_hi : i < n)
    (F : Word → Word → Nat) :
    let d := owfOutLen G n
    let tG := n - cStar
    let tH := cStar + 4 * ilL n
    let rhoLen := ilInvRhoLen G rhoC rhoK n
    let len_kGp := (ilMaxT n - tG) * (d + 1)
    let lenOm := len_kGp + (tH + (ilLenKH n + (ilMaxT n + rhoLen)))
    let K := wordsOfLen (tG * (d + 1))
    let Z := wordsOfLen tG
    let pairs := K.flatMap fun kG => Z.map fun z => (kG, z)
    let omegaList := wordsOfLen lenOm
    (pairs.map fun p => (omegaList.map fun ω =>
      let kGp := ω.take len_kGp; let r1 := ω.drop len_kGp
      let u2 := r1.take tH; let r2 := r1.drop tH
      let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
      let tail := r3.take (ilMaxT n); let rhoAlg := r3.drop (ilMaxT n)
      let inst := natToWord (ilBW n) cStar ++ natToWord (ilBW n) i ++
        (p.1 ++ kGp) ++ (p.2 ++ u2) ++ kHfull ++ tail
      F inst rhoAlg).sum).sum ≤
    ((wordsOfLen (ilInLen G n)).map fun z =>
      ((wordsOfLen rhoLen).map fun ρ => F z ρ).sum).sum := by
  intro d tG tH rhoLen len_kGp lenOm K Z pairs omegaList
  have htGtH : tG + tH = ilMaxT n := by dsimp only [tG, tH, ilMaxT]; omega
  have htG_le : tG ≤ ilMaxT n := by omega
  let cW₀ := natToWord (ilBW n) cStar
  let iW := natToWord (ilBW n) i
  have hcW₀ : cW₀.length = ilBW n := natToWord_length _ _
  have hiW : iW.length = ilBW n := natToWord_length _ _
  have hunpack : ∀ p : Word × Word,
      (omegaList.map fun ω =>
        let kGp := ω.take len_kGp; let r1 := ω.drop len_kGp
        let u2 := r1.take tH; let r2 := r1.drop tH
        let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
        let tail := r3.take (ilMaxT n); let rhoAlg := r3.drop (ilMaxT n)
        let inst := cW₀ ++ iW ++ (p.1 ++ kGp) ++ (p.2 ++ u2) ++ kHfull ++ tail
        F inst rhoAlg).sum =
      ((wordsOfLen len_kGp).map fun kGp =>
        ((wordsOfLen tH).map fun u2 =>
          ((wordsOfLen (ilLenKH n)).map fun kHfull =>
            ((wordsOfLen (ilMaxT n)).map fun tail =>
              ((wordsOfLen rhoLen).map fun rhoAlg =>
                F (cW₀ ++ iW ++ (p.1 ++ kGp) ++ (p.2 ++ u2) ++ kHfull ++ tail) rhoAlg).sum).sum).sum).sum).sum := by
    intro p
    dsimp only [omegaList, lenOm]
    rw [wordsOfLen_split_eq len_kGp]
    refine congrArg List.sum (List.map_congr_left fun kGp hkGp => ?_)
    have hkGpl : kGp.length = len_kGp := (mem_wordsOfLen_iff _ _).mp hkGp
    rw [wordsOfLen_split_eq tH]
    refine congrArg List.sum (List.map_congr_left fun u2 hu2 => ?_)
    have hu2l : u2.length = tH := (mem_wordsOfLen_iff _ _).mp hu2
    rw [wordsOfLen_split_eq (ilLenKH n)]
    refine congrArg List.sum (List.map_congr_left fun kHfull hkHf => ?_)
    have hkHfl : kHfull.length = ilLenKH n := (mem_wordsOfLen_iff _ _).mp hkHf
    rw [wordsOfLen_split_eq (ilMaxT n)]
    refine congrArg List.sum (List.map_congr_left fun tail htail => ?_)
    have htaill : tail.length = ilMaxT n := (mem_wordsOfLen_iff _ _).mp htail
    refine congrArg List.sum (List.map_congr_left fun rhoAlg _ => ?_)
    rw [list_take_append_eq hkGpl, list_drop_append_eq hkGpl]
    rw [list_take_append_eq hu2l, list_drop_append_eq hu2l]
    rw [list_take_append_eq hkHfl, list_drop_append_eq hkHfl]
    rw [list_take_append_eq htaill, list_drop_append_eq htaill]
  have hL : (pairs.map fun p => (omegaList.map fun ω =>
      let kGp := ω.take len_kGp; let r1 := ω.drop len_kGp
      let u2 := r1.take tH; let r2 := r1.drop tH
      let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
      let tail := r3.take (ilMaxT n); let rhoAlg := r3.drop (ilMaxT n)
      let inst := cW₀ ++ iW ++ (p.1 ++ kGp) ++ (p.2 ++ u2) ++ kHfull ++ tail
      F inst rhoAlg).sum).sum =
      ((wordsOfLen (ilLenKG G n)).map fun kGfull =>
        ((wordsOfLen (ilMaxT n)).map fun u =>
          ((wordsOfLen (ilLenKH n)).map fun kHfull =>
            ((wordsOfLen (ilMaxT n)).map fun tail =>
              ((wordsOfLen rhoLen).map fun rhoAlg =>
                F (cW₀ ++ iW ++ kGfull ++ u ++ kHfull ++ tail) rhoAlg).sum).sum).sum).sum).sum := by
    dsimp only [pairs]
    rw [fw_sum_flatMap]
    have hmap_z : ∀ kG : Word, ((Z.map fun z => (kG, z)).map fun p => (omegaList.map fun ω =>
        let kGp := ω.take len_kGp; let r1 := ω.drop len_kGp
        let u2 := r1.take tH; let r2 := r1.drop tH
        let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
        let tail := r3.take (ilMaxT n); let rhoAlg := r3.drop (ilMaxT n)
        let inst := cW₀ ++ iW ++ (p.1 ++ kGp) ++ (p.2 ++ u2) ++ kHfull ++ tail
        F inst rhoAlg).sum).sum =
        (Z.map fun z => (omegaList.map fun ω =>
          let kGp := ω.take len_kGp; let r1 := ω.drop len_kGp
          let u2 := r1.take tH; let r2 := r1.drop tH
          let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
          let tail := r3.take (ilMaxT n); let rhoAlg := r3.drop (ilMaxT n)
          let inst := cW₀ ++ iW ++ (kG ++ kGp) ++ (z ++ u2) ++ kHfull ++ tail
          F inst rhoAlg).sum).sum := fun kG => by rw [List.map_map]; rfl
    rw [congrArg List.sum (List.map_congr_left fun kG _ => hmap_z kG)]
    have hkG_len : tG * (d + 1) + len_kGp = ilLenKG G n := by
      dsimp only [len_kGp, ilLenKG]; rw [← Nat.add_mul, Nat.add_sub_of_le htG_le]
    rw [← hkG_len, wordsOfLen_split_eq (tG * (d + 1)) len_kGp]
    refine congrArg List.sum (List.map_congr_left fun kG _ => ?_)
    have hinner : ∀ z ∈ Z, (omegaList.map fun ω =>
        let kGp := ω.take len_kGp; let r1 := ω.drop len_kGp
        let u2 := r1.take tH; let r2 := r1.drop tH
        let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
        let tail := r3.take (ilMaxT n); let rhoAlg := r3.drop (ilMaxT n)
        let inst := cW₀ ++ iW ++ (kG ++ kGp) ++ (z ++ u2) ++ kHfull ++ tail
        F inst rhoAlg).sum =
        ((wordsOfLen len_kGp).map fun kGp =>
          ((wordsOfLen tH).map fun u2 =>
            ((wordsOfLen (ilLenKH n)).map fun kHfull =>
              ((wordsOfLen (ilMaxT n)).map fun tail =>
                ((wordsOfLen rhoLen).map fun rhoAlg =>
                  F (cW₀ ++ iW ++ (kG ++ kGp) ++ (z ++ u2) ++ kHfull ++ tail) rhoAlg).sum).sum).sum).sum).sum :=
      fun z _ => hunpack (kG, z)
    rw [congrArg List.sum (List.map_congr_left fun z hz => hinner z hz)]
    rw [fw_sum_comm Z (wordsOfLen len_kGp)]
    refine congrArg List.sum (List.map_congr_left fun kGp _ => ?_)
    dsimp only [Z]
    rw [← htGtH, wordsOfLen_split_eq tG tH]
  rw [hL]
  have hinLen_eq : ilInLen G n = ilBW n + (ilBW n + (ilLenKG G n + (ilMaxT n + (ilLenKH n + ilMaxT n)))) := by
    dsimp only [ilInLen]; omega
  rw [hinLen_eq]
  rw [wordsOfLen_split_eq (ilBW n)]
  refine le_trans ?_ (sum_wordsOfLen_ge_single (ilBW n) cW₀ hcW₀ _)
  rw [wordsOfLen_split_eq (ilBW n)]
  refine le_trans ?_ (sum_wordsOfLen_ge_single (ilBW n) iW hiW _)
  rw [wordsOfLen_split_eq (ilLenKG G n)]
  refine fw_sum_le _ _ _ fun kGf _ => ?_
  rw [wordsOfLen_split_eq (ilMaxT n)]
  refine fw_sum_le _ _ _ fun u _ => ?_
  rw [wordsOfLen_split_eq (ilLenKH n)]
  refine fw_sum_le _ _ _ fun kHf _ => ?_
  refine fw_sum_le _ _ _ fun tail _ => ?_
  refine fw_sum_le _ _ _ fun ρ _ => ?_
  simp only [List.append_assoc, le_refl]

private theorem il_error_single_step (M Nfull tot weighted Ylen two_tG four_L eight_L n : Nat)
    (hM_pos : 0 < M) (hM : M = 2 ^ 44 * (n + 2) ^ 14)
    (hL4 : four_L ≤ 2 ^ 16 * (n + 2) ^ 4)
    (h8 : eight_L ≤ 2 ^ 32 * (n + 2) ^ 8)
    (hpow8 : (four_L : Int) ^ 2 = (eight_L : Int))
    (hdense : two_tG ≤ 2 * (n + 1) * Ylen)
    (htot_ub : M * tot ≤ 4 * (n + 1) ^ 2 * Nfull)
    (hcs : ((two_tG : Int) * weighted - Ylen * tot) ^ 2 ≤ (Nfull : Int) * two_tG * Ylen * tot) :
    two_tG * weighted * (4 * four_L * n) ≤ Ylen * Nfull := by
  have hp7 : (n + 2) ^ 7 ≤ (n + 2) ^ 14 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp13 : (n + 2) ^ 13 ≤ (n + 2) ^ 14 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn12 : n + 1 ≤ n + 2 := by omega
  have hn2 : n ≤ n + 2 := by omega
  have hmt_ub : M * tot ≤ 4 * (n + 2) ^ 2 * Nfull :=
    htot_ub.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn12 2)))
  have hA : 8 * four_L * n * tot ≤ Nfull := by
    have hc1 : 8 * four_L * n ≤ 8 * (2 ^ 16 * (n + 2) ^ 4) * (n + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 hL4) hn2
    have hc2 : 2 ^ 21 * (n + 2) ^ 7 * Nfull ≤ 2 ^ 44 * (n + 2) ^ 14 * Nfull :=
      Nat.mul_le_mul_right Nfull (Nat.mul_le_mul (by decide : 2 ^ 21 ≤ 2 ^ 44) hp7)
    have hmul : M * (8 * four_L * n * tot) ≤ M * Nfull := by
      calc M * (8 * four_L * n * tot)
          = (8 * four_L * n) * (M * tot) := by ring
        _ ≤ (8 * (2 ^ 16 * (n + 2) ^ 4) * (n + 2)) * (4 * (n + 2) ^ 2 * Nfull) :=
            Nat.mul_le_mul hc1 hmt_ub
        _ = 2 ^ 21 * (n + 2) ^ 7 * Nfull := by ring
        _ ≤ 2 ^ 44 * (n + 2) ^ 14 * Nfull := hc2
        _ = M * Nfull := by rw [hM]
    exact Nat.le_of_mul_le_mul_left hmul hM_pos
  have hA_int : (8 * four_L * n : Int) * (Ylen * tot) ≤ (Ylen * Nfull : Int) := by
    exact_mod_cast (show 8 * four_L * n * (Ylen * tot) ≤ Ylen * Nfull by
      calc 8 * four_L * n * (Ylen * tot) = Ylen * (8 * four_L * n * tot) := by ring
        _ ≤ Ylen * Nfull := Nat.mul_le_mul_left _ hA)
  have hB_sq : ((8 * four_L * n : Int) * ((two_tG : Int) * weighted - Ylen * tot)) ^ 2 ≤
      (Ylen * Nfull : Int) ^ 2 := by
    have hM_int_pos : (0 : Int) < M := Int.natCast_pos.mpr hM_pos
    have h8i : (eight_L : Int) ≤ 2 ^ 32 * (n + 2 : Int) ^ 8 := by exact_mod_cast h8
    have hdi : (two_tG : Int) ≤ 2 * (n + 2 : Int) * (Ylen : Int) := by
      exact_mod_cast hdense.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hn12))
    have hti : (M * tot : Int) ≤ 4 * (n + 2 : Int) ^ 2 * (Nfull : Int) := by exact_mod_cast hmt_ub
    have hni : (n : Int) ^ 2 ≤ (n + 2 : Int) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hn2 2
    have hN0 : (0 : Int) ≤ Nfull := Int.natCast_nonneg _
    have hY0 : (0 : Int) ≤ Ylen := Int.natCast_nonneg _
    have h2tG0 : (0 : Int) ≤ two_tG := Int.natCast_nonneg _
    have hMt0 : (0 : Int) ≤ M * tot := Int.natCast_nonneg _
    have h80 : (0 : Int) ≤ eight_L := Int.natCast_nonneg _
    have hn20 : (0 : Int) ≤ (n + 2 : Int) := by omega
    have h64_0 : (0 : Int) ≤ 64 * (eight_L : Int) * (n : Int) ^ 2 :=
      mul_nonneg (mul_nonneg (by decide) h80) (sq_nonneg _)
    have hRHS_0 : (0 : Int) ≤ (Nfull : Int) * (two_tG : Int) * (Ylen : Int) * (M * tot : Int) :=
      mul_nonneg (mul_nonneg (mul_nonneg hN0 h2tG0) hY0) hMt0
    have hY2_0 : (0 : Int) ≤ (Nfull : Int) * (2 * (n + 2 : Int) * (Ylen : Int)) * (Ylen : Int) :=
      mul_nonneg (mul_nonneg hN0 (mul_nonneg (mul_nonneg (by decide) hn20) hY0)) hY0
    have h64_R : (0 : Int) ≤ 64 * (2 ^ 32 * (n + 2 : Int) ^ 8) * (n + 2 : Int) ^ 2 :=
      mul_nonneg (mul_nonneg (by decide) (mul_nonneg (by decide) (pow_nonneg hn20 _))) (sq_nonneg _)
    have hmul : (M : Int) * ((8 * four_L * n : Int) *
        ((two_tG : Int) * weighted - Ylen * tot)) ^ 2 ≤
        (M : Int) * (Ylen * Nfull : Int) ^ 2 := by
      have hL1 : 64 * (eight_L : Int) * (n : Int) ^ 2 ≤
          64 * (2 ^ 32 * (n + 2 : Int) ^ 8) * (n + 2 : Int) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h8i (by decide)) hni (sq_nonneg _)
          (mul_nonneg (by decide) (mul_nonneg (by decide) (pow_nonneg hn20 _)))
      have hL2 : (Nfull : Int) * (two_tG : Int) * (Ylen : Int) * (M * tot : Int) ≤
          (Nfull : Int) * (2 * (n + 2 : Int) * (Ylen : Int)) * (Ylen : Int) *
            (4 * (n + 2 : Int) ^ 2 * (Nfull : Int)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdi hN0) hY0)
          hti hMt0 hY2_0
      calc (M : Int) * ((8 * four_L * n : Int) * ((two_tG : Int) * weighted - Ylen * tot)) ^ 2
          = (64 * (eight_L : Int) * (n : Int) ^ 2) *
              ((M : Int) * ((two_tG : Int) * weighted - Ylen * tot) ^ 2) := by
              calc (M : Int) * ((8 * four_L * n : Int) * ((two_tG : Int) * weighted - Ylen * tot)) ^ 2
                  = (64 * (four_L : Int) ^ 2 * (n : Int) ^ 2) *
                      ((M : Int) * ((two_tG : Int) * weighted - Ylen * tot) ^ 2) := by ring
                _ = (64 * (eight_L : Int) * (n : Int) ^ 2) *
                      ((M : Int) * ((two_tG : Int) * weighted - Ylen * tot) ^ 2) := by rw [hpow8]
        _ ≤ (64 * (eight_L : Int) * (n : Int) ^ 2) *
              ((Nfull : Int) * (two_tG : Int) * (Ylen : Int) * (M * tot : Int)) := by
              have hcs_m := mul_le_mul_of_nonneg_left hcs (le_of_lt hM_int_pos)
              have hcs_r : (M : Int) * ((Nfull : Int) * two_tG * Ylen * tot) =
                  (Nfull : Int) * (two_tG : Int) * (Ylen : Int) * (M * tot : Int) := by ring
              rw [hcs_r] at hcs_m
              exact mul_le_mul_of_nonneg_left hcs_m h64_0
        _ ≤ (64 * (2 ^ 32 * (n + 2 : Int) ^ 8) * (n + 2 : Int) ^ 2) *
              ((Nfull : Int) * (2 * (n + 2 : Int) * (Ylen : Int)) * (Ylen : Int) *
                (4 * (n + 2 : Int) ^ 2 * (Nfull : Int))) :=
              mul_le_mul hL1 hL2 hRHS_0 h64_R
        _ = (2 ^ 41 : Int) * (n + 2 : Int) ^ 13 * (Ylen * Nfull : Int) ^ 2 := by ring
        _ ≤ (2 ^ 44 : Int) * (n + 2 : Int) ^ 14 * (Ylen * Nfull : Int) ^ 2 := by
              have hp13i : (n + 2 : Int) ^ 13 ≤ (n + 2 : Int) ^ 14 := by exact_mod_cast hp13
              have hcoef : (2 ^ 41 : Int) * (n + 2 : Int) ^ 13 ≤ (2 ^ 44 : Int) * (n + 2 : Int) ^ 14 :=
                mul_le_mul (by decide : (2 ^ 41 : Int) ≤ 2 ^ 44) hp13i (pow_nonneg hn20 _) (by decide)
              exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = (M : Int) * (Ylen * Nfull : Int) ^ 2 := by rw [hM]; push_cast; ring
    exact Int.le_of_mul_le_mul_left hmul hM_int_pos
  have hB_int : (8 * four_L * n : Int) * ((two_tG : Int) * weighted - Ylen * tot) ≤
      (Ylen * Nfull : Int) := by
    have h0 : (0 : Int) ≤ Ylen * Nfull := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    by_contra hlt
    push Not at hlt
    have hsq : (Ylen * Nfull : Int) ^ 2 <
        ((8 * four_L * n : Int) * ((two_tG : Int) * weighted - Ylen * tot)) ^ 2 := by
      nlinarith
    omega
  have hcomb : (2 : Int) * ((two_tG * weighted : Int) * (4 * four_L * n)) ≤
      (2 : Int) * (Ylen * Nfull : Int) := by
    have heq : (2 : Int) * ((two_tG * weighted : Int) * (4 * four_L * n)) =
        (8 * four_L * n : Int) * (Ylen * tot) +
        (8 * four_L * n : Int) * ((two_tG : Int) * weighted - Ylen * tot) := by ring
    rw [heq]; linarith
  exact_mod_cast (by omega :
    (two_tG * weighted : Int) * (4 * four_L * n) ≤ (Ylen * Nfull : Int))

private theorem il_error_term_bound (G : OWFData) (n cStar rhoC rhoK : Nat)
    (alg : Word → Word)
    (hc : cStar ≤ n) (hn : 1 ≤ n)
    (Y : List Word) (hYnodup : Y.Nodup)
    (hYlen : ∀ y ∈ Y, y.length = owfOutLen G n)
    (hYdense : 2 ^ (n - cStar) ≤ 2 * (n + 1) * Y.length)
    (halg : ∀ _i < n,
      ilInvM n * countPairs (wordsOfLen (ilInLen G n)) (wordsOfLen (ilInvRhoLen G rhoC rhoK n))
        (fun z ρ => decide (alg (pairWord (pairWord (List.replicate (ilInvM n) true) z) ρ) ≠
          [ilLang G z])) ≤
        2 ^ (ilInLen G n) * 2 ^ (ilInvRhoLen G rhoC rhoK n)) :
    let d := owfOutLen G n
    let tG := n - cStar
    let tH := cStar + 4 * ilL n
    let M := ilInvM n
    let rhoLen := ilInvRhoLen G rhoC rhoK n
    let len_kGp := (ilMaxT n - tG) * (d + 1)
    let lenOm := len_kGp + (tH + (ilLenKH n + (ilMaxT n + rhoLen)))
    let K := wordsOfLen (tG * (d + 1))
    let Z := wordsOfLen tG
    let pairs := K.flatMap fun kG => Z.map fun z => (kG, z)
    let omegaList := wordsOfLen lenOm
    let errAt (i : Nat) (p : Word × Word) (ω : Word) : Bool :=
      let kGp := ω.take len_kGp; let r1 := ω.drop len_kGp
      let u2 := r1.take tH; let r2 := r1.drop tH
      let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
      let tail := r3.take (ilMaxT n); let rhoAlg := r3.drop (ilMaxT n)
      let inst := natToWord (ilBW n) cStar ++ natToWord (ilBW n) i ++
        (p.1 ++ kGp) ++ (p.2 ++ u2) ++ kHfull ++ tail
      decide (alg (pairWord (pairWord (List.replicate M true) inst) rhoAlg) ≠ [ilLang G inst])
    let Nfull := 2 ^ (ilLenKG G n) * 2 ^ (ilMaxT n) * 2 ^ (ilLenKH n) * 2 ^ (ilMaxT n) * 2 ^ rhoLen
    ((List.range n).map fun i =>
      2 ^ tG * (pairs.map fun p => (omegaList.map fun ω =>
        if errAt i p ω then hashCount d tG Y p.1 p.2 else 0).sum).sum).sum *
      (4 * 2 ^ (4 * ilL n)) ≤ Y.length * Nfull := by
  intro d tG tH M rhoLen len_kGp lenOm K Z pairs omegaList errAt Nfull
  have htGtH : tG + tH = ilMaxT n := by dsimp only [tG, tH, ilMaxT]; omega
  have htG_le : tG ≤ ilMaxT n := by omega
  have hpairs_len : pairs.length = 2 ^ (tG * (d + 1)) * 2 ^ tG := by
    dsimp only [pairs, K, Z]
    rw [List.length_flatMap, fw_sum_nat_of_constant (wordsOfLen (tG * (d + 1))) (2 ^ tG)
      (fun k => ((wordsOfLen tG).map fun z => (k, z)).length)
      (fun _ _ => by rw [List.length_map, wordsOfLen_length]), wordsOfLen_length]
  have hom_len : omegaList.length = 2 ^ lenOm := wordsOfLen_length lenOm
  have hNfull_eq : pairs.length * omegaList.length = Nfull := by
    rw [hpairs_len, hom_len]
    have hpow_kg : 2 ^ (tG * (d + 1)) * 2 ^ len_kGp = 2 ^ ilLenKG G n := by
      rw [← Nat.pow_add]; congr 1
      dsimp only [len_kGp, ilLenKG]; rw [← Nat.add_mul, Nat.add_sub_of_le htG_le]
    have hpow_u : 2 ^ tG * 2 ^ tH = 2 ^ ilMaxT n := by rw [← Nat.pow_add, htGtH]
    dsimp only [lenOm, Nfull]
    simp only [Nat.pow_add]
    rw [← hpow_kg, ← hpow_u]
    ring
  have hL_bd : 2 ^ ilL n ≤ 16 * (n + 2) := by
    dsimp only [ilL]
    have hp := (pow_log2_bounds (n + 2)).1 (by omega)
    rw [Nat.pow_add]; omega
  have h4L_bd : 2 ^ (4 * ilL n) ≤ 2 ^ 16 * (n + 2) ^ 4 := by
    calc 2 ^ (4 * ilL n) = (2 ^ ilL n) ^ 4 := by rw [← Nat.pow_mul]; ring_nf
      _ ≤ (16 * (n + 2)) ^ 4 := Nat.pow_le_pow_left hL_bd 4
      _ = 2 ^ 16 * (n + 2) ^ 4 := by rw [Nat.mul_pow]; norm_num
  have h8L_bd : 2 ^ (8 * ilL n) ≤ 2 ^ 32 * (n + 2) ^ 8 := by
    calc 2 ^ (8 * ilL n) = (2 ^ (4 * ilL n)) ^ 2 := by rw [← Nat.pow_mul]; ring_nf
      _ ≤ (2 ^ 16 * (n + 2) ^ 4) ^ 2 := Nat.pow_le_pow_left h4L_bd 2
      _ = 2 ^ 32 * (n + 2) ^ 8 := by rw [Nat.mul_pow]; ring
  have hM_pos : 0 < M := by dsimp only [M, ilInvM]; positivity
  have hsingle : ∀ i < n,
      (2 ^ tG * (pairs.map fun p => (omegaList.map fun ω =>
        if errAt i p ω then hashCount d tG Y p.1 p.2 else 0).sum).sum) *
        (4 * 2 ^ (4 * ilL n) * n) ≤ Y.length * Nfull := by
    intro i hi
    set tot : Nat := (pairs.map fun p => (omegaList.map fun ω => if errAt i p ω then (1 : Nat) else 0).sum).sum
    set weighted := (pairs.map fun p =>
      (omegaList.map fun ω => if errAt i p ω then hashCount d tG Y p.1 p.2 else 0).sum).sum
    have hcs := ilErr_cs_bound d tG Y omegaList (errAt i) hYnodup hYlen
    dsimp only at hcs
    change ((2 ^ tG : Int) * weighted - Y.length * tot) ^ 2 ≤
      (pairs.length * omegaList.length : Int) * 2 ^ tG * Y.length * tot at hcs
    have hcs' : ((2 ^ tG : Int) * weighted - Y.length * tot) ^ 2 ≤
        (Nfull : Int) * 2 ^ tG * Y.length * tot := by
      rw [← hNfull_eq]; push_cast; exact hcs
    have htot_ub : M * tot ≤ 4 * (n + 1) ^ 2 * Nfull := by
      have hi_err := halg i hi
      let F (z ρ : Word) : Nat :=
        if alg (pairWord (pairWord (List.replicate M true) z) ρ) ≠ [ilLang G z] then 1 else 0
      have hcp : countPairs (wordsOfLen (ilInLen G n)) (wordsOfLen rhoLen)
          (fun z ρ => decide (alg (pairWord (pairWord (List.replicate M true) z) ρ) ≠
            [ilLang G z])) =
          ((wordsOfLen (ilInLen G n)).map fun z => ((wordsOfLen rhoLen).map fun ρ => F z ρ).sum).sum := by
        dsimp only [countPairs, F]
        refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
        rw [fw_filter_len_eq_sum]
      have hsub_tot : tot ≤ countPairs (wordsOfLen (ilInLen G n)) (wordsOfLen rhoLen)
          (fun z ρ => decide (alg (pairWord (pairWord (List.replicate M true) z) ρ) ≠
            [ilLang G z])) := by
        rw [hcp]
        simpa [tot, errAt, F] using il_error_total_le_inHeur G n cStar rhoC rhoK i hc hi F
      have hbw_sq : 2 ^ ilBW n * 2 ^ ilBW n ≤ 4 * (n + 1) ^ 2 := by
        have h1 : 2 ^ ilBW n ≤ 2 * (n + 1) := ilBW_pow_le n
        calc 2 ^ ilBW n * 2 ^ ilBW n ≤ (2 * (n + 1)) * (2 * (n + 1)) := Nat.mul_le_mul h1 h1
          _ = 4 * (n + 1) ^ 2 := by clear * -; ring
      calc M * tot ≤ M * countPairs _ _ _ := Nat.mul_le_mul_left M hsub_tot
        _ ≤ 2 ^ (ilInLen G n) * 2 ^ rhoLen := hi_err
        _ = (2 ^ ilBW n * 2 ^ ilBW n) * Nfull := by
            dsimp only [ilInLen, Nfull]; simp only [Nat.pow_add]; clear * -; ring
        _ ≤ 4 * (n + 1) ^ 2 * Nfull := Nat.mul_le_mul_right _ hbw_sq
    have hpow8 : (2 ^ (4 * ilL n) : Int) ^ 2 = (2 ^ (8 * ilL n) : Int) := by
      exact_mod_cast (show (2 ^ (4 * ilL n)) ^ 2 = 2 ^ (8 * ilL n) by
        rw [← Nat.pow_mul]; congr 1; clear * -; omega)
    exact il_error_single_step M Nfull tot weighted Y.length (2 ^ tG) (2 ^ (4 * ilL n))
      (2 ^ (8 * ilL n)) n hM_pos (by dsimp only [M, ilInvM]) h4L_bd h8L_bd hpow8 hYdense htot_ub hcs'
  have hsum : ((List.range n).map fun i =>
      2 ^ tG * (pairs.map fun p => (omegaList.map fun ω =>
        if errAt i p ω then hashCount d tG Y p.1 p.2 else 0).sum).sum).sum *
      (4 * 2 ^ (4 * ilL n)) * n ≤ n * (Y.length * Nfull) := by
    calc _ = ((List.range n).map fun i =>
          (2 ^ tG * (pairs.map fun p => (omegaList.map fun ω =>
            if errAt i p ω then hashCount d tG Y p.1 p.2 else 0).sum).sum) *
            (4 * 2 ^ (4 * ilL n) * n)).sum := by
          rw [Nat.mul_assoc, Nat.mul_comm _ (4 * 2 ^ (4 * ilL n) * n), fw_mul_sum]
          refine congrArg List.sum (List.map_congr_left fun i _ => Nat.mul_comm _ _)
      _ ≤ ((List.range n).map fun _ => Y.length * Nfull).sum :=
          fw_sum_le (List.range n) _ _ fun i hi => hsingle i (List.mem_range.mp hi)
      _ = n * (Y.length * Nfull) := by rw [fw_sum_map_const, List.length_range, Nat.mul_comm]
  rw [Nat.mul_comm _ (Y.length * Nfull)] at hsum
  exact Nat.le_of_mul_le_mul_right hsum hn

private theorem fw_sum_mul_const {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map fun x => f x * c).sum = (xs.map f).sum * c := by
  rw [Nat.mul_comm, fw_mul_sum]
  refine congrArg List.sum (List.map_congr_left fun x _ => (Nat.mul_comm c (f x)).symm)

private theorem il_good_count_eq (G : OWFData) (n cStar rhoLen : Nat) (y₀ : Word)
    (hc : cStar ≤ n) :
    let d := owfOutLen G n
    let tG := n - cStar
    let tH := cStar + 4 * ilL n
    let len_kGp := (ilMaxT n - tG) * (d + 1)
    let len_kHp := (ilMaxT n - tH) * (n + 1)
    let len_t2 := ilMaxT n - tH
    let lenOm := len_kGp + (tH + (ilLenKH n + (ilMaxT n + rhoLen)))
    let KOm := wordsOfLen (tG * (d + 1) + lenOm)
    (KOm.filter fun kOm =>
      let kG := kOm.take (tG * (d + 1)); let ω := kOm.drop (tG * (d + 1))
      let r1 := ω.drop len_kGp; let r2 := r1.drop tH
      let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
      let tail := r3.take (ilMaxT n)
      decide (ilGoodTriple G n cStar y₀ kG (kHfull.take (tH * (n + 1))) (tail.take tH))).length =
    ilGoodHitCount G n cStar y₀ * 2 ^ (len_kGp + tH + len_kHp + len_t2 + rhoLen) := by
  intro d tG tH len_kGp len_kHp len_t2 lenOm KOm
  have htGtH : tG + tH = ilMaxT n := by dsimp only [tG, tH, ilMaxT]; omega
  have htH_le : tH ≤ ilMaxT n := by omega
  have hkH_eq : tH * (n + 1) + len_kHp = ilLenKH n := by
    dsimp only [len_kHp, ilLenKH]; rw [← Nat.add_mul, Nat.add_sub_of_le htH_le]
  have htail_eq : tH + len_t2 = ilMaxT n := Nat.add_sub_of_le htH_le
  classical
  dsimp only [KOm, ilGoodHitCount]
  rw [fw_filter_len_eq_sum, wordsOfLen_split_eq (tG * (d + 1)) lenOm]
  have hsub : ∀ kG ∈ wordsOfLen (tG * (d + 1)),
      ((wordsOfLen lenOm).map fun ω =>
        let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
        let r1 := ω'.drop len_kGp; let r2 := r1.drop tH
        let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
        let tail := r3.take (ilMaxT n)
        if ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH) then 1 else 0).sum =
      ((wordsOfLen (tH * (n + 1))).map fun kH =>
        ((wordsOfLen tH).filter fun tail₁ =>
          decide (ilGoodTriple G n cStar y₀ kG kH tail₁)).length).sum *
        2 ^ (len_kGp + tH + len_kHp + len_t2 + rhoLen) := by
    intro kG hkG
    have hkGl : kG.length = tG * (d + 1) := (mem_wordsOfLen_iff _ _).mp hkG
    have h4 : ∀ kGp ∈ wordsOfLen len_kGp, ∀ u2 ∈ wordsOfLen tH,
        ∀ kH ∈ wordsOfLen (tH * (n + 1)), ∀ kHp ∈ wordsOfLen len_kHp,
        ((wordsOfLen (ilMaxT n + rhoLen)).map fun r3 =>
          let ω := kGp ++ (u2 ++ ((kH ++ kHp) ++ r3))
          let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
          let r1 := ω'.drop len_kGp; let r2 := r1.drop tH
          let kHfull := r2.take (ilLenKH n); let r3' := r2.drop (ilLenKH n)
          let tail := r3'.take (ilMaxT n)
          if ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH) then 1 else 0).sum =
        ((wordsOfLen tH).filter fun tail₁ =>
          decide (ilGoodTriple G n cStar y₀ kG kH tail₁)).length * 2 ^ (len_t2 + rhoLen) := by
      intro kGp hkGp u2 hu2 kH hkH kHp hkHp
      have hkGpl : kGp.length = len_kGp := (mem_wordsOfLen_iff _ _).mp hkGp
      have hu2l : u2.length = tH := (mem_wordsOfLen_iff _ _).mp hu2
      have hkHl : kH.length = tH * (n + 1) := (mem_wordsOfLen_iff _ _).mp hkH
      have hkHpl : kHp.length = len_kHp := (mem_wordsOfLen_iff _ _).mp hkHp
      have hspT_w : ilMaxT n + rhoLen = tH + (len_t2 + rhoLen) := by
        clear * - htail_eq; omega
      rw [hspT_w, wordsOfLen_split_eq tH (len_t2 + rhoLen)]
      have htail1 : ∀ tail₁ ∈ wordsOfLen tH,
          ((wordsOfLen (len_t2 + rhoLen)).map fun r4 =>
            let ω := kGp ++ (u2 ++ ((kH ++ kHp) ++ (tail₁ ++ r4)))
            let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
            let r1 := ω'.drop len_kGp; let r2 := r1.drop tH
            let kHfull := r2.take (ilLenKH n); let r3' := r2.drop (ilLenKH n)
            let tail := r3'.take (ilMaxT n)
            if ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH)
            then 1 else 0).sum =
          (if ilGoodTriple G n cStar y₀ kG kH tail₁ then 1 else 0) * 2 ^ (len_t2 + rhoLen) := by
        intro tail₁ htl1
        have htl1l : tail₁.length = tH := (mem_wordsOfLen_iff _ _).mp htl1
        rw [wordsOfLen_split_eq len_t2 rhoLen]
        have hinner : ∀ tail₂ ∈ wordsOfLen len_t2, ∀ rhoAlg ∈ wordsOfLen rhoLen,
            (let ω := kGp ++ (u2 ++ ((kH ++ kHp) ++ (tail₁ ++ (tail₂ ++ rhoAlg))))
             let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
             let r1 := ω'.drop len_kGp; let r2 := r1.drop tH
             let kHfull := r2.take (ilLenKH n); let r3' := r2.drop (ilLenKH n)
             let tail := r3'.take (ilMaxT n)
             ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH)) ↔
            ilGoodTriple G n cStar y₀ kG kH tail₁ := by
          intro tail₂ htl2 rhoAlg _
          have htl2l : tail₂.length = len_t2 := (mem_wordsOfLen_iff _ _).mp htl2
          dsimp only
          rw [list_take_append_eq hkGl, list_drop_append_eq hkGl]
          rw [list_drop_append_eq hkGpl, list_drop_append_eq hu2l]
          have hkhfull_len2 : (kH ++ kHp).length = ilLenKH n := by
            rw [List.length_append, hkHl, hkHpl, hkH_eq]
          rw [list_take_append_eq hkhfull_len2, list_drop_append_eq hkhfull_len2]
          have htail_len2 : (tail₁ ++ tail₂).length = ilMaxT n := by
            rw [List.length_append, htl1l, htl2l, htail_eq]
          have h5 : (tail₁ ++ (tail₂ ++ rhoAlg)).take (ilMaxT n) = tail₁ ++ tail₂ := by
            rw [← List.append_assoc]; exact list_take_append_eq htail_len2
          rw [h5, list_take_append_eq hkHl, list_take_append_eq htl1l]
        have hsum_t2 : ((wordsOfLen len_t2).map fun tail₂ => ((wordsOfLen rhoLen).map fun rhoAlg =>
            if (let ω := kGp ++ (u2 ++ ((kH ++ kHp) ++ (tail₁ ++ (tail₂ ++ rhoAlg))))
                let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
                let r1 := ω'.drop len_kGp; let r2 := r1.drop tH
                let kHfull := r2.take (ilLenKH n); let r3' := r2.drop (ilLenKH n)
                let tail := r3'.take (ilMaxT n)
                ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH))
            then 1 else 0).sum).sum =
            (if ilGoodTriple G n cStar y₀ kG kH tail₁ then 1 else 0) * 2 ^ (len_t2 + rhoLen) := by
          have hconst : ∀ tail₂ ∈ wordsOfLen len_t2,
              ((wordsOfLen rhoLen).map fun rhoAlg =>
                if (let ω := kGp ++ (u2 ++ ((kH ++ kHp) ++ (tail₁ ++ (tail₂ ++ rhoAlg))))
                    let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
                    let r1 := ω'.drop len_kGp; let r2 := r1.drop tH
                    let kHfull := r2.take (ilLenKH n); let r3' := r2.drop (ilLenKH n)
                    let tail := r3'.take (ilMaxT n)
                    ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH))
                then 1 else 0).sum =
              (if ilGoodTriple G n cStar y₀ kG kH tail₁ then 1 else 0) * 2 ^ rhoLen := by
            intro tail₂ htl2
            have hmap : ((wordsOfLen rhoLen).map fun rhoAlg =>
                if (let ω := kGp ++ (u2 ++ ((kH ++ kHp) ++ (tail₁ ++ (tail₂ ++ rhoAlg))))
                    let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
                    let r1 := ω'.drop len_kGp; let r2 := r1.drop tH
                    let kHfull := r2.take (ilLenKH n); let r3' := r2.drop (ilLenKH n)
                    let tail := r3'.take (ilMaxT n)
                    ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH))
                then 1 else 0) =
                ((wordsOfLen rhoLen).map fun _ =>
                  if ilGoodTriple G n cStar y₀ kG kH tail₁ then 1 else 0) :=
              List.map_congr_left fun rhoAlg hrho => by simp only [hinner tail₂ htl2 rhoAlg hrho]
            rw [hmap, fw_sum_map_const, wordsOfLen_length, Nat.mul_comm]
          rw [fw_sum_nat_of_constant (wordsOfLen len_t2) _ _ hconst, wordsOfLen_length, Nat.pow_add]
          ring
        exact hsum_t2
      rw [congrArg List.sum (List.map_congr_left htail1), fw_sum_mul_const, fw_filter_len_eq_sum]
    dsimp only [lenOm]
    rw [wordsOfLen_split_eq len_kGp]
    have h3 : ∀ kGp ∈ wordsOfLen len_kGp,
        ((wordsOfLen (tH + (ilLenKH n + (ilMaxT n + rhoLen)))).map fun r1 =>
          let ω := kGp ++ r1
          let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
          let r1' := ω'.drop len_kGp; let r2 := r1'.drop tH
          let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
          let tail := r3.take (ilMaxT n)
          if ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH)
          then 1 else 0).sum =
        ((wordsOfLen (tH * (n + 1))).map fun kH =>
          ((wordsOfLen tH).filter fun tail₁ =>
            decide (ilGoodTriple G n cStar y₀ kG kH tail₁)).length).sum *
          2 ^ (tH + len_kHp + len_t2 + rhoLen) := by
      intro kGp hkGp
      rw [wordsOfLen_split_eq tH]
      have h2 : ∀ u2 ∈ wordsOfLen tH,
          ((wordsOfLen (ilLenKH n + (ilMaxT n + rhoLen))).map fun r2 =>
            let ω := kGp ++ (u2 ++ r2)
            let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
            let r1 := ω'.drop len_kGp; let r2' := r1.drop tH
            let kHfull := r2'.take (ilLenKH n); let r3 := r2'.drop (ilLenKH n)
            let tail := r3.take (ilMaxT n)
            if ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH)
            then 1 else 0).sum =
          ((wordsOfLen (tH * (n + 1))).map fun kH =>
            ((wordsOfLen tH).filter fun tail₁ =>
              decide (ilGoodTriple G n cStar y₀ kG kH tail₁)).length).sum *
            2 ^ (len_kHp + len_t2 + rhoLen) := by
        intro u2 hu2
        have hspH_w : ilLenKH n + (ilMaxT n + rhoLen) = tH * (n + 1) + (len_kHp + (ilMaxT n + rhoLen)) := by
          clear * - hkH_eq; omega
        rw [hspH_w, wordsOfLen_split_eq (tH * (n + 1)) (len_kHp + (ilMaxT n + rhoLen))]
        have h1 : ∀ kH ∈ wordsOfLen (tH * (n + 1)),
            ((wordsOfLen (len_kHp + (ilMaxT n + rhoLen))).map fun rk =>
              let ω := kGp ++ (u2 ++ ((kH ++ rk.take len_kHp) ++ rk.drop len_kHp))
              let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
              let r1 := ω'.drop len_kGp; let r2' := r1.drop tH
              let kHfull := r2'.take (ilLenKH n); let r3 := r2'.drop (ilLenKH n)
              let tail := r3.take (ilMaxT n)
              if ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH)
              then 1 else 0).sum =
            ((wordsOfLen tH).filter fun tail₁ =>
              decide (ilGoodTriple G n cStar y₀ kG kH tail₁)).length *
              2 ^ (len_kHp + len_t2 + rhoLen) := by
          intro kH hkH
          rw [wordsOfLen_split_eq len_kHp (ilMaxT n + rhoLen)]
          have h0 : ∀ kHp ∈ wordsOfLen len_kHp,
              ((wordsOfLen (ilMaxT n + rhoLen)).map fun r3 =>
                let rk := kHp ++ r3
                let ω := kGp ++ (u2 ++ ((kH ++ rk.take len_kHp) ++ rk.drop len_kHp))
                let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
                let r1 := ω'.drop len_kGp; let r2' := r1.drop tH
                let kHfull := r2'.take (ilLenKH n); let r3' := r2'.drop (ilLenKH n)
                let tail := r3'.take (ilMaxT n)
                if ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH)
                then 1 else 0).sum =
              ((wordsOfLen tH).filter fun tail₁ =>
                decide (ilGoodTriple G n cStar y₀ kG kH tail₁)).length *
                2 ^ (len_t2 + rhoLen) := by
            intro kHp hkHp
            have hkHpl : kHp.length = len_kHp := (mem_wordsOfLen_iff _ _).mp hkHp
            have heq := h4 kGp hkGp u2 hu2 kH hkH kHp hkHp
            refine (congrArg List.sum (List.map_congr_left fun r3 _ => ?_)).trans heq
            dsimp only
            rw [list_take_append_eq hkHpl, list_drop_append_eq hkHpl]
          let cnt := ((wordsOfLen tH).filter fun tail₁ => decide (ilGoodTriple G n cStar y₀ kG kH tail₁)).length
          rw [fw_sum_nat_of_constant (wordsOfLen len_kHp) _ _ h0, wordsOfLen_length]
          have hp : 2 ^ len_kHp * (cnt * 2 ^ (len_t2 + rhoLen)) =
              cnt * 2 ^ (len_kHp + len_t2 + rhoLen) := by
            rw [Nat.pow_add, Nat.pow_add]; ring
          exact hp
        have h1' : ∀ kH ∈ wordsOfLen (tH * (n + 1)),
            ((wordsOfLen (len_kHp + (ilMaxT n + rhoLen))).map fun r =>
              let ω := kGp ++ (u2 ++ (kH ++ r))
              let kG' := (kG ++ ω).take (tG * (d + 1)); let ω' := (kG ++ ω).drop (tG * (d + 1))
              let r1 := ω'.drop len_kGp; let r2' := r1.drop tH
              let kHfull := r2'.take (ilLenKH n); let r3 := r2'.drop (ilLenKH n)
              let tail := r3.take (ilMaxT n)
              if ilGoodTriple G n cStar y₀ kG' (kHfull.take (tH * (n + 1))) (tail.take tH)
              then 1 else 0).sum =
            ((wordsOfLen tH).filter fun tail₁ =>
              decide (ilGoodTriple G n cStar y₀ kG kH tail₁)).length *
              2 ^ (len_kHp + len_t2 + rhoLen) := by
          intro kH hkH
          rw [← h1 kH hkH]
          refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
          simp only [List.append_assoc, List.take_append_drop]
        rw [congrArg List.sum (List.map_congr_left h1'), fw_sum_mul_const]
      let sumKH := ((wordsOfLen (tH * (n + 1))).map fun kH =>
        ((wordsOfLen tH).filter fun tail₁ =>
          decide (ilGoodTriple G n cStar y₀ kG kH tail₁)).length).sum
      rw [fw_sum_nat_of_constant (wordsOfLen tH) _ _ h2, wordsOfLen_length]
      have hp : 2 ^ tH * (sumKH * 2 ^ (len_kHp + len_t2 + rhoLen)) =
          sumKH * 2 ^ (tH + len_kHp + len_t2 + rhoLen) := by
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; ring
      exact hp
    rw [fw_sum_nat_of_constant (wordsOfLen len_kGp) _ _ h3, wordsOfLen_length]
    let sumKH := ((wordsOfLen (tH * (n + 1))).map fun kH =>
      ((wordsOfLen tH).filter fun tail₁ =>
        decide (ilGoodTriple G n cStar y₀ kG kH tail₁)).length).sum
    have hp : 2 ^ len_kGp * (sumKH * 2 ^ (tH + len_kHp + len_t2 + rhoLen)) =
        sumKH * 2 ^ (len_kGp + tH + len_kHp + len_t2 + rhoLen) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add]; ring
    exact hp
  rw [congrArg List.sum (List.map_congr_left hsub), fw_sum_mul_const]

/-- Lower bound on the count of good `kOm` coins per dense bucket image `y₀`. -/
private theorem il_good_lb (G : OWFData) (n cStar rhoLen : Nat) (y₀ : Word)
    (hc : cStar ≤ n) (hyLen : y₀.length = owfOutLen G n)
    (hfib : 2 ^ cStar ≤ (preFiber G n y₀).length)
    (hSyUb : (preFiber G n y₀).length < 2 ^ (cStar + 1)) :
    let d := owfOutLen G n
    let tG := n - cStar
    let tH := cStar + 4 * ilL n
    let len_kGp := (ilMaxT n - tG) * (d + 1)
    let lenOm := len_kGp + (tH + (ilLenKH n + (ilMaxT n + rhoLen)))
    let KOm := wordsOfLen (tG * (d + 1) + lenOm)
    let Nfull := 2 ^ (ilLenKG G n) * 2 ^ (ilMaxT n) * 2 ^ (ilLenKH n) * 2 ^ (ilMaxT n) * 2 ^ rhoLen
    2 ^ (4 * ilL n) * (2 * 2 ^ tG *
      (KOm.filter fun kOm =>
        let kG := kOm.take (tG * (d + 1)); let ω := kOm.drop (tG * (d + 1))
        let r1 := ω.drop len_kGp; let r2 := r1.drop tH
        let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
        let tail := r3.take (ilMaxT n)
        decide (ilGoodTriple G n cStar y₀ kG (kHfull.take (tH * (n + 1))) (tail.take tH))).length) ≥
      Nfull := by
  intro d tG tH len_kGp lenOm KOm Nfull
  let len_kHp := (ilMaxT n - tH) * (n + 1)
  let len_t2 := ilMaxT n - tH
  have htGtH : tG + tH = ilMaxT n := by dsimp only [tG, tH, ilMaxT]; clear * - hc; omega
  have htG_le : tG ≤ ilMaxT n := by clear * - htGtH; omega
  have htH_le : tH ≤ ilMaxT n := by clear * - htGtH; omega
  have hkH_eq : tH * (n + 1) + len_kHp = ilLenKH n := by
    dsimp only [len_kHp, ilLenKH]; rw [← Nat.add_mul, Nat.add_sub_of_le htH_le]
  have hhit := ilHit_count_lb G n cStar y₀ hc hyLen hSyUb
  have hcount := il_good_count_eq G n cStar rhoLen y₀ hc
  dsimp only at hhit hcount
  rw [hcount]
  have hp1 : 2 ^ (tG * (d + 1)) * 2 ^ len_kGp = 2 ^ ilLenKG G n := by
    have hexp : tG * (d + 1) + len_kGp = ilLenKG G n := by
      dsimp only [len_kGp, ilLenKG]; rw [← Nat.add_mul, Nat.add_sub_of_le htG_le]
    rw [← Nat.pow_add, hexp]
  have hp2 : 2 ^ tG * 2 ^ tH = 2 ^ ilMaxT n := by rw [← Nat.pow_add, htGtH]
  have hp3 : 2 ^ (tH * (n + 1)) * 2 ^ len_kHp = 2 ^ ilLenKH n := by
    rw [← Nat.pow_add, hkH_eq]
  have hp4 : 2 ^ (4 * ilL n) * 2 ^ cStar * 2 ^ len_t2 = 2 ^ ilMaxT n := by
    have hexp : 4 * ilL n + cStar + len_t2 = ilMaxT n := by
      dsimp only [len_t2, tH, ilMaxT]; clear * - hc; omega
    rw [← Nat.pow_add, ← Nat.pow_add, hexp]
  have htotN : 2 ^ (4 * ilL n) * 2 ^ tG * 2 ^ (len_kGp + tH + len_kHp + len_t2 + rhoLen) *
      (2 ^ cStar * 2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1))) = Nfull := by
    dsimp only [Nfull]
    simp only [Nat.pow_add]
    rw [← hp1]
    nth_rw 1 [← hp2]
    rw [← hp3, ← hp4]
    clear * -
    ring
  calc Nfull
      = 2 ^ (4 * ilL n) * 2 ^ tG * 2 ^ (len_kGp + tH + len_kHp + len_t2 + rhoLen) *
          (2 ^ cStar * 2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1))) := htotN.symm
    _ ≤ 2 ^ (4 * ilL n) * 2 ^ tG * 2 ^ (len_kGp + tH + len_kHp + len_t2 + rhoLen) *
          ((preFiber G n y₀).length * 2 ^ (tG * (d + 1)) * 2 ^ (tH * (n + 1))) := by
          gcongr
    _ ≤ 2 ^ (4 * ilL n) * 2 ^ tG * 2 ^ (len_kGp + tH + len_kHp + len_t2 + rhoLen) *
          (2 * ilGoodHitCount G n cStar y₀) := by gcongr
    _ = 2 ^ (4 * ilL n) * (2 * 2 ^ tG *
          (ilGoodHitCount G n cStar y₀ * 2 ^ (len_kGp + tH + len_kHp + len_t2 + rhoLen))) := by
          clear * -; ring

/-- Regroups per-image inversion error counts over `(kG, z)` pairs weighted by `hashCount`. -/
private theorem il_err_group (d tG lenOm : Nat) (Y : List Word)
    (errAt : Word × Word → Word → Bool) :
    (Y.map fun y₀ => ((wordsOfLen (tG * (d + 1) + lenOm)).filter fun kOm =>
      decide (errAt (kOm.take (tG * (d + 1)), gf2Hash d tG (kOm.take (tG * (d + 1))) y₀)
        (kOm.drop (tG * (d + 1))) = true)).length).sum =
    (((wordsOfLen (tG * (d + 1))).flatMap fun kG =>
        (wordsOfLen tG).map fun z => (kG, z)).map fun p =>
      ((wordsOfLen lenOm).map fun ω =>
        if errAt p ω then hashCount d tG Y p.1 p.2 else 0).sum).sum := by
  let K := wordsOfLen (tG * (d + 1))
  let Z := wordsOfLen tG
  let omegaList := wordsOfLen lenOm
  have h1 : ∀ y₀ ∈ Y,
      ((wordsOfLen (tG * (d + 1) + lenOm)).filter fun kOm =>
        decide (errAt (kOm.take (tG * (d + 1)), gf2Hash d tG (kOm.take (tG * (d + 1))) y₀)
          (kOm.drop (tG * (d + 1))) = true)).length =
      (K.map fun kG => (omegaList.map fun ω =>
        if errAt (kG, gf2Hash d tG kG y₀) ω then 1 else 0).sum).sum := by
    intro y₀ _
    dsimp only [K, omegaList]
    rw [fw_filter_len_eq_sum, wordsOfLen_split_eq (tG * (d + 1)) lenOm]
    refine congrArg List.sum (List.map_congr_left fun kG hkG => ?_)
    have hkGl : kG.length = tG * (d + 1) := (mem_wordsOfLen_iff _ _).mp hkG
    refine congrArg List.sum (List.map_congr_left fun ω _ => ?_)
    rw [list_take_append_eq hkGl, list_drop_append_eq hkGl]
  rw [congrArg List.sum (List.map_congr_left h1), fw_sum_comm Y K]
  rw [fw_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun kG _ => ?_)
  have hmz : ((wordsOfLen tG).map fun z => (kG, z)).map (fun p =>
      ((wordsOfLen lenOm).map fun ω => if errAt p ω then hashCount d tG Y p.1 p.2 else 0).sum) =
      (wordsOfLen tG).map fun z =>
        ((wordsOfLen lenOm).map fun ω => if errAt (kG, z) ω then hashCount d tG Y kG z else 0).sum := by
    rw [List.map_map]; rfl
  rw [hmz, fw_sum_comm Y omegaList, fw_sum_comm Z omegaList]
  refine congrArg List.sum (List.map_congr_left fun ω _ => ?_)
  have hind : ∀ y₀ ∈ Y,
      (if errAt (kG, gf2Hash d tG kG y₀) ω then 1 else 0) =
      (Z.map fun z =>
        if z = gf2Hash d tG kG y₀ ∧ errAt (kG, z) ω then 1 else 0).sum := by
    intro y₀ _
    have hzmem : gf2Hash d tG kG y₀ ∈ Z :=
      (mem_wordsOfLen_iff tG _).mpr (gf2Hash_length d tG kG y₀)
    by_cases he : errAt (kG, gf2Hash d tG kG y₀) ω
    · simp only [he, ↓reduceIte]
      have hm : (Z.map fun z => if z = gf2Hash d tG kG y₀ ∧ errAt (kG, z) ω then 1 else 0) =
          (Z.map fun z => if z = gf2Hash d tG kG y₀ then 1 else 0) := by
        refine List.map_congr_left fun z _ => ?_
        by_cases hz : z = gf2Hash d tG kG y₀
        · subst hz; simp [he]
        · simp [hz]
      rw [hm]
      exact (fw_sum_indicator_eq Z (gf2Hash d tG kG y₀) (wordsOfLen_nodup tG) hzmem).symm
    · simp only [he, ↓reduceIte, Bool.false_eq_true]
      have hm : (Z.map fun z => if z = gf2Hash d tG kG y₀ ∧ errAt (kG, z) ω then 1 else 0) =
          (Z.map fun _ => 0) := by
        refine List.map_congr_left fun z _ => ?_
        by_cases hz : z = gf2Hash d tG kG y₀
        · subst hz; simp [he]
        · simp [hz]
      rw [hm, fw_sum_map_const, Nat.mul_zero]
  rw [congrArg List.sum (List.map_congr_left hind), fw_sum_comm Y Z]
  refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  by_cases he : errAt (kG, z) ω
  · simp only [he, ↓reduceIte, hashCount, fw_filter_len_eq_sum]
    refine congrArg List.sum (List.map_congr_left fun y₀ _ => ?_)
    by_cases hz : z = gf2Hash d tG kG y₀
    · simp [hz]
    · simp [hz, Ne.symm hz]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, and_false]
    rw [fw_sum_map_const, Nat.mul_zero]

/-- Bounds padded inversion successes against full coin evaluations on a fixed input `x₀`. -/
private theorem il_win_le_owf_inner (G : OWFData) (eval : Nat → Word → Word → Word)
    (n cStar tG tH len_kGp rhoLen extra : Nat) (x₀ padU₁ : Word)
    (hkG_sp : ilLenKG G n = tG * (owfOutLen G n + 1) + len_kGp)
    (winPred : Word → Prop) [DecidablePred winPred]
    (hwin_eval : ∀ kG kGp u2 kHfull tail rhoAlg ex,
      kG.length = tG * (owfOutLen G n + 1) → kGp.length = len_kGp →
      u2.length = tH → kHfull.length = ilLenKH n → tail.length = ilMaxT n →
      rhoAlg.length = rhoLen → ex ∈ wordsOfLen extra →
      winPred (kG ++ (kGp ++ (u2 ++ (kHfull ++ (tail ++ rhoAlg))))) →
      G.g (eval n (G.g x₀) (natToWord (ilBW n) cStar ++
        ((kG ++ kGp) ++ (padU₁ ++ (u2 ++ (kHfull ++ (tail ++ (rhoAlg ++ ex)))))))) = G.g x₀) :
    ((wordsOfLen (tG * (owfOutLen G n + 1) +
        (len_kGp + (tH + (ilLenKH n + (ilMaxT n + rhoLen)))))).filter
      fun kOm => decide (winPred kOm)).length * 2 ^ extra ≤
    ((wordsOfLen (ilLenKG G n)).map fun kGfull =>
      ((wordsOfLen (tH + (ilLenKH n + (ilMaxT n + (rhoLen + extra))))).map fun r =>
        if G.g (eval n (G.g x₀) (natToWord (ilBW n) cStar ++ (kGfull ++ (padU₁ ++ r)))) = G.g x₀
        then 1 else 0).sum).sum := by
  let d := owfOutLen G n
  rw [fw_filter_len_eq_sum]
  rw [wordsOfLen_split_eq (tG * (d + 1)), hkG_sp, wordsOfLen_split_eq (tG * (d + 1)) len_kGp]
  rw [Nat.mul_comm _ (2 ^ extra), fw_mul_sum]
  refine fw_sum_le (wordsOfLen (tG * (d + 1))) _ _ fun kG hkG => ?_
  have hkGl : kG.length = tG * (d + 1) := (mem_wordsOfLen_iff _ _).mp hkG
  rw [wordsOfLen_split_eq len_kGp, fw_mul_sum]
  refine fw_sum_le (wordsOfLen len_kGp) _ _ fun kGp hkGp => ?_
  have hkGpl : kGp.length = len_kGp := (mem_wordsOfLen_iff _ _).mp hkGp
  rw [wordsOfLen_split_eq tH, wordsOfLen_split_eq tH, fw_mul_sum]
  refine fw_sum_le (wordsOfLen tH) _ _ fun u2 hu2 => ?_
  have hu2l : u2.length = tH := (mem_wordsOfLen_iff _ _).mp hu2
  rw [wordsOfLen_split_eq (ilLenKH n), wordsOfLen_split_eq (ilLenKH n), fw_mul_sum]
  refine fw_sum_le (wordsOfLen (ilLenKH n)) _ _ fun kHfull hkHf => ?_
  have hkHfl : kHfull.length = ilLenKH n := (mem_wordsOfLen_iff _ _).mp hkHf
  rw [wordsOfLen_split_eq (ilMaxT n), wordsOfLen_split_eq (ilMaxT n), fw_mul_sum]
  refine fw_sum_le (wordsOfLen (ilMaxT n)) _ _ fun tail htail => ?_
  have htaill : tail.length = ilMaxT n := (mem_wordsOfLen_iff _ _).mp htail
  rw [wordsOfLen_split_eq rhoLen extra, fw_mul_sum]
  refine fw_sum_le (wordsOfLen rhoLen) _ _ fun rhoAlg hrho => ?_
  have hrhol : rhoAlg.length = rhoLen := (mem_wordsOfLen_iff _ _).mp hrho
  by_cases hwin : winPred (kG ++ (kGp ++ (u2 ++ (kHfull ++ (tail ++ rhoAlg)))))
  · simp only [hwin, ↓reduceIte, Nat.mul_one]
    have hconst1 : ∀ ex ∈ wordsOfLen extra,
        (if G.g (eval n (G.g x₀) (natToWord (ilBW n) cStar ++ ((kG ++ kGp) ++ (padU₁ ++
          (u2 ++ (kHfull ++ (tail ++ (rhoAlg ++ ex)))))))) = G.g x₀
        then 1 else 0) = 1 := fun ex hex => by
      have hev := hwin_eval kG kGp u2 kHfull tail rhoAlg ex hkGl hkGpl hu2l hkHfl htaill hrhol hex hwin
      simp only [hev, ↓reduceIte]
    rw [fw_sum_nat_of_constant (wordsOfLen extra) 1 _ hconst1, wordsOfLen_length, Nat.mul_one]
  · simp only [hwin, ↓reduceIte, Nat.mul_zero, Nat.zero_le]

private theorem il_halg_adapt (G : OWFData) (rhoC rhoK : Nat) (alg : Word → Word)
    (halg_err : ∀ (n m : Nat), 1 ≤ m →
      m * countPairs (wordsOfLen (uniformSampler.seedLen n))
        (wordsOfLen (rhoC * (n + m + 1) ^ rhoK))
        (fun r ρ => decide (alg (pairWord (pairWord (List.replicate m true)
          (uniformSampler.sample n r)) ρ) ≠ [ilLang G (uniformSampler.sample n r)])) ≤
        2 ^ (uniformSampler.seedLen n) * 2 ^ (rhoC * (n + m + 1) ^ rhoK))
    (n : Nat) :
    ilInvM n * countPairs (wordsOfLen (ilInLen G n)) (wordsOfLen (ilInvRhoLen G rhoC rhoK n))
      (fun z ρ => decide (alg (pairWord (pairWord (List.replicate (ilInvM n) true) z) ρ) ≠
        [ilLang G z])) ≤
      2 ^ (ilInLen G n) * 2 ^ (ilInvRhoLen G rhoC rhoK n) := by
  have hm : 1 ≤ ilInvM n := by
    dsimp only [ilInvM]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  have h1 := halg_err (ilInLen G n) (ilInvM n) hm
  simp only [uniformSampler_sample] at h1
  have hseed : uniformSampler.seedLen (ilInLen G n) = ilInLen G n := rfl
  have hrho : rhoC * (ilInLen G n + ilInvM n + 1) ^ rhoK = ilInvRhoLen G rhoC rhoK n := rfl
  rw [hseed, hrho] at h1
  exact h1

/-- **Impagliazzo–Levin (`1990`) Hard-on-Average `DistNP` from Any One-Way Function:**
if any strong one-way function exists (`ExistsOWF`), then `(ilLang G, uniformSampler) ∈ DistNP`
lies outside `InHeurBPP` (and hence outside `InHeurP` and `InAvgP`). -/
theorem existsOWF_implies_distNP_not_in_heurBPP (hOWF : ExistsOWF) :
    ¬ ∀ P : DistProblem, InDistNP P → InHeurBPP P := by
  intro hall
  rcases hOWF with ⟨f, hf⟩
  have hcore_f : CorePolyTimeFn f := (corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf.1
  rcases hcore_f with ⟨wf⟩
  let G : OWFData := ⟨f, wf⟩
  have hheur : InHeurBPP ⟨ilLang G, uniformSampler⟩ := hall ⟨ilLang G, uniformSampler⟩ (inNP_ilLang G)
  rcases hheur with ⟨rhoC, rhoK, alg, halg_bm, halg_err⟩
  let A := ilInvAlg G rhoC rhoK alg halg_bm
  obtain ⟨n₀, hn₀⟩ := hf.2 A 7
  let n := max n₀ (2 ^ 26)
  have hn_ge : n ≥ n₀ := le_max_left _ _
  have hn_big : 2 ^ 26 ≤ n := le_max_right _ _
  have hn_pos : 1 ≤ n := by omega
  obtain ⟨cStar, hc, hYnodup, hYprop, hYdense⟩ := ilBucket_pigeonhole G n
  set Y := ilBucketImages G n cStar
  set d := owfOutLen G n
  set tG := n - cStar
  set tH := cStar + 4 * ilL n
  set M := ilInvM n
  set rhoLen := ilInvRhoLen G rhoC rhoK n
  set len_kGp := (ilMaxT n - tG) * (d + 1)
  set len_kHp := (ilMaxT n - tH) * (n + 1)
  set len_t2 := ilMaxT n - tH
  set lenOm := len_kGp + (tH + (ilLenKH n + (ilMaxT n + rhoLen)))
  have htGtH : tG + tH = ilMaxT n := by dsimp only [tG, tH, ilMaxT]; omega
  have htG_le : tG ≤ ilMaxT n := by omega
  have htH_le : tH ≤ ilMaxT n := by omega
  have hkH_eq : tH * (n + 1) + len_kHp = ilLenKH n := by
    dsimp only [len_kHp, ilLenKH]; rw [← Nat.add_mul, Nat.add_sub_of_le htH_le]
  have htail_eq : tH + len_t2 = ilMaxT n := Nat.add_sub_of_le htH_le
  let Nfull := 2 ^ (ilLenKG G n) * 2 ^ (ilMaxT n) * 2 ^ (ilLenKH n) * 2 ^ (ilMaxT n) * 2 ^ rhoLen
  let K := wordsOfLen (tG * (d + 1))
  let Z := wordsOfLen tG
  let pairs := K.flatMap fun kG => Z.map fun z => (kG, z)
  let omegaList := wordsOfLen lenOm
  let extra := A.coinLen n - ilInvUsedCoinLen G rhoC rhoK n
  have hcoin_used : ilInvUsedCoinLen G rhoC rhoK n ≤ A.coinLen n :=
    ilInvAlg_coinLen_ge G rhoC rhoK alg halg_bm n
  have halg_n : ∀ i < n, M * countPairs (wordsOfLen (ilInLen G n)) (wordsOfLen rhoLen)
      (fun z ρ => decide (alg (pairWord (pairWord (List.replicate M true) z) ρ) ≠ [ilLang G z])) ≤
      2 ^ (ilInLen G n) * 2 ^ rhoLen := fun _ _ =>
    il_halg_adapt G rhoC rhoK alg halg_err n
  have herr_bd := il_error_term_bound G n cStar rhoC rhoK alg hc hn_pos Y hYnodup
    (fun y hy => (hYprop y hy).1) hYdense halg_n
  dsimp only at herr_bd
  let errAt (i : Nat) (p : Word × Word) (ω : Word) : Bool :=
    let kGp := ω.take len_kGp; let r1 := ω.drop len_kGp
    let u2 := r1.take tH; let r2 := r1.drop tH
    let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
    let tail := r3.take (ilMaxT n); let rhoAlg := r3.drop (ilMaxT n)
    let inst := natToWord (ilBW n) cStar ++ natToWord (ilBW n) i ++
      (p.1 ++ kGp) ++ (p.2 ++ u2) ++ kHfull ++ tail
    decide (alg (pairWord (pairWord (List.replicate M true) inst) rhoAlg) ≠ [ilLang G inst])
  let KOm := wordsOfLen (tG * (d + 1) + lenOm)
  let goodKOm (y₀ kOm : Word) : Prop :=
    let kG := kOm.take (tG * (d + 1)); let ω := kOm.drop (tG * (d + 1))
    let r1 := ω.drop len_kGp; let r2 := r1.drop tH
    let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
    let tail := r3.take (ilMaxT n)
    ilGoodTriple G n cStar y₀ kG (kHfull.take (tH * (n + 1))) (tail.take tH)
  let errKOm (y₀ : Word) (i : Nat) (kOm : Word) : Prop :=
    let kG := kOm.take (tG * (d + 1)); let ω := kOm.drop (tG * (d + 1))
    errAt i (kG, gf2Hash d tG kG y₀) ω = true
  let winKOm (y₀ : Word) (kOm : Word) : Prop :=
    let kG := kOm.take (tG * (d + 1)); let ω := kOm.drop (tG * (d + 1))
    let kGp := ω.take len_kGp; let r1 := ω.drop len_kGp
    let u2 := r1.take tH; let r2 := r1.drop tH
    let kHfull := r2.take (ilLenKH n); let r3 := r2.drop (ilLenKH n)
    let tail := r3.take (ilMaxT n); let rhoAlg := r3.drop (ilMaxT n)
    let cW₀ := natToWord (ilBW n) cStar
    let kGfull := kG ++ kGp
    let kH := kHfull.take (tH * (n + 1)); let kHp := kHfull.drop (tH * (n + 1))
    let tail1 := tail.take tH; let tail2 := tail.drop tH
    ∀ x₀ ∈ preFiber G n y₀, ∀ padU₁ ∈ wordsOfLen tG, ∀ ex ∈ wordsOfLen extra,
      f (A.eval n (f x₀) (cW₀ ++ kGfull ++ (padU₁ ++ u2) ++ kHfull ++ tail ++ rhoAlg ++ ex)) = f x₀
  classical
  have hwin_imp : ∀ y₀ ∈ Y, ∀ kOm ∈ KOm, goodKOm y₀ kOm → (∀ i < n, ¬ errKOm y₀ i kOm) →
      winKOm y₀ kOm := by
    intro y₀ hy₀ kOm hkOm hgood hno x₀ hx₀ padU₁ hpad1 ex hex
    have hy0len : y₀.length = d := (hYprop y₀ hy₀).1
    have hkOm_len : kOm.length = tG * (d + 1) + lenOm := (mem_wordsOfLen_iff _ _).mp hkOm
    set kG := kOm.take (tG * (d + 1))
    set ω := kOm.drop (tG * (d + 1))
    have hkGlen : kG.length = tG * (d + 1) := by dsimp only [kG]; rw [List.length_take]; omega
    have hωlen : ω.length = lenOm := by dsimp only [ω]; rw [List.length_drop]; omega
    set kGp := ω.take len_kGp; set r1 := ω.drop len_kGp
    set u2 := r1.take tH; set r2 := r1.drop tH
    set kHfull := r2.take (ilLenKH n); set r3 := r2.drop (ilLenKH n)
    set tail := r3.take (ilMaxT n); set rhoAlg := r3.drop (ilMaxT n)
    have hkGp_len : kGp.length = len_kGp := by dsimp only [kGp]; rw [List.length_take]; omega
    have hr1_len : r1.length = tH + (ilLenKH n + (ilMaxT n + rhoLen)) := by
      dsimp only [r1]; rw [List.length_drop, hωlen]; dsimp only [lenOm]; omega
    have hu2_len : u2.length = tH := by dsimp only [u2]; rw [List.length_take]; omega
    have hr2_len : r2.length = ilLenKH n + (ilMaxT n + rhoLen) := by
      dsimp only [r2]; rw [List.length_drop, hr1_len]; omega
    have hkHfull_len : kHfull.length = ilLenKH n := by dsimp only [kHfull]; rw [List.length_take]; omega
    have hr3_len : r3.length = ilMaxT n + rhoLen := by
      dsimp only [r3]; rw [List.length_drop, hr2_len]; omega
    have htail_len : tail.length = ilMaxT n := by dsimp only [tail]; rw [List.length_take]; omega
    have hrho_len : rhoAlg.length = rhoLen := by dsimp only [rhoAlg]; rw [List.length_drop, hr3_len]; omega
    set kH := kHfull.take (tH * (n + 1)); set kHp := kHfull.drop (tH * (n + 1))
    set tail1 := tail.take tH; set tail2 := tail.drop tH
    have hkH_len : kH.length = tH * (n + 1) := by dsimp only [kH]; rw [List.length_take]; omega
    have hkHp_len : kHp.length = len_kHp := by
      dsimp only [kHp, len_kHp]; rw [List.length_drop, hkHfull_len]; dsimp only [ilLenKH]
      rw [← Nat.sub_mul]
    have htail1_len : tail1.length = tH := by dsimp only [tail1]; rw [List.length_take]; omega
    have htail2_len : tail2.length = len_t2 := by
      dsimp only [tail2, len_t2]; rw [List.length_drop, htail_len]
    have hpad1_len : padU₁.length = tG := (mem_wordsOfLen_iff _ _).mp hpad1
    have hspH : kHfull = kH ++ kHp := (List.take_append_drop (tH * (n + 1)) kHfull).symm
    have hspT : tail = tail1 ++ tail2 := (List.take_append_drop tH tail).symm
    have hsuc := ilInv_succeeds_of_goodTriple_and_no_err G rhoC rhoK alg halg_bm n cStar hc y₀ x₀
      kG kGp u2 kH kHp tail1 tail2 rhoAlg ex padU₁ hy0len hx₀ hkGlen hkGp_len hpad1_len hu2_len
      hkH_len hkHp_len htail1_len htail2_len hrho_len hgood (fun i hi => by
        have hne := hno i hi
        dsimp only [errKOm, errAt] at hne
        simp only [decide_eq_true_eq, ne_eq, not_not] at hne
        simpa only [← hspH, ← hspT] using hne)
    dsimp only at hsuc
    simpa only [← hspH, ← hspT, A, G] using hsuc
  have hgood_lb : ∀ y₀ ∈ Y, 2 ^ (4 * ilL n) * (2 * 2 ^ tG *
      (KOm.filter fun kOm => decide (goodKOm y₀ kOm)).length) ≥ Nfull :=
    fun y₀ hy₀ => il_good_lb G n cStar rhoLen y₀ hc (hYprop y₀ hy₀).1
      (hYprop y₀ hy₀).2.1 (hYprop y₀ hy₀).2.2
  have herr_group : ∀ i < n,
      (Y.map fun y₀ => (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum =
      (pairs.map fun p => (omegaList.map fun ω =>
        if errAt i p ω then hashCount d tG Y p.1 p.2 else 0).sum).sum := fun i _ =>
    il_err_group d tG lenOm Y (errAt i)
  let Wcount := (Y.map fun y₀ =>
    2 ^ cStar * (2 ^ tG * (KOm.filter fun kOm => decide (winKOm y₀ kOm)).length)).sum
  have hW_lb : Y.length * 2 ^ cStar * Nfull ≤ 4 * 2 ^ (4 * ilL n) * Wcount := by
    have hwin_y : ∀ y₀ ∈ Y,
        ((KOm.filter fun kOm => decide (goodKOm y₀ kOm)).length : Int) -
          (((List.range n).map fun i => (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum : Int) ≤
        ((KOm.filter fun kOm => decide (winKOm y₀ kOm)).length : Int) := fun y₀ hy₀ =>
      filter_union_bound KOm (winKOm y₀) (goodKOm y₀) (errKOm y₀) n (hwin_imp y₀ hy₀)
    have hGoodTot : Y.length * 2 ^ cStar * Nfull ≤
        4 * 2 ^ (4 * ilL n) *
          ((Y.map fun y₀ =>
            2 ^ cStar * (2 ^ tG * (KOm.filter fun kOm => decide (goodKOm y₀ kOm)).length)).sum) -
        Y.length * 2 ^ cStar * Nfull := by
      have hsumG : Y.length * Nfull ≤
          (Y.map fun y₀ => 2 ^ (4 * ilL n) * (2 * 2 ^ tG *
            (KOm.filter fun kOm => decide (goodKOm y₀ kOm)).length)).sum := by
        calc Y.length * Nfull
            = (Y.map fun _ => Nfull).sum := by rw [fw_sum_map_const, Nat.mul_comm]
          _ ≤ _ := fw_sum_le Y _ _ hgood_lb
      have hfac : 2 ^ cStar * (Y.map fun y₀ => 2 ^ (4 * ilL n) * (2 * 2 ^ tG *
            (KOm.filter fun kOm => decide (goodKOm y₀ kOm)).length)).sum =
          2 * 2 ^ (4 * ilL n) *
            (Y.map fun y₀ =>
              2 ^ cStar * (2 ^ tG * (KOm.filter fun kOm => decide (goodKOm y₀ kOm)).length)).sum := by
        rw [fw_mul_sum, fw_mul_sum]
        refine congrArg List.sum (List.map_congr_left fun y₀ _ => by clear * -; ring)
      have hdbl := Nat.mul_le_mul_left (2 ^ cStar) hsumG
      rw [hfac] at hdbl
      have heqL : 2 ^ cStar * (Y.length * Nfull) = Y.length * 2 ^ cStar * Nfull := by clear * -; ring
      rw [heqL] at hdbl
      have hdbl2 : 2 * (Y.length * 2 ^ cStar * Nfull) ≤
          4 * 2 ^ (4 * ilL n) *
            ((Y.map fun y₀ =>
              2 ^ cStar * (2 ^ tG * (KOm.filter fun kOm => decide (goodKOm y₀ kOm)).length)).sum) := by
        calc 2 * (Y.length * 2 ^ cStar * Nfull)
            ≤ 2 * (2 * 2 ^ (4 * ilL n) *
                ((Y.map fun y₀ =>
                  2 ^ cStar * (2 ^ tG * (KOm.filter fun kOm => decide (goodKOm y₀ kOm)).length)).sum)) :=
              Nat.mul_le_mul_left 2 hdbl
          _ = 4 * 2 ^ (4 * ilL n) *
                ((Y.map fun y₀ =>
                  2 ^ cStar * (2 ^ tG * (KOm.filter fun kOm => decide (goodKOm y₀ kOm)).length)).sum) := by
              ring
      omega
    have hErrTot : 4 * 2 ^ (4 * ilL n) *
        (2 ^ cStar * (2 ^ tG * ((List.range n).map fun i =>
          (Y.map fun y₀ => (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum).sum)) ≤
        Y.length * 2 ^ cStar * Nfull := by
      have hrew : ((List.range n).map fun i =>
          (Y.map fun y₀ => (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum).sum =
          ((List.range n).map fun i =>
            (pairs.map fun p => (omegaList.map fun ω =>
              if errAt i p ω then hashCount d tG Y p.1 p.2 else 0).sum).sum).sum := by
        refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
        exact herr_group i (List.mem_range.mp hi)
      rw [hrew]
      let Esum := ((List.range n).map fun i =>
        (pairs.map fun p => (omegaList.map fun ω =>
          if errAt i p ω then hashCount d tG Y p.1 p.2 else 0).sum).sum).sum
      have herr2 : 2 ^ tG * Esum =
          ((List.range n).map fun i => 2 ^ tG * (pairs.map fun p => (omegaList.map fun ω =>
            if errAt i p ω then hashCount d tG Y p.1 p.2 else 0).sum).sum).sum := fw_mul_sum _ _ _
      calc 4 * 2 ^ (4 * ilL n) * (2 ^ cStar * (2 ^ tG * Esum))
          = 2 ^ cStar * (4 * 2 ^ (4 * ilL n) * (2 ^ tG * Esum)) := by ring
        _ = 2 ^ cStar * (((List.range n).map fun i => 2 ^ tG * (pairs.map fun p =>
              (omegaList.map fun ω => if errAt i p ω then hashCount d tG Y p.1 p.2 else 0).sum).sum).sum *
              (4 * 2 ^ (4 * ilL n))) := by rw [herr2]; ring
        _ ≤ 2 ^ cStar * (Y.length * Nfull) := Nat.mul_le_mul_left _ herr_bd
        _ = Y.length * 2 ^ cStar * Nfull := by ring
    have hcombInt : ((Y.map fun y₀ =>
          2 ^ cStar * (2 ^ tG * (KOm.filter fun kOm => decide (goodKOm y₀ kOm)).length)).sum : Int) -
        ((2 ^ cStar * (2 ^ tG * ((List.range n).map fun i =>
          (Y.map fun y₀ => (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum).sum)) : Int) ≤
        (Wcount : Int) := by
      have hswap : ((List.range n).map fun i =>
          (Y.map fun y₀ => (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum).sum =
          (Y.map fun y₀ => ((List.range n).map fun i =>
            (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum).sum := by
        rw [fw_sum_comm (List.range n) Y]
      have hpull : 2 ^ cStar * (2 ^ tG * (Y.map fun y₀ => ((List.range n).map fun i =>
          (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum).sum) =
          (Y.map fun y₀ => 2 ^ cStar * (2 ^ tG * ((List.range n).map fun i =>
            (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum)).sum := by
        rw [fw_mul_sum, fw_mul_sum]
      have hcastL : (2 ^ cStar : Int) * ((2 ^ tG : Int) *
          (((Y.map fun y₀ => ((List.range n).map fun i =>
            (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum).sum) : Int)) =
          ((2 ^ cStar * (2 ^ tG * (Y.map fun y₀ => ((List.range n).map fun i =>
            (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum).sum) : Nat) : Int) := by
        push_cast; rfl
      rw [hswap, hcastL, hpull]
      dsimp only [Wcount]
      rw [← fw_sum_int_cast, ← fw_sum_int_cast, ← fw_sum_int_cast, ← fw_sum_int_sub]
      refine fw_sum_int_le Y _ _ fun y₀ hy₀ => ?_
      have hw := hwin_y y₀ hy₀
      have hmulInt : (0 : Int) ≤ (2 ^ cStar * 2 ^ tG : Nat) := Int.natCast_nonneg _
      have hw2 := mul_le_mul_of_nonneg_left hw hmulInt
      push_cast at hw2 ⊢
      linarith
    have hscale : (4 * 2 ^ (4 * ilL n) : Int) * _ ≤ (4 * 2 ^ (4 * ilL n) : Int) * Wcount :=
      mul_le_mul_of_nonneg_left hcombInt (by positivity)
    have hgInt : (2 * (Y.length * 2 ^ cStar * Nfull) : Int) ≤
        (4 * 2 ^ (4 * ilL n) : Int) * ((Y.map fun y₀ =>
          2 ^ cStar * (2 ^ tG * (KOm.filter fun kOm => decide (goodKOm y₀ kOm)).length)).sum : Int) := by
      exact_mod_cast (by omega : 2 * (Y.length * 2 ^ cStar * Nfull) ≤ _)
    have heInt : (4 * 2 ^ (4 * ilL n) : Int) *
        ((2 ^ cStar * (2 ^ tG * ((List.range n).map fun i =>
          (Y.map fun y₀ => (KOm.filter fun kOm => decide (errKOm y₀ i kOm)).length).sum).sum)) : Int) ≤
        (Y.length * 2 ^ cStar * Nfull : Int) := by
      exact_mod_cast hErrTot
    exact_mod_cast (by linarith : (Y.length * 2 ^ cStar * Nfull : Int) ≤ (4 * 2 ^ (4 * ilL n) : Int) * Wcount)
  have hWin_le_owf : Wcount * 2 ^ extra ≤
      countPairs (wordsOfLen n) (wordsOfLen (A.coinLen n))
        (fun x ρ => decide (f (A.eval n (f x) ρ) = f x)) := by
    let Φ (x : Word) : Nat :=
      ((wordsOfLen (A.coinLen n)).filter fun ρ => decide (f (A.eval n (f x) ρ) = f x)).length
    have hcp : countPairs (wordsOfLen n) (wordsOfLen (A.coinLen n))
        (fun x ρ => decide (f (A.eval n (f x) ρ) = f x)) = ((wordsOfLen n).map Φ).sum := by
      dsimp only [countPairs, Φ]
    rw [hcp]
    refine le_trans ?_ (sum_fibers_le G n Y hYnodup Φ)
    dsimp only [Wcount]
    rw [Nat.mul_comm _ (2 ^ extra), fw_mul_sum]
    refine fw_sum_le Y _ _ fun y₀ hy₀ => ?_
    have hfib_sub : 2 ^ cStar * (2 ^ tG * (KOm.filter fun kOm => decide (winKOm y₀ kOm)).length * 2 ^ extra) ≤
        ((preFiber G n y₀).map Φ).sum := by
      have hlen_fib : 2 ^ cStar ≤ (preFiber G n y₀).length := (hYprop y₀ hy₀).2.1
      calc 2 ^ cStar * (2 ^ tG * (KOm.filter fun kOm => decide (winKOm y₀ kOm)).length * 2 ^ extra)
          ≤ (preFiber G n y₀).length *
              (2 ^ tG * (KOm.filter fun kOm => decide (winKOm y₀ kOm)).length * 2 ^ extra) :=
            Nat.mul_le_mul_right _ hlen_fib
        _ = ((preFiber G n y₀).map fun _ =>
              2 ^ tG * (KOm.filter fun kOm => decide (winKOm y₀ kOm)).length * 2 ^ extra).sum := by
            rw [fw_sum_map_const, Nat.mul_comm]
        _ ≤ ((preFiber G n y₀).map Φ).sum := by
            refine fw_sum_le (preFiber G n y₀) _ _ fun x₀ hx₀ => ?_
            dsimp only [Φ]
            rw [fw_filter_len_eq_sum (wordsOfLen (A.coinLen n))]
            have hcoin_sp : A.coinLen n =
                ilBW n + (ilLenKG G n + (tG + (tH + (ilLenKH n + (ilMaxT n + (rhoLen + extra)))))) := by
              have huse : ilInvUsedCoinLen G rhoC rhoK n =
                  ilBW n + (ilLenKG G n + (tG + (tH + (ilLenKH n + (ilMaxT n + rhoLen))))) := by
                dsimp only [ilInvUsedCoinLen, ilMaxT]; omega
              omega
            rw [hcoin_sp, wordsOfLen_split_eq (ilBW n)]
            refine le_trans ?_ (sum_wordsOfLen_ge_single (ilBW n) (natToWord (ilBW n) cStar)
              (natToWord_length _ _) _)
            rw [wordsOfLen_split_eq (ilLenKG G n)]
            simp_rw [wordsOfLen_split_eq tG]
            rw [fw_sum_comm (wordsOfLen (ilLenKG G n)) (wordsOfLen tG)]
            have hkG_sp : ilLenKG G n = tG * (d + 1) + len_kGp := by
              dsimp only [ilLenKG, len_kGp]; rw [← Nat.add_mul, Nat.add_sub_of_le htG_le]
            -- Directly expand `KOm` and match `winKOm` pointwise under `padU₁ ∈ wordsOfLen tG`
            have hper_pad : ∀ padU₁ ∈ wordsOfLen tG,
                (KOm.filter fun kOm => decide (winKOm y₀ kOm)).length * 2 ^ extra ≤
                  ((wordsOfLen (ilLenKG G n)).map fun kGfull =>
                    ((wordsOfLen (tH + (ilLenKH n + (ilMaxT n + (rhoLen + extra))))).map fun r =>
                      if f (A.eval n (f x₀) (natToWord (ilBW n) cStar ++ (kGfull ++ (padU₁ ++ r)))) = f x₀
                      then 1 else 0).sum).sum := fun padU₁ hpad1 =>
              il_win_le_owf_inner G A.eval n cStar tG tH len_kGp rhoLen extra x₀ padU₁ hkG_sp
                (winKOm y₀) fun kG kGp u2 kHfull tail rhoAlg ex
                  hkGl hkGpl hu2l hkHfl htaill hrhol hex hwin => by
                dsimp only [winKOm] at hwin
                rw [list_take_append_eq hkGl, list_drop_append_eq hkGl] at hwin
                rw [list_take_append_eq hkGpl, list_drop_append_eq hkGpl] at hwin
                rw [list_take_append_eq hu2l, list_drop_append_eq hu2l] at hwin
                rw [list_take_append_eq hkHfl, list_drop_append_eq hkHfl] at hwin
                rw [list_take_append_eq htaill, list_drop_append_eq htaill] at hwin
                have hev := hwin x₀ hx₀ padU₁ hpad1 ex hex
                simpa only [List.append_assoc] using hev
            calc 2 ^ tG * (KOm.filter fun kOm => decide (winKOm y₀ kOm)).length * 2 ^ extra
                = ((wordsOfLen tG).map fun _ =>
                    (KOm.filter fun kOm => decide (winKOm y₀ kOm)).length * 2 ^ extra).sum := by
                    rw [fw_sum_map_const, wordsOfLen_length]; ring
              _ ≤ ((wordsOfLen tG).map fun padU₁ =>
                    ((wordsOfLen (ilLenKG G n)).map fun kGfull =>
                      ((wordsOfLen (tH + (ilLenKH n + (ilMaxT n + (rhoLen + extra))))).map fun r =>
                        if f (A.eval n (f x₀) (natToWord (ilBW n) cStar ++ (kGfull ++ (padU₁ ++ r)))) = f x₀
                        then 1 else 0).sum).sum).sum := fw_sum_le _ _ _ hper_pad
    calc 2 ^ extra * (2 ^ cStar * (2 ^ tG *
          (KOm.filter fun kOm => decide (winKOm y₀ kOm)).length))
        = 2 ^ cStar * (2 ^ tG *
            (KOm.filter fun kOm => decide (winKOm y₀ kOm)).length * 2 ^ extra) := by ring
      _ ≤ ((preFiber G n y₀).map Φ).sum := hfib_sub
  have hL_bd : 2 ^ ilL n ≤ 16 * (n + 2) := by
    dsimp only [ilL]
    have hp := (pow_log2_bounds (n + 2)).1 (by omega)
    rw [Nat.pow_add]; omega
  have h4L_bd : 2 ^ (4 * ilL n) ≤ 2 ^ 16 * (n + 2) ^ 4 := by
    calc 2 ^ (4 * ilL n) = (2 ^ ilL n) ^ 4 := by rw [← Nat.pow_mul]; ring_nf
      _ ≤ (16 * (n + 2)) ^ 4 := Nat.pow_le_pow_left hL_bd 4
      _ = 2 ^ 16 * (n + 2) ^ 4 := by rw [Nat.mul_pow]; norm_num
  have hcontra_coeff : 16 * (n + 1) ^ 2 * 2 ^ (4 * ilL n) ≤ (n + 1) ^ 7 := by
    have hn2 : n + 2 ≤ 2 * (n + 1) := by omega
    calc 16 * (n + 1) ^ 2 * 2 ^ (4 * ilL n)
        ≤ 16 * (n + 1) ^ 2 * (2 ^ 16 * (n + 2) ^ 4) := by gcongr
      _ ≤ 16 * (n + 1) ^ 2 * (2 ^ 16 * (2 * (n + 1)) ^ 4) := by gcongr
      _ = 2 ^ 24 * (n + 1) ^ 6 := by rw [Nat.mul_pow]; ring
      _ ≤ n * (n + 1) ^ 6 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (n + 1) * (n + 1) ^ 6 := Nat.mul_le_mul_right _ (Nat.le_succ n)
      _ = (n + 1) ^ 7 := by rw [← Nat.pow_succ']
  have hpow_n : 2 ^ n ≤ 2 * (n + 1) * Y.length * 2 ^ cStar := by
    have hsplit : 2 ^ n = 2 ^ cStar * 2 ^ tG := by rw [← Nat.pow_add, Nat.add_sub_of_le hc]
    calc 2 ^ n = 2 ^ cStar * 2 ^ tG := hsplit
      _ ≤ 2 ^ cStar * (2 * (n + 1) * Y.length) := Nat.mul_le_mul_left _ hYdense
      _ = 2 * (n + 1) * Y.length * 2 ^ cStar := by ring
  have hpow_c : 2 ^ A.coinLen n ≤ 2 * (n + 1) * Nfull * 2 ^ extra := by
    have hcoin_sp2 : A.coinLen n = ilBW n + (ilLenKG G n + ilMaxT n + ilLenKH n + ilMaxT n + rhoLen) + extra := by
      dsimp only [extra, ilInvUsedCoinLen, rhoLen] at hcoin_used ⊢
      clear * - hcoin_used; omega
    have hbw : 2 ^ ilBW n ≤ 2 * (n + 1) := by have := ilBW_pow_le n; omega
    calc 2 ^ A.coinLen n
        = 2 ^ ilBW n * Nfull * 2 ^ extra := by
            rw [hcoin_sp2]; dsimp only [Nfull]; simp only [Nat.pow_add]
      _ ≤ 2 * (n + 1) * Nfull * 2 ^ extra := by gcongr
  have hbig : 2 ^ n * 2 ^ A.coinLen n ≤
      (n + 1) ^ 7 * countPairs (wordsOfLen n) (wordsOfLen (A.coinLen n))
        (fun x ρ => decide (f (A.eval n (f x) ρ) = f x)) := by
    calc 2 ^ n * 2 ^ A.coinLen n
        ≤ (2 * (n + 1) * Y.length * 2 ^ cStar) * (2 * (n + 1) * Nfull * 2 ^ extra) :=
          Nat.mul_le_mul hpow_n hpow_c
      _ = 4 * (n + 1) ^ 2 * (Y.length * 2 ^ cStar * Nfull) * 2 ^ extra := by ring
      _ ≤ 4 * (n + 1) ^ 2 * (4 * 2 ^ (4 * ilL n) * Wcount) * 2 ^ extra := by gcongr
      _ = (16 * (n + 1) ^ 2 * 2 ^ (4 * ilL n)) * (Wcount * 2 ^ extra) := by ring
      _ ≤ (n + 1) ^ 7 * countPairs (wordsOfLen n) (wordsOfLen (A.coinLen n))
            (fun x ρ => decide (f (A.eval n (f x) ρ) = f x)) :=
          Nat.mul_le_mul hcontra_coeff hWin_le_owf
  exact absurd (hn₀ n hn_ge) (not_lt.mpr hbig)

/-- `ExistsOWF` also excludes `InHeurP` on `DistNP` via `heurP_subset_heurBPP`. -/
theorem existsOWF_implies_distNP_not_in_heurP (hOWF : ExistsOWF) :
    ¬ ∀ P : DistProblem, InDistNP P → InHeurP P := fun h =>
  existsOWF_implies_distNP_not_in_heurBPP hOWF fun P hNP => heurP_subset_heurBPP (h P hNP)

/-- `ExistsOWF` excludes `InAvgP` on `DistNP` via `avgP_subset_heurP`. -/
theorem existsOWF_implies_distNP_not_in_avgP (hOWF : ExistsOWF) :
    ¬ ∀ P : DistProblem, InDistNP P → InAvgP P := fun h =>
  existsOWF_implies_distNP_not_in_heurP hOWF fun P hNP => avgP_subset_heurP (h P hNP)

/-! ## Section 4: Impagliazzo's (1995) Five Worlds Partition and Collapse Theorems -/

/-- All `NP` languages are solvable in worst-case polynomial time (`NP ⊆ P`). -/
def AllInNPInP : Prop :=
  ∀ L : Word → Bool, InNP L → InP L

/-- All `DistNP` problems lie in errorless average-case polynomial time (`DistNP ⊆ AvgP`). -/
def AllDistNPInAvgP : Prop :=
  ∀ P : DistProblem, InDistNP P → InAvgP P

/-- All `DistNP` problems lie in deterministic heuristic polynomial time (`DistNP ⊆ HeurP`). -/
def AllDistNPInHeurP : Prop :=
  ∀ P : DistProblem, InDistNP P → InHeurP P

/-- All `DistNP` problems lie in randomized heuristic polynomial time (`DistNP ⊆ HeurBPP`). -/
def AllDistNPInHeurBPP : Prop :=
  ∀ P : DistProblem, InDistNP P → InHeurBPP P

/-- Impagliazzo World 1 (`Algorithmica`): `NP ⊆ P` (`P = NP`). -/
def Algorithmica : Prop :=
  AllInNPInP

/-- Impagliazzo World 2 (`Heuristica`): `NP ⊈ P` yet `DistNP ⊆ HeurBPP` (worst-case hard,
average-case heuristically easy). -/
def Heuristica : Prop :=
  ¬ AllInNPInP ∧ AllDistNPInHeurBPP

/-- Impagliazzo World 3 (`Pessiland`): `DistNP ⊈ HeurBPP` and `¬ ExistsOWF` (hard-on-average
`DistNP` instances exist without one-way functions). -/
def Pessiland : Prop :=
  ¬ AllDistNPInHeurBPP ∧ ¬ ExistsOWF

/-- Impagliazzo World 4 (`Minicrypt`): `ExistsOWF ∧ ¬ ExistsPKC` (symmetric cryptography
without public-key encryption). -/
def Minicrypt : Prop :=
  ExistsOWF ∧ ¬ ExistsPKC

/-- Impagliazzo World 5 (`Cryptomania`): `ExistsPKC` (public-key cryptography exists). -/
def Cryptomania : Prop :=
  ExistsPKC

/-- `Algorithmica` holds iff `SATCertificate.satWord ∈ InP`. -/
theorem algorithmica_iff_inP_satWord : Algorithmica ↔ InP SATCertificate.satWord :=
  ⟨fun h => h SATCertificate.satWord PNP.UniversalMachineNKt.inBM_NP_satWord,
   fun h => inP_satWord_implies_all_inNP_inP h⟩

/-- If `satWord ∈ InP`, then Impagliazzo's `Algorithmica` world holds. -/
theorem inP_satWord_implies_algorithmica (hsat : InP SATCertificate.satWord) : Algorithmica :=
  algorithmica_iff_inP_satWord.mpr hsat

/-- `Algorithmica` implies `DistNP ⊆ AvgP`, hence `DistNP ⊆ HeurP` and `DistNP ⊆ HeurBPP`. -/
theorem algorithmica_implies_distNP_in_avgP (hA : Algorithmica) : AllDistNPInAvgP :=
  inP_satWord_implies_distNP_in_avgP (algorithmica_iff_inP_satWord.mp hA)

/-- `Algorithmica` implies `DistNP ⊆ HeurBPP`. -/
theorem algorithmica_implies_distNP_in_heurBPP (hA : Algorithmica) : AllDistNPInHeurBPP := fun P hNP =>
  heurP_subset_heurBPP (avgP_subset_heurP (algorithmica_implies_distNP_in_avgP hA P hNP))

/-- Any one-way function rules out both `Algorithmica` and `Heuristica`. -/
theorem owf_excludes_algorithmica_and_heuristica (hOWF : ExistsOWF) :
    ¬ Algorithmica ∧ ¬ Heuristica :=
  ⟨fun hA => existsOWF_implies_distNP_not_in_heurBPP hOWF
     (algorithmica_implies_distNP_in_heurBPP hA),
   fun hH => existsOWF_implies_distNP_not_in_heurBPP hOWF hH.2⟩

/-- `Pessiland` is equivalently the absence of `Algorithmica`, `Heuristica`, and `ExistsOWF`. -/
theorem pessiland_characterization :
    Pessiland ↔ ¬ Algorithmica ∧ ¬ Heuristica ∧ ¬ ExistsOWF := by
  constructor
  · rintro ⟨hNotHeur, hNoOWF⟩
    refine ⟨fun hA => hNotHeur (algorithmica_implies_distNP_in_heurBPP hA),
      fun hH => hNotHeur hH.2, hNoOWF⟩
  · rintro ⟨hNotAlg, hNotHeur, hNoOWF⟩
    refine ⟨fun hBPP => ?_, hNoOWF⟩
    exact hNotHeur ⟨hNotAlg, hBPP⟩

/-- **Impagliazzo (1995) Five Worlds Universe Partition Theorem:**
every computational universe falls into **at least one** and **at most one** of the five worlds
(`Algorithmica`, `Heuristica`, `Pessiland`, `Minicrypt`, `Cryptomania`). -/
theorem five_worlds_partition_universe :
    (Algorithmica ∨ Heuristica ∨ Pessiland ∨ Minicrypt ∨ Cryptomania) ∧
    (Algorithmica → ¬ Heuristica ∧ ¬ Pessiland ∧ ¬ Minicrypt ∧ ¬ Cryptomania) ∧
    (Heuristica → ¬ Pessiland ∧ ¬ Minicrypt ∧ ¬ Cryptomania) ∧
    (Pessiland → ¬ Minicrypt ∧ ¬ Cryptomania) ∧
    (Minicrypt → ¬ Cryptomania) := by
  have hexh : Algorithmica ∨ Heuristica ∨ Pessiland ∨ Minicrypt ∨ Cryptomania := by
    by_cases hA : Algorithmica
    · exact Or.inl hA
    · by_cases hB : AllDistNPInHeurBPP
      · exact Or.inr (Or.inl ⟨hA, hB⟩)
      · by_cases hO : ExistsOWF
        · by_cases hP : ExistsPKC
          · exact Or.inr (Or.inr (Or.inr (Or.inr hP)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hO, hP⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨hB, hO⟩))
  refine ⟨hexh, ?_, ?_, ?_, ?_⟩
  · intro hA
    have hB := algorithmica_implies_distNP_in_heurBPP hA
    have hNoO : ¬ ExistsOWF := fun hO => (owf_excludes_algorithmica_and_heuristica hO).1 hA
    exact ⟨fun hH => hH.1 hA, fun hP => hP.1 hB, fun hM => hNoO hM.1,
      fun hC => hNoO (existsPKC_implies_existsOWF hC)⟩
  · intro hH
    have hNoO : ¬ ExistsOWF := fun hO => (owf_excludes_algorithmica_and_heuristica hO).2 hH
    exact ⟨fun hP => hP.1 hH.2, fun hM => hNoO hM.1,
      fun hC => hNoO (existsPKC_implies_existsOWF hC)⟩
  · intro hP
    exact ⟨fun hM => hP.2 hM.1, fun hC => hP.2 (existsPKC_implies_existsOWF hC)⟩
  · intro hM hC
    exact hM.2 hC

end PNP.ImpagliazzoLevinFiveWorlds

