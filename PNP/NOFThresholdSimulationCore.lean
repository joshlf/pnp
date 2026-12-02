/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3ThresholdCircuitCore

/-!
# Multiparty NOF Simulation of `THR ∘ SYM ∘ AND_{k-1}` and the `GIP` Lower Bound

This module proves the Håstad–Goldmann (1991) lower bound for depth-3 threshold circuits with
small bottom fan-in: every `THR ∘ SYM ∘ AND` circuit whose bottom `AND` gates have fan-in at most
`k - 1` and which computes `GIP_{n,k}` has size `2^{Ω(n / (k 4^k))}`, provided its top weight is
at most exponential in the size. The argument combines three ingredients.

1. **Blind gates (`Section 1`):** a function on `k`-party inputs is *blind to party `j`* when it
   does not depend on party `j`'s input. An `AND` gate whose literals avoid party `j` is blind to
   `j` (`andGate_blindTo_of_misses`), and an `AND` gate of fan-in at most `k - 1` avoids some party
   by pigeonhole (`and_small_is_nof_cylinder`). Party `j` evaluates a gate blind to `j` without
   communication (`viewEval_eq`); the gate's support is a `j`-cylinder (`blindTo_isCylinder`).
2. **Counting protocol (`Section 2`):** a symmetric gate over `t < 2^b` blind gates has a
   deterministic `k`-party NOF protocol of cost at most `k b`: each party broadcasts, in `b` bits,
   how many of the gates assigned to it are true (`sym_blind_nof_protocol`).
3. **Discriminator lemma (`Section 3`):** if `f = [θ ≤ ∑_j w_j g_j]` and every `g_j` has a NOF
   protocol of cost at most `c`, then `|Ω| ≤ (2 ∑ |w_j| + |1 - 2θ|) · 2^c · D` whenever every
   cylinder intersection has correlation at most `D` with `f` (`threshold_discriminator`). This is
   the Hajnal–Maass–Pudlák–Szegedy–Turán discriminator argument, phrased with integer weights.

Plugging in the Babai–Nisan–Szegedy discrepancy bound for `GIP` (`Section 4`) gives
`2^{⌊n / 2^m⌋} ≤ (W · 2^{(m+1) b})^{2^m}` for `k = m + 1` parties (`thr_sym_blind_gip_lb`), and
therefore `⌊n / 2^m⌋ ≤ 2^m ((m + 2)(log₂ S + 1) + 2)` for `MAJ ∘ MAJ ∘ AND_{k-1}` and
`MAJ ∘ SYM ∘ AND_{k-1}` circuits of size `S` (`maj_sym_and_gip_lb`). The companion upper bounds
`gipSymCircuit_computes` and `gipMajCircuit_computes` show that bottom fan-in `k` suffices for
circuits of size `n + 1` and `n + n²`.

## References

- Johan Håstad and Mikael Goldmann, *On the power of small-depth threshold circuits*,
  Comput. Complexity 1(2):113–129, 1991.
- András Hajnal, Wolfgang Maass, Pavel Pudlák, Márió Szegedy, and György Turán, *Threshold circuits
  of bounded depth*, J. Comput. System Sci. 46(2):129–154, 1993.
- Mikael Goldmann, Johan Håstad, and Alexander Razborov, *Majority gates vs. general weighted
  threshold gates*, Comput. Complexity 2(4):277–300, 1992.
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992.
-/

namespace PNP.NOFThresholdSimulationCore

open scoped BigOperators
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.Depth3ThresholdCircuitCore

/-! ## Section 1: Blind Gates and Small-Fan-In `AND` Gates -/

/-- A function on `k`-party inputs is blind to party `j` if it does not depend on coordinate `j`:
any two inputs agreeing off `j` receive the same value. -/
def BlindTo {k : Nat} {X : Fin k → Type} (j : Fin k) (h : NOFDomain k X → Bool) : Prop :=
  ∀ x x' : NOFDomain k X, (∀ i, i ≠ j → x i = x' i) → h x = h x'

/-- Complete party `j`'s view `v` to a full input by placing `d` in coordinate `j`. -/
def fillView {k : Nat} {X : Fin k → Type} (j : Fin k) (d : X j) (v : NOFView k X j) :
    NOFDomain k X :=
  fun i => if hi : i = j then cast (congrArg X hi.symm) d else v i hi

/-- Completing the view of `x` agrees with `x` off coordinate `j`. -/
theorem fillView_agree {k : Nat} {X : Fin k → Type} (j : Fin k) (d : X j) (x : NOFDomain k X) :
    ∀ i, i ≠ j → fillView j d (nofViewOf j x) i = x i := by
  intro i hi
  simp [fillView, hi, nofViewOf]

/-- Party `j`'s zero-communication evaluation of `h`: complete the view with a default value. -/
def viewEval {k : Nat} {X : Fin k → Type} [∀ j, Inhabited (X j)] (j : Fin k)
    (h : NOFDomain k X → Bool) (v : NOFView k X j) : Bool :=
  h (fillView j default v)

/-- If `h` is blind to `j`, party `j` computes `h` exactly from its view. -/
theorem viewEval_eq {k : Nat} {X : Fin k → Type} [∀ j, Inhabited (X j)] {j : Fin k}
    {h : NOFDomain k X → Bool} (hb : BlindTo j h) (x : NOFDomain k X) :
    viewEval j h (nofViewOf j x) = h x :=
  hb _ _ (fillView_agree j default x)

/-- The support of a function blind to `j` is a `j`-cylinder. -/
theorem blindTo_isCylinder {k : Nat} {X : Fin k → Type} [∀ j, Inhabited (X j)] {j : Fin k}
    {h : NOFDomain k X → Bool} (hb : BlindTo j h) :
    IsCylinder k X j (fun x => h x = true) :=
  ⟨fun v => viewEval j h v = true, fun x => by
    show h x = true ↔ viewEval j h (nofViewOf j x) = true
    rw [viewEval_eq hb]⟩

/-- An `AND` gate over `Fin k × Fin n` misses party `j` if none of its literals reads a variable
of party `j`. -/
def MissesParty {k n : Nat} (A : AndGate (Fin k × Fin n)) (j : Fin k) : Prop :=
  ∀ l ∈ A, l.var.1 ≠ j

/-- An `AND` gate missing party `j` is blind to party `j`. -/
theorem andGate_blindTo_of_misses {k n : Nat} {A : AndGate (Fin k × Fin n)} {j : Fin k}
    (hA : MissesParty A j) :
    BlindTo (X := fun _ => Fin n → Bool) j (fun y => A.eval (nofAssign y)) := by
  intro y y' hyy
  apply AndGate.eval_congr
  intro l hl
  simp [nofAssign, hyy l.var.1 (hA l hl)]

/-- Pigeonhole: an `AND` gate of fan-in at most `m` over `m + 1` parties misses some party. -/
theorem exists_missed_party {m n : Nat} (A : AndGate (Fin (m + 1) × Fin n)) (hA : A.length ≤ m) :
    ∃ j : Fin (m + 1), MissesParty A j := by
  classical
  by_contra hcon
  have hall : ∀ j : Fin (m + 1), j ∈ (A.map fun l => l.var.1).toFinset := by
    intro j
    by_contra hj
    apply hcon
    refine ⟨j, fun l hl hlj => hj ?_⟩
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨l, hl, hlj⟩
  have huniv : (A.map fun l => l.var.1).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall hall
  have hcard := List.toFinset_card_le (A.map fun l => l.var.1)
  rw [huniv, Finset.card_univ, Fintype.card_fin, List.length_map] at hcard
  omega

/-- **Small `AND` gates are NOF cylinders (`and_small_is_nof_cylinder`):** an `AND` gate of fan-in
at most `k - 1` over `k = m + 1` parties is blind to some party `j`, so party `j` evaluates it
with no communication and its support is a `j`-cylinder. -/
theorem and_small_is_nof_cylinder {m n : Nat} (A : AndGate (Fin (m + 1) × Fin n))
    (hA : A.length ≤ m) :
    ∃ j : Fin (m + 1), BlindTo (X := fun _ => Fin n → Bool) j (fun y => A.eval (nofAssign y)) ∧
      IsCylinder (m + 1) (fun _ => Fin n → Bool) j (fun y => A.eval (nofAssign y) = true) := by
  obtain ⟨j, hj⟩ := exists_missed_party A hA
  have hb := andGate_blindTo_of_misses hj
  exact ⟨j, hb, blindTo_isCylinder hb⟩

/-! ## Section 2: The Counting Protocol for `SYM ∘ (blind gates)` -/

/-- Parties in the list `js` broadcast, one after another, a `b`-bit count computed from their
views; the leaf applies `F` to the accumulated total. -/
def sumSendProto {k : Nat} {X : Fin k → Type} {α : Type} (b : Nat) (F : Nat → α)
    (cnt : (j : Fin k) → NOFView k X j → Nat) : List (Fin k) → Nat → NOFProtocol k X α
  | [], acc => .leaf (F acc)
  | j :: js, acc => nofSend j (cnt j) b fun v => sumSendProto b F cnt js (acc + v)

/-- If every broadcast count fits in `b` bits, `sumSendProto` outputs `F` of the exact total. -/
theorem sumSendProto_eval {k : Nat} {X : Fin k → Type} {α : Type} (b : Nat) (F : Nat → α)
    (cnt : (j : Fin k) → NOFView k X j → Nat) (x : NOFDomain k X)
    (hlt : ∀ j, cnt j (nofViewOf j x) < 2 ^ b) :
    ∀ (js : List (Fin k)) (acc : Nat),
      (sumSendProto b F cnt js acc).eval x =
        F (acc + (js.map fun j => cnt j (nofViewOf j x)).sum)
  | [], acc => by simp [sumSendProto, NOFProtocol.eval]
  | j :: js, acc => by
      simp only [sumSendProto]
      rw [nofSend_eval, sumSendProto_eval b F cnt x hlt js]
      have hv : (fun i (_ : i ≠ j) => x i) = nofViewOf j x := rfl
      rw [hv, Nat.mod_eq_of_lt (hlt j), List.map_cons, List.sum_cons, Nat.add_assoc]

/-- `sumSendProto` broadcasts `b` bits per listed party. -/
theorem sumSendProto_cost {k : Nat} {X : Fin k → Type} {α : Type} (b : Nat) (F : Nat → α)
    (cnt : (j : Fin k) → NOFView k X j → Nat) :
    ∀ (js : List (Fin k)) (acc : Nat), (sumSendProto b F cnt js acc).cost ≤ b * js.length
  | [], acc => by simp [sumSendProto, NOFProtocol.cost]
  | j :: js, acc => by
      simp only [sumSendProto]
      have h := nofSend_cost j (cnt j) b (fun v => sumSendProto b F cnt js (acc + v))
        (b * js.length) (fun v => sumSendProto_cost b F cnt js (acc + v))
      rw [List.length_cons, Nat.mul_succ]
      omega

/-- **Counting protocol (`sym_blind_nof_protocol`):** let `h_0, ..., h_{t-1}` be functions on
`k`-party inputs, each blind to some party, and let `t < 2^b`. Then for every symmetric rule `φ`
there is a deterministic `k`-party NOF protocol of cost at most `k b` computing
`φ (#{a | h_a x})`. Each gate is assigned to a party it is blind to; that party counts its true
gates and broadcasts the count in `b` bits. -/
theorem sym_blind_nof_protocol {k : Nat} {X : Fin k → Type} [∀ j, Inhabited (X j)] {t b : Nat}
    (ht : t < 2 ^ b) (h : Fin t → NOFDomain k X → Bool) (hblind : ∀ a, ∃ j, BlindTo j (h a))
    (φ : Nat → Bool) :
    ∃ π : NOFProtocol k X Bool, π.cost ≤ k * b ∧
      ∀ x, π.eval x = φ (Finset.univ.filter fun a => h a x = true).card := by
  classical
  choose own hown using hblind
  let cnt : (j : Fin k) → NOFView k X j → Nat := fun j v =>
    (Finset.univ.filter fun a => own a = j ∧ h a (fillView j default v) = true).card
  refine ⟨sumSendProto b φ cnt (List.finRange k) 0, ?_, ?_⟩
  · have hc := sumSendProto_cost b φ cnt (List.finRange k) 0
    rw [List.length_finRange] at hc
    rw [Nat.mul_comm]
    exact hc
  · intro x
    have hcnt : ∀ j, cnt j (nofViewOf j x) =
        ((Finset.univ.filter fun a => h a x = true).filter fun a => own a = j).card := by
      intro j
      simp only [cnt, Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro a _
      constructor
      · rintro ⟨hj, ha⟩
        refine ⟨?_, hj⟩
        have hb := hown a
        rw [hj] at hb
        rw [← viewEval_eq hb x]
        exact ha
      · rintro ⟨ha, hj⟩
        refine ⟨hj, ?_⟩
        have hb := hown a
        rw [hj] at hb
        rw [← viewEval_eq hb x] at ha
        exact ha
    have hlt : ∀ j, cnt j (nofViewOf j x) < 2 ^ b := by
      intro j
      refine lt_of_le_of_lt ?_ ht
      exact (Finset.card_filter_le _ _).trans (by simp)
    rw [sumSendProto_eval b φ cnt x hlt, Nat.zero_add]
    congr 1
    rw [← Fin.sum_univ_def (fun j => cnt j (nofViewOf j x))]
    simp only [hcnt]
    exact (Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_univ (own a))).symm

/-! ## Section 3: Discrepancy and the Discriminator Lemma -/

/-- Every cylinder correlation is bounded by the size of the domain. -/
theorem cylCorr_natAbs_le_card {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (f : NOFDomain k X → Bool) (C : CylPred k X) :
    (cylCorr f C).natAbs ≤ Fintype.card (NOFDomain k X) := by
  unfold cylCorr
  refine (natAbs_sum_le _ _).trans ?_
  calc (∑ x : NOFDomain k X, (if cylInterEval C x = true then sgn (f x) else 0).natAbs)
      ≤ ∑ _x : NOFDomain k X, 1 := Finset.sum_le_sum fun x _ => by split <;> simp
    _ = Fintype.card (NOFDomain k X) := by simp

/-- The discrepancy of `f`: the largest correlation magnitude of `f` with a `k`-party cylinder
intersection. -/
noncomputable def discOf {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (f : NOFDomain k X → Bool) : Nat :=
  sSup (Set.range fun C : CylPred k X => (cylCorr f C).natAbs)

/-- The set of cylinder correlations is bounded above. -/
theorem discOf_bddAbove {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (f : NOFDomain k X → Bool) :
    BddAbove (Set.range fun C : CylPred k X => (cylCorr f C).natAbs) :=
  ⟨Fintype.card (NOFDomain k X), by
    rintro _ ⟨C, rfl⟩
    exact cylCorr_natAbs_le_card f C⟩

/-- `discOf f` is a cylinder discrepancy bound for `f`. -/
theorem hasCylDiscBound_discOf {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (f : NOFDomain k X → Bool) : HasCylDiscBound f (discOf f) :=
  fun C => le_csSup (discOf_bddAbove f) ⟨C, rfl⟩

/-- `discOf f` is attained by some cylinder intersection. -/
theorem discOf_attained {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (f : NOFDomain k X → Bool) : ∃ C : CylPred k X, (cylCorr f C).natAbs = discOf f :=
  Nat.sSup_mem (⟨_, CylPred.univ k X, rfl⟩ :
    (Set.range fun C : CylPred k X => (cylCorr f C).natAbs).Nonempty) (discOf_bddAbove f)

/-- The Babai–Nisan–Szegedy bound for the discrepancy of `GIP_{n, m+1}`:
`disc^{2^m} · (2^m)^n ≤ (2^{(m+1) n})^{2^m} · (2^m - 1)^n`. -/
theorem discOf_gip_bound (m n : Nat) :
    discOf (gip (m + 1) n) ^ (2 ^ m) * (2 ^ m) ^ n ≤
      (2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m - 1) ^ n := by
  obtain ⟨C, hC⟩ := discOf_attained (gip (m + 1) n)
  rw [← hC]
  exact gip_bns_discrepancy_bound m n C

/-- The correlation of `f` with the constant protocol: `|∑_x sgn (f x)| ≤ D`. -/
theorem sum_sgn_natAbs_le {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    {f : NOFDomain k X → Bool} {D : Nat} (hdisc : HasCylDiscBound f D) :
    (∑ x : NOFDomain k X, sgn (f x)).natAbs ≤ D := by
  have h := hdisc (CylPred.univ k X)
  simpa [cylCorr] using h

/-- Pointwise sign inequality behind the discriminator lemma: if `f x = [θ ≤ L]`, then
`-sgn (f x) · (2 (L - θ) + 1) ≥ 1`. -/
theorem one_le_neg_sgn_mul (θ L : Int) :
    1 ≤ -sgn (decide (θ ≤ L)) * (2 * (L - θ) + 1) := by
  by_cases h : θ ≤ L
  · rw [decide_eq_true h]
    show 1 ≤ -(-1 : Int) * (2 * (L - θ) + 1)
    linarith
  · rw [decide_eq_false h]
    show 1 ≤ -(1 : Int) * (2 * (L - θ) + 1)
    linarith

/-- Triangle inequality for a difference of integers: `|a - b| ≤ |a| + |b|`. -/
theorem abs_sub_le_abs_add_abs (a b : Int) : |a - b| ≤ |a| + |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, neg_abs_le b, le_abs_self a, le_abs_self b],
    by linarith [neg_abs_le a, neg_abs_le b, le_abs_self a, le_abs_self b]⟩

/-- Integer arithmetic of the discriminator lemma: if `N ≤ ∑_j w_j (S_j - T) - (1 - 2θ) T` with
`|S_j| ≤ B`, `|T| ≤ D`, and `D ≤ B`, then `N ≤ (2 ∑_j |w_j| + |1 - 2θ|) · B`. -/
theorem discriminator_arith {s : Nat} (wt : Fin s → Int) (θ : Int) (S : Fin s → Int)
    (T N D B : Int) (hN : N ≤ ∑ j, wt j * (S j - T) - (1 - 2 * θ) * T) (hS : ∀ j, |S j| ≤ B)
    (hT : |T| ≤ D) (hDB : D ≤ B) :
    N ≤ (2 * ∑ j, |wt j| + |1 - 2 * θ|) * B := by
  have hTB : |T| ≤ B := hT.trans hDB
  have h1 : |∑ j, wt j * (S j - T)| ≤ ∑ j, |wt j| * (2 * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := abs_sub_le_abs_add_abs (S j) T
    linarith [hS j]
  have h2 : |(1 - 2 * θ) * T| ≤ |1 - 2 * θ| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hTB (abs_nonneg _)
  have h3 := abs_sub_le_abs_add_abs (∑ j, wt j * (S j - T)) ((1 - 2 * θ) * T)
  have h4 := le_abs_self (∑ j, wt j * (S j - T) - (1 - 2 * θ) * T)
  have h5 : ∑ j, |wt j| * (2 * B) + |1 - 2 * θ| * B = (2 * ∑ j, |wt j| + |1 - 2 * θ|) * B := by
    rw [← Finset.sum_mul]
    ring
  linarith

/-- **Discriminator lemma (`threshold_discriminator`):** let `f = [θ ≤ ∑_j w_j · [g_j]]` where
each `g_j` has a `k`-party NOF protocol of cost at most `c`, and let every cylinder intersection
have correlation at most `D` with `f`. Then `|Ω| ≤ (2 ∑_j |w_j| + |1 - 2θ|) · 2^c · D`. -/
theorem threshold_discriminator {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    {f : NOFDomain k X → Bool} {D : Nat} (hdisc : HasCylDiscBound f D) {s c : Nat}
    (g : Fin s → NOFDomain k X → Bool) (wt : Fin s → Int) (θ : Int)
    (hπ : ∀ j, ∃ π : NOFProtocol k X Bool, π.cost ≤ c ∧ ∀ x, π.eval x = g j x)
    (hf : ∀ x, f x = decide (θ ≤ ∑ j, wt j * boolInt (g j x))) :
    Fintype.card (NOFDomain k X) ≤ (2 * ∑ j, (wt j).natAbs + (1 - 2 * θ).natAbs) * 2 ^ c * D := by
  -- Pointwise identity rewriting the margin in terms of signs.
  have hid : ∀ x, -sgn (f x) * (2 * (∑ j, wt j * boolInt (g j x) - θ) + 1) =
      ∑ j, wt j * (sgn (f x) * sgn (g j x) - sgn (f x)) - (1 - 2 * θ) * sgn (f x) := by
    intro x
    have h2 : 2 * (∑ j, wt j * boolInt (g j x) - θ) + 1 =
        ∑ j, wt j * (1 - sgn (g j x)) + (1 - 2 * θ) := by
      rw [mul_sub, Finset.mul_sum]
      have : ∑ j, 2 * (wt j * boolInt (g j x)) = ∑ j, wt j * (1 - sgn (g j x)) :=
        Finset.sum_congr rfl fun j _ => by rw [← two_mul_boolInt]; ring
      rw [this]
      ring
    rw [h2, mul_add, Finset.mul_sum, sub_eq_add_neg]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  -- Summed identity.
  have hsum : ∑ x, -sgn (f x) * (2 * (∑ j, wt j * boolInt (g j x) - θ) + 1) =
      ∑ j, wt j * ((∑ x, sgn (f x) * sgn (g j x)) - ∑ x, sgn (f x)) -
        (1 - 2 * θ) * ∑ x, sgn (f x) := by
    rw [Finset.sum_congr rfl fun x _ => hid x, Finset.sum_sub_distrib, Finset.sum_comm,
      ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  -- Lower bound by the domain size.
  have hlow : (Fintype.card (NOFDomain k X) : Int) ≤
      ∑ x, -sgn (f x) * (2 * (∑ j, wt j * boolInt (g j x) - θ) + 1) := by
    have : (Fintype.card (NOFDomain k X) : Int) = ∑ _x : NOFDomain k X, (1 : Int) := by simp
    rw [this]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := one_le_neg_sgn_mul θ (∑ j, wt j * boolInt (g j x))
    rw [← hf x] at h1
    exact h1
  rw [hsum] at hlow
  -- Correlation bounds.
  have hTle : |∑ x, sgn (f x)| ≤ (D : Int) := by
    have h := sum_sgn_natAbs_le hdisc
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have hSle : ∀ j, |∑ x, sgn (f x) * sgn (g j x)| ≤ ((2 ^ c * D : Nat) : Int) := by
    intro j
    obtain ⟨π, hπc, hπe⟩ := hπ j
    have h := nof_approx_comm_lb_of_discrepancy hdisc π
    have heq : (∑ x, sgn (π.eval x) * sgn (f x)) = ∑ x, sgn (f x) * sgn (g j x) :=
      Finset.sum_congr rfl fun x _ => by rw [hπe x, mul_comm]
    rw [heq] at h
    have h2 : 2 ^ π.cost * D ≤ 2 ^ c * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) hπc)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h.trans h2
  have hDB : (D : Int) ≤ ((2 ^ c * D : Nat) : Int) := by
    have : D ≤ 2 ^ c * D := Nat.le_mul_of_pos_left D (Nat.pow_pos (by decide))
    exact_mod_cast this
  have hkey := discriminator_arith wt θ _ _ _ _ _ hlow hSle hTle hDB
  have hcast : (((2 * ∑ j, (wt j).natAbs + (1 - 2 * θ).natAbs) * 2 ^ c * D : Nat) : Int) =
      (2 * ∑ j, |wt j| + |1 - 2 * θ|) * ((2 ^ c * D : Nat) : Int) := by
    push_cast [Int.natCast_natAbs]
    ring
  rw [← hcast] at hkey
  exact_mod_cast hkey

/-! ## Section 4: The `GIP` Lower Bound for `THR ∘ SYM ∘ AND_{k-1}` -/

/-- Arithmetic core: a correlation bound `2^{(m+1) n} ≤ A · D` together with the
Babai–Nisan–Szegedy bound on `D` yields `(2^m)^n ≤ A^{2^m} · (2^m - 1)^n`. -/
theorem pow_ineq_of_corr {m n A D : Nat} (hcorr : 2 ^ ((m + 1) * n) ≤ A * D)
    (hD : D ^ (2 ^ m) * (2 ^ m) ^ n ≤ (2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m - 1) ^ n) :
    (2 ^ m) ^ n ≤ A ^ (2 ^ m) * (2 ^ m - 1) ^ n := by
  set N := 2 ^ ((m + 1) * n)
  have hN : 0 < N ^ (2 ^ m) := Nat.pow_pos (Nat.pow_pos (by decide))
  have hstep : N ^ (2 ^ m) * (2 ^ m) ^ n ≤ N ^ (2 ^ m) * (A ^ (2 ^ m) * (2 ^ m - 1) ^ n) := by
    calc N ^ (2 ^ m) * (2 ^ m) ^ n ≤ (A * D) ^ (2 ^ m) * (2 ^ m) ^ n :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcorr _)
      _ = A ^ (2 ^ m) * (D ^ (2 ^ m) * (2 ^ m) ^ n) := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ A ^ (2 ^ m) * (N ^ (2 ^ m) * (2 ^ m - 1) ^ n) := Nat.mul_le_mul_left _ hD
      _ = N ^ (2 ^ m) * (A ^ (2 ^ m) * (2 ^ m - 1) ^ n) := by ring
  exact Nat.le_of_mul_le_mul_left hstep hN

/-- Arithmetic core: for `m ≥ 1`, `(2^m)^n ≤ A · (2^m - 1)^n` implies `2^{⌊n / 2^m⌋} ≤ A`. -/
theorem two_pow_div_le_of_pow_ineq {m n A : Nat} (hm : 1 ≤ m)
    (h : (2 ^ m) ^ n ≤ A * (2 ^ m - 1) ^ n) : 2 ^ (n / 2 ^ m) ≤ A := by
  set M := 2 ^ m with hMdef
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hstep := two_mul_pred_pow_le_pow hM2
  set q := n / M
  have hMq : M * q ≤ n := Nat.mul_div_le n M
  have hq_ineq : 2 ^ q * (M - 1) ^ (M * q) ≤ M ^ (M * q) := by
    calc 2 ^ q * (M - 1) ^ (M * q) = (2 * (M - 1) ^ M) ^ q := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (M ^ M) ^ q := Nat.pow_le_pow_left hstep q
      _ = M ^ (M * q) := (Nat.pow_mul M M q).symm
  have hmul : 2 ^ q * (M - 1) ^ n ≤ M ^ n := by
    have hr : n = M * q + (n - M * q) := (Nat.add_sub_of_le hMq).symm
    conv_lhs => rw [hr, Nat.pow_add]
    conv_rhs => rw [hr, Nat.pow_add]
    calc 2 ^ q * ((M - 1) ^ (M * q) * (M - 1) ^ (n - M * q))
        = (2 ^ q * (M - 1) ^ (M * q)) * (M - 1) ^ (n - M * q) := by ring
      _ ≤ M ^ (M * q) * M ^ (n - M * q) :=
          Nat.mul_le_mul hq_ineq (Nat.pow_le_pow_left (by omega) _)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hmul h) (Nat.pow_pos (by omega : 0 < M - 1))

/-- **`THR ∘ SYM ∘ (blind gates)` lower bound for `GIP` (`thr_sym_blind_gip_lb`):** suppose
`GIP_{n, m+1}` is computed as a top threshold `[θ ≤ ∑_j w_j · φ_j(#{a | h_{j,a}})]` of symmetric
gates over functions `h_{j,a}` that are each blind to some party, with every middle fan-in below
`2^b`. Then `2^{⌊n / 2^m⌋} ≤ ((2 ∑ |w_j| + |1 - 2θ|) · 2^{(m+1) b})^{2^m}`. -/
theorem thr_sym_blind_gip_lb {m n s b : Nat} (hm : 1 ≤ m) (fan : Fin s → Nat)
    (h : (j : Fin s) → Fin (fan j) → NOFDomain (m + 1) (fun _ => Fin n → Bool) → Bool)
    (hblind : ∀ j a, ∃ p, BlindTo p (h j a)) (φ : Fin s → Nat → Bool) (wt : Fin s → Int)
    (θ : Int) (hb : ∀ j, fan j < 2 ^ b)
    (hf : ∀ y, gip (m + 1) n y =
      decide (θ ≤ ∑ j, wt j * boolInt (φ j (Finset.univ.filter fun a => h j a y = true).card))) :
    2 ^ (n / 2 ^ m) ≤
      ((2 * ∑ j, (wt j).natAbs + (1 - 2 * θ).natAbs) * 2 ^ ((m + 1) * b)) ^ (2 ^ m) := by
  have hπ : ∀ j, ∃ π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool,
      π.cost ≤ (m + 1) * b ∧
        ∀ y, π.eval y = φ j (Finset.univ.filter fun a => h j a y = true).card :=
    fun j => sym_blind_nof_protocol (hb j) (h j) (hblind j) (φ j)
  have hdisc := threshold_discriminator (hasCylDiscBound_discOf (gip (m + 1) n))
    (fun j y => φ j (Finset.univ.filter fun a => h j a y = true).card) wt θ hπ hf
  have hcard : Fintype.card (NOFDomain (m + 1) (fun _ => Fin n → Bool)) = 2 ^ ((m + 1) * n) := by
    simp [NOFDomain, ← Nat.pow_mul, Nat.mul_comm]
  rw [hcard] at hdisc
  exact two_pow_div_le_of_pow_ineq hm (pow_ineq_of_corr hdisc (discOf_gip_bound m n))

/-- **Circuit form (`depth3_gip_lb_of_misses`):** every depth-3 circuit over `Fin (m+1) × Fin n`
whose bottom gates each miss some party and whose middle fan-ins are below `2^b`, if it computes
`GIP_{n, m+1}`, satisfies `2^{⌊n / 2^m⌋} ≤ (W · 2^{(m+1) b})^{2^m}` with `W` its top weight. -/
theorem depth3_gip_lb_of_misses {m n b : Nat} (hm : 1 ≤ m) (C : Depth3Circuit (Fin (m + 1) × Fin n))
    (hmiss : ∀ j a, ∃ p, MissesParty ((C.mid j).ands a) p)
    (hb : ∀ j, (C.mid j).fanin < 2 ^ b) (hC : ∀ y, C.eval (nofAssign y) = gip (m + 1) n y) :
    2 ^ (n / 2 ^ m) ≤ (C.topWeight * 2 ^ ((m + 1) * b)) ^ (2 ^ m) := by
  refine thr_sym_blind_gip_lb hm (fun j => (C.mid j).fanin)
    (fun j a y => ((C.mid j).ands a).eval (nofAssign y)) ?_ (fun j => (C.mid j).φ) C.wt C.θ hb ?_
  · intro j a
    obtain ⟨p, hp⟩ := hmiss j a
    exact ⟨p, andGate_blindTo_of_misses hp⟩
  · intro y
    rw [← hC y]
    rfl

/-- **Bottom fan-in form (`thr_sym_and_small_gip_lb`):** the same bound for every circuit whose
bottom gates have fan-in at most `k - 1 = m`. -/
theorem thr_sym_and_small_gip_lb {m n b : Nat} (hm : 1 ≤ m)
    (C : Depth3Circuit (Fin (m + 1) × Fin n)) (hfan : C.BottomFaninLe m)
    (hb : ∀ j, (C.mid j).fanin < 2 ^ b) (hC : ∀ y, C.eval (nofAssign y) = gip (m + 1) n y) :
    2 ^ (n / 2 ^ m) ≤ (C.topWeight * 2 ^ ((m + 1) * b)) ^ (2 ^ m) :=
  depth3_gip_lb_of_misses hm C (fun j a => exists_missed_party _ (hfan j a)) hb hC

/-- Exponent form: if `2^q ≤ (W · 2^{(m+1) b})^{2^m}`, `W ≤ 2^e`, then `q ≤ 2^m (e + (m+1) b)`. -/
theorem exponent_le_of_two_pow_le {q m b W e : Nat} (hW : W ≤ 2 ^ e)
    (h : 2 ^ q ≤ (W * 2 ^ ((m + 1) * b)) ^ (2 ^ m)) : q ≤ 2 ^ m * (e + (m + 1) * b) := by
  have h2 : (W * 2 ^ ((m + 1) * b)) ^ (2 ^ m) ≤ 2 ^ (2 ^ m * (e + (m + 1) * b)) := by
    calc (W * 2 ^ ((m + 1) * b)) ^ (2 ^ m) ≤ (2 ^ e * 2 ^ ((m + 1) * b)) ^ (2 ^ m) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hW) _
      _ = 2 ^ (2 ^ m * (e + (m + 1) * b)) := by
          rw [← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans h2)

/-- **`MAJ ∘ SYM ∘ AND_{k-1}` lower bound for `GIP` (`maj_sym_and_gip_lb`):** every depth-3
circuit of size `S` with unweighted majority at the top (threshold `0 ≤ θ ≤ s + 1`), arbitrary
symmetric middle gates, and bottom fan-in at most `k - 1 = m` that computes `GIP_{n, m+1}`
satisfies `⌊n / 2^m⌋ ≤ 2^m ((m + 2)(log₂ S + 1) + 2)`; that is,
`log₂ S = Ω(n / (k · 4^k))`. This covers `MAJ ∘ MAJ ∘ AND_{k-1}` in particular. -/
theorem maj_sym_and_gip_lb {m n : Nat} (hm : 1 ≤ m) (C : Depth3Circuit (Fin (m + 1) × Fin n))
    (hmaj : C.IsMajTop) (hθ0 : 0 ≤ C.θ) (hθ1 : C.θ ≤ C.s + 1) (hfan : C.BottomFaninLe m)
    (hC : ∀ y, C.eval (nofAssign y) = gip (m + 1) n y) :
    n / 2 ^ m ≤ 2 ^ m * ((m + 2) * (Nat.log 2 C.size + 1) + 2) := by
  set b := Nat.log 2 C.size + 1 with hbdef
  have hS : C.size < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) _
  have hb : ∀ j, (C.mid j).fanin < 2 ^ b := fun j => lt_of_le_of_lt (C.fanin_le_size j) hS
  have h := thr_sym_and_small_gip_lb hm C hfan hb hC
  have hW : C.topWeight ≤ 2 ^ (b + 2) := by
    have h1 := C.topWeight_le_of_majTop hmaj hθ0 hθ1
    have h2 := C.s_le_size
    rw [Nat.pow_add]
    omega
  have h3 := exponent_le_of_two_pow_le hW h
  have h4 : b + 2 + (m + 1) * b = (m + 2) * b + 2 := by ring
  rw [h4] at h3
  exact h3

/-- **`MAJ ∘ MAJ ∘ AND_{k-1}` lower bound for `GIP` (`maj_maj_and_bounded_fanin_lb`):** the
special case of `maj_sym_and_gip_lb` in which the middle gates are majority-type gates. -/
theorem maj_maj_and_bounded_fanin_lb {m n : Nat} (hm : 1 ≤ m)
    (C : Depth3Circuit (Fin (m + 1) × Fin n)) (hmaj : C.IsMajMajAnd) (hθ0 : 0 ≤ C.θ)
    (hθ1 : C.θ ≤ C.s + 1) (hfan : C.BottomFaninLe m)
    (hC : ∀ y, C.eval (nofAssign y) = gip (m + 1) n y) :
    n / 2 ^ m ≤ 2 ^ m * ((m + 2) * (Nat.log 2 C.size + 1) + 2) :=
  maj_sym_and_gip_lb hm C hmaj.1 hθ0 hθ1 hfan hC

/-- **Bottom fan-in `k` versus `k - 1` (`gip_bottom_fanin_separation`):** `GIP_{n,k}` has a
`MAJ ∘ SYM ∘ AND_k` circuit of size `n + 1`, while every `MAJ ∘ SYM ∘ AND_{k-1}` circuit for it
obeys the exponential bound of `maj_sym_and_gip_lb`. -/
theorem gip_bottom_fanin_separation {m : Nat} (hm : 1 ≤ m) (n : Nat) :
    ((gipSymCircuit (m + 1) n).BottomFaninLe (m + 1) ∧ (gipSymCircuit (m + 1) n).size = n + 1 ∧
      ∀ y, (gipSymCircuit (m + 1) n).eval (nofAssign y) = gip (m + 1) n y) ∧
    ∀ C : Depth3Circuit (Fin (m + 1) × Fin n), C.IsMajTop → 0 ≤ C.θ → C.θ ≤ C.s + 1 →
      C.BottomFaninLe m → (∀ y, C.eval (nofAssign y) = gip (m + 1) n y) →
        n / 2 ^ m ≤ 2 ^ m * ((m + 2) * (Nat.log 2 C.size + 1) + 2) :=
  ⟨⟨(gipSymCircuit_shape (m + 1) n).1, (gipSymCircuit_shape (m + 1) n).2.2.1,
      gipSymCircuit_computes (m + 1) n⟩,
    fun C hmaj hθ0 hθ1 hfan hC => maj_sym_and_gip_lb hm C hmaj hθ0 hθ1 hfan hC⟩

end PNP.NOFThresholdSimulationCore
