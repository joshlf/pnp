/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BaudruDLMRT22RationallyAdditiveCore

/-!
# Concrete Zero-Mathlib Rationally Additive Semirings (`TropicalInt`, `QPlusInfty`)

Zero-Mathlib constructions of the extended tropical integer semiring `TropicalInt`
(`Int U {-infty, +infty}`) and exact non-negative rationals `QPlusInfty` (`Q_+ U {infty}`) via
coprime `Nat x Nat` pairs (`PosRat`), proving all `Ax.1-Ax.5` axioms of
`RationallyAdditiveSemiring` (`Baudru et al. 2022`, Section 2).
-/

set_option autoImplicit false

namespace PNP.Baudru21

/-! ## Section 1: Extended Tropical Semiring `TropicalInt` (`Int U {-infty, +infty}`) -/

/-- Extended integer tropical (arctic) semiring `Z U {-infty, +infty}`. -/
inductive TropicalInt : Type where
  | negInfty : TropicalInt
  | finite : Int -> TropicalInt
  | posInfty : TropicalInt
  deriving DecidableEq

/-- Tropical addition (`sup`, with `-infty` identity and `+infty` top). -/
def TropicalInt.add : TropicalInt -> TropicalInt -> TropicalInt
  | .negInfty, x => x
  | x, .negInfty => x
  | .posInfty, _ => .posInfty
  | _, .posInfty => .posInfty
  | .finite a, .finite b => .finite (if a <= b then b else a)

/-- Tropical multiplication (`Int` addition, with `-infty` strictly absorbing). -/
def TropicalInt.mul : TropicalInt -> TropicalInt -> TropicalInt
  | .negInfty, _ => .negInfty
  | _, .negInfty => .negInfty
  | .posInfty, _ => .posInfty
  | _, .posInfty => .posInfty
  | .finite a, .finite b => .finite (a + b)

/-- Ordering on `TropicalInt`. -/
def TropicalInt.le : TropicalInt -> TropicalInt -> Prop
  | .negInfty, _ => True
  | _, .posInfty => True
  | .finite a, .finite b => a <= b
  | _, _ => False

/-- `TropicalInt` forms a `SemiringStr`. -/
instance : SemiringStr TropicalInt where
  zero := .negInfty
  one := .finite 0
  add := TropicalInt.add
  mul := TropicalInt.mul
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [TropicalInt.add] <;>
      repeat (first | split | (congr 1; omega))
  zero_add _ := rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by
    cases a <;> cases b <;> simp [TropicalInt.add] <;>
      repeat (first | split | (congr 1; omega))
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [TropicalInt.mul, Int.add_assoc]
  one_mul a := by cases a <;> simp [TropicalInt.mul]
  mul_one a := by cases a <;> simp [TropicalInt.mul]
  zero_mul _ := rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;> simp [TropicalInt.add, TropicalInt.mul] <;>
      repeat (first | split | (congr 1; omega))
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;> simp [TropicalInt.add, TropicalInt.mul] <;>
      repeat (first | split | (congr 1; omega))

private theorem TropicalInt.le_refl (a : TropicalInt) : TropicalInt.le a a := by
  cases a <;> simp [TropicalInt.le]

private theorem TropicalInt.le_trans {a b c : TropicalInt} (h1 : TropicalInt.le a b)
    (h2 : TropicalInt.le b c) : TropicalInt.le a c := by
  cases a <;> cases b <;> cases c <;> simp only [TropicalInt.le] at h1 h2 <;>
    simp only [TropicalInt.le] <;>
    first | exact True.intro | exact False.elim h1 | exact False.elim h2 | exact Int.le_trans h1 h2

private theorem TropicalInt.le_posInfty (a : TropicalInt) : TropicalInt.le a .posInfty := by
  cases a <;> trivial

private theorem TropicalInt.add_le_iff (x y B : TropicalInt) :
    TropicalInt.le (TropicalInt.add x y) B <-> TropicalInt.le x B /\ TropicalInt.le y B := by
  cases B <;> cases x <;> cases y <;> simp [TropicalInt.add, TropicalInt.le]
  split <;> (constructor <;> intro h <;> first | exact And.intro (by omega) (by omega) | exact h.1 | exact h.2)

private def tropOrder : LUBOrder TropicalInt where
  le := TropicalInt.le
  le_refl := TropicalInt.le_refl
  le_trans := TropicalInt.le_trans
  le_antisymm {a b} h1 h2 := by
    cases a <;> cases b <;> simp [TropicalInt.le] at h1 h2 <;>
      first | rfl | exact congrArg TropicalInt.finite (Int.le_antisymm h1 h2)
  zero_le a := by change TropicalInt.le .negInfty a; trivial
  add_le_add {a1 a2 b1 b2} ha hb := (TropicalInt.add_le_iff a1 b1 _).mpr
    (And.intro (TropicalInt.le_trans ha ((TropicalInt.add_le_iff a2 b2 _).mp (TropicalInt.le_refl _)).1)
      (TropicalInt.le_trans hb ((TropicalInt.add_le_iff a2 b2 _).mp (TropicalInt.le_refl _)).2))

private theorem trop_mul_comm (a b : TropicalInt) : TropicalInt.mul a b = TropicalInt.mul b a := by
  cases a <;> cases b <;> simp [TropicalInt.mul, Int.add_comm]

private theorem trop_mul_le_left (beta a b : TropicalInt) (h : TropicalInt.le a b) :
    TropicalInt.le (TropicalInt.mul beta a) (TropicalInt.mul beta b) := by
  cases beta <;> cases a <;> cases b <;> simp only [TropicalInt.le] at h <;>
    simp only [TropicalInt.mul, TropicalInt.le] <;>
    first | exact True.intro | exact False.elim h | omega

private theorem trop_lub_attained (f : Nat -> Option TropicalInt) (m : Int)
    (h : IsLUB tropOrder f (.finite m)) : Exists fun N => finPrefixSum f N = .finite m := by
  refine Classical.byContradiction (fun hno => ?_)
  have h1 : forall N, TropicalInt.le (finPrefixSum f N) (.finite (m - 1)) := fun N => by
    have hN := h.1 N
    cases hfn : finPrefixSum f N with
    | negInfty => trivial
    | posInfty => rw [hfn] at hN; cases hN
    | finite z =>
      rw [hfn] at hN
      have hne : Not (z = m) := fun heq => hno (Exists.intro N (by rw [hfn, heq]))
      change z <= m - 1; change z <= m at hN; omega
  have hle := h.2 (.finite (m - 1)) h1
  change m <= m - 1 at hle; omega

private theorem trop_lub_total (f : Nat -> Option TropicalInt) :
    Exists fun s => IsLUB tropOrder f s := by
  classical
  by_cases hneg : forall N, finPrefixSum f N = .negInfty
  . exact Exists.intro .negInfty (And.intro (fun N => by rw [hneg N]; trivial) (fun B _ => tropOrder.zero_le B))
  . by_cases hpos : Exists fun N => finPrefixSum f N = .posInfty
    . match hpos with
      | Exists.intro N0 hN0 =>
        refine Exists.intro .posInfty (And.intro (fun _ => TropicalInt.le_posInfty _) (fun B hBN => ?_))
        have h1 := hBN N0; rw [hN0] at h1
        cases B <;> first | exact False.elim h1 | exact trivial
    . have hex0 : Exists fun N => Not (finPrefixSum f N = .negInfty) :=
        Classical.byContradiction (fun h => hneg (fun N => Classical.byContradiction (fun h' => h (Exists.intro N h'))))
      match hex0 with
      | Exists.intro N0 hN0 =>
        have hz0 : Exists fun z0 : Int => finPrefixSum f N0 = .finite z0 := by
          cases hfn : finPrefixSum f N0 with
          | negInfty => exact False.elim (hN0 hfn)
          | posInfty => exact False.elim (hpos (Exists.intro N0 hfn))
          | finite z0 => exact Exists.intro z0 rfl
        match hz0 with
        | Exists.intro z0 hfz0 =>
          by_cases hB : Exists fun B : Int => forall N, TropicalInt.le (finPrefixSum f N) (.finite B)
          . let B := Classical.choose hB
            have hBN := Classical.choose_spec hB
            have hzB : z0 <= B := by have := hBN N0; rw [hfz0] at this; exact this
            let P : Nat -> Prop := fun k => Exists fun N => finPrefixSum f N = .finite (z0 + Int.ofNat k)
            have hsp := maxBoundedNat_spec P (Int.toNat (B - z0)) (Exists.intro N0 (by simp [hfz0]))
              (fun k hk => match hk with
                | Exists.intro N hN => by
                  have hle := hBN N; rw [hN] at hle; change z0 + Int.ofNat k <= B at hle
                  have hk0 : (k : Int) <= B - z0 := by change z0 + (k : Int) <= B at hle; omega
                  rw [<- Int.ofNat_le, Int.toNat_of_nonneg (by omega)]; exact hk0)
            refine Exists.intro (.finite (z0 + Int.ofNat (maxBoundedNat P (Int.toNat (B - z0)))))
              (And.intro (fun N => ?_) (fun C hCN => ?_))
            . have hmono := lub_finPrefixSum_mono tropOrder f (Nat.le_max_right N N0)
              have hmono' := lub_finPrefixSum_mono tropOrder f (Nat.le_max_left N N0)
              cases hm : finPrefixSum f (max N N0) with
              | negInfty => rw [hfz0, hm] at hmono; cases hmono
              | posInfty => exact False.elim (hpos (Exists.intro (max N N0) hm))
              | finite z =>
                have hleB := hBN (max N N0); rw [hm, hfz0] at hmono; rw [hm] at hleB
                change z0 <= z at hmono; change z <= B at hleB
                have hof : z0 + Int.ofNat (Int.toNat (z - z0)) = z := by
                  change z0 + ((z - z0).toNat : Int) = z; rw [Int.toNat_of_nonneg (by omega)]; omega
                have hle_k : ((z - z0).toNat : Int) <= (maxBoundedNat P (Int.toNat (B - z0)) : Int) :=
                  Int.ofNat_le.mpr (hsp.2 _ (Exists.intro (max N N0) (by rw [hm, hof])))
                exact TropicalInt.le_trans hmono' (by
                  rw [hm]; change z <= z0 + ((maxBoundedNat P (Int.toNat (B - z0)) : Nat) : Int); omega)
            . match hsp.1 with | Exists.intro Nm hNm => have := hCN Nm; rw [hNm] at this; exact this
          . refine Exists.intro .posInfty (And.intro (fun _ => TropicalInt.le_posInfty _) (fun C hCN => ?_))
            cases C with
            | posInfty => exact trivial
            | negInfty => have h1 := hCN N0; rw [hfz0] at h1; exact False.elim h1
            | finite b => exact False.elim (hB (Exists.intro b hCN))

private theorem trop_mul_left_lub (f : Nat -> Option TropicalInt) (s beta : TropicalInt)
    (h : IsLUB tropOrder f s) :
    IsLUB tropOrder (fun n => (f n).map (SemiringStr.mul beta)) (TropicalInt.mul beta s) := by
  have hmulN : forall N, finPrefixSum (fun n => (f n).map (SemiringStr.mul beta)) N =
      TropicalInt.mul beta (finPrefixSum f N) := fun N => finPrefixSum_map_mul_left f beta N
  refine And.intro (fun N => by rw [hmulN N]; exact trop_mul_le_left beta _ _ (h.1 N)) (fun B hBN => ?_)
  cases beta with
  | negInfty => exact tropOrder.zero_le B
  | finite b =>
    cases B with
    | posInfty => exact TropicalInt.le_posInfty _
    | negInfty =>
      exact trop_mul_le_left (.finite b) s .negInfty (h.2 .negInfty (fun N => by
        have h1 := hBN N; rw [hmulN N] at h1
        cases hfn : finPrefixSum f N <;> rw [hfn] at h1 <;> first | trivial | cases h1))
    | finite q =>
      have hs := h.2 (.finite (q - b)) (fun N => by
        have h1 := hBN N; rw [hmulN N] at h1
        cases hfn : finPrefixSum f N with
        | negInfty => trivial | posInfty => rw [hfn] at h1; cases h1
        | finite z => rw [hfn] at h1; change z <= q - b; change b + z <= q at h1; omega)
      cases s with
      | negInfty => trivial | posInfty => cases hs
      | finite z => change b + z <= q; change z <= q - b at hs; omega
  | posInfty =>
    cases s with
    | negInfty => exact tropOrder.zero_le B
    | _ =>
      have hex : Exists fun N => Not (TropicalInt.le (finPrefixSum f N) .negInfty) :=
        Classical.byContradiction (fun hno => by
          have := h.2 .negInfty (fun N => Classical.byContradiction (fun h' => hno (Exists.intro N h')))
          cases this)
      match hex with
      | Exists.intro N0 hN0 =>
        have h1 := hBN N0; rw [hmulN N0] at h1
        cases hfn : finPrefixSum f N0 with
        | negInfty => exact False.elim (hN0 (by rw [hfn]; trivial))
        | posInfty => rw [hfn] at h1; cases B <;> first | exact False.elim h1 | exact trivial
        | finite _ => rw [hfn] at h1; cases B <;> first | exact False.elim h1 | exact trivial

private theorem trop_partition_ub (f : Nat -> Option TropicalInt)
    (blocks : Nat -> Nat -> Option TropicalInt) (activeJ : Nat -> Prop) (r : Nat -> Option TropicalInt)
    (hpart : PartitionOf f blocks activeJ)
    (hr_act : forall j, activeJ j -> Exists fun rj => r j = some rj /\ IsLUB tropOrder (blocks j) rj)
    (hr_none : forall j, Not (activeJ j) -> r j = none) (B : TropicalInt)
    (hf : forall N, TropicalInt.le (finPrefixSum f N) B) (M : Nat) :
    TropicalInt.le (finPrefixSum r M) B := by
  cases B with
  | posInfty => exact TropicalInt.le_posInfty _
  | negInfty =>
    have hf0 : forall i, (f i).getD .negInfty = .negInfty := fun i => by
      have h2 := ((TropicalInt.add_le_iff _ _ .negInfty).mp (hf (i + 1))).2
      cases hfi : f i with
      | none => rfl | some x => rw [hfi, Option.getD_some] at h2; cases x <;> first | rfl | exact False.elim h2
    induction M with
    | zero => trivial
    | succ m ih =>
      apply (TropicalInt.add_le_iff _ _ .negInfty).mpr (And.intro ih ?_)
      by_cases hm : activeJ m
      . match hr_act m hm with
        | Exists.intro rm (And.intro hrm hsum) =>
          rw [hrm, Option.getD_some]
          exact hsum.2 .negInfty (fun N => by
            induction N with
            | zero => trivial
            | succ n ihn =>
              apply (TropicalInt.add_le_iff _ _ .negInfty).mpr (And.intro ihn ?_)
              cases hbi : blocks m n with
              | none => trivial
              | some x => have hi0 := hf0 n; rw [hpart.block_sub m n x hbi, Option.getD_some] at hi0; rw [hi0]; trivial)
      . rw [hr_none m hm]; trivial
  | finite b =>
    refine lub_partition_ub_attained tropOrder f blocks activeJ r hpart hr_act hr_none (.finite b) hf ?_ M
    intro j rj hsum
    cases rj with
    | negInfty => exact Or.inl trivial
    | finite km => exact Or.inr (Or.inl (trop_lub_attained (blocks j) km hsum))
    | posInfty => exact Or.inr (Or.inr (Classical.byContradiction (fun h =>
      hsum.2 (.finite b) (fun N => Classical.byContradiction (fun h' => h (Exists.intro N h'))))))

/-- Extended tropical/arctic integer semiring `TropicalInt` is rationally additive (`Section 2`). -/
noncomputable
instance tropicalIntRAS : RationallyAdditiveSemiring TropicalInt :=
  lub_mkRAS_comm tropOrder trop_mul_comm
    (fun a => trop_lub_total (fun n => some (powK a n)))
    trop_mul_left_lub trop_partition_ub

/-! ## Section 2: Exact Coprime Non-Negative Rationals (`PosRat`) -/

/-- Exact non-negative rational `num / den` normalized by `Nat.Coprime num den` with `0 < den`. -/
structure PosRat : Type where
  num : Nat
  den : Nat
  den_pos : 0 < den
  coprime : Nat.Coprime num den
  deriving DecidableEq

/-- Canonical zero rational `0 / 1`. -/
def PosRat.zero : PosRat :=
  { num := 0, den := 1, den_pos := Nat.zero_lt_succ 0, coprime := by simp [Nat.Coprime] }

/-- Canonical unit rational `1 / 1`. -/
def PosRat.one : PosRat :=
  { num := 1, den := 1, den_pos := Nat.zero_lt_succ 0, coprime := by simp [Nat.Coprime] }

/-- Embed a natural number `n` as `n / 1`. -/
def PosRat.ofNat (n : Nat) : PosRat :=
  { num := n, den := 1, den_pos := Nat.zero_lt_succ 0, coprime := by simp [Nat.Coprime] }

/-- Normalize `(n, d)` with `0 < d` by dividing out `Nat.gcd n d`. -/
def PosRat.mkNorm (n d : Nat) (hd : 0 < d) : PosRat :=
  let g := Nat.gcd n d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hd
  have hdvd : Dvd.dvd g d := Nat.gcd_dvd_right n d
  have hdp : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hdvd) hg
  { num := n / g, den := d / g, den_pos := hdp, coprime := Nat.coprime_div_gcd_div_gcd hg }

/-- Cross-product invariant of `PosRat.mkNorm`. -/
theorem PosRat.mkNorm_cross (n d : Nat) (hd : 0 < d) :
    (PosRat.mkNorm n d hd).num * d = n * (PosRat.mkNorm n d hd).den := by
  dsimp only [PosRat.mkNorm]
  let g := Nat.gcd n d
  have hn : (n / g) * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have hd' : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right n d)
  calc (n / g) * d = (n / g) * (g * (d / g)) := by rw [hd']
    _ = ((n / g) * g) * (d / g) := (Nat.mul_assoc _ _ _).symm
    _ = n * (d / g) := by rw [hn]

/-- Two reduced `PosRat` values with equal cross-products are identical. -/
theorem PosRat.eq_of_cross {x y : PosRat} (h : x.num * y.den = y.num * x.den) : x = y := by
  have hd : Dvd.dvd x.den (x.num * y.den) := by rw [h]; exact Nat.dvd_mul_left _ _
  have hxy : Dvd.dvd x.den y.den := x.coprime.symm.dvd_of_dvd_mul_left hd
  have hy : Dvd.dvd y.den (y.num * x.den) := by rw [<- h]; exact Nat.dvd_mul_left _ _
  have hyx : Dvd.dvd y.den x.den := y.coprime.symm.dvd_of_dvd_mul_left hy
  have hden : x.den = y.den := Nat.dvd_antisymm hxy hyx
  have hmul : x.num * x.den = y.num * x.den := by rw [<- hden] at h; exact h
  have hnum : x.num = y.num := Nat.eq_of_mul_eq_mul_right x.den_pos hmul
  cases x; cases y; simp only at hnum hden; subst hnum; subst hden; rfl

/-- Cross-product equivalence for two `PosRat.mkNorm` constructions. -/
theorem PosRat.mkNorm_eq_of_cross {n1 d1 n2 d2 : Nat} (h1 : 0 < d1) (h2 : 0 < d2)
    (hc : n1 * d2 = n2 * d1) : PosRat.mkNorm n1 d1 h1 = PosRat.mkNorm n2 d2 h2 := by
  apply PosRat.eq_of_cross
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos h1 h2)
  let r1 := PosRat.mkNorm n1 d1 h1
  let r2 := PosRat.mkNorm n2 d2 h2
  have c1 : r1.num * d1 = n1 * r1.den := PosRat.mkNorm_cross n1 d1 h1
  have c2 : r2.num * d2 = n2 * r2.den := PosRat.mkNorm_cross n2 d2 h2
  calc r1.num * r2.den * (d1 * d2) = (r1.num * d1) * d2 * r2.den := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = (n1 * d2) * r1.den * r2.den := by
        rw [c1]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = (n2 * d1) * r1.den * r2.den := by rw [hc]
    _ = (n2 * r2.den) * d1 * r1.den := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = (r2.num * d2) * d1 * r1.den := by rw [<- c2]
    _ = r2.num * r1.den * (d1 * d2) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Reducing `(x.num, x.den)` recovers `x`. -/
theorem PosRat.mkNorm_self (x : PosRat) : PosRat.mkNorm x.num x.den x.den_pos = x :=
  PosRat.eq_of_cross (PosRat.mkNorm_cross x.num x.den x.den_pos)

/-- Exact addition on `PosRat`. -/
def PosRat.add (a b : PosRat) : PosRat :=
  PosRat.mkNorm (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

/-- Exact multiplication on `PosRat`. -/
def PosRat.mul (a b : PosRat) : PosRat :=
  PosRat.mkNorm (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

/-- Truncated rational subtraction `max(a - b, 0)`. -/
def PosRat.sub (a b : PosRat) : PosRat :=
  if a.num * b.den <= b.num * a.den then PosRat.zero
  else PosRat.mkNorm (a.num * b.den - b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

/-- Ordering `a <= b` on `PosRat`. -/
def PosRat.le (a b : PosRat) : Prop := a.num * b.den <= b.num * a.den

/-- Cross-product comparison for `PosRat.mkNorm`. -/
theorem PosRat.mkNorm_le_iff {n1 d1 n2 d2 : Nat} (h1 : 0 < d1) (h2 : 0 < d2) :
    PosRat.le (PosRat.mkNorm n1 d1 h1) (PosRat.mkNorm n2 d2 h2) <-> n1 * d2 <= n2 * d1 := by
  let r1 := PosRat.mkNorm n1 d1 h1
  let r2 := PosRat.mkNorm n2 d2 h2
  have c1 : r1.num * d1 = n1 * r1.den := PosRat.mkNorm_cross n1 d1 h1
  have c2 : r2.num * d2 = n2 * r2.den := PosRat.mkNorm_cross n2 d2 h2
  have hk : 0 < r1.den * r2.den * d1 * d2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos r1.den_pos r2.den_pos) h1) h2
  dsimp only [PosRat.le]
  constructor
  . intro hle
    have hmul := Nat.mul_le_mul_right (d1 * d2) hle
    have hstep : n1 * d2 * (r1.den * r2.den) <= n2 * d1 * (r1.den * r2.den) := by
      calc n1 * d2 * (r1.den * r2.den) = (n1 * r1.den) * d2 * r2.den := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = (r1.num * d1) * d2 * r2.den := by rw [c1]
        _ = r1.num * r2.den * (d1 * d2) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ <= r2.num * r1.den * (d1 * d2) := hmul
        _ = (r2.num * d2) * d1 * r1.den := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = (n2 * r2.den) * d1 * r1.den := by rw [c2]
        _ = n2 * d1 * (r1.den * r2.den) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_right hstep (Nat.mul_pos r1.den_pos r2.den_pos)
  . intro hle
    have hmul := Nat.mul_le_mul_right (r1.den * r2.den) hle
    have hstep : r1.num * r2.den * (d1 * d2) <= r2.num * r1.den * (d1 * d2) := by
      calc r1.num * r2.den * (d1 * d2) = (r1.num * d1) * d2 * r2.den := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = (n1 * r1.den) * d2 * r2.den := by rw [c1]
        _ = n1 * d2 * (r1.den * r2.den) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ <= n2 * d1 * (r1.den * r2.den) := hmul
        _ = (n2 * r2.den) * d1 * r1.den := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = (r2.num * d2) * d1 * r1.den := by rw [c2]
        _ = r2.num * r1.den * (d1 * d2) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_right hstep (Nat.mul_pos h1 h2)

/-- `PosRat.add` preserves `mkNorm` equivalence. -/
theorem PosRat.add_mkNorm {n1 d1 n2 d2 : Nat} (h1 : 0 < d1) (h2 : 0 < d2) :
    PosRat.add (PosRat.mkNorm n1 d1 h1) (PosRat.mkNorm n2 d2 h2) =
      PosRat.mkNorm (n1 * d2 + n2 * d1) (d1 * d2) (Nat.mul_pos h1 h2) := by
  dsimp only [PosRat.add]
  apply PosRat.mkNorm_eq_of_cross
  let r1 := PosRat.mkNorm n1 d1 h1
  let r2 := PosRat.mkNorm n2 d2 h2
  have c1 : r1.num * d1 = n1 * r1.den := PosRat.mkNorm_cross n1 d1 h1
  have c2 : r2.num * d2 = n2 * r2.den := PosRat.mkNorm_cross n2 d2 h2
  calc (r1.num * r2.den + r2.num * r1.den) * (d1 * d2)
      = (r1.num * d1) * r2.den * d2 + (r2.num * d2) * r1.den * d1 := by
        rw [Nat.add_mul]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = (n1 * r1.den) * r2.den * d2 + (n2 * r2.den) * r1.den * d1 := by rw [c1, c2]
    _ = (n1 * d2 + n2 * d1) * (r1.den * r2.den) := by
        rw [Nat.add_mul]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- `PosRat.mul` preserves `mkNorm` equivalence. -/
theorem PosRat.mul_mkNorm {n1 d1 n2 d2 : Nat} (h1 : 0 < d1) (h2 : 0 < d2) :
    PosRat.mul (PosRat.mkNorm n1 d1 h1) (PosRat.mkNorm n2 d2 h2) =
      PosRat.mkNorm (n1 * n2) (d1 * d2) (Nat.mul_pos h1 h2) := by
  dsimp only [PosRat.mul]
  apply PosRat.mkNorm_eq_of_cross
  let r1 := PosRat.mkNorm n1 d1 h1
  let r2 := PosRat.mkNorm n2 d2 h2
  have c1 : r1.num * d1 = n1 * r1.den := PosRat.mkNorm_cross n1 d1 h1
  have c2 : r2.num * d2 = n2 * r2.den := PosRat.mkNorm_cross n2 d2 h2
  calc (r1.num * r2.num) * (d1 * d2)
      = (r1.num * d1) * (r2.num * d2) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
    _ = (n1 * r1.den) * (n2 * r2.den) := by rw [c1, c2]
    _ = (n1 * n2) * (r1.den * r2.den) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]

/-- Exact semiring instance on `PosRat`. -/
instance : SemiringStr PosRat where
  zero := PosRat.zero
  one := PosRat.one
  add := PosRat.add
  mul := PosRat.mul
  add_assoc a b c := by
    rw [<- PosRat.mkNorm_self a, <- PosRat.mkNorm_self b, <- PosRat.mkNorm_self c]
    rw [PosRat.add_mkNorm, PosRat.add_mkNorm, PosRat.add_mkNorm, PosRat.add_mkNorm]
    apply PosRat.mkNorm_eq_of_cross
    rw [Nat.add_mul, Nat.add_mul]
    simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm]
  zero_add a := by
    have hz : PosRat.zero = PosRat.mkNorm 0 1 (Nat.zero_lt_succ 0) := PosRat.eq_of_cross (by
      have h := PosRat.mkNorm_cross 0 1 (Nat.zero_lt_succ 0)
      dsimp only [PosRat.zero] at *; exact h.symm)
    rw [hz, <- PosRat.mkNorm_self a, PosRat.add_mkNorm]
    exact PosRat.mkNorm_eq_of_cross _ _ (by simp)
  add_zero a := by
    have hz : PosRat.zero = PosRat.mkNorm 0 1 (Nat.zero_lt_succ 0) := PosRat.eq_of_cross (by
      have h := PosRat.mkNorm_cross 0 1 (Nat.zero_lt_succ 0)
      dsimp only [PosRat.zero] at *; exact h.symm)
    rw [hz, <- PosRat.mkNorm_self a, PosRat.add_mkNorm]
    exact PosRat.mkNorm_eq_of_cross _ _ (by simp)
  add_comm a b := by
    dsimp only [PosRat.add]
    exact PosRat.mkNorm_eq_of_cross _ _ (by simp only [Nat.add_comm, Nat.mul_comm])
  mul_assoc a b c := by
    rw [<- PosRat.mkNorm_self a, <- PosRat.mkNorm_self b, <- PosRat.mkNorm_self c]
    rw [PosRat.mul_mkNorm, PosRat.mul_mkNorm, PosRat.mul_mkNorm, PosRat.mul_mkNorm]
    exact PosRat.mkNorm_eq_of_cross _ _ (by simp only [Nat.mul_assoc])
  one_mul a := by
    have ho : PosRat.one = PosRat.mkNorm 1 1 (Nat.zero_lt_succ 0) := PosRat.eq_of_cross (by
      have h := PosRat.mkNorm_cross 1 1 (Nat.zero_lt_succ 0)
      dsimp only [PosRat.one] at *; exact h.symm)
    rw [ho, <- PosRat.mkNorm_self a, PosRat.mul_mkNorm]
    exact PosRat.mkNorm_eq_of_cross _ _ (by simp)
  mul_one a := by
    have ho : PosRat.one = PosRat.mkNorm 1 1 (Nat.zero_lt_succ 0) := PosRat.eq_of_cross (by
      have h := PosRat.mkNorm_cross 1 1 (Nat.zero_lt_succ 0)
      dsimp only [PosRat.one] at *; exact h.symm)
    rw [ho, <- PosRat.mkNorm_self a, PosRat.mul_mkNorm]
    exact PosRat.mkNorm_eq_of_cross _ _ (by simp)
  zero_mul a := by
    have hz : PosRat.zero = PosRat.mkNorm 0 1 (Nat.zero_lt_succ 0) := PosRat.eq_of_cross (by
      have h := PosRat.mkNorm_cross 0 1 (Nat.zero_lt_succ 0)
      dsimp only [PosRat.zero] at *; exact h.symm)
    rw [hz, <- PosRat.mkNorm_self a, PosRat.mul_mkNorm]
    exact PosRat.mkNorm_eq_of_cross _ _ (by simp)
  mul_zero a := by
    have hz : PosRat.zero = PosRat.mkNorm 0 1 (Nat.zero_lt_succ 0) := PosRat.eq_of_cross (by
      have h := PosRat.mkNorm_cross 0 1 (Nat.zero_lt_succ 0)
      dsimp only [PosRat.zero] at *; exact h.symm)
    rw [hz, <- PosRat.mkNorm_self a, PosRat.mul_mkNorm]
    exact PosRat.mkNorm_eq_of_cross _ _ (by simp)
  left_distrib a b c := by
    rw [<- PosRat.mkNorm_self a, <- PosRat.mkNorm_self b, <- PosRat.mkNorm_self c]
    rw [PosRat.add_mkNorm, PosRat.mul_mkNorm, PosRat.mul_mkNorm, PosRat.mul_mkNorm, PosRat.add_mkNorm]
    apply PosRat.mkNorm_eq_of_cross
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  right_distrib a b c := by
    rw [<- PosRat.mkNorm_self a, <- PosRat.mkNorm_self b, <- PosRat.mkNorm_self c]
    rw [PosRat.add_mkNorm, PosRat.mul_mkNorm, PosRat.mul_mkNorm, PosRat.mul_mkNorm, PosRat.add_mkNorm]
    apply PosRat.mkNorm_eq_of_cross
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]

/-- A `PosRat` equals zero iff its numerator is zero. -/
theorem PosRat.eq_zero_iff (a : PosRat) : a = PosRat.zero <-> a.num = 0 := by
  constructor
  . intro h; subst h; rfl
  . intro h; exact PosRat.eq_of_cross (by simp [PosRat.zero, h])

/-- Multiplicative inverse of a strictly positive `PosRat`. -/
def PosRat.inv (a : PosRat) (ha : 0 < a.num) : PosRat :=
  { num := a.den, den := a.num, den_pos := ha, coprime := a.coprime.symm }

/-- `a * a^{-1} = 1` for positive `a`. -/
theorem PosRat.mul_inv (a : PosRat) (ha : 0 < a.num) :
    PosRat.mul a (PosRat.inv a ha) = PosRat.one := by
  dsimp only [PosRat.mul, PosRat.inv]
  have ho : PosRat.one = PosRat.mkNorm 1 1 (Nat.zero_lt_succ 0) := PosRat.eq_of_cross (by
    have hc := PosRat.mkNorm_cross 1 1 (Nat.zero_lt_succ 0)
    dsimp only [PosRat.one] at *; exact hc.symm)
  rw [ho]
  exact PosRat.mkNorm_eq_of_cross _ _ (by simp [Nat.mul_comm])

/-- Reflexivity of `PosRat.le`. -/
theorem PosRat.le_refl (a : PosRat) : PosRat.le a a := Nat.le_refl _

/-- Transitivity of `PosRat.le`. -/
theorem PosRat.le_trans {a b c : PosRat} (h1 : PosRat.le a b) (h2 : PosRat.le b c) : PosRat.le a c := by
  dsimp only [PosRat.le] at h1 h2
  dsimp only [PosRat.le]
  have h1' := Nat.mul_le_mul_right c.den h1
  have h2' := Nat.mul_le_mul_right a.den h2
  have hstep : a.num * c.den * b.den <= c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ <= b.num * a.den * c.den := h1'
      _ = b.num * c.den * a.den := by simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ <= c.num * b.den * a.den := h2'
      _ = c.num * a.den * b.den := by simp only [Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_right hstep b.den_pos

/-- Antisymmetry of `PosRat.le`. -/
theorem PosRat.le_antisymm {a b : PosRat} (h1 : PosRat.le a b) (h2 : PosRat.le b a) : a = b :=
  PosRat.eq_of_cross (Nat.le_antisymm h1 h2)

/-- Zero is least in `PosRat`. -/
theorem PosRat.zero_le (a : PosRat) : PosRat.le PosRat.zero a := by
  simp [PosRat.le, PosRat.zero]

/-- Monotonicity of `PosRat.add` under `PosRat.le`. -/
theorem PosRat.add_le_add {a1 a2 b1 b2 : PosRat} (ha : PosRat.le a1 a2) (hb : PosRat.le b1 b2) :
    PosRat.le (PosRat.add a1 b1) (PosRat.add a2 b2) := by
  dsimp only [PosRat.add]
  rw [PosRat.mkNorm_le_iff]
  have hsum := Nat.add_le_add (Nat.mul_le_mul_right (b1.den * b2.den) ha) (Nat.mul_le_mul_right (a1.den * a2.den) hb)
  calc (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
      = a1.num * a2.den * (b1.den * b2.den) + b1.num * b2.den * (a1.den * a2.den) := by
        rw [Nat.add_mul]; simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ <= a2.num * a1.den * (b1.den * b2.den) + b2.num * b1.den * (a1.den * a2.den) := hsum
    _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by
        rw [Nat.add_mul]; simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- Left multiplication monotonicity on `PosRat`. -/
theorem PosRat.mul_le_mul_left (c : PosRat) {a b : PosRat} (h : PosRat.le a b) :
    PosRat.le (PosRat.mul c a) (PosRat.mul c b) := by
  dsimp only [PosRat.mul]
  rw [PosRat.mkNorm_le_iff]
  have h' := Nat.mul_le_mul_right (c.num * c.den) h
  calc (c.num * a.num) * (c.den * b.den) = a.num * b.den * (c.num * c.den) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ <= b.num * a.den * (c.num * c.den) := h'
    _ = (c.num * b.num) * (c.den * a.den) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- Divide `a : PosRat` by `k + 1`. -/
def PosRat.divNat (a : PosRat) (k : Nat) : PosRat :=
  PosRat.mkNorm a.num (a.den * (k + 1)) (Nat.mul_pos a.den_pos (Nat.succ_pos k))

/-- If `b < a`, `b + (a - b) = a`. -/
theorem PosRat.add_sub_of_lt {a b : PosRat} (h : Not (PosRat.le a b)) :
    PosRat.add b (PosRat.sub a b) = a := by
  have hlt : b.num * a.den < a.num * b.den := Nat.lt_of_not_le h
  let s := PosRat.mkNorm (a.num * b.den - b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
  have hsub : PosRat.sub a b = s := by
    dsimp only [PosRat.sub]; split
    . next hle => exact False.elim (h hle)
    . rfl
  rw [hsub]
  dsimp only [PosRat.add]
  have ha_eq : a = PosRat.mkNorm a.num a.den a.den_pos := (PosRat.mkNorm_self a).symm
  rw [ha_eq]
  apply PosRat.mkNorm_eq_of_cross
  have hs : s.num * (a.den * b.den) = (a.num * b.den - b.num * a.den) * s.den :=
    PosRat.mkNorm_cross _ _ (Nat.mul_pos a.den_pos b.den_pos)
  have hsub' : b.num * a.den + (a.num * b.den - b.num * a.den) = a.num * b.den := Nat.add_sub_of_le (Nat.le_of_lt hlt)
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos a.den_pos b.den_pos)
  calc (b.num * s.den + s.num * b.den) * a.den * (a.den * b.den)
      = b.num * a.den * (a.den * b.den) * s.den + (s.num * (a.den * b.den)) * a.den * b.den := by
        rw [Nat.add_mul, Nat.add_mul]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = (b.num * a.den + (a.num * b.den - b.num * a.den)) * (a.den * b.den * s.den) := by
        rw [hs, Nat.add_mul]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = (a.num * b.den) * (a.den * b.den * s.den) := by rw [hsub']
    _ = a.num * (b.den * s.den) * (a.den * b.den) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- For `0 < d.num`, `k * (d / (k + 1)) < d`. -/
theorem PosRat.ofNat_mul_divNat_lt {d : PosRat} (hd : 0 < d.num) (k : Nat) :
    Not (PosRat.le d (PosRat.mul (PosRat.ofNat k) (d.divNat k))) := by
  have hmul : PosRat.mul (PosRat.ofNat k) (d.divNat k) =
      PosRat.mkNorm (k * d.num) (d.den * (k + 1)) (Nat.mul_pos d.den_pos (Nat.succ_pos k)) := by
    dsimp only [PosRat.mul, PosRat.divNat, PosRat.ofNat]
    apply PosRat.mkNorm_eq_of_cross
    have hdv := PosRat.mkNorm_cross d.num (d.den * (k + 1)) (Nat.mul_pos d.den_pos (Nat.succ_pos k))
    calc (k * (PosRat.mkNorm d.num (d.den * (k + 1)) _).num) * (d.den * (k + 1))
        = k * ((PosRat.mkNorm d.num (d.den * (k + 1)) _).num * (d.den * (k + 1))) := by
          simp only [Nat.mul_assoc]
      _ = k * (d.num * (PosRat.mkNorm d.num (d.den * (k + 1)) _).den) := by rw [hdv]
      _ = (k * d.num) * (1 * (PosRat.mkNorm d.num (d.den * (k + 1)) _).den) := by
          simp only [Nat.one_mul, Nat.mul_assoc]
  rw [hmul]
  intro hle
  conv at hle => lhs; rw [<- PosRat.mkNorm_self d]
  rw [PosRat.mkNorm_le_iff] at hle
  have hpos : 0 < d.num * d.den := Nat.mul_pos hd d.den_pos
  have hk1 : (d.num * d.den) * (k + 1) <= (d.num * d.den) * k := by
    calc (d.num * d.den) * (k + 1) = d.num * (d.den * (k + 1)) := Nat.mul_assoc _ _ _
      _ <= (k * d.num) * d.den := hle
      _ = (d.num * d.den) * k := by simp only [Nat.mul_comm, Nat.mul_left_comm]
  have hk := Nat.le_of_mul_le_mul_left hk1 hpos
  omega

/-- Addition equals zero iff both summands are zero. -/
theorem PosRat.add_eq_zero_iff (a b : PosRat) :
    PosRat.add a b = PosRat.zero <-> a = PosRat.zero /\ b = PosRat.zero := by
  rw [PosRat.eq_zero_iff, PosRat.eq_zero_iff, PosRat.eq_zero_iff]
  have hc := PosRat.mkNorm_cross (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
  change (PosRat.add a b).num * (a.den * b.den) = (a.num * b.den + b.num * a.den) * (PosRat.add a b).den at hc
  constructor
  . intro h
    rw [h, Nat.zero_mul] at hc
    have hsum0 : a.num * b.den + b.num * a.den = 0 :=
      (Nat.mul_eq_zero.mp hc.symm).resolve_right (Nat.ne_of_gt (PosRat.add a b).den_pos)
    exact And.intro
      ((Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hsum0)).resolve_right (Nat.ne_of_gt b.den_pos))
      ((Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hsum0)).resolve_right (Nat.ne_of_gt a.den_pos))
  . intro h
    rw [h.1, h.2, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_mul] at hc
    exact (Nat.mul_eq_zero.mp hc).resolve_right (Nat.ne_of_gt (Nat.mul_pos a.den_pos b.den_pos))

/-- Product equals zero iff one factor is zero. -/
theorem PosRat.mul_eq_zero_iff (a b : PosRat) :
    PosRat.mul a b = PosRat.zero <-> a = PosRat.zero \/ b = PosRat.zero := by
  rw [PosRat.eq_zero_iff, PosRat.eq_zero_iff, PosRat.eq_zero_iff]
  have hc := PosRat.mkNorm_cross (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
  change (PosRat.mul a b).num * (a.den * b.den) = (a.num * b.num) * (PosRat.mul a b).den at hc
  constructor
  . intro h
    rw [h, Nat.zero_mul] at hc
    exact Nat.mul_eq_zero.mp ((Nat.mul_eq_zero.mp hc.symm).resolve_right (Nat.ne_of_gt (PosRat.mul a b).den_pos))
  . intro h
    have hmul0 : a.num * b.num = 0 := Nat.mul_eq_zero.mpr h
    rw [hmul0, Nat.zero_mul] at hc
    exact (Nat.mul_eq_zero.mp hc).resolve_right (Nat.ne_of_gt (Nat.mul_pos a.den_pos b.den_pos))

/-- Strict right addition comparison: `a <= b` and `d < c` implies `not (b + c <= a + d)`. -/
theorem PosRat.lt_of_add_le_add_left {a b c d : PosRat} (h1 : PosRat.le a b)
    (h2 : Not (PosRat.le c d)) : Not (PosRat.le (PosRat.add b c) (PosRat.add a d)) := by
  dsimp only [PosRat.add]
  rw [PosRat.mkNorm_le_iff]
  intro hle
  have h1' := Nat.mul_le_mul_right (c.den * d.den) h1
  have hcd : c.num * d.den * (a.den * b.den) <= d.num * c.den * (a.den * b.den) := by
    have heq1 : (b.num * c.den + c.num * b.den) * (a.den * d.den) =
        b.num * a.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by
      rw [Nat.add_mul]; simp only [Nat.mul_comm, Nat.mul_left_comm]
    have heq2 : (a.num * d.den + d.num * a.den) * (b.den * c.den) =
        a.num * b.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := by
      rw [Nat.add_mul]; simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [heq1, heq2] at hle
    omega
  exact h2 (Nat.le_of_mul_le_mul_right hcd (Nat.mul_pos a.den_pos b.den_pos))

/-! ## Section 3: Extended Rational Semiring `QPlusInfty` (`Q_+ U {infty}`) -/

/-- Extended non-negative rationals `Q_+ U {infty}` (`Baudru et al. 2022`, Section 2). -/
inductive QPlusInfty : Type where
  | finite : PosRat -> QPlusInfty
  | infty : QPlusInfty
  deriving DecidableEq

/-- Addition on `QPlusInfty`. -/
def QPlusInfty.add : QPlusInfty -> QPlusInfty -> QPlusInfty
  | .finite a, .finite b => .finite (PosRat.add a b)
  | _, _ => .infty

/-- Multiplication on `QPlusInfty` (`0 * infty = 0`, positive `* infty = infty`). -/
def QPlusInfty.mul : QPlusInfty -> QPlusInfty -> QPlusInfty
  | .finite a, .finite b => .finite (PosRat.mul a b)
  | .finite a, .infty => if a = PosRat.zero then .finite PosRat.zero else .infty
  | .infty, .finite b => if b = PosRat.zero then .finite PosRat.zero else .infty
  | .infty, .infty => .infty

/-- Ordering on `QPlusInfty`. -/
def QPlusInfty.le : QPlusInfty -> QPlusInfty -> Prop
  | .finite a, .finite b => PosRat.le a b
  | _, .infty => True
  | .infty, .finite _ => False

private theorem PosRat.zero_add_eq (a : PosRat) : PosRat.add PosRat.zero a = a := SemiringStr.zero_add a
private theorem PosRat.add_zero_eq (a : PosRat) : PosRat.add a PosRat.zero = a := SemiringStr.add_zero a
private theorem PosRat.zero_mul_eq (a : PosRat) : PosRat.mul PosRat.zero a = PosRat.zero := SemiringStr.zero_mul a
private theorem PosRat.mul_zero_eq (a : PosRat) : PosRat.mul a PosRat.zero = PosRat.zero := SemiringStr.mul_zero a
private theorem PosRat.one_mul_eq (a : PosRat) : PosRat.mul PosRat.one a = a := SemiringStr.one_mul a
private theorem PosRat.mul_one_eq (a : PosRat) : PosRat.mul a PosRat.one = a := SemiringStr.mul_one a
private theorem PosRat.add_comm_eq (a b : PosRat) : PosRat.add a b = PosRat.add b a := SemiringStr.add_comm a b
private theorem PosRat.add_assoc_eq (a b c : PosRat) :
    PosRat.add (PosRat.add a b) c = PosRat.add a (PosRat.add b c) := SemiringStr.add_assoc a b c
private theorem PosRat.mul_comm_eq (a b : PosRat) : PosRat.mul a b = PosRat.mul b a :=
  PosRat.mkNorm_eq_of_cross _ _ (by simp [Nat.mul_comm])
private theorem PosRat.mul_assoc_eq (a b c : PosRat) :
    PosRat.mul (PosRat.mul a b) c = PosRat.mul a (PosRat.mul b c) := SemiringStr.mul_assoc a b c
private theorem PosRat.left_distrib_eq (a b c : PosRat) :
    PosRat.mul a (PosRat.add b c) = PosRat.add (PosRat.mul a b) (PosRat.mul a c) :=
  SemiringStr.left_distrib a b c
private theorem PosRat.right_distrib_eq (a b c : PosRat) :
    PosRat.mul (PosRat.add a b) c = PosRat.add (PosRat.mul a c) (PosRat.mul b c) :=
  SemiringStr.right_distrib a b c

private theorem QPlusInfty.mul_comm (a b : QPlusInfty) : QPlusInfty.mul a b = QPlusInfty.mul b a := by
  cases a <;> cases b <;> simp [QPlusInfty.mul]
  exact PosRat.mul_comm_eq _ _

private theorem QPlusInfty.left_distrib_aux (a b c : QPlusInfty) :
    QPlusInfty.mul a (QPlusInfty.add b c) = QPlusInfty.add (QPlusInfty.mul a b) (QPlusInfty.mul a c) := by
  cases a with
  | infty =>
    cases b with
    | infty =>
      cases c with
      | infty => simp [QPlusInfty.add, QPlusInfty.mul]
      | finite z => by_cases hz : z = PosRat.zero <;> simp [QPlusInfty.add, QPlusInfty.mul, hz]
    | finite y =>
      cases c with
      | infty => by_cases hy : y = PosRat.zero <;> simp [QPlusInfty.add, QPlusInfty.mul, hy]
      | finite z =>
        by_cases hy : y = PosRat.zero <;> by_cases hz : z = PosRat.zero <;>
          simp [QPlusInfty.add, QPlusInfty.mul, hy, hz, PosRat.add_eq_zero_iff]
        exact (PosRat.zero_add_eq PosRat.zero).symm
  | finite x =>
    by_cases hx : x = PosRat.zero
    . subst hx
      cases b <;> cases c <;> simp [QPlusInfty.add, QPlusInfty.mul, PosRat.zero_mul_eq, PosRat.zero_add_eq]
    . cases b <;> cases c <;> simp [QPlusInfty.add, QPlusInfty.mul, hx]
      exact PosRat.left_distrib_eq _ _ _

/-- Exact semiring instance on `QPlusInfty`. -/
instance : SemiringStr QPlusInfty where
  zero := .finite PosRat.zero
  one := .finite PosRat.one
  add := QPlusInfty.add
  mul := QPlusInfty.mul
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [QPlusInfty.add]; exact PosRat.add_assoc_eq _ _ _
  zero_add a := by cases a <;> simp [QPlusInfty.add]; exact PosRat.zero_add_eq _
  add_zero a := by cases a <;> simp [QPlusInfty.add]; exact PosRat.add_zero_eq _
  add_comm a b := by cases a <;> cases b <;> simp [QPlusInfty.add]; exact PosRat.add_comm_eq _ _
  mul_assoc a b c := by
    cases a with
    | infty =>
      cases b with
      | infty =>
        cases c with
        | infty => simp [QPlusInfty.mul]
        | finite z => by_cases hz : z = PosRat.zero <;> simp [QPlusInfty.mul, hz]
      | finite y =>
        by_cases hy : y = PosRat.zero
        . subst hy
          cases c <;> simp [QPlusInfty.mul, PosRat.zero_mul_eq]
        . cases c with
          | infty => simp [QPlusInfty.mul, hy]
          | finite z => by_cases hz : z = PosRat.zero <;> simp [QPlusInfty.mul, hy, hz, PosRat.mul_eq_zero_iff]
    | finite x =>
      by_cases hx : x = PosRat.zero
      . subst hx
        cases b with
        | infty =>
          cases c with
          | infty => simp [QPlusInfty.mul]
          | finite z => by_cases hz : z = PosRat.zero <;> simp [QPlusInfty.mul, hz, PosRat.zero_mul_eq]
        | finite y =>
          cases c with
          | infty => by_cases hy : y = PosRat.zero <;> simp [QPlusInfty.mul, hy, PosRat.zero_mul_eq]
          | finite z => simp [QPlusInfty.mul, PosRat.zero_mul_eq]
      . cases b with
        | infty =>
          cases c with
          | infty => simp [QPlusInfty.mul, hx]
          | finite z =>
            by_cases hz : z = PosRat.zero
            . subst hz; simp [QPlusInfty.mul, hx, PosRat.mul_zero_eq]
            . simp [QPlusInfty.mul, hx, hz]
        | finite y =>
          cases c with
          | infty =>
            by_cases hy : y = PosRat.zero
            . subst hy; simp [QPlusInfty.mul, PosRat.mul_zero_eq]
            . simp [QPlusInfty.mul, hx, hy, PosRat.mul_eq_zero_iff]
          | finite z => simp [QPlusInfty.mul]; exact PosRat.mul_assoc_eq _ _ _
  one_mul a := by
    cases a with
    | infty => simp [QPlusInfty.mul]; intro h; cases h
    | finite x => exact congrArg QPlusInfty.finite (PosRat.one_mul_eq x)
  mul_one a := by
    cases a with
    | infty => simp [QPlusInfty.mul]; intro h; cases h
    | finite x => exact congrArg QPlusInfty.finite (PosRat.mul_one_eq x)
  zero_mul a := by cases a <;> simp [QPlusInfty.mul]; exact PosRat.zero_mul_eq _
  mul_zero a := by cases a <;> simp [QPlusInfty.mul]; exact PosRat.mul_zero_eq _
  left_distrib := QPlusInfty.left_distrib_aux
  right_distrib a b c := by
    rw [QPlusInfty.mul_comm (QPlusInfty.add a b) c, QPlusInfty.mul_comm a c, QPlusInfty.mul_comm b c]
    exact QPlusInfty.left_distrib_aux c a b

private def qPlusOrder : LUBOrder QPlusInfty where
  le := QPlusInfty.le
  le_refl a := by cases a <;> simp [QPlusInfty.le, PosRat.le_refl]
  le_trans {a b c} h1 h2 := by
    cases a <;> cases b <;> cases c <;> simp only [QPlusInfty.le] at h1 h2 <;> simp only [QPlusInfty.le]
    exact PosRat.le_trans h1 h2
  le_antisymm {a b} h1 h2 := by
    cases a <;> cases b <;> simp only [QPlusInfty.le] at h1 h2 <;>
      first | exact congrArg QPlusInfty.finite (PosRat.le_antisymm h1 h2) |
        exact False.elim h1 | exact False.elim h2 | rfl
  zero_le a := by change QPlusInfty.le (.finite PosRat.zero) a; cases a <;> simp [QPlusInfty.le, PosRat.zero_le]
  add_le_add {a1 a2 b1 b2} ha hb := by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp only [QPlusInfty.le] at ha hb <;> simp only [QPlusInfty.le] <;>
      first | exact False.elim ha | exact False.elim hb | exact True.intro | exact PosRat.add_le_add ha hb

private theorem bern_nat (a b k : Nat) : (a + k * b) * a ^ k <= a * (a + b) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have hstep : (a + (k + 1) * b) * a <= (a + k * b) * (a + b) := by
      have hba : b * a = a * b := Nat.mul_comm b a
      rw [Nat.add_mul, Nat.succ_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, hba]
      omega
    calc (a + (k + 1) * b) * (a ^ k * a)
        = ((a + (k + 1) * b) * a) * a ^ k := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ <= ((a + k * b) * (a + b)) * a ^ k := Nat.mul_le_mul_right _ hstep
      _ = ((a + k * b) * a ^ k) * (a + b) := by simp only [Nat.mul_assoc, Nat.mul_comm]
      _ <= (a * (a + b) ^ k) * (a + b) := Nat.mul_le_mul_right _ ih
      _ = a * ((a + b) ^ k * (a + b)) := Nat.mul_assoc _ _ _

private theorem qPlus_geom_bern (p d M : Nat) (hp : 0 < p) (hpd : p < d) :
    Exists fun N : Nat => M * p ^ N < d ^ N := by
  let b := d - p
  have hd : p + b = d := Nat.add_sub_of_le (Nat.le_of_lt hpd)
  have hb : 0 < b := by omega
  let N := p * M + 1
  have hbern := bern_nat p b N
  rw [hd] at hbern
  have hmul : p * M < p + N * b := by
    have h1 : p * M + 1 <= N * b := Nat.le_mul_of_pos_right N hb
    omega
  have hpN : 0 < p ^ N := Nat.pow_pos hp
  have hlt : p * (M * p ^ N) < p * d ^ N := by
    calc p * (M * p ^ N) = (p * M) * p ^ N := (Nat.mul_assoc _ _ _).symm
      _ < (p + N * b) * p ^ N := Nat.mul_lt_mul_of_pos_right hmul hpN
      _ <= p * d ^ N := hbern
  exact Exists.intro N (Nat.lt_of_mul_lt_mul_left hlt)

private def ratGeomSum (q : PosRat) : Nat -> PosRat
  | 0 => PosRat.zero
  | n + 1 => PosRat.add (ratGeomSum q n) (powK q n)

private theorem finPrefixSum_qPlus_geom (q : PosRat) (N : Nat) :
    finPrefixSum (fun n => some (powK (QPlusInfty.finite q) n)) N = QPlusInfty.finite (ratGeomSum q N) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    have hpow : powK (QPlusInfty.finite q) k = QPlusInfty.finite (powK q k) := by
      clear ih; induction k with
      | zero => rfl
      | succ m ihm => simp only [powK]; rw [ihm]; rfl
    simp only [finPrefixSum, ratGeomSum, Option.getD_some, ih, hpow]; rfl

private theorem ratPow_eq_mkNorm (q : PosRat) (n : Nat) :
    powK q n = PosRat.mkNorm (q.num ^ n) (q.den ^ n) (Nat.pow_pos q.den_pos) := by
  induction n with
  | zero =>
    exact PosRat.eq_of_cross (by
      have hc := PosRat.mkNorm_cross 1 1 (Nat.zero_lt_succ 0)
      dsimp only [powK, SemiringStr.one, PosRat.one]; exact hc.symm)
  | succ k ih =>
    simp only [powK, ih, Nat.pow_succ]
    have hq_mul : PosRat.mul q (PosRat.mkNorm (q.num ^ k) (q.den ^ k) (Nat.pow_pos q.den_pos)) =
        PosRat.mul (PosRat.mkNorm q.num q.den q.den_pos)
          (PosRat.mkNorm (q.num ^ k) (q.den ^ k) (Nat.pow_pos q.den_pos)) :=
      congrArg (fun x => PosRat.mul x _) (PosRat.mkNorm_self q).symm
    change PosRat.mul q (PosRat.mkNorm (q.num ^ k) (q.den ^ k) _) =
      PosRat.mkNorm (q.num ^ k * q.num) (q.den ^ k * q.den) _
    rw [hq_mul, PosRat.mul_mkNorm]
    exact PosRat.mkNorm_eq_of_cross _ _ (by simp only [Nat.mul_comm])

private theorem ratGeomSum_rem (q g : PosRat)
    (hg : PosRat.add PosRat.one (PosRat.mul q g) = g) (N : Nat) :
    PosRat.add (ratGeomSum q N) (PosRat.mul (powK q N) g) = g := by
  induction N with
  | zero =>
    simp only [ratGeomSum, powK, PosRat.zero_add_eq]
    exact PosRat.one_mul_eq g
  | succ k ih =>
    have hstep : PosRat.add (powK q k) (PosRat.mul (powK q (k + 1)) g) = PosRat.mul (powK q k) g := by
      have hassoc : PosRat.mul (powK q (k + 1)) g = PosRat.mul (powK q k) (PosRat.mul q g) := by
        change PosRat.mul (PosRat.mul q (powK q k)) g = PosRat.mul (powK q k) (PosRat.mul q g)
        rw [PosRat.mul_comm_eq q (powK q k), PosRat.mul_assoc_eq]
      rw [hassoc]
      have h1 : powK q k = PosRat.mul (powK q k) PosRat.one := (PosRat.mul_one_eq _).symm
      have hpow_mul : PosRat.add (PosRat.mul (powK q k) PosRat.one) (PosRat.mul (powK q k) (PosRat.mul q g)) =
          PosRat.mul (powK q k) (PosRat.add PosRat.one (PosRat.mul q g)) := (PosRat.left_distrib_eq _ _ _).symm
      calc PosRat.add (powK q k) (PosRat.mul (powK q k) (PosRat.mul q g))
          = PosRat.add (PosRat.mul (powK q k) PosRat.one) (PosRat.mul (powK q k) (PosRat.mul q g)) := by rw [<- h1]
        _ = PosRat.mul (powK q k) (PosRat.add PosRat.one (PosRat.mul q g)) := hpow_mul
        _ = PosRat.mul (powK q k) g := congrArg (PosRat.mul (powK q k)) hg
    calc PosRat.add (PosRat.add (ratGeomSum q k) (powK q k)) (PosRat.mul (powK q (k + 1)) g)
        = PosRat.add (ratGeomSum q k) (PosRat.add (powK q k) (PosRat.mul (powK q (k + 1)) g)) :=
          PosRat.add_assoc_eq _ _ _
      _ = PosRat.add (ratGeomSum q k) (PosRat.mul (powK q k) g) := by rw [hstep]
      _ = g := ih

private theorem qPlus_geom_lub (a : QPlusInfty) :
    Exists fun s => IsLUB qPlusOrder (fun n => some (powK a n)) s := by
  cases a with
  | infty =>
    refine Exists.intro .infty (And.intro (fun N => by
        cases finPrefixSum (fun n => some (powK QPlusInfty.infty n)) N <;> trivial) (fun B hBN => ?_))
    cases B with
    | infty => trivial
    | finite b =>
      have h2 := hBN 2
      have h10 : Not (PosRat.one = PosRat.zero) := by decide
      have h1 : powK QPlusInfty.infty 1 = .infty := by
        simp [powK, SemiringStr.mul, SemiringStr.one, QPlusInfty.mul, h10]
      simp only [finPrefixSum, Option.getD_some, h1] at h2
      cases h2
  | finite q =>
    by_cases hq0 : q.num = 0
    . have hqe : q = PosRat.zero := (PosRat.eq_zero_iff q).mpr hq0
      subst hqe
      refine Exists.intro (.finite PosRat.one) (And.intro (fun N => ?_) (fun B hBN => ?_))
      . rw [finPrefixSum_qPlus_geom]
        cases N with
        | zero => exact PosRat.zero_le _
        | succ k =>
          have heq : ratGeomSum PosRat.zero (k + 1) = PosRat.one := by
            induction k with
            | zero => simp only [ratGeomSum, powK]; exact PosRat.zero_add_eq _
            | succ m ihm =>
              have hzm : powK PosRat.zero (m + 1) = PosRat.zero := PosRat.zero_mul_eq _
              change PosRat.add (ratGeomSum PosRat.zero (m + 1)) (powK PosRat.zero (m + 1)) = PosRat.one
              rw [ihm, hzm, PosRat.add_zero_eq]
          rw [heq]; exact PosRat.le_refl _
      . have h1 := hBN 1
        rw [finPrefixSum_qPlus_geom] at h1
        have hr1 : ratGeomSum PosRat.zero 1 = PosRat.one := by
          simp only [ratGeomSum, powK]; exact PosRat.zero_add_eq _
        rw [hr1] at h1; exact h1
    . have hqp : 0 < q.num := Nat.pos_of_ne_zero hq0
      by_cases hlt : q.num < q.den
      . let g := PosRat.mkNorm q.den (q.den - q.num) (by omega)
        have hg : PosRat.add PosRat.one (PosRat.mul q g) = g := by
          have ho : PosRat.one = PosRat.mkNorm 1 1 (Nat.zero_lt_succ 0) := PosRat.eq_of_cross (by
            have hc := PosRat.mkNorm_cross 1 1 (Nat.zero_lt_succ 0)
            dsimp only [PosRat.one] at *; exact hc.symm)
          have hqg : PosRat.mul q g =
              PosRat.mkNorm (q.num * q.den) (q.den * (q.den - q.num)) (Nat.mul_pos q.den_pos (by omega)) := by
            have hqm : PosRat.mul q g = PosRat.mul (PosRat.mkNorm q.num q.den q.den_pos) g :=
              congrArg (fun x => PosRat.mul x g) (PosRat.mkNorm_self q).symm
            dsimp only [g] at hqm
            dsimp only [g]
            rw [hqm, PosRat.mul_mkNorm]
          rw [ho, hqg, PosRat.add_mkNorm]
          apply PosRat.mkNorm_eq_of_cross
          have hsub : q.den - q.num + q.num = q.den := Nat.sub_add_cancel (Nat.le_of_lt hlt)
          calc (1 * (q.den * (q.den - q.num)) + q.num * q.den * 1) * (q.den - q.num)
              = (q.den * (q.den - q.num) + q.den * q.num) * (q.den - q.num) := by
                rw [Nat.one_mul, Nat.mul_one, Nat.mul_comm q.num q.den]
            _ = (q.den * (q.den - q.num + q.num)) * (q.den - q.num) := by rw [<- Nat.mul_add]
            _ = q.den * (1 * (q.den * (q.den - q.num))) := by
                rw [hsub, Nat.one_mul, Nat.mul_assoc]
        refine Exists.intro (.finite g) (And.intro (fun N => ?_) (fun B hBN => ?_))
        . rw [finPrefixSum_qPlus_geom]
          have hrem := ratGeomSum_rem q g hg N
          have hle := PosRat.add_le_add (PosRat.le_refl (ratGeomSum q N)) (PosRat.zero_le (PosRat.mul (powK q N) g))
          rw [PosRat.add_zero_eq] at hle
          exact PosRat.le_trans hle (by rw [hrem]; exact PosRat.le_refl _)
        . cases B with
          | infty => trivial
          | finite b =>
            refine Classical.byContradiction (fun hno => ?_)
            change Not (PosRat.le g b) at hno
            let eps := PosRat.sub g b
            have heq_g : PosRat.add b eps = g := PosRat.add_sub_of_lt hno
            have heps_pos : 0 < eps.num := by
              refine Classical.byContradiction (fun he0 => ?_)
              have he0' : eps.num = 0 := by omega
              have hez : eps = PosRat.zero := (PosRat.eq_zero_iff eps).mpr he0'
              rw [hez, PosRat.add_zero_eq] at heq_g
              rw [heq_g] at hno; exact hno (PosRat.le_refl g)
            match qPlus_geom_bern q.num q.den (g.num * eps.den + 1) hqp hlt with
            | Exists.intro N hbern =>
              have htail : Not (PosRat.le eps (PosRat.mul (powK q N) g)) := by
                have hpg : PosRat.mul (powK q N) g =
                    PosRat.mkNorm (q.num ^ N * g.num) (q.den ^ N * g.den)
                      (Nat.mul_pos (Nat.pow_pos q.den_pos) g.den_pos) := by
                  have h1 : PosRat.mul (powK q N) g =
                      PosRat.mul (PosRat.mkNorm (q.num ^ N) (q.den ^ N) (Nat.pow_pos q.den_pos))
                        (PosRat.mkNorm g.num g.den g.den_pos) := by
                    rw [ratPow_eq_mkNorm q N]
                    exact congrArg (fun x => PosRat.mul _ x) (PosRat.mkNorm_self g).symm
                  rw [h1, PosRat.mul_mkNorm]
                have heps_eq : eps = PosRat.mkNorm eps.num eps.den eps.den_pos := (PosRat.mkNorm_self eps).symm
                rw [hpg]
                intro hle
                have hle' : PosRat.le (PosRat.mkNorm eps.num eps.den eps.den_pos)
                    (PosRat.mkNorm (q.num ^ N * g.num) (q.den ^ N * g.den)
                      (Nat.mul_pos (Nat.pow_pos q.den_pos) g.den_pos)) := by
                  rw [<- heps_eq]; exact hle
                rw [PosRat.mkNorm_le_iff] at hle'
                have h1 : (g.num * eps.den) * q.num ^ N < (g.num * eps.den + 1) * q.num ^ N :=
                  Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos hqp)
                have h2 : 1 <= eps.num * g.den := Nat.mul_pos heps_pos g.den_pos
                have h3 : q.den ^ N <= eps.num * (q.den ^ N * g.den) := by
                  calc q.den ^ N = 1 * q.den ^ N := (Nat.one_mul _).symm
                    _ <= (eps.num * g.den) * q.den ^ N := Nat.mul_le_mul_right _ h2
                    _ = eps.num * (q.den ^ N * g.den) := by simp only [Nat.mul_assoc, Nat.mul_comm]
                have hlt1 : (q.num ^ N * g.num) * eps.den < eps.num * (q.den ^ N * g.den) := by
                  calc (q.num ^ N * g.num) * eps.den = (g.num * eps.den) * q.num ^ N := by
                        simp only [Nat.mul_assoc, Nat.mul_comm]
                    _ < (g.num * eps.den + 1) * q.num ^ N := h1
                    _ < q.den ^ N := hbern
                    _ <= eps.num * (q.den ^ N * g.den) := h3
                omega
              have hB := hBN N
              rw [finPrefixSum_qPlus_geom] at hB
              have hnot := PosRat.lt_of_add_le_add_left hB htail
              rw [heq_g, ratGeomSum_rem q g hg N] at hnot
              exact hnot (PosRat.le_refl g)
      . have h1q : PosRat.le PosRat.one q := by simp [PosRat.le, PosRat.one]; omega
        have hpow1 : forall n : Nat, PosRat.le PosRat.one (powK q n) := by
          intro n; induction n with
          | zero => exact PosRat.le_refl _
          | succ k ih =>
            have hstep := PosRat.mul_le_mul_left q ih
            have hq1 : PosRat.mul q PosRat.one = q := PosRat.mul_one_eq q
            change PosRat.le (PosRat.mul q PosRat.one) (powK q (k + 1)) at hstep
            rw [hq1] at hstep
            exact PosRat.le_trans h1q hstep
        have hsumN : forall N : Nat, PosRat.le (PosRat.ofNat N) (ratGeomSum q N) := by
          intro N; induction N with
          | zero => exact PosRat.zero_le _
          | succ k ih =>
            have hof : PosRat.add (PosRat.ofNat k) PosRat.one = PosRat.ofNat (k + 1) := by
              apply PosRat.eq_of_cross
              have hc := PosRat.mkNorm_cross (k * 1 + 1 * 1) (1 * 1) (Nat.zero_lt_succ 0)
              simpa [PosRat.add, PosRat.ofNat, PosRat.one] using hc
            rw [<- hof]
            exact PosRat.add_le_add ih (hpow1 k)
        refine Exists.intro .infty (And.intro (fun N => by
            cases finPrefixSum (fun n => some (powK (QPlusInfty.finite q) n)) N <;> trivial) (fun B hBN => ?_))
        cases B with
        | infty => trivial
        | finite b =>
          have hB := hBN (b.num + 1)
          rw [finPrefixSum_qPlus_geom] at hB
          have hb_le : PosRat.le b (PosRat.ofNat b.num) := by
            simp only [PosRat.le, PosRat.ofNat, Nat.mul_one]
            exact Nat.le_mul_of_pos_right b.num b.den_pos
          have hfin := PosRat.le_trans (hsumN (b.num + 1)) (PosRat.le_trans hB hb_le)
          simp only [PosRat.le, PosRat.ofNat, Nat.mul_one] at hfin
          omega

private theorem qPlus_mul_le_left (c : QPlusInfty) {x y : QPlusInfty} (h : QPlusInfty.le x y) :
    QPlusInfty.le (QPlusInfty.mul c x) (QPlusInfty.mul c y) := by
  cases c with
  | infty =>
    cases x with
    | infty => cases y with | infty => trivial | finite _ => exact False.elim h
    | finite p =>
      cases y with
      | infty => by_cases hp : p = PosRat.zero <;> simp [QPlusInfty.mul, QPlusInfty.le, hp]
      | finite q =>
        by_cases hp : p = PosRat.zero <;> by_cases hq : q = PosRat.zero
        . subst hp; subst hq; simp [QPlusInfty.mul, QPlusInfty.le, PosRat.le_refl]
        . subst hp; simp [QPlusInfty.mul, QPlusInfty.le, hq]
        . subst hq; simp only [QPlusInfty.le] at h
          exact False.elim (hp (PosRat.le_antisymm h (PosRat.zero_le _)))
        . simp [QPlusInfty.mul, QPlusInfty.le, hp, hq]
  | finite b =>
    cases x with
    | infty =>
      cases y with
      | infty =>
        dsimp only [QPlusInfty.mul]
        by_cases hb : b = PosRat.zero <;> simp [hb, QPlusInfty.le, PosRat.le_refl]
      | finite _ => exact False.elim h
    | finite p =>
      cases y with
      | infty =>
        by_cases hb : b = PosRat.zero
        . subst hb; simp [QPlusInfty.mul, QPlusInfty.le, PosRat.zero_mul_eq, PosRat.le_refl]
        . simp [QPlusInfty.mul, QPlusInfty.le, hb]
      | finite q => exact PosRat.mul_le_mul_left b h

private theorem qPlus_mul_le_iff (b : PosRat) (hb : 0 < b.num) (x : QPlusInfty) (q : PosRat) :
    QPlusInfty.le (QPlusInfty.mul (.finite b) x) (.finite q) <->
      QPlusInfty.le x (.finite (PosRat.mul (PosRat.inv b hb) q)) := by
  have hb0 : Not (b = PosRat.zero) := fun h => by rw [(PosRat.eq_zero_iff b).mp h] at hb; omega
  have hinv : PosRat.mul (PosRat.inv b hb) b = PosRat.one := by
    rw [PosRat.mul_comm_eq]; exact PosRat.mul_inv b hb
  cases x with
  | infty => simp [QPlusInfty.mul, QPlusInfty.le, hb0]
  | finite p =>
    dsimp only [QPlusInfty.mul, QPlusInfty.le]
    constructor
    . intro hle
      have h1 := PosRat.mul_le_mul_left (PosRat.inv b hb) hle
      rw [<- PosRat.mul_assoc_eq, hinv, PosRat.one_mul_eq] at h1
      exact h1
    . intro hle
      have h1 := PosRat.mul_le_mul_left b hle
      rw [<- PosRat.mul_assoc_eq, PosRat.mul_inv b hb, PosRat.one_mul_eq] at h1
      exact h1

private theorem qPlus_mul_left_lub (f : Nat -> Option QPlusInfty) (s beta : QPlusInfty)
    (h : IsLUB qPlusOrder f s) :
    IsLUB qPlusOrder (fun n => (f n).map (SemiringStr.mul beta)) (QPlusInfty.mul beta s) := by
  have hmulN : forall N, finPrefixSum (fun n => (f n).map (SemiringStr.mul beta)) N =
      QPlusInfty.mul beta (finPrefixSum f N) := fun N => finPrefixSum_map_mul_left f beta N
  cases beta with
  | finite b =>
    by_cases hb0 : b.num = 0
    . have hb : b = PosRat.zero := (PosRat.eq_zero_iff b).mpr hb0
      subst hb
      have h0 : QPlusInfty.mul (.finite PosRat.zero) s = .finite PosRat.zero := by
        cases s with
        | infty => simp [QPlusInfty.mul]
        | finite x => exact congrArg QPlusInfty.finite (PosRat.zero_mul_eq x)
      rw [h0]
      refine And.intro (fun N => ?_) (fun B _ => qPlusOrder.zero_le B)
      rw [hmulN N]
      cases finPrefixSum f N with
      | infty => simp only [QPlusInfty.mul, ite_true]; exact PosRat.le_refl _
      | finite x =>
        change PosRat.le (PosRat.mul PosRat.zero x) PosRat.zero
        rw [PosRat.zero_mul_eq]; exact PosRat.le_refl _
    . have hb : 0 < b.num := Nat.pos_of_ne_zero hb0
      refine And.intro (fun N => ?_) (fun B hBN => ?_)
      . rw [hmulN N]; exact qPlus_mul_le_left (.finite b) (h.1 N)
      . cases B with
        | infty => cases QPlusInfty.mul (.finite b) s <;> trivial
        | finite q =>
          exact (qPlus_mul_le_iff b hb s q).mpr (h.2 (.finite (PosRat.mul (PosRat.inv b hb) q))
            (fun N => (qPlus_mul_le_iff b hb (finPrefixSum f N) q).mp (by rw [<- hmulN N]; exact hBN N)))
  | infty =>
    by_cases hz : forall N, finPrefixSum f N = .finite PosRat.zero
    . have hs0 : s = .finite PosRat.zero :=
        qPlusOrder.le_antisymm (h.2 (.finite PosRat.zero) (fun N => by rw [hz N]; exact PosRat.le_refl _))
          (qPlusOrder.zero_le s)
      subst hs0
      simp only [QPlusInfty.mul, ite_true]
      refine And.intro (fun N => ?_) (fun B _ => qPlusOrder.zero_le B)
      rw [hmulN N, hz N]; simp only [QPlusInfty.mul, ite_true]; exact PosRat.le_refl _
    . have hex : Exists fun N => Not (finPrefixSum f N = .finite PosRat.zero) :=
        Classical.byContradiction (fun hno => hz (fun N =>
          Classical.byContradiction (fun h' => hno (Exists.intro N h'))))
      match hex with
      | Exists.intro N0 hN0 =>
        have hs0 : Not (s = .finite PosRat.zero) := fun hs => by
          have h1 := h.1 N0; rw [hs] at h1
          cases hfn : finPrefixSum f N0 with
          | infty => rw [hfn] at h1; cases h1
          | finite p =>
            rw [hfn] at h1
            exact hN0 (by rw [hfn]; exact congrArg QPlusInfty.finite (PosRat.le_antisymm h1 (PosRat.zero_le _)))
        have hms : QPlusInfty.mul QPlusInfty.infty s = .infty := by
          cases s with
          | infty => rfl
          | finite p =>
            simp only [QPlusInfty.mul]
            by_cases hp : p = PosRat.zero
            . exact False.elim (hs0 (congrArg QPlusInfty.finite hp))
            . simp [hp]
        rw [hms]
        refine And.intro (fun N => by
            cases finPrefixSum (fun n => (f n).map (SemiringStr.mul QPlusInfty.infty)) N <;> trivial)
          (fun B hBN => ?_)
        cases B with
        | infty => trivial
        | finite q =>
          have hinf : finPrefixSum (fun n => (f n).map (SemiringStr.mul QPlusInfty.infty)) N0 = .infty := by
            rw [hmulN N0]
            cases hfn : finPrefixSum f N0 with
            | infty => rfl
            | finite p =>
              simp only [QPlusInfty.mul]
              by_cases hp : p = PosRat.zero
              . exact False.elim (hN0 (by rw [hfn, hp]))
              . simp [hp]
          have h1 := hBN N0; rw [hinf] at h1; cases h1

private def qPlusExtract : QPlusInfty -> PosRat
  | .finite p => p
  | .infty => PosRat.zero

private theorem finPrefixSum_last_le {K : Type} [SemiringStr K] (O : LUBOrder K)
    (g : Nat -> Option K) (j : Nat) : O.le ((g j).getD SemiringStr.zero) (finPrefixSum g (j + 1)) := by
  have h0 := O.add_le_add (O.zero_le (finPrefixSum g j)) (O.le_refl ((g j).getD SemiringStr.zero))
  rw [SemiringStr.zero_add] at h0; exact h0

private theorem qPlus_finPrefixSum_eq_finite (g : Nat -> Option QPlusInfty) (N : Nat) (b : PosRat)
    (h : QPlusInfty.le (finPrefixSum g N) (.finite b)) :
    finPrefixSum g N = .finite (finPrefixSum (fun n => (g n).map qPlusExtract) N) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    have hk := qPlusOrder.le_trans (lub_finPrefixSum_mono qPlusOrder g (Nat.le_succ k)) h
    have ihk := ih hk
    change QPlusInfty.add (finPrefixSum g k) ((g k).getD (.finite PosRat.zero)) =
      .finite (PosRat.add (finPrefixSum (fun n => (g n).map qPlusExtract) k)
        (((g k).map qPlusExtract).getD PosRat.zero))
    cases hgk : g k with
    | none => simp only [ihk]; rfl
    | some v =>
      cases v with
      | finite p => simp only [ihk]; rfl
      | infty =>
        dsimp only [finPrefixSum] at h
        rw [hgk, Option.getD_some] at h
        have hinf : QPlusInfty.add (finPrefixSum g k) .infty = .infty := by
          cases finPrefixSum g k <;> rfl
        change QPlusInfty.le (QPlusInfty.add (finPrefixSum g k) .infty) (.finite b) at h
        rw [hinf] at h; cases h

private theorem posRat_finPrefixSum_mono (g : Nat -> Option PosRat) {M N : Nat} (h : M <= N) :
    PosRat.le (finPrefixSum g M) (finPrefixSum g N) := by
  have hstep : forall k, PosRat.le (finPrefixSum g k) (finPrefixSum g (k + 1)) := fun k => by
    have h1 := PosRat.add_le_add (PosRat.le_refl (finPrefixSum g k)) (PosRat.zero_le ((g k).getD PosRat.zero))
    change PosRat.le (finPrefixSum g k) (PosRat.add (finPrefixSum g k) ((g k).getD PosRat.zero))
    exact PosRat.le_trans (by rw [PosRat.add_zero_eq]; exact PosRat.le_refl _) h1
  induction h with
  | refl => exact PosRat.le_refl _
  | step _ ih => exact PosRat.le_trans ih (hstep _)

private theorem posRat_finPrefixSum_le_of_le (g1 g2 : Nat -> Option PosRat) (N : Nat)
    (h : forall i, i < N -> PosRat.le ((g1 i).getD PosRat.zero) ((g2 i).getD PosRat.zero)) :
    PosRat.le (finPrefixSum g1 N) (finPrefixSum g2 N) := by
  induction N with
  | zero => exact PosRat.le_refl _
  | succ k ih => exact PosRat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private theorem qPlus_finPrefixSum_rows (blocks : Nat -> Nat -> Option QPlusInfty)
    (b : PosRat) (hblk_le : forall j N, QPlusInfty.le (finPrefixSum (blocks j) N) (.finite b))
    (N M : Nat) :
    finPrefixSum (fun j => some (finPrefixSum (blocks j) N)) M =
      .finite (finPrefixSum (fun j => some (finPrefixSum (fun n => (blocks j n).map qPlusExtract) N)) M) := by
  induction M with
  | zero => rfl
  | succ m ihm =>
    simp only [finPrefixSum, Option.getD_some]
    rw [ihm, qPlus_finPrefixSum_eq_finite (blocks m) N b (hblk_le m N)]
    rfl

private theorem qPlus_partition_ub (f : Nat -> Option QPlusInfty)
    (blocks : Nat -> Nat -> Option QPlusInfty) (activeJ : Nat -> Prop) (r : Nat -> Option QPlusInfty)
    (hpart : PartitionOf f blocks activeJ)
    (hr_act : forall j, activeJ j -> Exists fun rj => r j = some rj /\ IsLUB qPlusOrder (blocks j) rj)
    (hr_none : forall j, Not (activeJ j) -> r j = none) (B : QPlusInfty)
    (hf : forall N, QPlusInfty.le (finPrefixSum f N) B) (M : Nat) :
    QPlusInfty.le (finPrefixSum r M) B := by
  classical
  cases B with
  | infty => cases finPrefixSum r M <;> trivial
  | finite b =>
    refine Classical.byContradiction (fun hno => ?_)
    have hblk_le : forall j N, QPlusInfty.le (finPrefixSum (blocks j) N) (.finite b) := fun j N =>
      qPlusOrder.le_trans (finPrefixSum_last_le qPlusOrder (fun i => some (finPrefixSum (blocks i) N)) j)
        (qPlusOrder.le_trans (lub_partition_row_bound qPlusOrder hpart (j + 1) N) (hf N))
    have hr_le : forall j, QPlusInfty.le ((r j).getD (.finite PosRat.zero)) (.finite b) := fun j => by
      by_cases hj : activeJ j
      . match hr_act j hj with
        | Exists.intro rj (And.intro hrm hsum) =>
          rw [hrm, Option.getD_some]; exact hsum.2 (.finite b) (hblk_le j)
      . rw [hr_none j hj, Option.getD_none]; exact PosRat.zero_le _
    have hr_fin : forall m, finPrefixSum r m = .finite (finPrefixSum (fun j => (r j).map qPlusExtract) m) := fun m => by
      induction m with
      | zero => rfl
      | succ k ih =>
        have hle := hr_le k
        change QPlusInfty.add (finPrefixSum r k) ((r k).getD (.finite PosRat.zero)) =
          .finite (PosRat.add (finPrefixSum (fun j => (r j).map qPlusExtract) k)
            (((r k).map qPlusExtract).getD PosRat.zero))
        cases hrk : r k with
        | none => simp only [ih]; rfl
        | some v =>
          cases v with
          | finite p => simp only [ih]; rfl
          | infty => rw [hrk, Option.getD_some] at hle; cases hle
    let sr := finPrefixSum (fun j => (r j).map qPlusExtract) M
    have hlt : Not (PosRat.le sr b) := by
      intro hle; apply hno; rw [hr_fin M]; exact hle
    let delta := PosRat.sub sr b
    have heqS : PosRat.add b delta = sr := PosRat.add_sub_of_lt hlt
    have hdelta_pos : 0 < delta.num := Classical.byContradiction (fun h0 => by
      have hd0 : delta.num = 0 := by omega
      have hdz : delta = PosRat.zero := (PosRat.eq_zero_iff delta).mpr hd0
      rw [hdz, PosRat.add_zero_eq] at heqS; rw [<- heqS] at hlt; exact hlt (PosRat.le_refl b))
    let eps := delta.divNat M
    have heps_ne : Not (PosRat.le eps PosRat.zero) := by
      dsimp only [eps, PosRat.divNat]
      have hz0 : PosRat.zero = PosRat.mkNorm 0 1 (Nat.zero_lt_succ 0) := PosRat.eq_of_cross (by
        have hc := PosRat.mkNorm_cross 0 1 (Nat.zero_lt_succ 0)
        dsimp only [PosRat.zero] at *; exact hc.symm)
      intro hle
      have hle' : PosRat.le (PosRat.mkNorm delta.num (delta.den * (M + 1))
          (Nat.mul_pos delta.den_pos (Nat.succ_pos M))) (PosRat.mkNorm 0 1 (Nat.zero_lt_succ 0)) := by
        rw [<- hz0]; exact hle
      rw [PosRat.mkNorm_le_iff] at hle'
      simp at hle'; omega
    have hrow : forall j : Nat, Exists fun Nj : Nat =>
        PosRat.le (((r j).map qPlusExtract).getD PosRat.zero)
          (PosRat.add (finPrefixSum (fun n => (blocks j n).map qPlusExtract) Nj) eps) := by
      intro j
      by_cases hj : activeJ j
      . match hr_act j hj with
        | Exists.intro rj (And.intro hrm hsum) =>
          have hrj_le : QPlusInfty.le rj (.finite b) := by
            have := hr_le j; rw [hrm, Option.getD_some] at this; exact this
          cases rj with
          | infty => cases hrj_le
          | finite qj =>
            rw [hrm]; simp only [Option.map_some, qPlusExtract, Option.getD_some]
            by_cases hqe : PosRat.le qj eps
            . exact Exists.intro 0 (by
                change PosRat.le qj (PosRat.add PosRat.zero eps)
                rw [PosRat.zero_add_eq]; exact hqe)
            . let tj := PosRat.sub qj eps
              have htq : PosRat.add eps tj = qj := PosRat.add_sub_of_lt hqe
              have ht_lt : Not (PosRat.le qj tj) := by
                have h1 := PosRat.lt_of_add_le_add_left (PosRat.le_refl tj) heps_ne
                rw [PosRat.add_zero_eq, PosRat.add_comm_eq tj eps, htq] at h1; exact h1
              have hexN : Exists fun Nj => Not (QPlusInfty.le (finPrefixSum (blocks j) Nj) (.finite tj)) :=
                Classical.byContradiction (fun hnoN => ht_lt (hsum.2 (.finite tj) (fun N =>
                  Classical.byContradiction (fun h' => hnoN (Exists.intro N h')))))
              match hexN with
              | Exists.intro Nj hNj =>
                refine Exists.intro Nj ?_
                have hfinN := qPlus_finPrefixSum_eq_finite (blocks j) Nj b (hblk_le j Nj)
                dsimp only at hNj
                rw [hfinN] at hNj
                change Not (PosRat.le (finPrefixSum (fun n => (blocks j n).map qPlusExtract) Nj) tj) at hNj
                have hts : PosRat.le tj (finPrefixSum (fun n => (blocks j n).map qPlusExtract) Nj) := by
                  dsimp only [PosRat.le] at hNj; dsimp only [PosRat.le]; exact Nat.le_of_lt (Nat.lt_of_not_le hNj)
                have hadd := PosRat.add_le_add hts (PosRat.le_refl eps)
                rw [PosRat.add_comm_eq tj eps, htq] at hadd; exact hadd
      . rw [hr_none j hj]
        exact Exists.intro 0 (by
          change PosRat.le PosRat.zero (PosRat.add PosRat.zero eps)
          rw [PosRat.zero_add_eq]; exact PosRat.zero_le eps)
    have hcomb : forall m : Nat, Exists fun N : Nat =>
        PosRat.le (finPrefixSum (fun j => (r j).map qPlusExtract) m)
          (PosRat.add (finPrefixSum (fun j => some (finPrefixSum (fun n => (blocks j n).map qPlusExtract) N)) m)
            (PosRat.mul (PosRat.ofNat m) eps)) := by
      intro m; induction m with
      | zero => exact Exists.intro 0 (PosRat.zero_le _)
      | succ k ih =>
        match ih, hrow k with
        | Exists.intro N1 hN1, Exists.intro N2 hN2 =>
          refine Exists.intro (max N1 N2) ?_
          have hp1 := posRat_finPrefixSum_le_of_le
            (fun j => some (finPrefixSum (fun n => (blocks j n).map qPlusExtract) N1))
            (fun j => some (finPrefixSum (fun n => (blocks j n).map qPlusExtract) (max N1 N2))) k
            (fun i _ => by simp only [Option.getD_some]; exact posRat_finPrefixSum_mono _ (Nat.le_max_left N1 N2))
          have hp2 := PosRat.le_trans hN2 (PosRat.add_le_add
            (posRat_finPrefixSum_mono _ (Nat.le_max_right N1 N2)) (PosRat.le_refl eps))
          have hsum := PosRat.add_le_add (PosRat.le_trans hN1 (PosRat.add_le_add hp1 (PosRat.le_refl _))) hp2
          have hof : PosRat.add (PosRat.ofNat k) PosRat.one = PosRat.ofNat (k + 1) := by
            apply PosRat.eq_of_cross
            have hc := PosRat.mkNorm_cross (k * 1 + 1 * 1) (1 * 1) (Nat.zero_lt_succ 0)
            simpa [PosRat.add, PosRat.ofNat, PosRat.one] using hc
          let rN := finPrefixSum (fun j =>
            some (finPrefixSum (fun n => (blocks j n).map qPlusExtract) (max N1 N2))) k
          let bN := finPrefixSum (fun n => (blocks k n).map qPlusExtract) (max N1 N2)
          have hassoc : PosRat.add (PosRat.add rN (PosRat.mul (PosRat.ofNat k) eps)) (PosRat.add bN eps) =
              PosRat.add (PosRat.add rN bN) (PosRat.mul (PosRat.ofNat (k + 1)) eps) := by
            rw [<- hof, PosRat.right_distrib_eq, PosRat.one_mul_eq]
            simp only [PosRat.add_assoc_eq]
            congr 1
            rw [<- PosRat.add_assoc_eq, <- PosRat.add_assoc_eq]
            rw [PosRat.add_comm_eq (PosRat.mul (PosRat.ofNat k) eps)]
          have hsum' : PosRat.le (finPrefixSum (fun j => (r j).map qPlusExtract) (k + 1))
              (PosRat.add (PosRat.add rN (PosRat.mul (PosRat.ofNat k) eps)) (PosRat.add bN eps)) := hsum
          rw [hassoc] at hsum'; exact hsum'
    match hcomb M with
    | Exists.intro N hN =>
      have hrb : QPlusInfty.le (finPrefixSum (fun j => some (finPrefixSum (blocks j) N)) M) (.finite b) :=
        qPlusOrder.le_trans (lub_partition_row_bound qPlusOrder hpart M N) (hf N)
      have hfin_row := qPlus_finPrefixSum_rows blocks b hblk_le N M
      rw [hfin_row] at hrb
      have hle_b := PosRat.le_trans hN (PosRat.add_le_add hrb (PosRat.le_refl _))
      have hbad := PosRat.lt_of_add_le_add_left (PosRat.le_refl b) (PosRat.ofNat_mul_divNat_lt hdelta_pos M)
      rw [heqS] at hbad
      exact hbad hle_b

/-- Extended rational semiring `QPlusInfty` (`Q_+ U {infty}`) is rationally additive (`Section 2`). -/
noncomputable
instance qPlusRAS : RationallyAdditiveSemiring QPlusInfty :=
  lub_mkRAS_comm qPlusOrder QPlusInfty.mul_comm qPlus_geom_lub qPlus_mul_left_lub qPlus_partition_ub
