/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TC0FregeCore
import PNP.BussFregePHPPolyProof
import PNP.AC02FregeResXorSim

/-!
# Constant-Depth `TC⁰`-Frege Parity Algebra & `p`-Simulation of `AC⁰[2]`-Frege and `Res(⊕)`

Building on `PNP.TC0FregeCore`, this module develops the constant-depth polynomial-size algebra of
the threshold-compiled parity connective `parityPKT` (`⋁_{j odd} Ex_j`) inside `PKT`
(`[propext, Quot.sound]`) and proves that constant-depth `TC⁰`-Frege polynomially `p`-simulates
`AC⁰`-Frege, `DAGRes`, bounded-depth `AC⁰[2]`-Frege, and parity-extended resolution `Res(⊕)`.

## Main Results

- `PSimulates.refl`, `PSimulates.trans`, `tc0_frege_p_simulates_mono`: preorder structure of
  polynomial simulation `PSimulates` and depth monotonicity of `tc0PKFregeSystem`.
- `pkt_xor_cons`, `pkt_xor_cons_inv`, `pkt_xor_pair_intro`, `pkt_xor_pair_elim`, `pkt_xor_append`,
  `pkt_xorEq_perm`, `pkt_xor_dup_false`, `pkt_ac02_xor_mod2`: constant-depth polynomial-size
  sequent rules for signed `𝔽₂` parity equations `pktXorEq` in `PKT`.
- `ac02ToPKT`, `eval_ac02ToPKT`, `depth_ac02ToPKT_le`, `size_ac02ToPKT_le`: constant-depth
  (`≤ 3 * d`) polynomial-size (`≤ (6 * S) ^ d * |φ|`) formula compilation of `AC02Formula`.
- `ac02_to_tc0_frege`, `tc0_frege_p_simulates_ac02_frege`: for every depth `d`,
  `PSimulates (tc0PKFregeSystem (3 * d + 8)) (ac02FregeSystem d)`.
- `tc0_frege_p_simulates_resXor`: explicit depth-`26` `TC⁰`-Frege simulation of `Res(⊕)`
  (`ParityExtendedResProof`).
- `ac02NoXorToPKT`, `tc0_frege_p_simulates_ac0_frege`, `dagRes_to_tc0_frege`: zero-overhead
  embedding of pure `AC⁰`-Frege and depth-`1` cubic simulation of general `DAGRes` in `PKT`.
-/

namespace PNP.TC0Frege

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP

private theorem npow_add_sim {N c₁ c₂ a b k : Nat} (hN : 1 ≤ N) (ha : a ≤ k) (hb : b ≤ k)
    {x y : Nat} (hx : x ≤ c₁ * N ^ a) (hy : y ≤ c₂ * N ^ b) :
    x + y ≤ (c₁ + c₂) * N ^ k := by
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.le_trans hx (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hN ha)))
    (Nat.le_trans hy (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hN hb)))

private theorem npow_mul_sim {N c₁ c₂ a b : Nat} {x y : Nat}
    (hx : x ≤ c₁ * N ^ a) (hy : y ≤ c₂ * N ^ b) :
    x * y ≤ (c₁ * c₂) * N ^ (a + b) := by
  have hm := Nat.mul_le_mul hx hy
  have heq : (c₁ * N ^ a) * (c₂ * N ^ b) = (c₁ * c₂) * (N ^ a * N ^ b) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [heq, ← Nat.pow_add] at hm
  exact hm

local macro "pkt_depth" : tactic =>
  `(tactic| ((try simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth,
      PKTFormula.maxDepth_append, depth_exFormula, depth_majFormula] at *); omega))

local macro "pkt_size" : tactic =>
  `(tactic| ((try simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize,
      PKTFormula.sumSize_append, size_exFormula, size_majFormula] at *); omega))

/-- Reflexivity of `PSimulates`. -/
theorem PSimulates.refl (S : CNFProofSystem) : PSimulates S S := by
  refine ⟨1, 1, fun {n cnf} π => ⟨π, ?_⟩⟩
  rw [Nat.pow_one, Nat.one_mul]; omega

/-- Transitivity of `PSimulates`: composing polynomial simulations preserves polynomial overhead. -/
theorem PSimulates.trans {A B C : CNFProofSystem}
    (hAB : PSimulates A B) (hBC : PSimulates B C) : PSimulates A C := by
  obtain ⟨c₁, k₁, simAB⟩ := hAB
  obtain ⟨c₂, k₂, simBC⟩ := hBC
  refine ⟨c₁ * (c₂ + 1) ^ k₁, (k₂ + 1) * k₁, fun {n cnf} π => ?_⟩
  obtain ⟨pf₁, h₁⟩ := simBC π
  obtain ⟨pf₂, h₂⟩ := simAB pf₁
  refine ⟨pf₂, Nat.le_trans h₂ ?_⟩
  let Z := C.size π + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hbase : B.size pf₁ + cnfSize cnf + n + 2 ≤ (c₂ + 1) * Z ^ (k₂ + 1) := by
    have hZ_pow : Z ≤ 1 * Z ^ (k₂ + 1) := by
      rw [Nat.one_mul]
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hZ1 (Nat.le_add_left 1 k₂)
    have hsum := npow_add_sim hZ1 (Nat.le_succ k₂) (Nat.le_refl (k₂ + 1)) h₁ hZ_pow
    exact Nat.le_trans (by dsimp only [Z]; omega) hsum
  have hpow : (B.size pf₁ + cnfSize cnf + n + 2) ^ k₁ ≤ ((c₂ + 1) * Z ^ (k₂ + 1)) ^ k₁ :=
    Nat.pow_le_pow_left hbase k₁
  have hm := Nat.mul_le_mul_left c₁ hpow
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at hm
  exact hm

/-- Monotonicity of `tc0PKFregeSystem` in the alternation depth bound `d₁ ≤ d₂`. -/
theorem tc0_frege_p_simulates_mono {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    PSimulates (tc0PKFregeSystem d₂) (tc0PKFregeSystem d₁) := by
  refine ⟨1, 1, fun {n cnf} π => ⟨π.monoDepth hd, ?_⟩⟩
  show π.symbolSize ≤ 1 * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]; omega

/-- Signed literal wrapper on arbitrary `PKTFormula`: `φ` if `s = true`, `¬φ` if `s = false`. -/
def pktSigned {n : Nat} (φ : PKTFormula n) (s : Bool) : PKTFormula n :=
  if s then φ else .neg φ

/-- Signed parity equation `⨁ gs = r` in `PKTFormula n` (`parityPKT gs` or `¬parityPKT gs`). -/
def pktXorEq {n : Nat} (gs : List (PKTFormula n)) (r : Bool) : PKTFormula n :=
  pktSigned (parityPKT gs) r

private theorem depth_pktSigned_eq {n : Nat} (φ : PKTFormula n) (s : Bool) :
    (pktSigned φ s).depth = φ.depth := by
  cases s <;> rfl

private theorem size_pktSigned_le {n : Nat} (φ : PKTFormula n) (s : Bool) :
    (pktSigned φ s).size ≤ φ.size + 1 := by
  cases s <;> simp only [pktSigned, ↓reduceIte, Bool.false_eq_true, PKTFormula.size] <;> omega

private theorem depth_pktXorEq_le {n : Nat} (gs : List (PKTFormula n)) (r : Bool) :
    (pktXorEq gs r).depth ≤ 3 + PKTFormula.depth.maxDepth gs := by
  rw [pktXorEq, depth_pktSigned_eq]
  exact depth_parityPKT_le gs

private theorem size_pktXorEq_le {n : Nat} (gs : List (PKTFormula n)) (r : Bool) :
    (pktXorEq gs r).size ≤ 2 + (gs.length + 1) * (4 + 2 * PKTFormula.size.sumSize gs) := by
  have h1 := size_pktSigned_le (parityPKT gs) r
  have h2 := size_parityPKT_le gs
  dsimp only [pktXorEq]
  omega

/-- Excluded middle `⇒ pktSigned φ true, pktSigned φ false` in `4` steps. -/
theorem pkt_signed_em {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (φ : PKTFormula n) (hd : φ.depth ≤ d) (hw : 2 * φ.size + 4 ≤ w) :
    PKTDerives cnf avail d w ⟨[], [pktSigned φ true, pktSigned φ false]⟩ 4 := by
  simp only [pktSigned, ↓reduceIte, Bool.false_eq_true]
  have h0 : PKTDerives cnf avail d w ⟨[φ], [φ]⟩ 1 :=
    PKTDerives.axRaw φ hd (by omega)
  have h1 := PKTDerives.negR φ h0 (by pkt_depth) (by pkt_size)
  exact (PKTDerives.struct h1 (fun _ hx => hx)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
    (by pkt_depth) (by pkt_size)).steps_le (by decide)

/-- Excluded middle `⇒ pktSigned φ (!b), pktSigned φ b` for arbitrary `b : Bool` in `5` steps. -/
private theorem pkt_signed_em_bool {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w : Nat} (φ : PKTFormula n) (b : Bool) (hd : φ.depth ≤ d) (hw : 3 * φ.size + 6 ≤ w) :
    PKTDerives cnf avail d w ⟨[], [pktSigned φ (!b), pktSigned φ b]⟩ 5 := by
  have h0 := pkt_signed_em (cnf := cnf) (avail := avail) (d := d) (w := w) φ hd (by omega)
  cases b with
  | false => exact h0.steps_le (by decide)
  | true =>
      change PKTDerives cnf avail d w ⟨[], [pktSigned φ false, pktSigned φ true]⟩ 5
      exact PKTDerives.struct h0 (fun _ hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
        (by have := depth_pktSigned_eq φ false; have := depth_pktSigned_eq φ true; pkt_depth)
        (by have := size_pktSigned_le φ false; have := size_pktSigned_le φ true; pkt_size)

/-- Contradiction between opposite signs `pktSigned φ s, pktSigned φ (!s) ⇒` in `4` steps. -/
theorem pkt_signed_contra {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (φ : PKTFormula n) (s : Bool) (hd : φ.depth ≤ d) (hw : 2 * φ.size + 4 ≤ w) :
    PKTDerives cnf avail d w ⟨[pktSigned φ s, pktSigned φ (!s)], []⟩ 4 := by
  have h0 : PKTDerives cnf avail d w ⟨[φ], [φ]⟩ 1 :=
    PKTDerives.axRaw φ hd (by omega)
  have h1 := PKTDerives.negL φ h0 (by pkt_depth) (by pkt_size)
  cases s with
  | false =>
      exact h1.steps_le (by decide)
  | true =>
      exact (h1.swapL (by pkt_depth) (by pkt_size)).steps_le (by decide)

/-- Consecutive exact-count range `[Ex_off(fs), …, Ex_{off + len - 1}(fs)]`. -/
def exRange {n : Nat} (fs : List (PKTFormula n)) : Nat → Nat → List (PKTFormula n)
  | _, 0 => []
  | off, len + 1 => exFormula off fs :: exRange fs (off + 1) len

private theorem mem_exRange_iff {n : Nat} (fs : List (PKTFormula n)) :
    ∀ (off len : Nat) {g : PKTFormula n},
      g ∈ exRange fs off len ↔ ∃ j, off ≤ j ∧ j < off + len ∧ g = exFormula j fs
  | off, 0, g => by
      simp only [exRange, List.not_mem_nil, false_iff]
      rintro ⟨j, h1, h2, _⟩; omega
  | off, len + 1, g => by
      simp only [exRange, List.mem_cons, mem_exRange_iff fs (off + 1) len]
      constructor
      · rintro (rfl | ⟨j, h1, h2, rfl⟩)
        · exact ⟨off, Nat.le_refl _, by omega, rfl⟩
        · exact ⟨j, by omega, by omega, rfl⟩
      · rintro ⟨j, h1, h2, rfl⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨j, by omega, by omega, rfl⟩

private theorem exRange_bounds {n : Nat} (fs : List (PKTFormula n)) :
    ∀ (off len : Nat),
      PKTFormula.depth.maxDepth (exRange fs off len) ≤ 2 + PKTFormula.depth.maxDepth fs ∧
      PKTFormula.size.sumSize (exRange fs off len) =
        len * (4 + 2 * PKTFormula.size.sumSize fs)
  | _, 0 => ⟨Nat.zero_le _, by simp [exRange, PKTFormula.size.sumSize]⟩
  | off, len + 1 => by
      obtain ⟨hd, hs⟩ := exRange_bounds fs (off + 1) len
      refine ⟨?_, ?_⟩
      · simp only [exRange, PKTFormula.depth.maxDepth, depth_exFormula]
        exact Nat.max_le.mpr ⟨Nat.le_refl _, hd⟩
      · simp only [exRange, PKTFormula.size.sumSize, size_exFormula, hs, Nat.add_mul, Nat.one_mul]
        omega

private theorem pkt_th_to_exRange {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (fs : List (PKTFormula n)) (hd : PKTFormula.depth.maxDepth fs + 2 ≤ d) :
    ∀ (off len : Nat),
      (len + 4) * (4 + 2 * PKTFormula.size.sumSize fs) ≤ w →
      PKTDerives cnf avail d w ⟨[.th off fs], exRange fs off len ++ [.th (off + len) fs]⟩
        (10 * len + 2)
  | off, 0, hw => by
      simp only [exRange, List.nil_append, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
      have hw' : 4 * (4 + 2 * PKTFormula.size.sumSize fs) ≤ w := hw
      exact PKTDerives.ax (.th off fs) List.mem_cons_self List.mem_cons_self
        (by pkt_depth) (by pkt_size)
  | off, len + 1, hw => by
      obtain ⟨hdR, hsR⟩ := exRange_bounds fs (off + 1) len
      have hw_exp : len * (4 + 2 * PKTFormula.size.sumSize fs) +
          5 * (4 + 2 * PKTFormula.size.sumSize fs) ≤ w := by
        have : len + 1 + 4 = len + 5 := by omega
        rw [this, Nat.add_mul] at hw; exact hw
      have hex := pkt_ex_intro (cnf := cnf) (avail := avail) (d := d) (w := w)
        off fs hd (by omega)
      have ih := pkt_th_to_exRange (cnf := cnf) (avail := avail) (d := d) (w := w)
        fs hd (off + 1) len (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hw)
      have hex_sw : PKTDerives cnf avail d w
          ⟨[.th off fs], [.th (off + 1) fs, exFormula off fs]⟩ 7 :=
        PKTDerives.struct hex (fun x hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
          (by pkt_depth) (by pkt_size)
      have hcut : PKTDerives cnf avail d w
          ⟨[.th off fs], exFormula off fs :: (exRange fs (off + 1) len ++ [.th (off + 1 + len) fs])⟩
          (7 + (10 * len + 2) + 3) :=
        PKTDerives.cutGen (.th (off + 1) fs) hex_sw ih
          (fun x hx => hx)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun _ hx => by cases hx)
          (fun x hx => List.mem_cons_of_mem _ hx)
          (by pkt_depth) (by pkt_depth) (by pkt_size)
      rw [show off + 1 + len = off + (len + 1) by omega] at hcut
      exact hcut.steps_le (by omega)

/-- **Exact-Count Exhaustiveness (`pkt_ex_exhaust`):** derives `⇒ Ex_0(fs), …, Ex_{|fs|}(fs)`. -/
theorem pkt_ex_exhaust {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (fs : List (PKTFormula n))
    (hd : PKTFormula.depth.maxDepth fs + 2 ≤ d)
    (hw : (fs.length + 6) * (4 + 2 * PKTFormula.size.sumSize fs) ≤ w) :
    PKTDerives cnf avail d w ⟨[], exRange fs 0 (fs.length + 1)⟩
      (20 * (fs.length + 1) * (fs.length + 1) * (fs.length + 2) + 10 * fs.length + 24) := by
  obtain ⟨hdR, hsR⟩ := exRange_bounds fs 0 (fs.length + 1)
  have hw_exp : fs.length * (4 + 2 * PKTFormula.size.sumSize fs) +
      6 * (4 + 2 * PKTFormula.size.sumSize fs) ≤ w := by
    rw [Nat.add_mul] at hw; exact hw
  have hw_r : (fs.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs) +
      5 * (4 + 2 * PKTFormula.size.sumSize fs) ≤ w := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hz : PKTDerives cnf avail d w ⟨[], [.th 0 fs]⟩ 2 :=
    PKTDerives.thZeroR fs (by pkt_depth) (by pkt_size)
  have hchn := pkt_th_to_exRange (cnf := cnf) (avail := avail) (d := d) (w := w)
    fs hd 0 (fs.length + 1) (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hw)
  rw [Nat.zero_add] at hchn
  have hc1 := PKTDerives.mp0 hz hchn (by pkt_depth) (by pkt_depth) (by pkt_size)
  have hov := pkt_th_overflow_self (cnf := cnf) (avail := avail) (d := d) (w := w)
    fs (by omega) (by omega)
  have hc2 : PKTDerives cnf avail d w ⟨[], exRange fs 0 (fs.length + 1)⟩ _ :=
    PKTDerives.cutGen (.th (fs.length + 1) fs)
      (PKTDerives.struct hc1 (fun _ hx => hx)
        (fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_cons_of_mem _ h1
          · rw [List.mem_singleton.mp h2]; exact List.mem_cons_self)
        (by pkt_depth) (by pkt_size))
      hov
      (fun _ hx => by cases hx) (fun x hx => hx)
      (fun _ hx => by cases hx) (fun _ hx => by cases hx)
      (by pkt_depth) (by pkt_depth) (by pkt_size)
  exact hc2.steps_le (by omega)

/-- Positive exact-count step `φ, Ex_j(fs) ⇒ Ex_{j+1}(φ :: fs)`. -/
theorem pkt_ex_cons_pos {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (j : Nat) (φ : PKTFormula n) (fs : List (PKTFormula n))
    (hd : PKTFormula.depth.maxDepth (φ :: fs) + 2 ≤ d)
    (hw : 8 * PKTFormula.size.sumSize (φ :: fs) + 24 ≤ w) :
    PKTDerives cnf avail d w ⟨[φ, exFormula j fs], [exFormula (j + 1) (φ :: fs)]⟩
      (14 * (fs.length + 1) * (j + 3) + 3 * (j + 2) + 32) := by
  have hd_fs : PKTFormula.depth.maxDepth fs ≤ PKTFormula.depth.maxDepth (φ :: fs) :=
    Nat.le_max_right _ _
  have hd_φ : φ.depth ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_left _ _
  have hs_le : PKTFormula.size.sumSize fs + φ.size = PKTFormula.size.sumSize (φ :: fs) := by
    simp only [PKTFormula.size.sumSize]; omega
  have hge := pkt_ex_elim_ge (cnf := cnf) (avail := avail) (d := d) (w := w)
    j fs (by omega) (by omega)
  have hinc := (pkt_th_inc_cons (cnf := cnf) (avail := avail) (d := d) (w := w)
    j φ fs (by omega) (by omega)).swapL (by pkt_depth) (by pkt_size)
  have hL : PKTDerives cnf avail d w ⟨[φ, exFormula j fs], [.th (j + 1) (φ :: fs)]⟩ 11 :=
    (PKTDerives.cutGen (.th j fs) hge hinc
      (fun x hx => List.mem_cons_of_mem _ hx) (fun _ hx => by cases hx)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun x hx => hx)
      (by pkt_depth) (by pkt_depth) (by pkt_size)).steps_le (by decide)
  have hlt := pkt_ex_elim_lt (cnf := cnf) (avail := avail) (d := d) (w := w)
    j fs (by omega) (by omega)
  have hb1 : PKTDerives cnf avail d w ⟨[φ, .th (j + 1) fs, φ, exFormula j fs], []⟩ 5 :=
    PKTDerives.struct hlt
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ hx => hx)
      (by pkt_depth) (by pkt_size)
  have hmo := pkt_th_mono (cnf := cnf) (avail := avail) (d := d) (w := w)
    (a := j + 1) (b := j + 2) fs (by omega) (by omega) (by omega)
  have hb2 : PKTDerives cnf avail d w ⟨[.th (j + 2) fs, φ, exFormula j fs], []⟩
      (14 * (fs.length + 1) * (j + 3) + 3 * (j + 2) + 10) := by
    have hc : PKTDerives cnf avail d w ⟨[.th (j + 2) fs, φ, exFormula j fs], []⟩ _ :=
      PKTDerives.cutGen (.th (j + 1) fs) hmo
        (hlt.swapL (by pkt_depth) (by pkt_size))
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun _ hx => by cases hx)
        (fun x hx => by
          rw [List.mem_singleton.mp hx]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ hx => by cases hx)
        (by pkt_depth) (by pkt_depth) (by pkt_size)
    rw [show j + 2 + 1 = j + 3 by omega] at hc
    exact hc.steps_le (by omega)
  have hthL := PKTDerives.thConsL (j + 1) φ fs hb1 hb2 (by pkt_depth) (by pkt_size)
  have hR := PKTDerives.negR (.th (j + 2) (φ :: fs)) hthL (by pkt_depth) (by pkt_size)
  exact (PKTDerives.andR [.th (j + 1) (φ :: fs), .neg (.th (j + 2) (φ :: fs))]
    (PKTDerivesL.cons hL (PKTDerivesL.cons hR PKTDerivesL.nil))
    (by pkt_depth) (by pkt_size)).steps_le (by omega)

/-- Negative exact-count step `¬φ, Ex_j(fs) ⇒ Ex_j(φ :: fs)`. -/
theorem pkt_ex_cons_neg {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (j : Nat) (φ : PKTFormula n) (fs : List (PKTFormula n))
    (hd : PKTFormula.depth.maxDepth (φ :: fs) + 2 ≤ d)
    (hw : 8 * PKTFormula.size.sumSize (φ :: fs) + 24 ≤ w) :
    PKTDerives cnf avail d w ⟨[.neg φ, exFormula j fs], [exFormula j (φ :: fs)]⟩
      (14 * (fs.length + 1) * (j + 2) + 32) := by
  have hd_fs : PKTFormula.depth.maxDepth fs ≤ PKTFormula.depth.maxDepth (φ :: fs) :=
    Nat.le_max_right _ _
  have hd_φ : φ.depth ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_left _ _
  have hs_le : PKTFormula.size.sumSize fs + φ.size = PKTFormula.size.sumSize (φ :: fs) := by
    simp only [PKTFormula.size.sumSize]; omega
  have htab := pkt_th_mono_table (cnf := cnf) (avail := avail) (d := d) (w := w)
    (j + 1) fs (by omega) (by omega)
  let av' := monoRow (j + 1) fs ++ avail
  have hge := pkt_ex_elim_ge (cnf := cnf) (avail := av') (d := d) (w := w)
    j fs (by omega) (by omega)
  have hwk := pkt_th_weaken_cons (cnf := cnf) (avail := av') (d := d) (w := w)
    (K := j + 1) (k := j) φ fs (by omega)
    (fun i hi => List.mem_append_left _ (mem_monoRow fs hi)) (by omega) (by omega)
  have hL0 := PKTDerives.chain1 hge hwk (by pkt_depth) (by pkt_size)
  have hL : PKTDerives cnf av' d w ⟨[.neg φ, exFormula j fs], [.th j (φ :: fs)]⟩ 10 :=
    (PKTDerives.struct hL0
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun x hx => hx)
      (by pkt_depth) (by pkt_size)).steps_le (by decide)
  have hax : PKTDerives cnf av' d w ⟨[φ, .th j fs, exFormula j fs], [φ]⟩ 2 :=
    PKTDerives.ax φ List.mem_cons_self List.mem_cons_self (by pkt_depth) (by pkt_size)
  have hb1_0 := PKTDerives.negL φ hax (by pkt_depth) (by pkt_size)
  have hb1 : PKTDerives cnf av' d w ⟨[φ, .th j fs, .neg φ, exFormula j fs], []⟩ 4 :=
    PKTDerives.struct hb1_0
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx₁
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp hx₁ with rfl | hx₂
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hx₂ with rfl | hx₃
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ hx₃)))
      (fun _ hx => hx)
      (by pkt_depth) (by pkt_size)
  have hlt := pkt_ex_elim_lt (cnf := cnf) (avail := av') (d := d) (w := w)
    j fs (by omega) (by omega)
  have hb2 : PKTDerives cnf av' d w ⟨[.th (j + 1) fs, .neg φ, exFormula j fs], []⟩ 5 :=
    PKTDerives.struct hlt
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
      (fun _ hx => hx)
      (by pkt_depth) (by pkt_size)
  have hthL := PKTDerives.thConsL j φ fs hb1 hb2 (by pkt_depth) (by pkt_size)
  have hR := PKTDerives.negR (.th (j + 1) (φ :: fs)) hthL (by pkt_depth) (by pkt_size)
  have hand := PKTDerives.andR [.th j (φ :: fs), .neg (.th (j + 1) (φ :: fs))]
    (PKTDerivesL.cons hL (PKTDerivesL.cons hR PKTDerivesL.nil))
    (by pkt_depth) (by pkt_size)
  have htot := PKTDerivesL.chain htab hand
  rw [show j + 1 + 1 = j + 2 by omega] at htot
  exact htot.steps_le (by omega)

private theorem length_exRange {n : Nat} (fs : List (PKTFormula n)) :
    ∀ (off len : Nat), (exRange fs off len).length = len
  | _, 0 => rfl
  | off, len + 1 => by simp only [exRange, List.length_cons, length_exRange fs (off + 1) len]

private theorem PKTDerives.cutListR {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w : Nat} {Γ Δ : List (PKTFormula n)} (k₀ : Nat) :
    ∀ (Ls : List (PKTFormula n)) {k : Nat},
      PKTDerives cnf avail d w ⟨Γ, Ls ++ Δ⟩ k →
      (∀ ψ ∈ Ls, PKTDerives cnf avail d w ⟨ψ :: Γ, Δ⟩ k₀) →
      PKTFormula.depth.maxDepth Γ ≤ d →
      PKTFormula.depth.maxDepth Ls ≤ d →
      PKTFormula.depth.maxDepth Δ ≤ d →
      PKTFormula.size.sumSize Γ + PKTFormula.size.sumSize Ls +
        PKTFormula.size.sumSize Δ + 2 ≤ w →
      PKTDerives cnf avail d w ⟨Γ, Δ⟩ (k + Ls.length * (k₀ + 2))
  | [], _, h, _, _, _, _, _ => h.steps_le (by simp only [List.length_nil]; omega)
  | ψ :: Ls, k, h, hLs, hdΓ, hdLs, hdΔ, hw => by
      simp only [PKTFormula.depth.maxDepth, Nat.max_le] at hdLs
      simp only [PKTFormula.size.sumSize] at hw
      have h₁ : PKTDerives cnf avail d w ⟨ψ :: Γ, Ls ++ Δ⟩ (k₀ + 1) :=
        PKTDerives.struct (hLs ψ List.mem_cons_self) (fun x hx => hx)
          (fun x hx => List.mem_append_right _ hx) (by pkt_depth) (by pkt_size)
      have h₂ : PKTDerives cnf avail d w ⟨Γ, Ls ++ Δ⟩ (k + (k₀ + 1) + 1) :=
        PKTDerives.cut ψ h h₁ (by pkt_depth) (by pkt_size)
      have h₃ := PKTDerives.cutListR k₀ Ls h₂ (fun χ hχ => hLs χ (List.mem_cons_of_mem _ hχ))
        hdΓ hdLs.2 hdΔ (by omega)
      have hmul : (Ls.length + 1) * (k₀ + 2) = Ls.length * (k₀ + 2) + (k₀ + 2) := Nat.succ_mul _ _
      exact h₃.steps_le (by simp only [List.length_cons]; omega)

private theorem parity_size_le_mul {n : Nat} (gs : List (PKTFormula n)) {L S : Nat}
    (hL : gs.length ≤ L) (hS : PKTFormula.size.sumSize gs ≤ S) :
    (parityPKT gs).size ≤ (L + 1) * (2 * S + 6) ∧
    ∀ r : Bool, (pktXorEq gs r).size ≤ (L + 1) * (2 * S + 6) := by
  have hp := size_parityPKT_le gs
  have hm : (gs.length + 1) * (4 + 2 * PKTFormula.size.sumSize gs) ≤ (L + 1) * (2 * S + 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hgap : (L + 1) * (2 * S + 4) + 2 ≤ (L + 1) * (2 * S + 6) := by
    have heq : (L + 1) * (2 * S + 6) = (L + 1) * (2 * S + 4) + (L + 1) * 2 := by
      rw [show 2 * S + 6 = (2 * S + 4) + 2 by omega, Nat.mul_add (L + 1) (2 * S + 4) 2]
    rw [heq]; omega
  refine ⟨Nat.le_trans (by omega) hgap, fun r => ?_⟩
  have hx := size_pktXorEq_le gs r
  exact Nat.le_trans (by omega) hgap

private theorem pkt_ex_to_xorEq {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (j : Nat) (gs : List (PKTFormula n)) (hj : j ≤ gs.length)
    (hd : PKTFormula.depth.maxDepth gs + 3 ≤ d)
    (hw : (parityPKT gs).size + 8 * PKTFormula.size.sumSize gs + 28 ≤ w) :
    PKTDerives cnf avail d w ⟨[exFormula j gs], [pktXorEq gs (decide (j % 2 = 1))]⟩
      (36 * (gs.length + 2) ^ 3) := by
  have hM1 : 1 ≤ gs.length + 2 := by omega
  have hM3_ge : 8 ≤ (gs.length + 2) ^ 3 :=
    Nat.pow_le_pow_left (show 2 ≤ gs.length + 2 by omega) 3
  if hodd : j % 2 = 1 then
    rw [decide_eq_true hodd]
    dsimp only [pktXorEq, pktSigned]
    have hp := pkt_parity_of_ex_odd (cnf := cnf) (avail := avail) (d := d) (w := w)
      gs hj hodd hd (by omega)
    exact hp.steps_le (by omega)
  else
    have heven : j % 2 = 0 := by omega
    rw [decide_eq_false hodd]
    dsimp only [pktXorEq, pktSigned]
    have hnp := pkt_not_parity_of_ex_even (cnf := cnf) (avail := avail) (d := d) (w := w)
      (k := j) gs heven hd (by omega)
    rw [Nat.max_eq_right hj] at hnp
    have hsw := hnp.swapL (by have := depth_parityPKT_le gs; pkt_depth) (by pkt_size)
    have hnr := PKTDerives.negR (parityPKT gs) hsw
      (by have := depth_parityPKT_le gs; pkt_depth) (by pkt_size)
    have hL1 : gs.length + 1 ≤ 1 * (gs.length + 2) ^ 1 := by
      rw [Nat.pow_one, Nat.one_mul]; omega
    have h14 : 14 * (gs.length + 1) * (gs.length + 1) ≤ 14 * (gs.length + 2) ^ 2 := by
      rw [Nat.mul_assoc]
      have hm := Nat.mul_le_mul_left 14 (npow_mul_sim hL1 hL1)
      simpa only [Nat.one_mul] using hm
    have h3 : 3 * gs.length + 18 ≤ 18 * (gs.length + 2) ^ 2 := by
      have h1 : 3 * gs.length + 18 ≤ 18 * (gs.length + 2) ^ 1 := by rw [Nat.pow_one]; omega
      exact Nat.le_trans h1
        (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right hM1 (by decide : 1 ≤ 2)))
    have hsum1 : 14 * (gs.length + 1) * (gs.length + 1) + 3 * gs.length + 18 ≤
        32 * (gs.length + 2) ^ 2 :=
      npow_add_sim hM1 (Nat.le_refl 2) (Nat.le_refl 2) h14 h3
    have hprod : (14 * (gs.length + 1) * (gs.length + 1) + 3 * gs.length + 18) *
        (gs.length + 1) ≤ 32 * (gs.length + 2) ^ 3 := by
      simpa only [Nat.mul_one] using npow_mul_sim hsum1 hL1
    exact hnr.steps_le (by omega)

/-- **Master Constant-Depth Parity Cons Step (`pkt_xor_cons`):**
Derives `pktSigned φ s₁, pktXorEq fs s₂ ⇒ pktXorEq (φ :: fs) (xor s₁ s₂)` at depth
`3 + maxDepth (φ :: fs)` in `O(|fs|^4)` steps. -/
theorem pkt_xor_cons {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (φ : PKTFormula n) (fs : List (PKTFormula n)) (s₁ s₂ : Bool)
    (hd : PKTFormula.depth.maxDepth (φ :: fs) + 3 ≤ d)
    (hw : 24 * (fs.length + 3) * (PKTFormula.size.sumSize (φ :: fs) + 4) ≤ w) :
    PKTDerives cnf avail d w
      ⟨[pktSigned φ s₁, pktXorEq fs s₂], [pktXorEq (φ :: fs) (xor s₁ s₂)]⟩
      (120 * (fs.length + 3) ^ 4) := by
  have hM1 : 1 ≤ fs.length + 3 := by omega
  have hM3_ge : 27 ≤ (fs.length + 3) ^ 3 :=
    Nat.pow_le_pow_left (show 3 ≤ fs.length + 3 by omega) 3
  have hM4_ge : 81 ≤ (fs.length + 3) ^ 4 :=
    Nat.pow_le_pow_left (show 3 ≤ fs.length + 3 by omega) 4
  have hφ_pos : 1 ≤ φ.size := PKTFormula.size_pos φ
  have hd_fs : PKTFormula.depth.maxDepth fs ≤ PKTFormula.depth.maxDepth (φ :: fs) :=
    Nat.le_max_right _ _
  have hd_φ : φ.depth ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_left _ _
  have hs_fs : PKTFormula.size.sumSize fs ≤ PKTFormula.size.sumSize (φ :: fs) := by
    simp only [PKTFormula.size.sumSize]; omega
  let G := 2 * PKTFormula.size.sumSize (φ :: fs) + 6
  have hG_ge : 8 ≤ G := by dsimp only [G, PKTFormula.size.sumSize]; omega
  have hwG : 10 * ((fs.length + 3) * G) ≤ w := by
    have hG_le : 10 * G ≤ 24 * (PKTFormula.size.sumSize (φ :: fs) + 4) := by
      dsimp only [G]; omega
    calc 10 * ((fs.length + 3) * G)
        = (fs.length + 3) * (10 * G) := Nat.mul_left_comm 10 (fs.length + 3) G
      _ ≤ (fs.length + 3) * (24 * (PKTFormula.size.sumSize (φ :: fs) + 4)) :=
          Nat.mul_le_mul_left (fs.length + 3) hG_le
      _ = 24 * (fs.length + 3) * (PKTFormula.size.sumSize (φ :: fs) + 4) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (fs.length + 3) 24]
      _ ≤ w := hw
  have hMG_ge : 3 * G ≤ (fs.length + 3) * G := Nat.mul_le_mul_right G (by omega)
  obtain ⟨hp_fs, hx_fs⟩ := parity_size_le_mul fs (Nat.le_refl _) hs_fs
  obtain ⟨hp_cons, hx_cons⟩ := parity_size_le_mul (φ :: fs)
    (by simp only [List.length_cons]; exact Nat.le_refl _) (Nat.le_refl _)
  have hp_fs' : (parityPKT fs).size ≤ (fs.length + 3) * G :=
    Nat.le_trans hp_fs (Nat.mul_le_mul_right G (by omega))
  have hp_cons' : (parityPKT (φ :: fs)).size ≤ (fs.length + 3) * G :=
    Nat.le_trans hp_cons (Nat.mul_le_mul_right G (by omega))
  have hx_fs' : ∀ r, (pktXorEq fs r).size ≤ (fs.length + 3) * G := fun r =>
    Nat.le_trans (hx_fs r) (Nat.mul_le_mul_right G (by omega))
  have hx_cons' : ∀ r, (pktXorEq (φ :: fs) r).size ≤ (fs.length + 3) * G := fun r =>
    Nat.le_trans (hx_cons r) (Nat.mul_le_mul_right G (by omega))
  have hsgn_φ : ∀ s, (pktSigned φ s).size ≤ G := fun s => by
    have := size_pktSigned_le φ s
    have : φ.size ≤ PKTFormula.size.sumSize (φ :: fs) := by
      simp only [PKTFormula.size.sumSize]; omega
    dsimp only [G]; omega
  obtain ⟨hdR, hsR⟩ := exRange_bounds fs 0 (fs.length + 1)
  have hsR' : PKTFormula.size.sumSize (exRange fs 0 (fs.length + 1)) ≤ (fs.length + 3) * G := by
    rw [hsR]
    exact Nat.mul_le_mul (by omega) (by dsimp only [G]; omega)
  have h8S : 8 * PKTFormula.size.sumSize (φ :: fs) + 28 ≤ 5 * G := by dsimp only [G]; omega
  have hpar_fs_w : (parityPKT fs).size + 8 * PKTFormula.size.sumSize fs + 28 ≤ w := by omega
  have hpar_cons_w :
      (parityPKT (φ :: fs)).size + 8 * PKTFormula.size.sumSize (φ :: fs) + 28 ≤ w := by omega
  have hexh := pkt_ex_exhaust (cnf := cnf) (avail := avail) (d := d) (w := w) fs
    (by omega) (by
      have hm : (fs.length + 6) * (4 + 2 * PKTFormula.size.sumSize fs) ≤
          2 * ((fs.length + 3) * G) := by
        have h1 : fs.length + 6 ≤ 2 * (fs.length + 3) := by omega
        have h2 : 4 + 2 * PKTFormula.size.sumSize fs ≤ G := by dsimp only [G]; omega
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul h1 h2
      omega)
  have hexh_wk : PKTDerives cnf avail d w
      ⟨[pktSigned φ s₁, pktXorEq fs s₂],
        exRange fs 0 (fs.length + 1) ++ [pktXorEq (φ :: fs) (xor s₁ s₂)]⟩
      (20 * (fs.length + 1) * (fs.length + 1) * (fs.length + 2) + 10 * fs.length + 25) :=
    PKTDerives.struct hexh (fun _ hx => by cases hx)
      (fun x hx => List.mem_append_left _ hx)
      (by have := depth_pktXorEq_le fs s₂
          have := depth_pktXorEq_le (φ :: fs) (xor s₁ s₂)
          have := depth_pktSigned_eq φ s₁
          pkt_depth)
      (by have := hsgn_φ s₁; have := hx_fs' s₂; have := hx_cons' (xor s₁ s₂); pkt_size)
  have hbranch : ∀ ψ ∈ exRange fs 0 (fs.length + 1),
      PKTDerives cnf avail d w
        ⟨ψ :: [pktSigned φ s₁, pktXorEq fs s₂], [pktXorEq (φ :: fs) (xor s₁ s₂)]⟩
        (60 * (fs.length + 3) ^ 3) := by
    intro ψ hψ
    obtain ⟨j, _, hj_lt, rfl⟩ := (mem_exRange_iff fs 0 (fs.length + 1)).mp hψ
    have hj_le : j ≤ fs.length := by omega
    if hb : decide (j % 2 = 1) = s₂ then
      subst hb
      cases s₁ with
      | true =>
          dsimp only [pktSigned, ↓reduceIte]
          have hpos := (pkt_ex_cons_pos (cnf := cnf) (avail := avail) (d := d) (w := w)
            j φ fs (by omega) (by omega)).swapL (by pkt_depth) (by dsimp only [G] at *; pkt_size)
          have hmod : decide ((j + 1) % 2 = 1) = xor true (decide (j % 2 = 1)) := by
            rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
            · have h1' : (j + 1) % 2 = 1 := by omega
              have h0' : j % 2 ≠ 1 := by omega
              rw [decide_eq_true h1', decide_eq_false h0']; rfl
            · have h0' : (j + 1) % 2 ≠ 1 := by omega
              rw [decide_eq_false h0', decide_eq_true h1]; rfl
          have hto := pkt_ex_to_xorEq (cnf := cnf) (avail := avail) (d := d) (w := w)
            (j + 1) (φ :: fs) (by simp only [List.length_cons]; omega) (by omega) hpar_cons_w
          rw [hmod] at hto
          have hc : PKTDerives cnf avail d w
              ⟨exFormula j fs :: [φ, pktXorEq fs (decide (j % 2 = 1))],
                [pktXorEq (φ :: fs) (xor true (decide (j % 2 = 1)))]⟩ _ :=
            PKTDerives.cutGen (exFormula (j + 1) (φ :: fs)) hpos hto
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_self
                · rw [List.mem_singleton.mp hx']; exact List.mem_cons_of_mem _ List.mem_cons_self)
              (fun _ hx => by cases hx)
              (fun _ hx => by cases hx) (fun x hx => hx)
              (by pkt_depth)
              (by have := depth_pktXorEq_le fs (decide (j % 2 = 1))
                  have := depth_pktXorEq_le (φ :: fs) (xor true (decide (j % 2 = 1)))
                  pkt_depth)
              (by have := hx_fs' (decide (j % 2 = 1))
                  have := hx_cons' (xor true (decide (j % 2 = 1)))
                  have : φ.size ≤ PKTFormula.size.sumSize (φ :: fs) := by
                    simp only [PKTFormula.size.sumSize]; omega
                  pkt_size)
          have hA : fs.length + 1 ≤ 1 * (fs.length + 3) ^ 1 := by
            rw [Nat.pow_one, Nat.one_mul]; omega
          have hB : j + 3 ≤ 1 * (fs.length + 3) ^ 1 := by
            rw [Nat.pow_one, Nat.one_mul]; omega
          have hpAB : 14 * (fs.length + 1) * (j + 3) ≤ 14 * (fs.length + 3) ^ 2 := by
            rw [Nat.mul_assoc]
            simpa only [Nat.one_mul] using Nat.mul_le_mul_left 14 (npow_mul_sim hA hB)
          have hC : 3 * (j + 2) + 33 ≤ 6 * (fs.length + 3) ^ 3 := by
            have hM_le : fs.length + 3 ≤ (fs.length + 3) ^ 3 := by
              simpa only [Nat.pow_one] using Nat.pow_le_pow_right hM1 (by decide : 1 ≤ 3)
            omega
          have hst1 : 14 * (fs.length + 1) * (j + 3) + 3 * (j + 2) + 33 ≤
              20 * (fs.length + 3) ^ 3 := by
            have ht := npow_add_sim hM1 (by decide : 2 ≤ 3) (Nat.le_refl 3) hpAB hC
            omega
          simp only [List.length_cons, show fs.length + 1 + 2 = fs.length + 3 by omega] at hc
          exact hc.steps_le (by omega)
      | false =>
          dsimp only [pktSigned, Bool.false_eq_true, ↓reduceIte]
          have hneg := (pkt_ex_cons_neg (cnf := cnf) (avail := avail) (d := d) (w := w)
            j φ fs (by omega) (by omega)).swapL (by pkt_depth)
            (by have : φ.size ≤ PKTFormula.size.sumSize (φ :: fs) := by
                  simp only [PKTFormula.size.sumSize]; omega
                pkt_size)
          have hto := pkt_ex_to_xorEq (cnf := cnf) (avail := avail) (d := d) (w := w)
            j (φ :: fs) (by simp only [List.length_cons]; omega) (by omega) hpar_cons_w
          rw [Bool.false_xor]
          have hc : PKTDerives cnf avail d w
              ⟨exFormula j fs :: [.neg φ, pktXorEq fs (decide (j % 2 = 1))],
                [pktXorEq (φ :: fs) (decide (j % 2 = 1))]⟩ _ :=
            PKTDerives.cutGen (exFormula j (φ :: fs)) hneg hto
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_self
                · rw [List.mem_singleton.mp hx']; exact List.mem_cons_of_mem _ List.mem_cons_self)
              (fun _ hx => by cases hx)
              (fun _ hx => by cases hx) (fun x hx => hx)
              (by pkt_depth)
              (by have := depth_pktXorEq_le fs (decide (j % 2 = 1))
                  have := depth_pktXorEq_le (φ :: fs) (decide (j % 2 = 1))
                  pkt_depth)
              (by have := hx_fs' (decide (j % 2 = 1))
                  have := hx_cons' (decide (j % 2 = 1))
                  have : φ.size ≤ PKTFormula.size.sumSize (φ :: fs) := by
                    simp only [PKTFormula.size.sumSize]; omega
                  pkt_size)
          have hA : fs.length + 1 ≤ 1 * (fs.length + 3) ^ 1 := by
            rw [Nat.pow_one, Nat.one_mul]; omega
          have hB : j + 2 ≤ 1 * (fs.length + 3) ^ 1 := by
            rw [Nat.pow_one, Nat.one_mul]; omega
          have hpAB : 14 * (fs.length + 1) * (j + 2) ≤ 14 * (fs.length + 3) ^ 2 := by
            rw [Nat.mul_assoc]
            simpa only [Nat.one_mul] using Nat.mul_le_mul_left 14 (npow_mul_sim hA hB)
          have hC : 33 ≤ 4 * (fs.length + 3) ^ 3 := by omega
          have hst1 : 14 * (fs.length + 1) * (j + 2) + 33 ≤ 18 * (fs.length + 3) ^ 3 :=
            npow_add_sim hM1 (by decide : 2 ≤ 3) (Nat.le_refl 3) hpAB hC
          simp only [List.length_cons, show fs.length + 1 + 2 = fs.length + 3 by omega] at hc
          exact hc.steps_le (by omega)
    else
      have hs₂ : s₂ = !(decide (j % 2 = 1)) := by
        cases h1 : decide (j % 2 = 1) <;> cases h2 : s₂ <;>
        first | rfl | (exfalso; apply hb; rw [h1, h2])
      subst hs₂
      have hto := pkt_ex_to_xorEq (cnf := cnf) (avail := avail) (d := d) (w := w)
        j fs hj_le (by omega) hpar_fs_w
      have hcon := pkt_signed_contra (cnf := cnf) (avail := avail) (d := d) (w := w)
        (parityPKT fs) (decide (j % 2 = 1)) (Nat.le_trans (depth_parityPKT_le fs) (by omega))
        (by omega)
      have hc : PKTDerives cnf avail d w
          ⟨exFormula j fs :: [pktSigned φ s₁, pktXorEq fs (!(decide (j % 2 = 1)))],
            [pktXorEq (φ :: fs) (xor s₁ (!(decide (j % 2 = 1))))]⟩ _ :=
        PKTDerives.cutGen (pktXorEq fs (decide (j % 2 = 1))) hto hcon
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun _ hx => by cases hx)
          (fun x hx => by
            rw [List.mem_singleton.mp hx]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (fun _ hx => by cases hx)
          (Nat.le_trans (depth_pktXorEq_le fs (decide (j % 2 = 1))) (by omega))
          (by have := depth_pktXorEq_le fs (!(decide (j % 2 = 1)))
              have := depth_pktXorEq_le (φ :: fs) (xor s₁ (!(decide (j % 2 = 1))))
              have := depth_pktSigned_eq φ s₁
              pkt_depth)
          (by have := hx_fs' (!(decide (j % 2 = 1)))
              have := hx_fs' (decide (j % 2 = 1))
              have := hx_cons' (xor s₁ (!(decide (j % 2 = 1))))
              have := hsgn_φ s₁
              pkt_size)
      have hp : (fs.length + 2) ^ 3 ≤ (fs.length + 3) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have hm := Nat.mul_le_mul_left 36 hp
      exact hc.steps_le (by omega)
  have hcut := PKTDerives.cutListR (60 * (fs.length + 3) ^ 3) (exRange fs 0 (fs.length + 1))
    hexh_wk hbranch
    (by have := depth_pktXorEq_le fs s₂; have := depth_pktSigned_eq φ s₁; pkt_depth)
    (Nat.le_trans hdR (by omega))
    (by have := depth_pktXorEq_le (φ :: fs) (xor s₁ s₂); pkt_depth)
    (by have := hsgn_φ s₁; have := hx_fs' s₂; have := hx_cons' (xor s₁ s₂); pkt_size)
  rw [length_exRange] at hcut
  have h1 : fs.length + 1 ≤ 1 * (fs.length + 3) ^ 1 := by rw [Nat.pow_one, Nat.one_mul]; omega
  have h2 : fs.length + 2 ≤ 1 * (fs.length + 3) ^ 1 := by rw [Nat.pow_one, Nat.one_mul]; omega
  have hp20 : 20 * (fs.length + 1) * (fs.length + 1) * (fs.length + 2) ≤
      20 * (fs.length + 3) ^ 3 := by
    have ha : 20 * (fs.length + 1) * (fs.length + 1) * (fs.length + 2) =
        20 * (((fs.length + 1) * (fs.length + 1)) * (fs.length + 2)) := by
      simp only [Nat.mul_assoc]
    rw [ha]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_left 20 (npow_mul_sim (npow_mul_sim h1 h1) h2)
  have hp20_4 : 20 * (fs.length + 1) * (fs.length + 1) * (fs.length + 2) ≤
      20 * (fs.length + 3) ^ 4 :=
    Nat.le_trans hp20 (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_right hM1 (by decide : 3 ≤ 4)))
  have hlin : 10 * fs.length + 25 ≤ 30 * (fs.length + 3) ^ 4 := by
    have hM_le : fs.length + 3 ≤ (fs.length + 3) ^ 4 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hM1 (by decide : 1 ≤ 4)
    omega
  have hexh_bd : 20 * (fs.length + 1) * (fs.length + 1) * (fs.length + 2) + 10 * fs.length + 25 ≤
      50 * (fs.length + 3) ^ 4 := by
    have ht := npow_add_sim hM1 (Nat.le_refl 4) (Nat.le_refl 4) hp20_4 hlin
    omega
  have hbr2 : 60 * (fs.length + 3) ^ 3 + 2 ≤ 62 * (fs.length + 3) ^ 3 := by omega
  have hbr_bd : (fs.length + 1) * (60 * (fs.length + 3) ^ 3 + 2) ≤
      62 * (fs.length + 3) ^ 4 := by
    simpa only [Nat.one_mul, Nat.add_comm 1 3] using npow_mul_sim h1 hbr2
  exact hcut.steps_le (by omega)


private theorem maxDepth_perm {n : Nat} {xs ys : List (PKTFormula n)} (hp : xs.Perm ys) :
    PKTFormula.depth.maxDepth xs = PKTFormula.depth.maxDepth ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [PKTFormula.depth.maxDepth, ih]
  | swap x y zs => simp only [PKTFormula.depth.maxDepth]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem wunit_bounds {n : Nat} {L S w : Nat}
    (hw : 128 * ((L + 4) * (S + 4)) ≤ w) :
    16 ≤ (L + 4) * (S + 4) ∧
    S + 4 ≤ (L + 4) * (S + 4) ∧
    (∀ {m u : Nat}, m ≤ 2 * L + 2 → u ≤ 2 * S + 2 → 24 * (m + 3) * (u + 4) ≤ w) ∧
    (∀ (gs : List (PKTFormula n)), gs.length ≤ 2 * L + 2 →
      PKTFormula.size.sumSize gs ≤ 2 * S + 2 →
      (parityPKT gs).size ≤ 12 * ((L + 4) * (S + 4)) ∧
      ∀ r, (pktXorEq gs r).size ≤ 12 * ((L + 4) * (S + 4))) := by
  have h16 : 16 ≤ (L + 4) * (S + 4) :=
    show 4 * 4 ≤ (L + 4) * (S + 4) from Nat.mul_le_mul (by omega) (by omega)
  have hS4 : S + 4 ≤ (L + 4) * (S + 4) := by
    have h1 : 1 * (S + 4) ≤ (L + 4) * (S + 4) := Nat.mul_le_mul_right (S + 4) (by omega)
    omega
  refine ⟨h16, hS4, ?_, ?_⟩
  · intro m u hm hu
    have hprod : (m + 3) * (u + 4) ≤ 4 * ((L + 4) * (S + 4)) := by
      have hm1 : m + 3 ≤ 2 * (L + 4) := by omega
      have hu1 : u + 4 ≤ 2 * (S + 4) := by omega
      have hp := Nat.mul_le_mul hm1 hu1
      have heq : (2 * (L + 4)) * (2 * (S + 4)) = 4 * ((L + 4) * (S + 4)) := by
        calc (2 * (L + 4)) * (2 * (S + 4))
            = 2 * ((L + 4) * (2 * (S + 4))) := Nat.mul_assoc 2 _ _
          _ = 2 * (2 * ((L + 4) * (S + 4))) := by rw [Nat.mul_left_comm (L + 4) 2 (S + 4)]
          _ = 4 * ((L + 4) * (S + 4)) := by rw [← Nat.mul_assoc]
      rwa [heq] at hp
    have hmul24 := Nat.mul_le_mul_left 24 hprod
    rw [← Nat.mul_assoc 24 (m + 3) (u + 4), ← Nat.mul_assoc 24 4] at hmul24
    exact Nat.le_trans hmul24 (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 24 * 4 ≤ 128)) hw)
  · intro gs hgl hgs
    obtain ⟨hp, hx⟩ := parity_size_le_mul gs hgl hgs
    have hm : (2 * L + 2 + 1) * (2 * (2 * S + 2) + 6) ≤ 12 * ((L + 4) * (S + 4)) := by
      have h1 : 2 * L + 2 + 1 ≤ 3 * (L + 4) := by omega
      have h2 : 2 * (2 * S + 2) + 6 ≤ 4 * (S + 4) := by omega
      have hp0 := Nat.mul_le_mul h1 h2
      have heq : (3 * (L + 4)) * (4 * (S + 4)) = 12 * ((L + 4) * (S + 4)) := by
        calc (3 * (L + 4)) * (4 * (S + 4))
            = 3 * ((L + 4) * (4 * (S + 4))) := Nat.mul_assoc 3 _ _
          _ = 3 * (4 * ((L + 4) * (S + 4))) := by rw [Nat.mul_left_comm (L + 4) 4 (S + 4)]
          _ = 12 * ((L + 4) * (S + 4)) := by rw [← Nat.mul_assoc]
      rwa [heq] at hp0
    exact ⟨Nat.le_trans hp hm, fun r => Nat.le_trans (hx r) hm⟩

/-- Empty parity axiom `⇒ ¬parityPKT []` (`pktXorEq [] false`) in `2` steps. -/
theorem pkt_xor_nil {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (hd : 1 ≤ d) (hw : 6 ≤ w) :
    PKTDerives cnf avail d w ⟨[], [pktXorEq [] false]⟩ 2 := by
  dsimp only [pktXorEq, pktSigned, parityPKT, oddIndices]
  have h0 : PKTDerives cnf avail d w ⟨[.orList []], []⟩ 1 :=
    PKTDerives.orL [] PKTDerivesL.nil (by pkt_depth) (by pkt_size)
  exact PKTDerives.negR (.orList []) h0 (by pkt_depth) (by pkt_size)

/-- Singleton parity introduction `pktSigned α s ⇒ pktXorEq [α] s`. -/
theorem pkt_xor_singleton {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (α : PKTFormula n) (s : Bool)
    (hd : α.depth + 3 ≤ d) (hw : 128 * ((1 + 4) * (α.size + 4)) ≤ w) :
    PKTDerives cnf avail d w ⟨[pktSigned α s], [pktXorEq [α] s]⟩ 10000 := by
  obtain ⟨h16, hS4, hcons_w, hpar_u⟩ := wunit_bounds (n := n) (L := 1) (S := α.size) hw
  obtain ⟨_, hx0⟩ := hpar_u ([] : List (PKTFormula n)) (Nat.zero_le _)
    (by simp only [PKTFormula.size.sumSize]; omega)
  obtain ⟨_, hx1⟩ := hpar_u [α] (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [PKTFormula.size.sumSize]; omega)
  have hsα := size_pktSigned_le α s
  have hnil := pkt_xor_nil (cnf := cnf) (avail := avail) (d := d) (w := w) (by omega) (by omega)
  have hcons := pkt_xor_cons (cnf := cnf) (avail := avail) (d := d) (w := w)
    α [] s false (by pkt_depth)
    (hcons_w (Nat.zero_le _) (by simp only [PKTFormula.size.sumSize]; omega))
  rw [Bool.xor_false] at hcons
  have hc : PKTDerives cnf avail d w ⟨[pktSigned α s], [pktXorEq [α] s]⟩ _ :=
    PKTDerives.cutGen (pktXorEq [] false) hnil
      (hcons.swapL
        (by have := depth_pktXorEq_le ([] : List (PKTFormula n)) false
            have := depth_pktXorEq_le [α] s; have := depth_pktSigned_eq α s; pkt_depth)
        (by have := hx0 false; have := hx1 s; pkt_size))
      (fun _ hx => by cases hx) (fun _ hx => by cases hx)
      (fun x hx => hx) (fun x hx => hx)
      (Nat.le_trans (depth_pktXorEq_le ([] : List (PKTFormula n)) false) (by pkt_depth))
      (by have := depth_pktXorEq_le [α] s; have := depth_pktSigned_eq α s; pkt_depth)
      (by have := hx0 false; have := hx1 s; pkt_size)
  simp only [List.length_nil] at hc
  exact hc.steps_le (by omega)

/-- Binary parity introduction `pktSigned α s₁, pktSigned β s₂ ⇒ pktXorEq [α, β] (xor s₁ s₂)`. -/
theorem pkt_xor_pair_intro {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (α β : PKTFormula n) (s₁ s₂ : Bool)
    (hd : max α.depth β.depth + 3 ≤ d)
    (hw : 128 * ((2 + 4) * (α.size + β.size + 4)) ≤ w) :
    PKTDerives cnf avail d w
      ⟨[pktSigned α s₁, pktSigned β s₂], [pktXorEq [α, β] (xor s₁ s₂)]⟩ 42000 := by
  obtain ⟨h16, hS4, hcons_w, hpar_u⟩ :=
    wunit_bounds (n := n) (L := 2) (S := α.size + β.size) hw
  obtain ⟨_, hx1⟩ := hpar_u [β] (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [PKTFormula.size.sumSize]; omega)
  obtain ⟨_, hx2⟩ := hpar_u [α, β] (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [PKTFormula.size.sumSize]; omega)
  have hsα := size_pktSigned_le α s₁
  have hsβ := size_pktSigned_le β s₂
  have hsg := pkt_xor_singleton (cnf := cnf) (avail := avail) (d := d) (w := w) β s₂
    (by omega) (Nat.le_trans (Nat.mul_le_mul_left 128 (Nat.mul_le_mul (by omega) (by omega))) hw)
  have hcons := pkt_xor_cons (cnf := cnf) (avail := avail) (d := d) (w := w)
    α [β] s₁ s₂ (by pkt_depth)
    (hcons_w (by simp only [List.length_cons, List.length_nil]; omega)
      (by simp only [PKTFormula.size.sumSize]; omega))
  have hc : PKTDerives cnf avail d w
      ⟨[pktSigned α s₁, pktSigned β s₂], [pktXorEq [α, β] (xor s₁ s₂)]⟩ _ :=
    PKTDerives.cutGen (pktXorEq [β] s₂) hsg
      (hcons.swapL
        (by have := depth_pktXorEq_le [β] s₂; have := depth_pktXorEq_le [α, β] (xor s₁ s₂)
            have := depth_pktSigned_eq α s₁; pkt_depth)
        (by have := hx1 s₂; have := hx2 (xor s₁ s₂); pkt_size))
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ hx => by cases hx)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun x hx => hx)
      (Nat.le_trans (depth_pktXorEq_le [β] s₂) (by pkt_depth))
      (by have := depth_pktXorEq_le [α, β] (xor s₁ s₂)
          have := depth_pktSigned_eq α s₁; have := depth_pktSigned_eq β s₂; pkt_depth)
      (by have := hx1 s₂; have := hx2 (xor s₁ s₂); pkt_size)
  simp only [List.length_cons, List.length_nil] at hc
  exact hc.steps_le (by omega)

/-- Inverse parity cons step `pktSigned φ s₁, pktXorEq (φ :: fs) r ⇒ pktXorEq fs (xor s₁ r)`. -/
theorem pkt_xor_cons_inv {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    {L S : Nat} (φ : PKTFormula n) (fs : List (PKTFormula n)) (s₁ r : Bool)
    (hL : fs.length ≤ 2 * L + 1)
    (hS : PKTFormula.size.sumSize (φ :: fs) ≤ 2 * S + 2)
    (hd : PKTFormula.depth.maxDepth (φ :: fs) + 3 ≤ d)
    (hw : 128 * ((L + 4) * (S + 4)) ≤ w) :
    PKTDerives cnf avail d w
      ⟨[pktSigned φ s₁, pktXorEq (φ :: fs) r], [pktXorEq fs (xor s₁ r)]⟩
      (120 * (fs.length + 3) ^ 4 + 20) := by
  obtain ⟨h16, hS4, hcons_w, hpar_u⟩ := wunit_bounds (n := n) (L := L) (S := S) hw
  have hs_fs : PKTFormula.size.sumSize fs ≤ 2 * S + 2 := by
    simp only [PKTFormula.size.sumSize] at hS; omega
  have hd_fs : PKTFormula.depth.maxDepth fs ≤ PKTFormula.depth.maxDepth (φ :: fs) :=
    Nat.le_max_right _ _
  have hd_φ : φ.depth ≤ PKTFormula.depth.maxDepth (φ :: fs) := Nat.le_max_left _ _
  obtain ⟨hp_fs, hx_fs⟩ := hpar_u fs (by omega) hs_fs
  obtain ⟨hp_cons, hx_cons⟩ := hpar_u (φ :: fs) (by simp only [List.length_cons]; omega) hS
  have hsgn_φ : (pktSigned φ s₁).size ≤ 3 * ((L + 4) * (S + 4)) := by
    have := size_pktSigned_le φ s₁
    have : φ.size ≤ 2 * S + 2 := by simp only [PKTFormula.size.sumSize] at hS; omega
    omega
  let s₂ := xor s₁ r
  have hxor_neg : xor s₁ (!s₂) = !r := by cases s₁ <;> cases r <;> rfl
  have hem : PKTDerives cnf avail d w ⟨[], [pktXorEq fs (!s₂), pktXorEq fs s₂]⟩ 5 :=
    pkt_signed_em_bool (cnf := cnf) (avail := avail) (d := d) (w := w)
      (parityPKT fs) s₂ (Nat.le_trans (depth_parityPKT_le fs) (by omega)) (by omega)
  have hfw := pkt_xor_cons (cnf := cnf) (avail := avail) (d := d) (w := w)
    φ fs s₁ (!s₂) hd (hcons_w (by omega) hS)
  rw [hxor_neg] at hfw
  have hcon0 : PKTDerives cnf avail d w
      ⟨[pktXorEq (φ :: fs) r, pktXorEq (φ :: fs) (!r)], []⟩ 4 :=
    pkt_signed_contra (cnf := cnf) (avail := avail) (d := d) (w := w)
      (parityPKT (φ :: fs)) r (Nat.le_trans (depth_parityPKT_le (φ :: fs)) (by omega)) (by omega)
  have hcon := hcon0.swapL
    (by have := depth_pktXorEq_le (φ :: fs) (!r); have := depth_pktXorEq_le (φ :: fs) r; pkt_depth)
    (by have := hx_cons (!r); have := hx_cons r; pkt_size)
  have hc1 : PKTDerives cnf avail d w
      ⟨[pktXorEq fs (!s₂), pktSigned φ s₁, pktXorEq (φ :: fs) r], []⟩ _ :=
    PKTDerives.cutGen (pktXorEq (φ :: fs) (!r)) hfw hcon
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
      (fun _ hx => by cases hx)
      (fun x hx => by
        rw [List.mem_singleton.mp hx]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun _ hx => by cases hx)
      (Nat.le_trans (depth_pktXorEq_le (φ :: fs) (!r)) (by omega))
      (by have := depth_pktXorEq_le fs (!s₂); have := depth_pktXorEq_le (φ :: fs) r
          have := depth_pktSigned_eq φ s₁; pkt_depth)
      (by have := hx_fs (!s₂); have := hx_cons r; have := hx_cons (!r); pkt_size)
  have hc2 : PKTDerives cnf avail d w
      ⟨[pktSigned φ s₁, pktXorEq (φ :: fs) r], [pktXorEq fs s₂]⟩ _ :=
    PKTDerives.cutGen (pktXorEq fs (!s₂)) hem hc1
      (fun _ hx => by cases hx) (fun x hx => hx)
      (fun x hx => hx) (fun _ hx => by cases hx)
      (Nat.le_trans (depth_pktXorEq_le fs (!s₂)) (by omega))
      (by have := depth_pktXorEq_le (φ :: fs) r; have := depth_pktXorEq_le fs s₂
          have := depth_pktSigned_eq φ s₁; pkt_depth)
      (by have := hx_cons r; have := hx_fs s₂; have := hx_fs (!s₂); pkt_size)
  exact hc2.steps_le (by omega)

/-- Binary parity elimination `pktXorEq [α, β] (xor s₁ s₂), pktSigned α s₁ ⇒ pktSigned β s₂`. -/
theorem pkt_xor_pair_elim {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (α β : PKTFormula n) (s₁ s₂ : Bool)
    (hd : max α.depth β.depth + 3 ≤ d)
    (hw : 128 * ((2 + 4) * (α.size + β.size + 4)) ≤ w) :
    PKTDerives cnf avail d w
      ⟨[pktXorEq [α, β] (xor s₁ s₂), pktSigned α s₁], [pktSigned β s₂]⟩ 55000 := by
  obtain ⟨h16, hS4, _, hpar_u⟩ :=
    wunit_bounds (n := n) (L := 2) (S := α.size + β.size) hw
  obtain ⟨hp1, hx1⟩ := hpar_u [β] (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [PKTFormula.size.sumSize]; omega)
  obtain ⟨_, hx2⟩ := hpar_u [α, β] (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [PKTFormula.size.sumSize]; omega)
  have hsα := size_pktSigned_le α s₁
  have hsβ := size_pktSigned_le β s₂
  have hsβn := size_pktSigned_le β (!s₂)
  have hinv := pkt_xor_cons_inv (cnf := cnf) (avail := avail) (d := d) (w := w)
    (L := 2) (S := α.size + β.size) α [β] s₁ (xor s₁ s₂)
    (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [PKTFormula.size.sumSize]; omega) (by pkt_depth) hw
  have hxor_cancel : xor s₁ (xor s₁ s₂) = s₂ := by cases s₁ <;> cases s₂ <;> rfl
  rw [hxor_cancel] at hinv
  have hsg := pkt_xor_singleton (cnf := cnf) (avail := avail) (d := d) (w := w) β (!s₂)
    (by omega) (Nat.le_trans (Nat.mul_le_mul_left 128 (Nat.mul_le_mul (by omega) (by omega))) hw)
  have hcon0 : PKTDerives cnf avail d w ⟨[pktXorEq [β] s₂, pktXorEq [β] (!s₂)], []⟩ 4 :=
    pkt_signed_contra (cnf := cnf) (avail := avail) (d := d) (w := w)
      (parityPKT [β]) s₂ (Nat.le_trans (depth_parityPKT_le [β]) (by pkt_depth)) (by omega)
  have hcon := hcon0.swapL
    (by have := depth_pktXorEq_le [β] (!s₂); have := depth_pktXorEq_le [β] s₂; pkt_depth)
    (by have := hx1 (!s₂); have := hx1 s₂; pkt_size)
  have hc1 : PKTDerives cnf avail d w ⟨[pktSigned β (!s₂), pktXorEq [β] s₂], []⟩ _ :=
    PKTDerives.cutGen (pktXorEq [β] (!s₂)) hsg hcon
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun _ hx => by cases hx)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ hx => by cases hx)
      (Nat.le_trans (depth_pktXorEq_le [β] (!s₂)) (by pkt_depth))
      (by have := depth_pktSigned_eq β (!s₂); have := depth_pktXorEq_le [β] s₂; pkt_depth)
      (by have := hx1 s₂; have := hx1 (!s₂); pkt_size)
  have hemβ : PKTDerives cnf avail d w ⟨[], [pktSigned β (!s₂), pktSigned β s₂]⟩ 5 :=
    pkt_signed_em_bool (cnf := cnf) (avail := avail) (d := d) (w := w) β s₂ (by omega) (by omega)
  have hc2 : PKTDerives cnf avail d w ⟨[pktXorEq [β] s₂], [pktSigned β s₂]⟩ _ :=
    PKTDerives.cutGen (pktSigned β (!s₂)) hemβ hc1
      (fun _ hx => by cases hx) (fun x hx => hx)
      (fun x hx => hx) (fun _ hx => by cases hx)
      (by rw [depth_pktSigned_eq]; omega)
      (by have := depth_pktXorEq_le [β] s₂; have := depth_pktSigned_eq β s₂; pkt_depth)
      (by have := hx1 s₂; pkt_size)
  have hc3 : PKTDerives cnf avail d w
      ⟨[pktXorEq [α, β] (xor s₁ s₂), pktSigned α s₁], [pktSigned β s₂]⟩ _ :=
    PKTDerives.cutGen (pktXorEq [β] s₂) hinv hc2
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
      (fun _ hx => by cases hx)
      (fun _ hx => by cases hx) (fun x hx => hx)
      (Nat.le_trans (depth_pktXorEq_le [β] s₂) (by pkt_depth))
      (by have := depth_pktXorEq_le [α, β] (xor s₁ s₂)
          have := depth_pktSigned_eq α s₁; have := depth_pktSigned_eq β s₂; pkt_depth)
      (by have := hx2 (xor s₁ s₂); have := hx1 s₂; pkt_size)
  simp only [List.length_cons, List.length_nil] at hc3
  exact hc3.steps_le (by omega)

private def xorAppendPair {n : Nat} (fs gs : List (PKTFormula n)) (r₂ : Bool) :
    List (PKTSequent n) :=
  [⟨[pktXorEq fs false, pktXorEq gs r₂], [pktXorEq (fs ++ gs) r₂]⟩,
   ⟨[pktXorEq fs true, pktXorEq gs r₂], [pktXorEq (fs ++ gs) (!r₂)]⟩]

private theorem mem_xorAppendPair {n : Nat} (fs gs : List (PKTFormula n)) (r₁ r₂ : Bool) :
    (⟨[pktXorEq fs r₁, pktXorEq gs r₂], [pktXorEq (fs ++ gs) (xor r₁ r₂)]⟩ : PKTSequent n) ∈
      xorAppendPair fs gs r₂ := by
  cases r₁
  · rw [Bool.false_xor]; exact List.mem_cons_self
  · rw [Bool.true_xor]; exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem pkt_xor_append_pair {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w L S : Nat} :
    ∀ (fs gs : List (PKTFormula n)) (r₂ : Bool),
      (fs ++ gs).length ≤ 2 * L + 2 →
      PKTFormula.size.sumSize (fs ++ gs) ≤ 2 * S + 2 →
      PKTFormula.depth.maxDepth (fs ++ gs) + 3 ≤ d →
      128 * ((L + 4) * (S + 4)) ≤ w →
      PKTDerivesL cnf avail d w (xorAppendPair fs gs r₂)
        ((fs.length + 1) * (1100 * ((fs ++ gs).length + 4) ^ 4))
  | [], gs, r₂, hL, hS, hd, hw => by
      simp only [List.nil_append, List.length_nil, Nat.zero_add, Nat.one_mul] at hL hS hd ⊢
      obtain ⟨h16, _, _, hpar_u⟩ := wunit_bounds (n := n) (L := L) (S := S) hw
      obtain ⟨_, hx0⟩ := hpar_u ([] : List (PKTFormula n))
        (by simp only [List.length_nil]; omega) (by simp only [PKTFormula.size.sumSize]; omega)
      obtain ⟨_, hxg⟩ := hpar_u gs hL hS
      have h_f : PKTDerives cnf avail d w
          ⟨[pktXorEq [] false, pktXorEq gs r₂], [pktXorEq gs r₂]⟩ 2 :=
        PKTDerives.ax (pktXorEq gs r₂) (List.mem_cons_of_mem _ List.mem_cons_self)
          List.mem_cons_self
          (by have := depth_pktXorEq_le ([] : List (PKTFormula n)) false
              have := depth_pktXorEq_le gs r₂; pkt_depth)
          (by have := hx0 false; have := hxg r₂; pkt_size)
      have h_bot : PKTDerives cnf avail d w ⟨[.orList []], []⟩ 1 :=
        PKTDerives.orL [] PKTDerivesL.nil (by pkt_depth) (by pkt_size)
      have h_t : PKTDerives cnf avail d w
          ⟨[pktXorEq [] true, pktXorEq gs r₂], [pktXorEq gs (!r₂)]⟩ 2 :=
        PKTDerives.struct h_bot
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun _ hx => by cases hx)
          (by have := depth_pktXorEq_le ([] : List (PKTFormula n)) true
              have := depth_pktXorEq_le gs r₂
              have := depth_pktXorEq_le gs (!r₂); pkt_depth)
          (by have := hx0 true; have := hxg r₂; have := hxg (!r₂); pkt_size)
      have hpair := PKTDerivesL.cons h_f (PKTDerivesL.cons h_t PKTDerivesL.nil)
      have hp4 : 256 ≤ (gs.length + 4) ^ 4 :=
        Nat.pow_le_pow_left (show 4 ≤ gs.length + 4 by omega) 4
      exact hpair.steps_le (by omega)
  | φ :: fs, gs, r₂, hL, hS, hd, hw => by
      simp only [List.cons_append, List.length_cons, PKTFormula.depth.maxDepth,
        PKTFormula.size.sumSize] at hL hS hd
      have hmd_fg := PKTFormula.maxDepth_append fs gs
      have hφ_pos : 1 ≤ φ.size := PKTFormula.size_pos φ
      have hd1 : φ.depth + 3 ≤ d := by omega
      have hd2 : PKTFormula.depth.maxDepth (fs ++ gs) + 3 ≤ d := by omega
      have ih := pkt_xor_append_pair (cnf := cnf) (avail := avail) (d := d) (w := w)
        (L := L) (S := S) fs gs r₂ (by omega) (by omega) hd2 hw
      let av' := xorAppendPair fs gs r₂ ++ avail
      obtain ⟨h16, hS4, hcons_w, hpar_u⟩ := wunit_bounds (n := n) (L := L) (S := S) hw
      have hfs_len : fs.length ≤ 2 * L + 1 := by
        rw [List.length_append] at hL; omega
      have hfs_sz : PKTFormula.size.sumSize (φ :: fs) ≤ 2 * S + 2 := by
        simp only [PKTFormula.size.sumSize]
        rw [PKTFormula.sumSize_append] at hS; omega
      have hfs_d : PKTFormula.depth.maxDepth (φ :: fs) + 3 ≤ d := by
        simp only [PKTFormula.depth.maxDepth]; omega
      obtain ⟨_, hx_fs⟩ := hpar_u fs (by omega)
        (by rw [PKTFormula.sumSize_append] at hS; omega)
      obtain ⟨_, hx_cfs⟩ := hpar_u (φ :: fs) (by simp only [List.length_cons]; omega) hfs_sz
      obtain ⟨_, hx_gs⟩ := hpar_u gs (by rw [List.length_append] at hL; omega)
        (by rw [PKTFormula.sumSize_append] at hS; omega)
      obtain ⟨_, hx_fg⟩ := hpar_u (fs ++ gs) (by omega) (by omega)
      obtain ⟨_, hx_cfg⟩ := hpar_u (φ :: (fs ++ gs))
        (by simp only [List.length_cons]; omega)
        (by simp only [PKTFormula.size.sumSize]; omega)
      have hsgn_φ : ∀ b, (pktSigned φ b).size ≤ 3 * ((L + 4) * (S + 4)) := fun b => by
        have := size_pktSigned_le φ b; omega
      have hbranchOne : ∀ (r₁ b : Bool),
          PKTDerives cnf av' d w
            ⟨[pktSigned φ b, pktXorEq (φ :: fs) r₁, pktXorEq gs r₂],
              [pktXorEq ((φ :: fs) ++ gs) (xor r₁ r₂)]⟩
            (250 * ((φ :: (fs ++ gs)).length + 4) ^ 4) := fun r₁ b => by
        have h1 := pkt_xor_cons_inv (cnf := cnf) (avail := av') (d := d) (w := w)
          (L := L) (S := S) φ fs b r₁ hfs_len hfs_sz hfs_d hw
        have h2 : PKTDerives cnf av' d w
            ⟨[pktXorEq fs (xor b r₁), pktXorEq gs r₂],
              [pktXorEq (fs ++ gs) (xor (xor b r₁) r₂)]⟩ 0 :=
          PKTDerives.avail_mem (List.mem_append_left _ (mem_xorAppendPair fs gs (xor b r₁) r₂))
        have h3 := pkt_xor_cons (cnf := cnf) (avail := av') (d := d) (w := w)
          φ (fs ++ gs) b (xor (xor b r₁) r₂)
          (by simp only [PKTFormula.depth.maxDepth]; omega)
          (hcons_w (by omega) (by simp only [PKTFormula.size.sumSize]; omega))
        have hxor_id : xor b (xor (xor b r₁) r₂) = xor r₁ r₂ := by
          cases b <;> cases r₁ <;> cases r₂ <;> rfl
        rw [hxor_id] at h3
        have hc1 : PKTDerives cnf av' d w
            ⟨[pktSigned φ b, pktXorEq (φ :: fs) r₁, pktXorEq gs r₂],
              [pktXorEq (fs ++ gs) (xor (xor b r₁) r₂)]⟩ _ :=
          PKTDerives.cutGen (pktXorEq fs (xor b r₁)) h1 h2
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · rw [List.mem_singleton.mp hx']; exact List.mem_cons_of_mem _ List.mem_cons_self)
            (fun _ hx => by cases hx)
            (fun x hx => by
              rw [List.mem_singleton.mp hx]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (fun x hx => hx)
            (Nat.le_trans (depth_pktXorEq_le fs (xor b r₁)) (by omega))
            (by have := depth_pktXorEq_le (φ :: fs) r₁; have := depth_pktXorEq_le gs r₂
                have := depth_pktXorEq_le (fs ++ gs) (xor (xor b r₁) r₂)
                have := depth_pktSigned_eq φ b; pkt_depth)
            (by have := hsgn_φ b; have := hx_cfs r₁; have := hx_gs r₂
                have := hx_fg (xor (xor b r₁) r₂); have := hx_fs (xor b r₁); pkt_size)
        have hc2 : PKTDerives cnf av' d w
            ⟨[pktSigned φ b, pktXorEq (φ :: fs) r₁, pktXorEq gs r₂],
              [pktXorEq (φ :: (fs ++ gs)) (xor r₁ r₂)]⟩ _ :=
          PKTDerives.cutGen (pktXorEq (fs ++ gs) (xor (xor b r₁) r₂)) hc1
            (h3.swapL
              (by have := depth_pktXorEq_le (fs ++ gs) (xor (xor b r₁) r₂)
                  have := depth_pktXorEq_le (φ :: (fs ++ gs)) (xor r₁ r₂)
                  have := depth_pktSigned_eq φ b; pkt_depth)
              (by have := hsgn_φ b; have := hx_fg (xor (xor b r₁) r₂)
                  have := hx_cfg (xor r₁ r₂); pkt_size))
            (fun x hx => hx) (fun _ hx => by cases hx)
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
            (fun x hx => hx)
            (Nat.le_trans (depth_pktXorEq_le (fs ++ gs) (xor (xor b r₁) r₂)) (by omega))
            (by have := depth_pktXorEq_le (φ :: fs) r₁; have := depth_pktXorEq_le gs r₂
                have := depth_pktXorEq_le (φ :: (fs ++ gs)) (xor r₁ r₂)
                have := depth_pktSigned_eq φ b; pkt_depth)
            (by have := hsgn_φ b; have := hx_cfs r₁; have := hx_gs r₂
                have := hx_cfg (xor r₁ r₂); have := hx_fg (xor (xor b r₁) r₂); pkt_size)
        have hp1 : (fs.length + 3) ^ 4 ≤ ((φ :: (fs ++ gs)).length + 4) ^ 4 :=
          Nat.pow_le_pow_left (by simp only [List.length_cons, List.length_append]; omega) 4
        have hp2 : ((fs ++ gs).length + 3) ^ 4 ≤ ((φ :: (fs ++ gs)).length + 4) ^ 4 :=
          Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 4
        have hp4 : 256 ≤ ((φ :: (fs ++ gs)).length + 4) ^ 4 :=
          Nat.pow_le_pow_left (show 4 ≤ (φ :: (fs ++ gs)).length + 4 by
            simp only [List.length_cons]; omega) 4
        have hm1 := Nat.mul_le_mul_left 120 hp1
        have hm2 := Nat.mul_le_mul_left 120 hp2
        simpa only [List.cons_append] using hc2.steps_le (by omega)
      have hstepOne : ∀ r₁ : Bool,
          PKTDerives cnf av' d w
            ⟨[pktXorEq (φ :: fs) r₁, pktXorEq gs r₂],
              [pktXorEq ((φ :: fs) ++ gs) (xor r₁ r₂)]⟩
            (520 * ((φ :: (fs ++ gs)).length + 4) ^ 4) := fun r₁ => by
        have hem := pkt_signed_em (cnf := cnf) (avail := av') (d := d) (w := w)
          φ (by omega) (by omega)
        have hbT := hbranchOne r₁ true
        have hbF := hbranchOne r₁ false
        have hc1 : PKTDerives cnf av' d w
            ⟨[pktXorEq (φ :: fs) r₁, pktXorEq gs r₂],
              [pktSigned φ false, pktXorEq ((φ :: fs) ++ gs) (xor r₁ r₂)]⟩ _ :=
          PKTDerives.cutGen (pktSigned φ true) hem hbT
            (fun _ hx => by cases hx)
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
            (fun x hx => hx)
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            (by rw [depth_pktSigned_eq]; omega)
            (by simp only [List.cons_append]
                have := depth_pktXorEq_le (φ :: fs) r₁; have := depth_pktXorEq_le gs r₂
                have := depth_pktXorEq_le (φ :: (fs ++ gs)) (xor r₁ r₂)
                have := depth_pktSigned_eq φ false; pkt_depth)
            (by simp only [List.cons_append]
                have := hsgn_φ true; have := hsgn_φ false; have := hx_cfs r₁
                have := hx_gs r₂; have := hx_cfg (xor r₁ r₂); pkt_size)
        have hc2 : PKTDerives cnf av' d w
            ⟨[pktXorEq (φ :: fs) r₁, pktXorEq gs r₂],
              [pktXorEq ((φ :: fs) ++ gs) (xor r₁ r₂)]⟩ _ :=
          PKTDerives.cutGen (pktSigned φ false) hc1 hbF
            (fun x hx => hx) (fun x hx => hx)
            (fun x hx => hx) (fun x hx => hx)
            (by rw [depth_pktSigned_eq]; omega)
            (by simp only [List.cons_append]
                have := depth_pktXorEq_le (φ :: fs) r₁; have := depth_pktXorEq_le gs r₂
                have := depth_pktXorEq_le (φ :: (fs ++ gs)) (xor r₁ r₂); pkt_depth)
            (by simp only [List.cons_append]
                have := hsgn_φ false; have := hx_cfs r₁; have := hx_gs r₂
                have := hx_cfg (xor r₁ r₂); pkt_size)
        have hp4 : 256 ≤ ((φ :: (fs ++ gs)).length + 4) ^ 4 :=
          Nat.pow_le_pow_left (show 4 ≤ (φ :: (fs ++ gs)).length + 4 by
            simp only [List.length_cons]; omega) 4
        exact hc2.steps_le (by omega)
      have hpF := hstepOne false
      rw [Bool.false_xor] at hpF
      have hpT := hstepOne true
      rw [Bool.true_xor] at hpT
      have hpair := PKTDerivesL.cons hpF (PKTDerivesL.cons hpT PKTDerivesL.nil)
      have hp_mono : ((fs ++ gs).length + 4) ^ 4 ≤ ((φ :: (fs ++ gs)).length + 4) ^ 4 :=
        Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 4
      have hih_le : (fs.length + 1) * (1100 * ((fs ++ gs).length + 4) ^ 4) ≤
          (fs.length + 1) * (1100 * ((φ :: (fs ++ gs)).length + 4) ^ 4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 1100 hp_mono)
      have htot := PKTDerivesL.chain (ih.steps_le hih_le) hpair
      simp only [List.cons_append, List.length_cons] at htot ⊢
      refine htot.steps_le ?_
      rw [Nat.succ_mul (fs.length + 1) _]
      omega

/-- **Constant-Depth Parity Append (`pkt_xor_append`):**
Derives `pktXorEq fs r₁, pktXorEq gs r₂ ⇒ pktXorEq (fs ++ gs) (xor r₁ r₂)` in polynomial steps
(`O(|fs| · |fs ++ gs|^4)`) via memoized `PKTDerivesL` pairs. -/
theorem pkt_xor_append {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w L S : Nat}
    (fs gs : List (PKTFormula n)) (r₁ r₂ : Bool)
    (hL : (fs ++ gs).length ≤ 2 * L + 2)
    (hS : PKTFormula.size.sumSize (fs ++ gs) ≤ 2 * S + 2)
    (hd : PKTFormula.depth.maxDepth (fs ++ gs) + 3 ≤ d)
    (hw : 128 * ((L + 4) * (S + 4)) ≤ w) :
    PKTDerives cnf avail d w
      ⟨[pktXorEq fs r₁, pktXorEq gs r₂], [pktXorEq (fs ++ gs) (xor r₁ r₂)]⟩
      ((fs.length + 1) * (1100 * ((fs ++ gs).length + 4) ^ 4)) :=
  (pkt_xor_append_pair fs gs r₂ hL hS hd hw).subset fun _ h => by
    rw [List.mem_singleton.mp h]; exact mem_xorAppendPair fs gs r₁ r₂

/-- Exact-count permutation rule `xs.Perm ys ⊢ Ex_j(xs) ⇒ Ex_j(ys)` (`j ≤ |xs|`). -/
theorem pkt_ex_of_perm {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w L S : Nat}
    (j : Nat) {xs ys : List (PKTFormula n)} (hp : xs.Perm ys) (hj : j ≤ xs.length)
    (_hL : xs.length ≤ 2 * L + 2) (hS : PKTFormula.size.sumSize xs ≤ 2 * S + 2)
    (hd : PKTFormula.depth.maxDepth xs + 2 ≤ d)
    (hw : 128 * ((L + 4) * (S + 4)) ≤ w) :
    PKTDerives cnf avail d w ⟨[exFormula j xs], [exFormula j ys]⟩
      (400 * (xs.length + 4) ^ 4) := by
  obtain ⟨h16, hS4, _, _⟩ := wunit_bounds (n := n) (L := L) (S := S) hw
  have hlen_eq : xs.length = ys.length := hp.length_eq
  have hsum_eq : PKTFormula.size.sumSize xs = PKTFormula.size.sumSize ys :=
    PKTFormula.sumSize_perm hp
  have hd_eq : PKTFormula.depth.maxDepth xs = PKTFormula.depth.maxDepth ys :=
    maxDepth_perm hp
  have hM1 : 1 ≤ xs.length + 4 := by omega
  have hA : xs.length + 1 ≤ 1 * (xs.length + 4) ^ 1 := by rw [Nat.pow_one, Nat.one_mul]; omega
  have hB : xs.length + 4 ≤ 1 * (xs.length + 4) ^ 1 := by rw [Nat.pow_one, Nat.one_mul]
  have hJ1 : j + 1 ≤ 1 * (xs.length + 4) ^ 1 := by rw [Nat.pow_one, Nat.one_mul]; omega
  have hJ2 : j + 1 + 1 ≤ 1 * (xs.length + 4) ^ 1 := by rw [Nat.pow_one, Nat.one_mul]; omega
  have hp4_ge : 256 ≤ (xs.length + 4) ^ 4 :=
    Nat.pow_le_pow_left (show 4 ≤ xs.length + 4 by omega) 4
  have hpA : 160 * (xs.length + 1) * (xs.length + 4) * (xs.length + 4) * (j + 1) ≤
      160 * (xs.length + 4) ^ 4 := by
    have ha : 160 * (xs.length + 1) * (xs.length + 4) * (xs.length + 4) * (j + 1) =
        160 * ((((xs.length + 1) * (xs.length + 4)) * (xs.length + 4)) * (j + 1)) := by
      simp only [Nat.mul_assoc]
    rw [ha]
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_left 160 (npow_mul_sim (npow_mul_sim (npow_mul_sim hA hB) hB) hJ1)
  have hpB : 160 * (xs.length + 1) * (xs.length + 4) * (xs.length + 4) * (j + 1 + 1) ≤
      160 * (xs.length + 4) ^ 4 := by
    have ha : 160 * (xs.length + 1) * (xs.length + 4) * (xs.length + 4) * (j + 1 + 1) =
        160 * ((((xs.length + 1) * (xs.length + 4)) * (xs.length + 4)) * (j + 1 + 1)) := by
      simp only [Nat.mul_assoc]
    rw [ha]
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_left 160 (npow_mul_sim (npow_mul_sim (npow_mul_sim hA hB) hB) hJ2)
  have hge := pkt_ex_elim_ge (cnf := cnf) (avail := avail) (d := d) (w := w)
    j xs hd (by omega)
  have hp1 := (pkt_th_of_perm (cnf := cnf) (avail := avail) (d := d) (w := w)
    j hp (by omega) (by omega)).steps_le hpA
  have hL_br := PKTDerives.chain1 hge hp1 (by pkt_depth) (by pkt_size)
  have hp2_raw := pkt_th_of_perm (cnf := cnf) (avail := avail) (d := d) (w := w)
    (j + 1) hp.symm (by omega) (by omega)
  rw [← hlen_eq] at hp2_raw
  have hp2 := hp2_raw.steps_le hpB
  have hlt := (pkt_ex_elim_lt (cnf := cnf) (avail := avail) (d := d) (w := w)
    j xs hd (by omega)).swapL (by pkt_depth) (by pkt_size)
  have hc_lt : PKTDerives cnf avail d w ⟨[.th (j + 1) ys, exFormula j xs], []⟩
      (160 * (xs.length + 4) ^ 4 + 10) :=
    (PKTDerives.cutGen (.th (j + 1) xs) hp2 hlt
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun _ hx => by cases hx)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ hx => by cases hx)
      (by pkt_depth) (by pkt_depth) (by pkt_size)).steps_le (by omega)
  have hR_br := PKTDerives.negR (.th (j + 1) ys) hc_lt (by pkt_depth) (by pkt_size)
  have hL_bd := hL_br.steps_le (show _ ≤ 170 * (xs.length + 4) ^ 4 by omega)
  have hR_bd := hR_br.steps_le (show _ ≤ 170 * (xs.length + 4) ^ 4 by omega)
  have hand := PKTDerives.andR [.th j ys, .neg (.th (j + 1) ys)]
    (PKTDerivesL.cons hL_bd (PKTDerivesL.cons hR_bd PKTDerivesL.nil))
    (by pkt_depth) (by pkt_size)
  exact hand.steps_le (by omega)

/-- Signed parity permutation rule `xs.Perm ys ⊢ pktXorEq xs r ⇒ pktXorEq ys r`. -/
theorem pkt_xorEq_perm {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w L S : Nat}
    (r : Bool) {xs ys : List (PKTFormula n)} (hp : xs.Perm ys)
    (hL : xs.length ≤ 2 * L + 2) (hS : PKTFormula.size.sumSize xs ≤ 2 * S + 2)
    (hd : PKTFormula.depth.maxDepth xs + 3 ≤ d)
    (hw : 128 * ((L + 4) * (S + 4)) ≤ w) :
    PKTDerives cnf avail d w ⟨[pktXorEq xs r], [pktXorEq ys r]⟩
      (410 * (xs.length + 4) ^ 5) := by
  obtain ⟨h16, hS4, _, hpar_u⟩ := wunit_bounds (n := n) (L := L) (S := S) hw
  have hlen_eq : xs.length = ys.length := hp.length_eq
  have hsum_eq : PKTFormula.size.sumSize xs = PKTFormula.size.sumSize ys :=
    PKTFormula.sumSize_perm hp
  have hd_eq : PKTFormula.depth.maxDepth xs = PKTFormula.depth.maxDepth ys :=
    maxDepth_perm hp
  obtain ⟨hp_xs, hx_xs⟩ := hpar_u xs hL hS
  obtain ⟨hp_ys, hx_ys⟩ := hpar_u ys (by omega) (by omega)
  have hpar_core : ∀ {u v : List (PKTFormula n)}, u.Perm v →
      u.length = xs.length →
      PKTFormula.size.sumSize u = PKTFormula.size.sumSize xs →
      PKTFormula.depth.maxDepth u = PKTFormula.depth.maxDepth xs →
      (parityPKT u).size ≤ 12 * ((L + 4) * (S + 4)) →
      (parityPKT v).size ≤ 12 * ((L + 4) * (S + 4)) →
      PKTDerives cnf avail d w ⟨[parityPKT u], [parityPKT v]⟩
        ((400 * (xs.length + 4) ^ 4 + 2) * (xs.length + 1) + 1) := by
    intro u v huv hul hus hud hsz_u hsz_v
    have hdv : PKTFormula.depth.maxDepth v = PKTFormula.depth.maxDepth xs :=
      (maxDepth_perm huv).symm.trans hud
    have hm : PKTDerivesL cnf avail d w
        (((oddIndices u.length).map fun j => exFormula j u).map
          fun f => ⟨[f], [parityPKT v]⟩)
        ((400 * (u.length + 4) ^ 4 + 2) * (oddIndices u.length).length) := by
      rw [List.map_map]
      exact PKTDerivesL.of_forall_mem (avail := avail) (d := d) (w := w) (cnf := cnf)
        (oddIndices u.length)
        (fun j => ⟨[exFormula j u], [parityPKT v]⟩)
        (400 * (u.length + 4) ^ 4 + 2)
        (fun j hj => by
          obtain ⟨hj_le, hodd⟩ := mem_oddIndices.mp hj
          have hex := pkt_ex_of_perm (cnf := cnf) (avail := avail) (d := d) (w := w)
            (L := L) (S := S) j huv hj_le (by omega) (by omega) (by omega) hw
          have hmem : exFormula j v ∈ (oddIndices v.length).map (fun i => exFormula i v) :=
            List.mem_map.mpr ⟨j, mem_oddIndices.mpr ⟨by rw [← huv.length_eq]; exact hj_le, hodd⟩, rfl⟩
          exact (PKTDerives.orR_mem hmem hex
            (by have := depth_parityPKT_le v
                change (⟨[exFormula j u], [parityPKT v]⟩ : PKTSequent n).depth ≤ d; pkt_depth)
            (by change (⟨[exFormula j u], [parityPKT v]⟩ : PKTSequent n).size ≤ w; pkt_size)).steps_le
            (by omega))
    have hor : PKTDerives cnf avail d w ⟨[parityPKT u], [parityPKT v]⟩
        ((400 * (u.length + 4) ^ 4 + 2) * (oddIndices u.length).length + 1) :=
      PKTDerives.orL ((oddIndices u.length).map fun j => exFormula j u) hm
        (by have := depth_parityPKT_le u; have := depth_parityPKT_le v
            change (⟨[parityPKT u], [parityPKT v]⟩ : PKTSequent n).depth ≤ d; pkt_depth)
        (by change (⟨[parityPKT u], [parityPKT v]⟩ : PKTSequent n).size ≤ w; pkt_size)
    rw [hul] at hor
    have hmul := Nat.mul_le_mul_left (400 * (xs.length + 4) ^ 4 + 2)
      (length_oddIndices_le xs.length)
    exact hor.steps_le (by omega)
  have hM1 : 1 ≤ xs.length + 4 := by omega
  have hstep_bd : (400 * (xs.length + 4) ^ 4 + 2) * (xs.length + 1) + 4 ≤
      410 * (xs.length + 4) ^ 5 := by
    have hp4 : 256 ≤ (xs.length + 4) ^ 4 :=
      Nat.pow_le_pow_left (show 4 ≤ xs.length + 4 by omega) 4
    have hA : 400 * (xs.length + 4) ^ 4 + 2 ≤ 402 * (xs.length + 4) ^ 4 := by omega
    have hB : xs.length + 1 ≤ 1 * (xs.length + 4) ^ 1 := by rw [Nat.pow_one, Nat.one_mul]; omega
    have hp5 : 1 ≤ (xs.length + 4) ^ 5 := Nat.pow_pos hM1
    have hprod : (400 * (xs.length + 4) ^ 4 + 2) * (xs.length + 1) ≤
        402 * (xs.length + 4) ^ 5 := by
      simpa only [Nat.mul_one] using npow_mul_sim hA hB
    omega
  cases r with
  | true =>
      exact (hpar_core hp rfl rfl rfl hp_xs hp_ys).steps_le (by omega)
  | false =>
      have hrev := hpar_core hp.symm hlen_eq.symm hsum_eq.symm hd_eq.symm hp_ys hp_xs
      have hnl := PKTDerives.negL (parityPKT xs) hrev
        (by have := depth_parityPKT_le xs; have := depth_parityPKT_le ys; pkt_depth)
        (by pkt_size)
      have hsw := hnl.swapL
        (by have := depth_parityPKT_le xs; have := depth_parityPKT_le ys; pkt_depth)
        (by pkt_size)
      have hnr := PKTDerives.negR (parityPKT ys) hsw
        (by have := depth_parityPKT_le xs; have := depth_parityPKT_le ys; pkt_depth)
        (by pkt_size)
      exact hnr.steps_le (by omega)

private theorem pkt_xor_dup_false {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w L S : Nat} {k : Nat}
    (ψ : PKTFormula n) (ys : List (PKTFormula n))
    (hbase : PKTDerives cnf avail d w ⟨[], [pktXorEq ys false]⟩ k)
    (hL : (ψ :: ψ :: ys).length ≤ 2 * L + 2)
    (hS : PKTFormula.size.sumSize (ψ :: ψ :: ys) ≤ 2 * S + 2)
    (hd : PKTFormula.depth.maxDepth (ψ :: ψ :: ys) + 3 ≤ d)
    (hw : 128 * ((L + 4) * (S + 4)) ≤ w) :
    PKTDerives cnf avail d w ⟨[], [pktXorEq (ψ :: ψ :: ys) false]⟩
      (k + 500 * ((ψ :: ψ :: ys).length + 4) ^ 4) := by
  obtain ⟨h16, hS4, hcons_w, hpar_u⟩ := wunit_bounds (n := n) (L := L) (S := S) hw
  simp only [List.length_cons, PKTFormula.size.sumSize, PKTFormula.depth.maxDepth] at hL hS hd
  have hψ_pos : 1 ≤ ψ.size := PKTFormula.size_pos ψ
  obtain ⟨_, hx0⟩ := hpar_u ys (by omega) (by omega)
  obtain ⟨_, hx1⟩ := hpar_u (ψ :: ys) (by simp only [List.length_cons]; omega)
    (by simp only [PKTFormula.size.sumSize]; omega)
  obtain ⟨_, hx2⟩ := hpar_u (ψ :: ψ :: ys) (by simp only [List.length_cons]; omega)
    (by simp only [PKTFormula.size.sumSize]; omega)
  have hsgn_ψ : ∀ b, (pktSigned ψ b).size ≤ 3 * ((L + 4) * (S + 4)) := fun b => by
    have := size_pktSigned_le ψ b; omega
  let av' := [⟨[], [pktXorEq ys false]⟩] ++ avail
  have hbr : ∀ b : Bool,
      PKTDerives cnf av' d w ⟨[pktSigned ψ b], [pktXorEq (ψ :: ψ :: ys) false]⟩
        (245 * ((ψ :: ψ :: ys).length + 4) ^ 4) := fun b => by
    have hav : PKTDerives cnf av' d w ⟨[], [pktXorEq ys false]⟩ 0 :=
      PKTDerives.avail_mem (List.mem_append_left _ List.mem_cons_self)
    have hc_a := pkt_xor_cons (cnf := cnf) (avail := av') (d := d) (w := w)
      ψ ys b false (by simp only [PKTFormula.depth.maxDepth]; omega)
      (hcons_w (by omega) (by simp only [PKTFormula.size.sumSize]; omega))
    rw [Bool.xor_false] at hc_a
    have hm1 : PKTDerives cnf av' d w ⟨[pktSigned ψ b], [pktXorEq (ψ :: ys) b]⟩ _ :=
      PKTDerives.cutGen (pktXorEq ys false) hav
        (hc_a.swapL
          (by have := depth_pktXorEq_le ys false; have := depth_pktXorEq_le (ψ :: ys) b
              have := depth_pktSigned_eq ψ b; pkt_depth)
          (by have := hsgn_ψ b; have := hx0 false; have := hx1 b; pkt_size))
        (fun _ hx => by cases hx) (fun _ hx => by cases hx)
        (fun x hx => hx) (fun x hx => hx)
        (Nat.le_trans (depth_pktXorEq_le ys false) (by omega))
        (by have := depth_pktXorEq_le (ψ :: ys) b; have := depth_pktSigned_eq ψ b; pkt_depth)
        (by have := hsgn_ψ b; have := hx0 false; have := hx1 b; pkt_size)
    have hc_b := pkt_xor_cons (cnf := cnf) (avail := av') (d := d) (w := w)
      ψ (ψ :: ys) b b (by simp only [PKTFormula.depth.maxDepth]; omega)
      (hcons_w (by simp only [List.length_cons]; omega)
        (by simp only [PKTFormula.size.sumSize]; omega))
    rw [Bool.xor_self] at hc_b
    have hm2 : PKTDerives cnf av' d w ⟨[pktSigned ψ b], [pktXorEq (ψ :: ψ :: ys) false]⟩ _ :=
      PKTDerives.cutGen (pktXorEq (ψ :: ys) b) hm1
        (hc_b.swapL
          (by have := depth_pktXorEq_le (ψ :: ys) b
              have := depth_pktXorEq_le (ψ :: ψ :: ys) false
              have := depth_pktSigned_eq ψ b; pkt_depth)
          (by have := hsgn_ψ b; have := hx1 b; have := hx2 false; pkt_size))
        (fun x hx => hx) (fun _ hx => by cases hx)
        (fun x hx => hx) (fun x hx => hx)
        (Nat.le_trans (depth_pktXorEq_le (ψ :: ys) b) (by pkt_depth))
        (by have := depth_pktXorEq_le (ψ :: ψ :: ys) false
            have := depth_pktSigned_eq ψ b; pkt_depth)
        (by have := hsgn_ψ b; have := hx1 b; have := hx2 false; pkt_size)
    have hp1 : (ys.length + 3) ^ 4 ≤ ((ψ :: ψ :: ys).length + 4) ^ 4 :=
      Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 4
    have hp2 : ((ψ :: ys).length + 3) ^ 4 ≤ ((ψ :: ψ :: ys).length + 4) ^ 4 :=
      Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 4
    have hp4 : 256 ≤ ((ψ :: ψ :: ys).length + 4) ^ 4 :=
      Nat.pow_le_pow_left (show 4 ≤ (ψ :: ψ :: ys).length + 4 by omega) 4
    have hm_p1 := Nat.mul_le_mul_left 120 hp1
    have hm_p2 := Nat.mul_le_mul_left 120 hp2
    exact hm2.steps_le (by omega)
  have hem := pkt_signed_em (cnf := cnf) (avail := av') (d := d) (w := w)
    ψ (by omega) (by omega)
  have hc1 : PKTDerives cnf av' d w ⟨[], [pktSigned ψ false, pktXorEq (ψ :: ψ :: ys) false]⟩ _ :=
    PKTDerives.cutGen (pktSigned ψ true) hem (hbr true)
      (fun _ hx => by cases hx)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun _ hx => by cases hx)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (by rw [depth_pktSigned_eq]; omega)
      (by have := depth_pktXorEq_le (ψ :: ψ :: ys) false
          have := depth_pktSigned_eq ψ false; pkt_depth)
      (by have := hsgn_ψ true; have := hsgn_ψ false; have := hx2 false; pkt_size)
  have hc2 : PKTDerives cnf av' d w ⟨[], [pktXorEq (ψ :: ψ :: ys) false]⟩ _ :=
    PKTDerives.cutGen (pktSigned ψ false) hc1 (hbr false)
      (fun _ hx => by cases hx) (fun x hx => hx)
      (fun _ hx => by cases hx) (fun x hx => hx)
      (by rw [depth_pktSigned_eq]; omega)
      (by have := depth_pktXorEq_le (ψ :: ψ :: ys) false; pkt_depth)
      (by have := hsgn_ψ false; have := hx2 false; pkt_size)
  have htot := PKTDerivesL.chain hbase hc2
  have hp4 : 256 ≤ ((ψ :: ψ :: ys).length + 4) ^ 4 :=
    Nat.pow_le_pow_left (show 4 ≤ (ψ :: ψ :: ys).length + 4 by omega) 4
  exact htot.steps_le (by omega)


mutual
  /-- Translate an `AC02Formula n` into a constant-depth `PKTFormula n` by compiling every
  unbounded parity gate `.xorList fs` into `parityPKT (ac02ToPKTList fs)`. -/
  def ac02ToPKT {n : Nat} (φ : AC02Formula n) : PKTFormula n :=
    match φ with
    | .var v => .var v
    | .const b => .const b
    | .neg ψ => .neg (ac02ToPKT ψ)
    | .andList fs => .andList (ac02ToPKTList fs)
    | .orList fs => .orList (ac02ToPKTList fs)
    | .xorList fs => parityPKT (ac02ToPKTList fs)
  termination_by structural φ

  /-- Elementwise translation of `List (AC02Formula n)` under `ac02ToPKT`. -/
  def ac02ToPKTList {n : Nat} (fs : List (AC02Formula n)) : List (PKTFormula n) :=
    match fs with
    | [] => []
    | f :: rest => ac02ToPKT f :: ac02ToPKTList rest
  termination_by structural fs
end

private theorem ac02ToPKTList_eq_map {n : Nat} :
    ∀ (fs : List (AC02Formula n)), ac02ToPKTList fs = fs.map ac02ToPKT
  | [] => rfl
  | f :: fs => by simp only [ac02ToPKTList, List.map_cons, ac02ToPKTList_eq_map fs]

private theorem ac02_size_pos {n : Nat} (φ : AC02Formula n) : 1 ≤ φ.size := by
  cases φ <;> simp only [AC02Formula.size] <;> omega

private theorem ac02_length_le_sumSize {n : Nat} :
    ∀ (fs : List (AC02Formula n)), fs.length ≤ AC02Formula.size.sumSize fs
  | [] => Nat.zero_le 0
  | f :: fs => by
      have hf := ac02_size_pos f
      have hfs := ac02_length_le_sumSize fs
      simp only [List.length_cons, AC02Formula.size.sumSize]; omega

mutual
  /-- Semantic equivalence `(ac02ToPKT φ).eval a = φ.eval a`. -/
  theorem eval_ac02ToPKT {n : Nat} (a : Assignment n) (φ : AC02Formula n) :
      (ac02ToPKT φ).eval a = φ.eval a :=
    match φ with
    | .var _ | .const _ => rfl
    | .neg ψ => by simp only [ac02ToPKT, PKTFormula.eval, AC02Formula.eval, eval_ac02ToPKT a ψ]
    | .andList fs => by
        simp only [ac02ToPKT, ac02ToPKTList_eq_map, PKTFormula.eval, AC02Formula.eval]
        exact eval_ac02ToPKT_and a fs
    | .orList fs => by
        simp only [ac02ToPKT, ac02ToPKTList_eq_map, PKTFormula.eval, AC02Formula.eval]
        exact eval_ac02ToPKT_or a fs
    | .xorList fs => by
        simp only [ac02ToPKT, ac02ToPKTList_eq_map, eval_parityPKT, AC02Formula.eval]
        exact eval_ac02ToPKT_xor a fs
  termination_by structural φ

  private theorem eval_ac02ToPKT_and {n : Nat} (a : Assignment n) (fs : List (AC02Formula n)) :
      PKTFormula.eval.evalAnd a (fs.map ac02ToPKT) = AC02Formula.eval.evalAnd a fs :=
    match fs with
    | [] => rfl
    | f :: rest => by
        simp only [List.map_cons, PKTFormula.eval.evalAnd, AC02Formula.eval.evalAnd,
          eval_ac02ToPKT a f, eval_ac02ToPKT_and a rest]
  termination_by structural fs

  private theorem eval_ac02ToPKT_or {n : Nat} (a : Assignment n) (fs : List (AC02Formula n)) :
      PKTFormula.eval.evalOr a (fs.map ac02ToPKT) = AC02Formula.eval.evalOr a fs :=
    match fs with
    | [] => rfl
    | f :: rest => by
        simp only [List.map_cons, PKTFormula.eval.evalOr, AC02Formula.eval.evalOr,
          eval_ac02ToPKT a f, eval_ac02ToPKT_or a rest]
  termination_by structural fs

  private theorem eval_ac02ToPKT_xor {n : Nat} (a : Assignment n) (fs : List (AC02Formula n)) :
      DAGResolutionWidthSize.xorList (PKTFormula.eval a) (fs.map ac02ToPKT) =
        AC02Formula.eval.evalXor a fs :=
    match fs with
    | [] => rfl
    | f :: rest => by
        simp only [List.map_cons, DAGResolutionWidthSize.xorList, AC02Formula.eval.evalXor,
          eval_ac02ToPKT a f, eval_ac02ToPKT_xor a rest]
  termination_by structural fs
end

mutual
  /-- Alternation depth bound `(ac02ToPKT φ).depth ≤ 3 * φ.depth`. -/
  theorem depth_ac02ToPKT_le {n : Nat} (φ : AC02Formula n) :
      (ac02ToPKT φ).depth ≤ 3 * φ.depth :=
    match φ with
    | .var _ | .const _ => Nat.zero_le 0
    | .neg ψ => depth_ac02ToPKT_le ψ
    | .andList fs | .orList fs => by
        have hm := maxDepth_ac02ToPKT_le fs
        simp only [ac02ToPKT, ac02ToPKTList_eq_map, PKTFormula.depth, AC02Formula.depth]
        omega
    | .xorList fs => by
        have hp := depth_parityPKT_le (fs.map ac02ToPKT)
        have hm := maxDepth_ac02ToPKT_le fs
        simp only [ac02ToPKT, ac02ToPKTList_eq_map, AC02Formula.depth]
        omega
  termination_by structural φ

  private theorem maxDepth_ac02ToPKT_le {n : Nat} (fs : List (AC02Formula n)) :
      PKTFormula.depth.maxDepth (fs.map ac02ToPKT) ≤ 3 * AC02Formula.depth.maxDepth fs :=
    match fs with
    | [] => Nat.zero_le 0
    | f :: rest => by
        have hf := depth_ac02ToPKT_le f
        have hrest := maxDepth_ac02ToPKT_le rest
        simp only [List.map_cons, PKTFormula.depth.maxDepth, AC02Formula.depth.maxDepth]
        exact Nat.max_le.mpr ⟨Nat.le_trans hf (Nat.mul_le_mul_left 3 (Nat.le_max_left _ _)),
          Nat.le_trans hrest (Nat.mul_le_mul_left 3 (Nat.le_max_right _ _))⟩
  termination_by structural fs
end

mutual
  /-- Polynomial-in-`S` symbol size bound `(ac02ToPKT φ).size ≤ (6 * S) ^ d * φ.size` for every
  `φ` of depth `≤ d` and size `≤ S` (`1 ≤ S`). -/
  theorem size_ac02ToPKT_le {n S : Nat} (hS1 : 1 ≤ S) (d : Nat) (φ : AC02Formula n)
      (hd : φ.depth ≤ d) (hs : φ.size ≤ S) :
      (ac02ToPKT φ).size ≤ (6 * S) ^ d * φ.size :=
    match φ with
    | .var _ | .const _ => by
        have hp : 1 ≤ (6 * S) ^ d := Nat.pow_pos (by omega)
        simp only [ac02ToPKT, PKTFormula.size, AC02Formula.size, Nat.mul_one]; exact hp
    | .neg ψ => by
        simp only [AC02Formula.depth, AC02Formula.size] at hd hs
        have hψ := size_ac02ToPKT_le hS1 d ψ hd (by omega)
        have hp : 1 ≤ (6 * S) ^ d := Nat.pow_pos (by omega)
        simp only [ac02ToPKT, PKTFormula.size, AC02Formula.size, Nat.mul_add, Nat.mul_one]
        omega
    | .andList fs => by
        cases d with
        | zero => simp only [AC02Formula.depth] at hd; omega
        | succ d0 =>
            simp only [AC02Formula.depth, AC02Formula.size] at hd hs
            have hp : 1 ≤ (6 * S) ^ (d0 + 1) := Nat.pow_pos (by omega)
            have hsum := sumSize_ac02ToPKT_le hS1 d0 fs (by omega) (by omega)
            have hpow : (6 * S) ^ d0 * AC02Formula.size.sumSize fs ≤
                (6 * S) ^ (d0 + 1) * AC02Formula.size.sumSize fs :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
            have htr := Nat.le_trans hsum hpow
            simp only [ac02ToPKT, ac02ToPKTList_eq_map, PKTFormula.size, AC02Formula.size,
              Nat.mul_add, Nat.mul_one]
            omega
    | .orList fs => by
        cases d with
        | zero => simp only [AC02Formula.depth] at hd; omega
        | succ d0 =>
            simp only [AC02Formula.depth, AC02Formula.size] at hd hs
            have hp : 1 ≤ (6 * S) ^ (d0 + 1) := Nat.pow_pos (by omega)
            have hsum := sumSize_ac02ToPKT_le hS1 d0 fs (by omega) (by omega)
            have hpow : (6 * S) ^ d0 * AC02Formula.size.sumSize fs ≤
                (6 * S) ^ (d0 + 1) * AC02Formula.size.sumSize fs :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
            have htr := Nat.le_trans hsum hpow
            simp only [ac02ToPKT, ac02ToPKTList_eq_map, PKTFormula.size, AC02Formula.size,
              Nat.mul_add, Nat.mul_one]
            omega
    | .xorList fs => by
        cases d with
        | zero => simp only [AC02Formula.depth] at hd; omega
        | succ d0 =>
            simp only [AC02Formula.depth, AC02Formula.size] at hd hs
            have hp_pos : 1 ≤ (6 * S) ^ d0 := Nat.pow_pos (by omega)
            have hsum := sumSize_ac02ToPKT_le hS1 d0 fs (by omega) (by omega)
            have hlen : (fs.map ac02ToPKT).length + 1 ≤ S := by
              rw [List.length_map]; have := ac02_length_le_sumSize fs; omega
            have hpar := size_parityPKT_le (fs.map ac02ToPKT)
            have hm1 : ((fs.map ac02ToPKT).length + 1) *
                (4 + 2 * PKTFormula.size.sumSize (fs.map ac02ToPKT)) ≤
                S * (4 + 2 * ((6 * S) ^ d0 * AC02Formula.size.sumSize fs)) :=
              Nat.mul_le_mul hlen (by omega)
            have hexp : S * (4 + 2 * ((6 * S) ^ d0 * AC02Formula.size.sumSize fs)) =
                4 * S + (2 * S * (6 * S) ^ d0) * AC02Formula.size.sumSize fs := by
              rw [Nat.mul_add, Nat.mul_comm S 4]
              congr 1
              calc S * (2 * ((6 * S) ^ d0 * AC02Formula.size.sumSize fs))
                  = 2 * (S * ((6 * S) ^ d0 * AC02Formula.size.sumSize fs)) :=
                      Nat.mul_left_comm S 2 _
                _ = (2 * S * (6 * S) ^ d0) * AC02Formula.size.sumSize fs := by
                      simp only [Nat.mul_assoc]
            have hps : (6 * S) ^ (d0 + 1) = 6 * S * (6 * S) ^ d0 := by
              rw [Nat.pow_succ, Nat.mul_comm]
            have hhead : 1 + 4 * S ≤ 6 * S * (6 * S) ^ d0 := by
              have : 6 * S * 1 ≤ 6 * S * (6 * S) ^ d0 := Nat.mul_le_mul_left (6 * S) hp_pos
              omega
            have htail : (2 * S * (6 * S) ^ d0) * AC02Formula.size.sumSize fs ≤
                (6 * S * (6 * S) ^ d0) * AC02Formula.size.sumSize fs :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
            simp only [ac02ToPKT, ac02ToPKTList_eq_map, AC02Formula.size, hps,
              Nat.mul_add, Nat.mul_one]
            omega
  termination_by structural φ

  private theorem sumSize_ac02ToPKT_le {n S : Nat} (hS1 : 1 ≤ S) (d : Nat)
      (fs : List (AC02Formula n))
      (hd : AC02Formula.depth.maxDepth fs ≤ d)
      (hs : AC02Formula.size.sumSize fs ≤ S) :
      PKTFormula.size.sumSize (fs.map ac02ToPKT) ≤ (6 * S) ^ d * AC02Formula.size.sumSize fs :=
    match fs with
    | [] => by simp [PKTFormula.size.sumSize, AC02Formula.size.sumSize]
    | f :: rest => by
        simp only [AC02Formula.depth.maxDepth, AC02Formula.size.sumSize] at hd hs
        have hf := size_ac02ToPKT_le hS1 d f (by omega) (by omega)
        have hrest := sumSize_ac02ToPKT_le hS1 d rest (by omega) (by omega)
        simp only [List.map_cons, PKTFormula.size.sumSize, AC02Formula.size.sumSize, Nat.mul_add]
        exact Nat.add_le_add hf hrest
  termination_by structural fs
end

/-- Material implication `¬A ∨ B` in `PKTFormula n` matching `AC02Formula.imp`. -/
abbrev pktImp {n : Nat} (A B : PKTFormula n) : PKTFormula n :=
  .orList [.neg A, B]

private theorem ac02ToPKT_imp {n : Nat} (φ ψ : AC02Formula n) :
    ac02ToPKT (φ.imp ψ) = pktImp (ac02ToPKT φ) (ac02ToPKT ψ) := rfl

private theorem ac02ToPKT_signed {n : Nat} (φ : AC02Formula n) (s : Bool) :
    ac02ToPKT (if s then φ else .neg φ) = pktSigned (ac02ToPKT φ) s := by
  cases s <;> rfl

private theorem ac02ToPKT_xorEqFormula {n : Nat} (fs : List (AC02Formula n)) (r : Bool) :
    ac02ToPKT (xorEqFormula fs r) = pktXorEq (fs.map ac02ToPKT) r := by
  cases r <;> simp [xorEqFormula, ac02ToPKT, ac02ToPKTList_eq_map, pktXorEq, pktSigned]

private theorem ac02ToPKT_clauseToAC02 {n : Nat} (c : Clause n) :
    ac02ToPKT (clauseToAC02 c) = clauseToPKT c := by
  simp only [clauseToAC02, clauseToPKT, ac02ToPKT, ac02ToPKTList_eq_map, List.map_map]
  congr 1; apply List.map_congr_left
  intro l _; dsimp only [Function.comp, litToAC02, litToPKT]; cases l.sign <;> rfl

private theorem pkt_impR {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    {A B : PKTFormula n} {Γ Δ : List (PKTFormula n)} {k : Nat}
    (h : PKTDerives cnf avail d w ⟨A :: Γ, B :: Δ⟩ k)
    (hd : max A.depth B.depth + 1 ≤ d)
    (hdΓ : PKTFormula.depth.maxDepth Γ ≤ d)
    (hdΔ : PKTFormula.depth.maxDepth Δ ≤ d)
    (hw : 3 * (A.size + B.size) + PKTFormula.size.sumSize Γ + PKTFormula.size.sumSize Δ + 10 ≤ w) :
    PKTDerives cnf avail d w ⟨Γ, pktImp A B :: Δ⟩ (k + 5) := by
  have h1 := PKTDerives.negR A h (by pkt_depth) (by pkt_size)
  have h2 := PKTDerives.orR 0 [.neg A, B] (Nat.zero_lt_succ 1) h1 (by pkt_depth) (by pkt_size)
  have h3 : PKTDerives cnf avail d w ⟨Γ, B :: pktImp A B :: Δ⟩ (k + 3) :=
    (PKTDerives.struct h2 (fun x hx => hx)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx''))
      (by pkt_depth) (by pkt_size)).steps_le (by omega)
  have h4 := PKTDerives.orR 1 [.neg A, B] (Nat.lt_succ_self 1) h3 (by pkt_depth) (by pkt_size)
  exact (PKTDerives.struct h4 (fun x hx => hx)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact hx')
    (by pkt_depth) (by pkt_size)).steps_le (by omega)

private theorem pkt_imp_elim {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    (A B : PKTFormula n)
    (hd : max A.depth B.depth + 1 ≤ d)
    (hw : 3 * (A.size + B.size) + 10 ≤ w) :
    PKTDerives cnf avail d w ⟨[A, pktImp A B], [B]⟩ 8 := by
  have ha0 : PKTDerives cnf avail d w ⟨[A], [A, B]⟩ 2 :=
    PKTDerives.ax A List.mem_cons_self List.mem_cons_self (by pkt_depth) (by pkt_size)
  have hb1 := PKTDerives.negL A ha0 (by pkt_depth) (by pkt_size)
  have hb2 : PKTDerives cnf avail d w ⟨[B, A], [B]⟩ 2 :=
    PKTDerives.ax B List.mem_cons_self List.mem_cons_self (by pkt_depth) (by pkt_size)
  have hor := PKTDerives.orL [.neg A, B]
    (PKTDerivesL.cons hb1 (PKTDerivesL.cons hb2 PKTDerivesL.nil))
    (by pkt_depth) (by pkt_size)
  exact (hor.swapL (by pkt_depth) (by pkt_size)).steps_le (by decide)

private theorem pkt_imp_mp {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    {A B : PKTFormula n} {k₁ k₂ : Nat}
    (h₁ : PKTDerives cnf avail d w ⟨[], [A]⟩ k₁)
    (h₂ : PKTDerives cnf avail d w ⟨[], [pktImp A B]⟩ k₂)
    (hd : max A.depth B.depth + 1 ≤ d)
    (hw : 3 * (A.size + B.size) + 12 ≤ w) :
    PKTDerives cnf avail d w ⟨[], [B]⟩ (k₁ + k₂ + 14) := by
  have hel := pkt_imp_elim (cnf := cnf) (avail := avail) (d := d) (w := w) A B
    (by omega) (by omega)
  have hc1 : PKTDerives cnf avail d w ⟨[pktImp A B], [B]⟩ (k₁ + 11) :=
    PKTDerives.cutGen A h₁ hel
      (fun _ hx => by cases hx) (fun _ hx => by cases hx)
      (fun x hx => hx) (fun x hx => hx)
      (by omega) (by pkt_depth) (by pkt_size)
  exact (PKTDerives.mp0 h₂ hc1 (by pkt_depth) (by pkt_depth) (by pkt_size)).steps_le (by omega)

private def eraseFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseFirst x ys

private theorem countEq_pos_iff_mem {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (x : α), 0 < countEq xs x ↔ x ∈ xs
  | [], _ => by simp [countEq]
  | y :: ys, x => by
      dsimp only [countEq]
      if hy : y = x then
        subst hy
        simp only [↓reduceIte, List.mem_cons, true_or, iff_true]
        omega
      else
        have hxy : x ≠ y := Ne.symm hy
        simp only [hy, hxy, ↓reduceIte, Nat.zero_add, List.mem_cons, false_or,
          countEq_pos_iff_mem ys x]

private theorem countEq_append_eq {α : Type} [DecidableEq α] (xs ys : List α) (x : α) :
    countEq (xs ++ ys) x = countEq xs x + countEq ys x := by
  induction xs with
  | nil => simp [countEq]
  | cons y ys' ih => dsimp only [List.cons_append, countEq]; rw [ih, Nat.add_assoc]

private theorem eraseFirst_spec {α : Type} [DecidableEq α] (x : α) :
    ∀ (xs : List α), x ∈ xs →
      (eraseFirst x xs).length + 1 = xs.length ∧
      xs.Perm (x :: eraseFirst x xs) ∧
      (∀ z, countEq xs z = (if z = x then 1 else 0) + countEq (eraseFirst x xs) z)
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [eraseFirst]
      if hy : y = x then
        subst hy
        simp only [↓reduceIte, List.length_cons]
        refine ⟨trivial, List.Perm.refl _, fun z => ?_⟩
        dsimp only [countEq]
        if hz : y = z then
          subst hz; simp only [↓reduceIte]
        else
          have hzy : z ≠ y := Ne.symm hz
          simp only [hz, hzy, ↓reduceIte]
      else
        have hx_ys : x ∈ ys := (List.mem_cons.mp h).resolve_left (Ne.symm hy)
        obtain ⟨hlen, hperm, hcnt⟩ := eraseFirst_spec x ys hx_ys
        simp only [hy, ↓reduceIte, List.length_cons]
        refine ⟨by omega, (hperm.cons y).trans (List.Perm.swap x y _), fun z => ?_⟩
        dsimp only [countEq]; rw [hcnt z]; omega

private theorem pkt_ac02_even_xor_false {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w L E : Nat} :
    ∀ (m : Nat) (W : List (AC02Formula n)),
      W.length ≤ m →
      W.length ≤ 2 * L + 2 →
      PKTFormula.size.sumSize (W.map ac02ToPKT) ≤ 2 * E + 2 →
      PKTFormula.depth.maxDepth (W.map ac02ToPKT) + 3 ≤ d →
      128 * ((L + 4) * (E + 4)) ≤ w →
      (∀ φ ∈ W, φ = .const false ∨ countEq W φ % 2 = 0) →
      PKTDerives cnf avail d w ⟨[], [pktXorEq (W.map ac02ToPKT) false]⟩
        ((m + 1) * (1000 * (2 * L + 6) ^ 5))
  | 0, W, hm, _, _, hd, hw, _ => by
      have hnil : W = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)
      subst hnil
      obtain ⟨h16, _, _, _⟩ := wunit_bounds (n := n) (L := L) (S := E) hw
      have h0 := pkt_xor_nil (cnf := cnf) (avail := avail) (d := d) (w := w)
        (by simp only [List.map_nil, PKTFormula.depth.maxDepth] at hd; omega) (by omega)
      have hp5 : 1 ≤ (2 * L + 6) ^ 5 := Nat.pow_pos (by omega)
      simpa only [List.map_nil, Nat.zero_add, Nat.one_mul] using h0.steps_le (by omega)
  | m + 1, [], _, _, _, hd, hw, _ => by
      obtain ⟨h16, _, _, _⟩ := wunit_bounds (n := n) (L := L) (S := E) hw
      have h0 := pkt_xor_nil (cnf := cnf) (avail := avail) (d := d) (w := w)
        (by simp only [List.map_nil, PKTFormula.depth.maxDepth] at hd; omega) (by omega)
      have hp5 : 1 ≤ (2 * L + 6) ^ 5 := Nat.pow_pos (by omega)
      have hm_pos : 1 * (1000 * (2 * L + 6) ^ 5) ≤ (m + 1 + 1) * (1000 * (2 * L + 6) ^ 5) :=
        Nat.mul_le_mul_right _ (by omega)
      simpa only [List.map_nil] using h0.steps_le (by omega)
  | m + 1, φ :: W', hm, hL, hS, hd, hw, hev => by
      obtain ⟨h16, hE4, hcons_w, hpar_u⟩ := wunit_bounds (n := n) (L := L) (S := E) hw
      simp only [List.length_cons, List.map_cons, PKTFormula.size.sumSize,
        PKTFormula.depth.maxDepth] at hm hL hS hd
      if hcf : φ = .const false then
        subst hcf
        simp only [ac02ToPKT, PKTFormula.size, PKTFormula.depth] at hS hd ⊢
        have hdW' : PKTFormula.depth.maxDepth (W'.map ac02ToPKT) + 3 ≤ d := by omega
        have hev' : ∀ ψ ∈ W', ψ = .const false ∨ countEq W' ψ % 2 = 0 := fun ψ hψ => by
          rcases hev ψ (List.mem_cons_of_mem _ hψ) with h1 | h2
          · exact Or.inl h1
          · if hψf : ψ = .const false then
              exact Or.inl hψf
            else
              dsimp only [countEq] at h2
              have hne : (AC02Formula.const false : AC02Formula n) ≠ ψ := Ne.symm hψf
              simp only [hne, ↓reduceIte, Nat.zero_add] at h2
              exact Or.inr h2
        have ih := pkt_ac02_even_xor_false (cnf := cnf) (avail := avail) (d := d) (w := w)
          (L := L) (E := E) m W' (by omega) (by omega) (by omega) hdW' hw hev'
        have hcf0 : PKTDerives cnf avail d w ⟨[.const false], []⟩ 2 :=
          PKTDerives.constFalseL List.mem_cons_self (by pkt_depth) (by pkt_size)
        have hnf : PKTDerives cnf avail d w ⟨[], [pktSigned (.const false) false]⟩ 3 :=
          PKTDerives.negR (.const false) hcf0 (by pkt_depth) (by pkt_size)
        have hcons := pkt_xor_cons (cnf := cnf) (avail := avail) (d := d) (w := w)
          (.const false) (W'.map ac02ToPKT) false false
          (by simp only [PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
          (hcons_w (by rw [List.length_map]; omega)
            (by simp only [PKTFormula.size.sumSize, PKTFormula.size]; omega))
        obtain ⟨_, hxW⟩ := hpar_u (W'.map ac02ToPKT) (by rw [List.length_map]; omega) (by omega)
        obtain ⟨_, hxCW⟩ := hpar_u (.const false :: W'.map ac02ToPKT)
          (by simp only [List.length_cons, List.length_map]; omega)
          (by simp only [PKTFormula.size.sumSize, PKTFormula.size]; omega)
        have hc1 : PKTDerives cnf avail d w
            ⟨[pktXorEq (W'.map ac02ToPKT) false],
              [pktXorEq (.const false :: W'.map ac02ToPKT) false]⟩ _ :=
          PKTDerives.cutGen (pktSigned (.const false) false) hnf hcons
            (fun _ hx => by cases hx) (fun _ hx => by cases hx)
            (fun x hx => hx) (fun x hx => hx)
            (by rw [depth_pktSigned_eq]; exact Nat.zero_le d)
            (by have := depth_pktXorEq_le (W'.map ac02ToPKT) false
                have := depth_pktXorEq_le (.const false :: W'.map ac02ToPKT) false
                pkt_depth)
            (by have : (pktSigned (.const false : PKTFormula n) false).size = 2 := rfl
                have := hxW false; have := hxCW false; pkt_size)
        have hc2 := PKTDerives.mp0 ih hc1
          (Nat.le_trans (depth_pktXorEq_le (W'.map ac02ToPKT) false) (by omega))
          (by have := depth_pktXorEq_le (.const false :: W'.map ac02ToPKT) false; pkt_depth)
          (by have := hxW false; have := hxCW false; pkt_size)
        have hp4 : ((W'.map ac02ToPKT).length + 3) ^ 4 ≤ (2 * L + 6) ^ 5 := by
          rw [List.length_map]
          exact Nat.le_trans (Nat.pow_le_pow_left (show W'.length + 3 ≤ 2 * L + 6 by omega) 4)
            (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 5))
        have hp5_ge : 32 ≤ (2 * L + 6) ^ 5 :=
          Nat.pow_le_pow_left (show 2 ≤ 2 * L + 6 by omega) 5
        have hm120 := Nat.mul_le_mul_left 120 hp4
        rw [show m + 1 + 1 = (m + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        exact hc2.steps_le (by omega)
      else
        have hcnt0 : countEq (φ :: W') φ % 2 = 0 :=
          (hev φ List.mem_cons_self).resolve_left hcf
        dsimp only [countEq] at hcnt0
        simp only [↓reduceIte] at hcnt0
        have hpos : 0 < countEq W' φ := by omega
        have hmem_W' : φ ∈ W' := (countEq_pos_iff_mem W' φ).mp hpos
        obtain ⟨hlen_er, hperm_er, hcnt_er⟩ := eraseFirst_spec φ W' hmem_W'
        let W'' := eraseFirst φ W'
        have hperm_full : (φ :: W').Perm (φ :: φ :: W'') := hperm_er.cons φ
        have hperm_map : (ac02ToPKT φ :: W'.map ac02ToPKT).Perm
            (ac02ToPKT φ :: ac02ToPKT φ :: W''.map ac02ToPKT) := by
          simpa only [List.map_cons] using hperm_full.map ac02ToPKT
        have hev'' : ∀ ψ ∈ W'', ψ = .const false ∨ countEq W'' ψ % 2 = 0 := fun ψ hψ => by
          have hψ_W' : ψ ∈ W' := hperm_er.symm.subset (List.mem_cons_of_mem φ hψ)
          rcases hev ψ (List.mem_cons_of_mem _ hψ_W') with h1 | h2
          · exact Or.inl h1
          · dsimp only [countEq] at h2
            have hcψ := hcnt_er ψ
            if hφψ : φ = ψ then
              subst hφψ
              simp only [↓reduceIte] at h2 hcψ
              exact Or.inr (by dsimp only [W'']; omega)
            else
              have hψφ : ψ ≠ φ := Ne.symm hφψ
              simp only [hφψ, hψφ, ↓reduceIte, Nat.zero_add] at h2 hcψ
              exact Or.inr (by dsimp only [W'']; omega)
        have hsum_eq := PKTFormula.sumSize_perm hperm_map
        have hd_eq := maxDepth_perm hperm_map
        simp only [PKTFormula.size.sumSize, PKTFormula.depth.maxDepth] at hsum_eq hd_eq
        have hd_W'' : PKTFormula.depth.maxDepth (W''.map ac02ToPKT) + 3 ≤ d := by omega
        have hd_dup : PKTFormula.depth.maxDepth
            (ac02ToPKT φ :: ac02ToPKT φ :: W''.map ac02ToPKT) + 3 ≤ d := by
          simp only [PKTFormula.depth.maxDepth]; omega
        have ih := pkt_ac02_even_xor_false (cnf := cnf) (avail := avail) (d := d) (w := w)
          (L := L) (E := E) m W''
          (by dsimp only [W'']; omega) (by dsimp only [W'']; omega)
          (by omega) hd_W'' hw hev''
        have hdup := pkt_xor_dup_false (cnf := cnf) (avail := avail) (d := d) (w := w)
          (L := L) (S := E) (ac02ToPKT φ) (W''.map ac02ToPKT) ih
          (by simp only [List.length_cons, List.length_map]; dsimp only [W'']; omega)
          (by simp only [PKTFormula.size.sumSize]; omega) hd_dup hw
        have hpm := pkt_xorEq_perm (cnf := cnf) (avail := avail) (d := d) (w := w)
          (L := L) (S := E) false hperm_map.symm
          (by simp only [List.length_cons, List.length_map]; dsimp only [W'']; omega)
          (by simp only [PKTFormula.size.sumSize]; omega) hd_dup hw
        obtain ⟨_, hx1⟩ := hpar_u (ac02ToPKT φ :: ac02ToPKT φ :: W''.map ac02ToPKT)
          (by simp only [List.length_cons, List.length_map]; dsimp only [W'']; omega)
          (by simp only [PKTFormula.size.sumSize]; omega)
        obtain ⟨_, hx2⟩ := hpar_u (ac02ToPKT φ :: W'.map ac02ToPKT)
          (by simp only [List.length_cons, List.length_map]; omega)
          (by simp only [PKTFormula.size.sumSize]; omega)
        have hfin := PKTDerives.mp0 hdup hpm
          (Nat.le_trans (depth_pktXorEq_le _ false) (by omega))
          (by have := depth_pktXorEq_le (ac02ToPKT φ :: W'.map ac02ToPKT) false; pkt_depth)
          (by have := hx1 false; have := hx2 false; pkt_size)
        have hlen_bd : (ac02ToPKT φ :: ac02ToPKT φ :: W''.map ac02ToPKT).length + 4 ≤
            2 * L + 6 := by
          simp only [List.length_cons, List.length_map]; dsimp only [W'']; omega
        have hp4 : ((ac02ToPKT φ :: ac02ToPKT φ :: W''.map ac02ToPKT).length + 4) ^ 4 ≤
            (2 * L + 6) ^ 5 :=
          Nat.le_trans (Nat.pow_le_pow_left hlen_bd 4)
            (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 5))
        have hp5 : ((ac02ToPKT φ :: ac02ToPKT φ :: W''.map ac02ToPKT).length + 4) ^ 5 ≤
            (2 * L + 6) ^ 5 :=
          Nat.pow_le_pow_left hlen_bd 5
        have hp5_ge : 32 ≤ (2 * L + 6) ^ 5 :=
          Nat.pow_le_pow_left (show 2 ≤ 2 * L + 6 by omega) 5
        have hm500 := Nat.mul_le_mul_left 500 hp4
        have hm410 := Nat.mul_le_mul_left 410 hp5
        rw [show m + 1 + 1 = (m + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        exact hfin.steps_le (by omega)

/-- **Constant-Depth `𝔽₂` Multiplicity-Cancellation Rule (`pkt_ac02_xor_mod2`):**
Whenever `fs, gs : List (AC02Formula n)` have matching multiplicities mod `2` on all non-`false`
formulas, derives `pktXorEq (fs.map ac02ToPKT) r ⇒ pktXorEq (gs.map ac02ToPKT) r` at constant
depth `3 + maxDepth` in polynomial steps. -/
theorem pkt_ac02_xor_mod2 {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w L E : Nat} (fs gs : List (AC02Formula n)) (r : Bool)
    (hL : (fs ++ gs).length ≤ 2 * L + 2)
    (hS : PKTFormula.size.sumSize ((fs ++ gs).map ac02ToPKT) ≤ 2 * E + 2)
    (hd : PKTFormula.depth.maxDepth ((fs ++ gs).map ac02ToPKT) + 3 ≤ d)
    (hw : 128 * ((L + 4) * (E + 4)) ≤ w)
    (heq : ∀ φ ∈ fs ++ gs, φ = .const false ∨ countEq fs φ % 2 = countEq gs φ % 2) :
    PKTDerives cnf avail d w
      ⟨[pktXorEq (fs.map ac02ToPKT) r], [pktXorEq (gs.map ac02ToPKT) r]⟩
      ((2 * L + 3) * (2200 * (2 * L + 6) ^ 5)) := by
  obtain ⟨h16, hE4, _, hpar_u⟩ := wunit_bounds (n := n) (L := L) (S := E) hw
  have hev : ∀ φ ∈ fs ++ gs, φ = .const false ∨ countEq (fs ++ gs) φ % 2 = 0 := fun φ hφ => by
    rcases heq φ hφ with h1 | h2
    · exact Or.inl h1
    · rw [countEq_append_eq]
      exact Or.inr (by omega)
  have hzero0 := pkt_ac02_even_xor_false (cnf := cnf) (avail := avail) (d := d) (w := w)
    (L := L) (E := E) (2 * L + 2) (fs ++ gs) hL hL hS hd hw hev
  let Fs := fs.map ac02ToPKT
  let Gs := gs.map ac02ToPKT
  have hmap_FG : (fs ++ gs).map ac02ToPKT = Fs ++ Gs := List.map_append
  have hzero : PKTDerives cnf avail d w ⟨[], [pktXorEq (Fs ++ Gs) false]⟩
      ((2 * L + 3) * (1000 * (2 * L + 6) ^ 5)) := by
    rw [hmap_FG, show 2 * L + 2 + 1 = 2 * L + 3 by omega] at hzero0
    exact hzero0
  have hS_FG : PKTFormula.size.sumSize (Fs ++ Gs) ≤ 2 * E + 2 := by rwa [hmap_FG] at hS
  have hd_FG : PKTFormula.depth.maxDepth (Fs ++ Gs) + 3 ≤ d := by rwa [hmap_FG] at hd
  have hlen_FG : (Fs ++ Gs).length ≤ 2 * L + 2 := by
    rw [← hmap_FG, List.length_map]; exact hL
  have hsum_sp := PKTFormula.sumSize_append Fs Gs
  have hmd_sp := PKTFormula.maxDepth_append Fs Gs
  obtain ⟨_, hxF⟩ := hpar_u Fs
    (by rw [List.length_append] at hlen_FG; omega) (by omega)
  obtain ⟨hpG, hxG⟩ := hpar_u Gs
    (by rw [List.length_append] at hlen_FG; omega) (by omega)
  obtain ⟨hpFG, hxFG⟩ := hpar_u (Fs ++ Gs) hlen_FG hS_FG
  have happ := pkt_xor_append (cnf := cnf) (avail := avail) (d := d) (w := w)
    (L := L) (S := E) Fs Gs r (!r) hlen_FG hS_FG hd_FG hw
  have hxor_rn : xor r (!r) = true := by cases r <;> rfl
  rw [hxor_rn] at happ
  have hcon0 : PKTDerives cnf avail d w
      ⟨[pktXorEq (Fs ++ Gs) false, pktXorEq (Fs ++ Gs) true], []⟩ 4 :=
    pkt_signed_contra (cnf := cnf) (avail := avail) (d := d) (w := w)
      (parityPKT (Fs ++ Gs)) false (Nat.le_trans (depth_parityPKT_le _) (by omega)) (by omega)
  have hnot_true : PKTDerives cnf avail d w ⟨[pktXorEq (Fs ++ Gs) true], []⟩ _ :=
    PKTDerives.cutGen (pktXorEq (Fs ++ Gs) false) hzero hcon0
      (fun _ hx => by cases hx) (fun _ hx => by cases hx)
      (fun x hx => hx) (fun _ hx => by cases hx)
      (Nat.le_trans (depth_pktXorEq_le _ false) (by omega))
      (by have := depth_pktXorEq_le (Fs ++ Gs) true; pkt_depth)
      (by have := hxFG false; have := hxFG true; pkt_size)
  have hc1 : PKTDerives cnf avail d w ⟨[pktXorEq Gs (!r), pktXorEq Fs r], []⟩ _ :=
    PKTDerives.cutGen (pktXorEq (Fs ++ Gs) true) happ hnot_true
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
      (fun _ hx => by cases hx)
      (fun _ hx => by cases hx) (fun _ hx => by cases hx)
      (Nat.le_trans (depth_pktXorEq_le _ true) (by omega))
      (by have := depth_pktXorEq_le Gs (!r); have := depth_pktXorEq_le Fs r; pkt_depth)
      (by have := hxF r; have := hxG (!r); have := hxFG true; pkt_size)
  have hemG : PKTDerives cnf avail d w ⟨[], [pktXorEq Gs (!r), pktXorEq Gs r]⟩ 5 :=
    pkt_signed_em_bool (cnf := cnf) (avail := avail) (d := d) (w := w)
      (parityPKT Gs) r (Nat.le_trans (depth_parityPKT_le Gs) (by omega)) (by omega)
  have hc2 : PKTDerives cnf avail d w ⟨[pktXorEq Fs r], [pktXorEq Gs r]⟩ _ :=
    PKTDerives.cutGen (pktXorEq Gs (!r)) hemG hc1
      (fun _ hx => by cases hx) (fun x hx => hx)
      (fun x hx => hx) (fun _ hx => by cases hx)
      (Nat.le_trans (depth_pktXorEq_le Gs (!r)) (by omega))
      (by have := depth_pktXorEq_le Fs r; have := depth_pktXorEq_le Gs r; pkt_depth)
      (by have := hxF r; have := hxG r; have := hxG (!r); pkt_size)
  have hF_le : Fs.length + 1 ≤ 2 * L + 3 := by
    rw [List.length_append] at hlen_FG; omega
  have hp4 : ((Fs ++ Gs).length + 4) ^ 4 ≤ (2 * L + 6) ^ 5 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 4)
      (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 5))
  have hm_app : (Fs.length + 1) * (1100 * ((Fs ++ Gs).length + 4) ^ 4) ≤
      (2 * L + 3) * (1100 * (2 * L + 6) ^ 5) :=
    Nat.mul_le_mul hF_le (Nat.mul_le_mul_left 1100 hp4)
  have hp5_ge : 32 ≤ (2 * L + 6) ^ 5 :=
    Nat.pow_le_pow_left (show 2 ≤ 2 * L + 6 by omega) 5
  have hsum : (2 * L + 3) * (1000 * (2 * L + 6) ^ 5) +
      (2 * L + 3) * (1100 * (2 * L + 6) ^ 5) + 20 ≤
      (2 * L + 3) * (2200 * (2 * L + 6) ^ 5) := by
    have : 2200 * (2 * L + 6) ^ 5 =
        1000 * (2 * L + 6) ^ 5 + 1100 * (2 * L + 6) ^ 5 + 100 * (2 * L + 6) ^ 5 := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    rw [this, Nat.mul_add, Nat.mul_add]
    have h100 : 20 ≤ (2 * L + 3) * (100 * (2 * L + 6) ^ 5) := by
      have : 1 * (100 * 32) ≤ (2 * L + 3) * (100 * (2 * L + 6) ^ 5) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 100 hp5_ge)
      omega
    omega
  exact hc2.steps_le (by omega)


private theorem eq_of_asXorEq {n : Nat} {f : AC02Formula n} {fs : List (AC02Formula n)} {r : Bool}
    (h : asXorEq f = some (fs, r)) : f = xorEqFormula fs r := by
  cases f with
  | xorList fs' =>
      simp only [asXorEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
  | neg φ =>
      cases φ with
      | xorList fs' =>
          simp only [asXorEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
      | _ => simp [asXorEq] at h
  | _ => simp [asXorEq] at h

private theorem imp_sub_bounds {n : Nat} (φ ψ : AC02Formula n) :
    φ.depth ≤ (φ.imp ψ).depth ∧ ψ.depth ≤ (φ.imp ψ).depth ∧
    φ.size ≤ (φ.imp ψ).size ∧ ψ.size ≤ (φ.imp ψ).size := by
  simp only [AC02Formula.imp, AC02Formula.depth, AC02Formula.depth.maxDepth,
    AC02Formula.size, AC02Formula.size.sumSize]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem signed_sub_bounds {n : Nat} (α : AC02Formula n) (s : Bool) :
    α.depth ≤ (if s then α else .neg α).depth ∧ α.size ≤ (if s then α else .neg α).size := by
  cases s <;> simp only [↓reduceIte, Bool.false_eq_true, AC02Formula.depth, AC02Formula.size] <;>
    exact ⟨by omega, by omega⟩

private theorem xorEq_sub_bounds {n : Nat} (fs : List (AC02Formula n)) (r : Bool) :
    AC02Formula.depth.maxDepth fs ≤ (xorEqFormula fs r).depth ∧
    AC02Formula.size.sumSize fs ≤ (xorEqFormula fs r).size := by
  cases r <;> simp only [xorEqFormula, ↓reduceIte, Bool.false_eq_true,
    AC02Formula.depth, AC02Formula.size] <;> exact ⟨by omega, by omega⟩

private def ac02E (S d₀ : Nat) : Nat := (6 * S) ^ (d₀ + 1)

private theorem ac02E_bounds {S d₀ : Nat} (hS1 : 1 ≤ S) :
    1 ≤ ac02E S d₀ ∧ S ≤ ac02E S d₀ := by
  dsimp only [ac02E]
  refine ⟨Nat.pow_pos (by omega), ?_⟩
  have h1 : (6 * S) ^ 1 ≤ (6 * S) ^ (d₀ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_one] at h1; omega

private theorem ac02ToPKT_bounds {n S : Nat} (hS1 : 1 ≤ S) (d₀ : Nat) {φ : AC02Formula n}
    (hd : φ.depth ≤ d₀) (hs : φ.size ≤ S) :
    (ac02ToPKT φ).depth ≤ 3 * d₀ ∧ (ac02ToPKT φ).size ≤ ac02E S d₀ := by
  refine ⟨Nat.le_trans (depth_ac02ToPKT_le φ) (Nat.mul_le_mul_left 3 hd), ?_⟩
  dsimp only [ac02E]
  have h1 := size_ac02ToPKT_le hS1 d₀ φ hd hs
  have h2 : (6 * S) ^ d₀ * φ.size ≤ (6 * S) ^ d₀ * (6 * S) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [← Nat.pow_succ] at h2
  exact Nat.le_trans h1 h2

private theorem ac02ToPKT_list_bounds {n S : Nat} (hS1 : 1 ≤ S) (d₀ : Nat)
    {fs : List (AC02Formula n)}
    (hd : AC02Formula.depth.maxDepth fs ≤ d₀) (hs : AC02Formula.size.sumSize fs ≤ S) :
    PKTFormula.depth.maxDepth (fs.map ac02ToPKT) ≤ 3 * d₀ ∧
    PKTFormula.size.sumSize (fs.map ac02ToPKT) ≤ ac02E S d₀ ∧
    fs.length ≤ S := by
  refine ⟨Nat.le_trans (maxDepth_ac02ToPKT_le fs) (Nat.mul_le_mul_left 3 hd), ?_,
    Nat.le_trans (ac02_length_le_sumSize fs) hs⟩
  dsimp only [ac02E]
  have h1 := sumSize_ac02ToPKT_le hS1 d₀ fs hd hs
  have h2 : (6 * S) ^ d₀ * AC02Formula.size.sumSize fs ≤ (6 * S) ^ d₀ * (6 * S) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [← Nat.pow_succ] at h2
  exact Nat.le_trans h1 h2

private theorem getD_map_ac02ToPKT {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (k : Nat), k < fs.length →
      (fs.map ac02ToPKT).getD k (.const false) = ac02ToPKT (fs.getD k (.const false))
  | [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, 0, _ => rfl
  | _ :: fs, k + 1, hk => getD_map_ac02ToPKT fs k (Nat.lt_of_succ_lt_succ hk)

private theorem ac02_mem_bounds :
    ∀ {n : Nat} (fs : List (AC02Formula n)) {f : AC02Formula n}, f ∈ fs →
      f.depth ≤ AC02Formula.depth.maxDepth fs ∧ f.size ≤ AC02Formula.size.sumSize fs
  | _, [], _, hf => by cases hf
  | _, g :: gs, f, hf => by
      simp only [AC02Formula.depth.maxDepth, AC02Formula.size.sumSize]
      rcases List.mem_cons.mp hf with rfl | hrest
      · exact ⟨Nat.le_max_left _ _, by omega⟩
      · obtain ⟨hd, hs⟩ := ac02_mem_bounds gs hrest
        exact ⟨Nat.le_trans hd (Nat.le_max_right _ _), by omega⟩

private def ac02W (S d₀ : Nat) : Nat := 512 * ((S + 4) * (ac02E S d₀ + 4))

private theorem ac02W_props {S d₀ : Nat} (hS1 : 1 ≤ S) :
    1 ≤ ac02E S d₀ ∧ S ≤ ac02E S d₀ ∧
    25 ≤ (S + 4) * (ac02E S d₀ + 4) ∧
    ac02E S d₀ + 4 ≤ (S + 4) * (ac02E S d₀ + 4) ∧
    30 * ac02E S d₀ + 100 ≤ ac02W S d₀ ∧
    128 * ((S + 4) * (ac02E S d₀ + 4)) ≤ ac02W S d₀ := by
  obtain ⟨hE1, hSE⟩ := ac02E_bounds (d₀ := d₀) hS1
  have hU25 : 25 ≤ (S + 4) * (ac02E S d₀ + 4) :=
    Nat.mul_le_mul (show 5 ≤ S + 4 by omega) (show 5 ≤ ac02E S d₀ + 4 by omega)
  have hEU : ac02E S d₀ + 4 ≤ (S + 4) * (ac02E S d₀ + 4) := by
    have h1 : 1 * (ac02E S d₀ + 4) ≤ (S + 4) * (ac02E S d₀ + 4) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  dsimp only [ac02W]
  exact ⟨hE1, hSE, hU25, hEU, by omega, by omega⟩

private theorem sim_ac02_axK {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d₀ S : Nat} (hS1 : 1 ≤ S) (φ ψ : AC02Formula n)
    (hout_d : (φ.imp (ψ.imp φ)).depth ≤ d₀) (hout_s : (φ.imp (ψ.imp φ)).size ≤ S) :
    PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
      ⟨[], [ac02ToPKT (φ.imp (ψ.imp φ))]⟩ 20 := by
  obtain ⟨_, _, _, _, hw30, _⟩ := ac02W_props (d₀ := d₀) hS1
  obtain ⟨hdφ, hd1, hsφ, hs1⟩ := imp_sub_bounds φ (ψ.imp φ)
  obtain ⟨hdψ, _, hsψ, _⟩ := imp_sub_bounds ψ φ
  obtain ⟨hdA, hsA⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := φ)
  obtain ⟨hdB, hsB⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := ψ)
  rw [ac02ToPKT_imp, ac02ToPKT_imp]
  have h0 : PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
      ⟨[ac02ToPKT ψ, ac02ToPKT φ], [ac02ToPKT φ]⟩ 2 :=
    PKTDerives.ax (ac02ToPKT φ) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (by pkt_depth) (by pkt_size)
  have h1 := pkt_impR h0 (by pkt_depth) (by pkt_depth) (by pkt_depth) (by pkt_size)
  have h2 := pkt_impR h1 (by pkt_depth) (by pkt_depth) (by pkt_depth) (by pkt_size)
  exact h2.steps_le (by omega)

private theorem sim_ac02_axS {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d₀ S : Nat} (hS1 : 1 ≤ S) (φ ψ χ : AC02Formula n)
    (hout_d : ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).depth ≤ d₀)
    (hout_s : ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).size ≤ S) :
    PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
      ⟨[], [ac02ToPKT ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))]⟩ 60 := by
  obtain ⟨_, _, _, _, hw30, _⟩ := ac02W_props (d₀ := d₀) hS1
  obtain ⟨hdL, _, hsL, _⟩ := imp_sub_bounds (φ.imp (ψ.imp χ)) ((φ.imp ψ).imp (φ.imp χ))
  obtain ⟨hdφ, hdψχ, hsφ, hsψχ⟩ := imp_sub_bounds φ (ψ.imp χ)
  obtain ⟨hdψ, hdχ, hsψ, hsχ⟩ := imp_sub_bounds ψ χ
  obtain ⟨hdA, hsA⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := φ)
  obtain ⟨hdB, hsB⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := ψ)
  obtain ⟨hdC, hsC⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := χ)
  simp only [ac02ToPKT_imp]
  let A := ac02ToPKT φ; let B := ac02ToPKT ψ; let C := ac02ToPKT χ
  change A.depth ≤ 3 * d₀ at hdA; change A.size ≤ ac02E S d₀ at hsA
  change B.depth ≤ 3 * d₀ at hdB; change B.size ≤ ac02E S d₀ at hsB
  change C.depth ≤ 3 * d₀ at hdC; change C.size ≤ ac02E S d₀ at hsC
  have e1 := pkt_imp_elim (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8) (w := ac02W S d₀) A B
    (by pkt_depth) (by pkt_size)
  have e2 := pkt_imp_elim (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8) (w := ac02W S d₀)
    A (pktImp B C) (by pkt_depth) (by pkt_size)
  have e3 := pkt_imp_elim (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8) (w := ac02W S d₀) B C
    (by pkt_depth) (by pkt_size)
  have c1 : PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
      ⟨[A, pktImp A B, pktImp B C], [C]⟩ 19 :=
    (PKTDerives.cutGen B e1 e3
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ hx => by cases hx)
      (fun x hx => by
        rw [List.mem_singleton.mp hx]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun x hx => hx)
      (by omega) (by pkt_depth) (by pkt_size)).steps_le (by omega)
  have c2 : PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
      ⟨[A, pktImp A B, pktImp A (pktImp B C)], [C]⟩ 32 :=
    (PKTDerives.cutGen (pktImp B C) e2
      (PKTDerives.struct c1
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rw [List.mem_singleton.mp hx'']; exact List.mem_cons_self)
        (fun x hx => hx) (by pkt_depth) (by pkt_size))
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp hx']
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun _ hx => by cases hx) (fun x hx => hx) (fun x hx => hx)
      (by pkt_depth) (by pkt_depth) (by pkt_size)).steps_le (by omega)
  have r1 := pkt_impR c2 (by pkt_depth) (by pkt_depth) (by pkt_depth) (by pkt_size)
  have r2 := pkt_impR r1 (by pkt_depth) (by pkt_depth) (by pkt_depth) (by pkt_size)
  have r3 := pkt_impR r2 (by pkt_depth) (by pkt_depth) (by pkt_depth) (by pkt_size)
  exact r3.steps_le (by omega)

private theorem sim_ac02_axDN_exFalso {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d₀ S : Nat} (hS1 : 1 ≤ S) :
    (∀ φ : AC02Formula n, (φ.neg.neg.imp φ).depth ≤ d₀ → (φ.neg.neg.imp φ).size ≤ S →
      PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀) ⟨[], [ac02ToPKT (φ.neg.neg.imp φ)]⟩ 20) ∧
    (∀ α β : AC02Formula n, (α.neg.imp (α.imp β)).depth ≤ d₀ → (α.neg.imp (α.imp β)).size ≤ S →
      PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀) ⟨[], [ac02ToPKT (α.neg.imp (α.imp β))]⟩ 20) := by
  obtain ⟨_, _, _, _, hw30, _⟩ := ac02W_props (d₀ := d₀) hS1
  refine ⟨fun φ hout_d hout_s => ?_, fun α β hout_d hout_s => ?_⟩
  · obtain ⟨_, hdφ, _, hsφ⟩ := imp_sub_bounds φ.neg.neg φ
    obtain ⟨hdA, hsA⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := φ)
    simp only [ac02ToPKT_imp, ac02ToPKT]
    have h0 : PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀) ⟨[ac02ToPKT φ], [ac02ToPKT φ]⟩ 2 :=
      PKTDerives.ax _ List.mem_cons_self List.mem_cons_self (by pkt_depth) (by pkt_size)
    have h1 := PKTDerives.negR _ h0 (by pkt_depth) (by pkt_size)
    have h2 := PKTDerives.negL _ h1 (by pkt_depth) (by pkt_size)
    have h3 := pkt_impR h2 (by pkt_depth) (by pkt_depth) (by pkt_depth) (by pkt_size)
    exact h3.steps_le (by omega)
  · obtain ⟨_, hd1, _, hs1⟩ := imp_sub_bounds α.neg (α.imp β)
    obtain ⟨hdα, hdβ, hsα, hsβ⟩ := imp_sub_bounds α β
    obtain ⟨hdA, hsA⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := α)
    obtain ⟨hdB, hsB⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := β)
    simp only [ac02ToPKT_imp, ac02ToPKT]
    have h0 : PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
        ⟨[ac02ToPKT α], [ac02ToPKT α, ac02ToPKT β]⟩ 2 :=
      PKTDerives.ax _ List.mem_cons_self List.mem_cons_self (by pkt_depth) (by pkt_size)
    have h1 := (PKTDerives.negL _ h0 (by pkt_depth) (by pkt_size)).swapL
      (by pkt_depth) (by pkt_size)
    have h2 := pkt_impR h1 (by pkt_depth) (by pkt_depth) (by pkt_depth) (by pkt_size)
    have h3 := pkt_impR h2 (by pkt_depth) (by pkt_depth) (by pkt_depth) (by pkt_size)
    exact h3.steps_le (by omega)

private theorem sim_ac02_xor_pair {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d₀ S : Nat} (hS1 : 1 ≤ S) (α β : AC02Formula n) (s₁ s₂ : Bool) :
    (((if s₁ then α else .neg α).imp
        ((if s₂ then β else .neg β).imp (xorEqFormula [α, β] (xor s₁ s₂)))).depth ≤ d₀ →
      ((if s₁ then α else .neg α).imp
        ((if s₂ then β else .neg β).imp (xorEqFormula [α, β] (xor s₁ s₂)))).size ≤ S →
      PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
        ⟨[], [ac02ToPKT ((if s₁ then α else .neg α).imp
          ((if s₂ then β else .neg β).imp (xorEqFormula [α, β] (xor s₁ s₂))))]⟩ 42020) ∧
    (((xorEqFormula [α, β] (xor s₁ s₂)).imp
        ((if s₁ then α else .neg α).imp (if s₂ then β else .neg β))).depth ≤ d₀ →
      ((xorEqFormula [α, β] (xor s₁ s₂)).imp
        ((if s₁ then α else .neg α).imp (if s₂ then β else .neg β))).size ≤ S →
      PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
        ⟨[], [ac02ToPKT ((xorEqFormula [α, β] (xor s₁ s₂)).imp
          ((if s₁ then α else .neg α).imp (if s₂ then β else .neg β)))]⟩ 55020) := by
  obtain ⟨_, _, _, hEU, hw30, _⟩ := ac02W_props (d₀ := d₀) hS1
  have hw_pair_of : (ac02ToPKT α).size ≤ ac02E S d₀ → (ac02ToPKT β).size ≤ ac02E S d₀ →
      128 * ((2 + 4) * ((ac02ToPKT α).size + (ac02ToPKT β).size + 4)) ≤ ac02W S d₀ := by
    intro hsA hsB
    have h1 : (2 + 4) * ((ac02ToPKT α).size + (ac02ToPKT β).size + 4) ≤
        12 * (ac02E S d₀ + 4) := by omega
    have h2 : 4 * (ac02E S d₀ + 4) ≤ (S + 4) * (ac02E S d₀ + 4) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [ac02W]; omega
  refine ⟨fun hout_d hout_s => ?_, fun hout_d hout_s => ?_⟩
  · obtain ⟨hda, hrest_d, hsa, hrest_s⟩ := imp_sub_bounds
      (if s₁ then α else .neg α) ((if s₂ then β else .neg β).imp (xorEqFormula [α, β] (xor s₁ s₂)))
    obtain ⟨hdb, hdx, hsb, hsx⟩ := imp_sub_bounds
      (if s₂ then β else .neg β) (xorEqFormula [α, β] (xor s₁ s₂))
    obtain ⟨hdα, hsα⟩ := signed_sub_bounds α s₁
    obtain ⟨hdβ, hsβ⟩ := signed_sub_bounds β s₂
    obtain ⟨hdA, hsA⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := α)
    obtain ⟨hdB, hsB⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := β)
    obtain ⟨_, hsX⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega)
      (φ := xorEqFormula [α, β] (xor s₁ s₂))
    rw [ac02ToPKT_imp, ac02ToPKT_imp, ac02ToPKT_signed, ac02ToPKT_signed, ac02ToPKT_xorEqFormula]
    rw [ac02ToPKT_xorEqFormula] at hsX
    simp only [List.map_cons, List.map_nil] at hsX ⊢
    have hp := (pkt_xor_pair_intro (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8)
      (w := ac02W S d₀) (ac02ToPKT α) (ac02ToPKT β) s₁ s₂
      (by omega) (hw_pair_of hsA hsB)).swapL
      (by have := depth_pktXorEq_le [ac02ToPKT α, ac02ToPKT β] (xor s₁ s₂)
          have := depth_pktSigned_eq (ac02ToPKT α) s₁
          have := depth_pktSigned_eq (ac02ToPKT β) s₂; pkt_depth)
      (by have := size_pktSigned_le (ac02ToPKT α) s₁
          have := size_pktSigned_le (ac02ToPKT β) s₂; pkt_size)
    have r1 := pkt_impR hp
      (by have := depth_pktXorEq_le [ac02ToPKT α, ac02ToPKT β] (xor s₁ s₂)
          have := depth_pktSigned_eq (ac02ToPKT β) s₂; pkt_depth)
      (by have := depth_pktSigned_eq (ac02ToPKT α) s₁; pkt_depth)
      (by pkt_depth)
      (by have := size_pktSigned_le (ac02ToPKT α) s₁
          have := size_pktSigned_le (ac02ToPKT β) s₂; pkt_size)
    have r2 := pkt_impR r1
      (by have := depth_pktXorEq_le [ac02ToPKT α, ac02ToPKT β] (xor s₁ s₂)
          have := depth_pktSigned_eq (ac02ToPKT α) s₁
          have := depth_pktSigned_eq (ac02ToPKT β) s₂; pkt_depth)
      (by pkt_depth) (by pkt_depth)
      (by have := size_pktSigned_le (ac02ToPKT α) s₁
          have := size_pktSigned_le (ac02ToPKT β) s₂; pkt_size)
    exact r2.steps_le (by omega)
  · obtain ⟨hdl, hrest_d, hsl, hrest_s⟩ := imp_sub_bounds
      (xorEqFormula [α, β] (xor s₁ s₂))
      ((if s₁ then α else .neg α).imp (if s₂ then β else .neg β))
    obtain ⟨hda, hdb, hsa, hsb⟩ := imp_sub_bounds
      (if s₁ then α else .neg α) (if s₂ then β else .neg β)
    obtain ⟨hdα, hsα⟩ := signed_sub_bounds α s₁
    obtain ⟨hdβ, hsβ⟩ := signed_sub_bounds β s₂
    obtain ⟨hdA, hsA⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := α)
    obtain ⟨hdB, hsB⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := β)
    obtain ⟨_, hsX⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega)
      (φ := xorEqFormula [α, β] (xor s₁ s₂))
    rw [ac02ToPKT_imp, ac02ToPKT_imp, ac02ToPKT_xorEqFormula, ac02ToPKT_signed, ac02ToPKT_signed]
    rw [ac02ToPKT_xorEqFormula] at hsX
    simp only [List.map_cons, List.map_nil] at hsX ⊢
    have hp := (pkt_xor_pair_elim (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8)
      (w := ac02W S d₀) (ac02ToPKT α) (ac02ToPKT β) s₁ s₂
      (by omega) (hw_pair_of hsA hsB)).swapL
      (by have := depth_pktXorEq_le [ac02ToPKT α, ac02ToPKT β] (xor s₁ s₂)
          have := depth_pktSigned_eq (ac02ToPKT α) s₁
          have := depth_pktSigned_eq (ac02ToPKT β) s₂; pkt_depth)
      (by have := size_pktSigned_le (ac02ToPKT α) s₁
          have := size_pktSigned_le (ac02ToPKT β) s₂; pkt_size)
    have r1 := pkt_impR hp
      (by have := depth_pktSigned_eq (ac02ToPKT α) s₁
          have := depth_pktSigned_eq (ac02ToPKT β) s₂; pkt_depth)
      (by have := depth_pktXorEq_le [ac02ToPKT α, ac02ToPKT β] (xor s₁ s₂); pkt_depth)
      (by pkt_depth)
      (by have := size_pktSigned_le (ac02ToPKT α) s₁
          have := size_pktSigned_le (ac02ToPKT β) s₂; pkt_size)
    have r2 := pkt_impR r1
      (by have := depth_pktXorEq_le [ac02ToPKT α, ac02ToPKT β] (xor s₁ s₂)
          have := depth_pktSigned_eq (ac02ToPKT α) s₁
          have := depth_pktSigned_eq (ac02ToPKT β) s₂; pkt_depth)
      (by pkt_depth) (by pkt_depth)
      (by have := size_pktSigned_le (ac02ToPKT α) s₁
          have := size_pktSigned_le (ac02ToPKT β) s₂; pkt_size)
    exact r2.steps_le (by omega)

private theorem sim_ac02_xor_combine_ax {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d₀ S : Nat} (hS1 : 1 ≤ S) (fs gs : List (AC02Formula n)) (r₁ r₂ : Bool)
    (hout_d : ((xorEqFormula fs r₁).imp
        ((xorEqFormula gs r₂).imp (xorEqFormula (fs ++ gs) (xor r₁ r₂)))).depth ≤ d₀)
    (hout_s : ((xorEqFormula fs r₁).imp
        ((xorEqFormula gs r₂).imp (xorEqFormula (fs ++ gs) (xor r₁ r₂)))).size ≤ S) :
    PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
      ⟨[], [ac02ToPKT ((xorEqFormula fs r₁).imp
        ((xorEqFormula gs r₂).imp (xorEqFormula (fs ++ gs) (xor r₁ r₂))))]⟩
      (2300 * (2 * S + 6) ^ 6) := by
  obtain ⟨_, _, hU25, _, _, hw128⟩ := ac02W_props (d₀ := d₀) hS1
  have hB6 : 262144 ≤ (2 * S + 6) ^ 6 :=
    Nat.pow_le_pow_left (show 8 ≤ 2 * S + 6 by omega) 6
  obtain ⟨hdx1, hrd, hsx1, hrs⟩ := imp_sub_bounds (xorEqFormula fs r₁)
    ((xorEqFormula gs r₂).imp (xorEqFormula (fs ++ gs) (xor r₁ r₂)))
  obtain ⟨hdx2, hdx12, hsx2, hsx12⟩ := imp_sub_bounds (xorEqFormula gs r₂)
    (xorEqFormula (fs ++ gs) (xor r₁ r₂))
  obtain ⟨hmd_fg, hsum_fg⟩ := xorEq_sub_bounds (fs ++ gs) (xor r₁ r₂)
  obtain ⟨hdFG, hsFG, hlenFG⟩ := ac02ToPKT_list_bounds hS1 d₀
    (by omega) (by omega) (fs := fs ++ gs)
  obtain ⟨_, _, _, hpar_u⟩ := wunit_bounds (n := n) (L := S) (S := ac02E S d₀) hw128
  let Fs := fs.map ac02ToPKT
  let Gs := gs.map ac02ToPKT
  have hmap_sp : (fs ++ gs).map ac02ToPKT = Fs ++ Gs := List.map_append
  rw [hmap_sp] at hdFG hsFG
  rw [List.length_append] at hlenFG
  have hsum_sp := PKTFormula.sumSize_append Fs Gs
  have hmd_sp := PKTFormula.maxDepth_append Fs Gs
  have hlen_FG : (Fs ++ Gs).length ≤ 2 * S + 2 := by
    rw [List.length_append, List.length_map, List.length_map]; omega
  obtain ⟨_, hxF⟩ := hpar_u Fs (by rw [List.length_map]; omega) (by omega)
  obtain ⟨_, hxG⟩ := hpar_u Gs (by rw [List.length_map]; omega) (by omega)
  obtain ⟨_, hxFG⟩ := hpar_u (Fs ++ Gs) hlen_FG (by omega)
  simp only [ac02ToPKT_imp, ac02ToPKT_xorEqFormula]
  rw [hmap_sp]
  have hw_u : 120 * ((S + 4) * (ac02E S d₀ + 4)) + 20 ≤ ac02W S d₀ := by
    dsimp only [ac02W]; omega
  have happ := (pkt_xor_append (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8) (w := ac02W S d₀)
    (L := S) (S := ac02E S d₀) Fs Gs r₁ r₂ hlen_FG (by omega) (by omega) hw128).swapL
    (by have := depth_pktXorEq_le Fs r₁; have := depth_pktXorEq_le Gs r₂
        have := depth_pktXorEq_le (Fs ++ Gs) (xor r₁ r₂); pkt_depth)
    (by have := hxF r₁; have := hxG r₂; have := hxFG (xor r₁ r₂); pkt_size)
  have r1 := pkt_impR happ
    (by have := depth_pktXorEq_le Gs r₂
        have := depth_pktXorEq_le (Fs ++ Gs) (xor r₁ r₂); pkt_depth)
    (by have := depth_pktXorEq_le Fs r₁; pkt_depth) (by pkt_depth)
    (by have := hxF r₁; have := hxG r₂; have := hxFG (xor r₁ r₂); pkt_size)
  have r2 := pkt_impR r1
    (by have := depth_pktXorEq_le Fs r₁; have := depth_pktXorEq_le Gs r₂
        have := depth_pktXorEq_le (Fs ++ Gs) (xor r₁ r₂); pkt_depth)
    (by pkt_depth) (by pkt_depth)
    (by have := hxF r₁; have := hxG r₂; have := hxFG (xor r₁ r₂); pkt_size)
  have hF_bd : Fs.length + 1 ≤ 2 * S + 6 := by rw [List.length_map]; omega
  have hp4 : ((Fs ++ Gs).length + 4) ^ 4 ≤ (2 * S + 6) ^ 5 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 4)
      (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 5))
  have hm : (Fs.length + 1) * (1100 * ((Fs ++ Gs).length + 4) ^ 4) ≤
      (2 * S + 6) * (1100 * (2 * S + 6) ^ 5) :=
    Nat.mul_le_mul hF_bd (Nat.mul_le_mul_left 1100 hp4)
  have heq_p6 : (2 * S + 6) * (1100 * (2 * S + 6) ^ 5) = 1100 * (2 * S + 6) ^ 6 := by
    rw [Nat.mul_left_comm (2 * S + 6) 1100, ← Nat.pow_succ', Nat.succ_eq_add_one]
  rw [heq_p6] at hm
  exact r2.steps_le (by omega)

private theorem ac02Step_to_pkt {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d₀ S : Nat} (hS1 : 1 ≤ S) (prev : List (AC02Formula n)) (s : AC02Step n)
    (hs : s.isValid cnf prev = true)
    (hprev : ∀ φ ∈ prev, φ.depth ≤ d₀ ∧ φ.size ≤ S ∧
      (⟨[], [ac02ToPKT φ]⟩ : PKTSequent n) ∈ avail)
    (hout_d : (s.formula prev).depth ≤ d₀)
    (hout_s : (s.formula prev).size ≤ S) :
    PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
      ⟨[], [ac02ToPKT (s.formula prev)]⟩ (2300 * (2 * S + 6) ^ 6) := by
  obtain ⟨hE1, hSE, hU25, hEU, hw30, hw128⟩ := ac02W_props (d₀ := d₀) hS1
  have hB6 : 262144 ≤ (2 * S + 6) ^ 6 :=
    Nat.pow_le_pow_left (show 8 ≤ 2 * S + 6 by omega) 6
  have hS_le_B6 : S ≤ (2 * S + 6) ^ 6 := by
    have h1 : (2 * S + 6) ^ 1 ≤ (2 * S + 6) ^ 6 :=
      Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 6)
    rw [Nat.pow_one] at h1; omega
  obtain ⟨hd_out, hs_out⟩ := ac02ToPKT_bounds hS1 d₀ hout_d hout_s
  cases s with
  | hyp c =>
      have hc : c ∈ cnf := of_decide_eq_true hs
      dsimp only [AC02Step.formula] at hs_out ⊢
      rw [ac02ToPKT_clauseToAC02] at hs_out ⊢
      exact (PKTDerives.hyp hc (by omega) (by omega)).steps_le (by omega)
  | axK φ ψ =>
      exact (sim_ac02_axK hS1 φ ψ hout_d hout_s).steps_le (by omega)
  | axS φ ψ χ =>
      exact (sim_ac02_axS hS1 φ ψ χ hout_d hout_s).steps_le (by omega)
  | axDN φ =>
      exact ((sim_ac02_axDN_exFalso hS1).1 φ hout_d hout_s).steps_le (by omega)
  | axExFalso α β =>
      exact ((sim_ac02_axDN_exFalso hS1).2 α β hout_d hout_s).steps_le (by omega)
  | xorPairIntro α β s₁ s₂ =>
      exact ((sim_ac02_xor_pair hS1 α β s₁ s₂).1 hout_d hout_s).steps_le (by omega)
  | xorPairElim α β s₁ s₂ =>
      exact ((sim_ac02_xor_pair hS1 α β s₁ s₂).2 hout_d hout_s).steps_le (by omega)
  | axXorCombine fs gs r₁ r₂ =>
      exact sim_ac02_xor_combine_ax hS1 fs gs r₁ r₂ hout_d hout_s
  | xorNil =>
      dsimp only [AC02Step.formula]
      have h : ac02ToPKT (.neg (.xorList ([] : List (AC02Formula n)))) =
          pktXorEq ([] : List (PKTFormula n)) false := rfl
      rw [h]
      exact (pkt_xor_nil (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8) (w := ac02W S d₀)
        (by omega) (by omega)).steps_le (by omega)
  | axXorSingleton α s =>
      dsimp only [AC02Step.formula] at hout_d hout_s ⊢
      obtain ⟨hda, hdx, hsa, hsx⟩ := imp_sub_bounds
        (if s then α else .neg α) (xorEqFormula [α] s)
      obtain ⟨hdα, hsα⟩ := signed_sub_bounds α s
      obtain ⟨hdA, hsA⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := α)
      obtain ⟨_, hsX⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := xorEqFormula [α] s)
      rw [ac02ToPKT_imp, ac02ToPKT_signed, ac02ToPKT_xorEqFormula]
      rw [ac02ToPKT_xorEqFormula] at hsX
      simp only [List.map_cons, List.map_nil] at hsX ⊢
      have hsg := pkt_xor_singleton (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8)
        (w := ac02W S d₀) (ac02ToPKT α) s (by omega)
        (Nat.le_trans (Nat.mul_le_mul_left 128 (Nat.mul_le_mul (by omega) (by omega))) hw128)
      have himp := pkt_impR hsg
        (by have := depth_pktXorEq_le [ac02ToPKT α] s
            have := depth_pktSigned_eq (ac02ToPKT α) s; pkt_depth)
        (by pkt_depth) (by pkt_depth)
        (by have := size_pktSigned_le (ac02ToPKT α) s; pkt_size)
      exact himp.steps_le (by omega)
  | mp i j =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs ⊢
      rcases hi : prev[i]? with _ | φ <;> rcases hj : prev[j]? with _ | χ
      · simp [hi, hj] at hs
      · simp [hi, hj] at hs
      · simp [hi, hj] at hs
      · simp only [hi, hj] at hs ⊢
        rcases χ with _ | _ | _ | _ | fs | _
        all_goals try simp at hs
        rcases fs with _ | ⟨g1, fs1⟩
        · simp at hs
        · rcases g1 with _ | _ | φ' | _ | _ | _
          all_goals try simp at hs
          rcases fs1 with _ | ⟨ψ, fs2⟩
          · simp at hs
          · rcases fs2 with _ | _
            · have heq : φ = φ' := of_decide_eq_true hs
              subst heq
              obtain ⟨hdφ, hsφ, havφ⟩ := hprev φ (List.mem_of_getElem? hi)
              obtain ⟨hd_imp, hs_imp, hav_imp⟩ := hprev (φ.imp ψ) (List.mem_of_getElem? hj)
              obtain ⟨_, hdψ, _, hsψ⟩ := imp_sub_bounds φ ψ
              obtain ⟨hdA, hsA⟩ := ac02ToPKT_bounds hS1 d₀ hdφ hsφ
              obtain ⟨hdB, hsB⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := ψ)
              rw [ac02ToPKT_imp] at hav_imp
              have hmp := pkt_imp_mp (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8)
                (w := ac02W S d₀) (PKTDerives.avail_mem havφ) (PKTDerives.avail_mem hav_imp)
                (by omega) (by omega)
              exact hmp.steps_le (by omega)
            · simp at hs
  | andIntro idxs fs =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs hd_out hs_out ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      have hlist : PKTDerivesL cnf avail (3 * d₀ + 8) (ac02W S d₀)
          ((fs.map ac02ToPKT).map fun g => ⟨[], [g]⟩) 0 := by
        rw [List.map_map]
        exact (PKTDerivesL.of_forall_mem (avail := avail) (d := 3 * d₀ + 8) (w := ac02W S d₀)
          (cnf := cnf) fs (fun f => ⟨[], [ac02ToPKT f]⟩) 0 (fun f hf => by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
            have hk_zip : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
              rw [List.mem_iff_getElem]; exact ⟨k, by simp [hs.1, hk], by simp⟩
            have hp := hs.2 _ hk_zip
            exact PKTDerives.avail_mem (hprev _ (List.mem_of_getElem? hp)).2.2)).steps_le (by simp)
      simp only [ac02ToPKT, ac02ToPKTList_eq_map] at hd_out hs_out ⊢
      exact (PKTDerives.andR (fs.map ac02ToPKT) hlist
        (by pkt_depth) (by pkt_size)).steps_le (by omega)
  | andElim i k =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs ⊢
      rcases hi : prev[i]? with _ | χ
      · simp [hi] at hs
      · rcases χ with _ | _ | _ | fs | _ | _
        all_goals try simp [hi] at hs
        have hk : k < fs.length := of_decide_eq_true (by simpa [hi] using hs)
        obtain ⟨hd_and, hs_and, hav_and⟩ := hprev (.andList fs) (List.mem_of_getElem? hi)
        obtain ⟨hd_andP, hs_andP⟩ := ac02ToPKT_bounds hS1 d₀ hd_and hs_and
        have hmem_k : fs.getD k (.const false) ∈ fs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          exact List.getElem_mem hk
        obtain ⟨hdk0, hsk0⟩ := ac02_mem_bounds fs hmem_k
        simp only [AC02Formula.depth, AC02Formula.size] at hd_and hs_and
        obtain ⟨hdk, hsk⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega)
          (φ := fs.getD k (.const false))
        simp only [ac02ToPKT, ac02ToPKTList_eq_map] at hav_and hd_andP hs_andP
        have hax : PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
            ⟨[(fs.map ac02ToPKT).getD k (.const false)],
              [ac02ToPKT (fs.getD k (.const false))]⟩ 2 := by
          rw [getD_map_ac02ToPKT fs k hk]
          exact PKTDerives.ax _ List.mem_cons_self List.mem_cons_self (by pkt_depth) (by pkt_size)
        have hand := PKTDerives.andL k (fs.map ac02ToPKT) (by rw [List.length_map]; exact hk) hax
          (by pkt_depth) (by pkt_size)
        have hmp := PKTDerives.mp0 (PKTDerives.avail_mem hav_and) hand
          (by omega) (by pkt_depth) (by pkt_size)
        exact hmp.steps_le (by omega)
  | orIntro fs i k =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs hd_out hs_out ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨_, _, hav_k⟩ := hprev _ (List.mem_of_getElem? hs.2)
      have hav0 : PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
          ⟨[], [(fs.map ac02ToPKT).getD k (.const false)]⟩ 0 := by
        rw [getD_map_ac02ToPKT fs k hs.1]; exact PKTDerives.avail_mem hav_k
      simp only [ac02ToPKT, ac02ToPKTList_eq_map] at hd_out hs_out ⊢
      exact (PKTDerives.orR k (fs.map ac02ToPKT) (by rw [List.length_map]; exact hs.1) hav0
        (by pkt_depth) (by pkt_size)).steps_le (by omega)
  | orCases i idxs ψ =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs hout_d hout_s ⊢
      rcases hi : prev[i]? with _ | χ
      · simp [hi] at hs
      · rcases χ with _ | _ | _ | _ | fs | _
        all_goals try simp [hi] at hs
        have hs' : idxs.length = fs.length ∧
            ∀ a b, (a, b) ∈ idxs.zip fs → prev[a]? = some (b.imp ψ) := by
          simpa only [hi, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using hs
        obtain ⟨hd_or, hs_or, hav_or⟩ := hprev (.orList fs) (List.mem_of_getElem? hi)
        obtain ⟨hd_orP, hs_orP⟩ := ac02ToPKT_bounds hS1 d₀ hd_or hs_or
        obtain ⟨hdB, hsB⟩ := ac02ToPKT_bounds hS1 d₀ hout_d hout_s
        have hfs_len : fs.length ≤ S := by
          have := ac02_length_le_sumSize fs
          simp only [AC02Formula.size] at hs_or; omega
        have hbranches : PKTDerivesL cnf avail (3 * d₀ + 8) (ac02W S d₀)
            ((fs.map ac02ToPKT).map fun g => ⟨[g], [ac02ToPKT ψ]⟩) (12 * fs.length) := by
          rw [List.map_map]
          exact PKTDerivesL.of_forall_mem (avail := avail) (d := 3 * d₀ + 8) (w := ac02W S d₀)
            (cnf := cnf) fs (fun f => ⟨[ac02ToPKT f], [ac02ToPKT ψ]⟩) 12 (fun f hf => by
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
              have hk_zip : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
                rw [List.mem_iff_getElem]; exact ⟨k, by simp [hs'.1, hk], by simp⟩
              have himp_mem := List.mem_of_getElem? (hs'.2 (idxs[k]'(by omega)) (fs[k]'hk) hk_zip)
              obtain ⟨hd_imp, hs_imp, hav_imp⟩ := hprev ((fs[k]'hk).imp ψ) himp_mem
              obtain ⟨hdf, _, hsf, _⟩ := imp_sub_bounds (fs[k]'hk) ψ
              obtain ⟨hdA, hsA⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := fs[k]'hk)
              rw [ac02ToPKT_imp] at hav_imp
              have hav_imp0 : PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
                  ⟨[], [pktImp (ac02ToPKT (fs[k]'hk)) (ac02ToPKT ψ)]⟩ 0 :=
                PKTDerives.avail_mem hav_imp
              have hel := (pkt_imp_elim (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8)
                (w := ac02W S d₀) (ac02ToPKT (fs[k]'hk)) (ac02ToPKT ψ) (by omega) (by omega)).swapL
                (by pkt_depth) (by pkt_size)
              exact (PKTDerives.cutGen (pktImp (ac02ToPKT (fs[k]'hk)) (ac02ToPKT ψ))
                hav_imp0 hel
                (fun _ hx => by cases hx) (fun _ hx => by cases hx)
                (fun x hx => hx) (fun x hx => hx)
                (by pkt_depth) (by pkt_depth) (by pkt_size)).steps_le (by omega))
        simp only [ac02ToPKT, ac02ToPKTList_eq_map] at hav_or hd_orP hs_orP
        have horL := PKTDerives.orL (fs.map ac02ToPKT) hbranches (by pkt_depth) (by pkt_size)
        have hmp := PKTDerives.mp0 (PKTDerives.avail_mem hav_or) horL
          (by omega) (by pkt_depth) (by pkt_size)
        exact hmp.steps_le (by omega)
  | axOrIntro fs k =>
      dsimp only [AC02Step.formula] at hout_d hout_s ⊢
      if hk : k < fs.length then
        simp only [hk, ↓reduceIte] at hout_d hout_s ⊢
        obtain ⟨hdg0, hd_or0, hsg0, hs_or0⟩ := imp_sub_bounds
          (fs.getD k (.const false)) (.orList fs)
        obtain ⟨hdg, hsg⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega)
          (φ := fs.getD k (.const false))
        obtain ⟨hdO, hsO⟩ := ac02ToPKT_bounds hS1 d₀ (by omega) (by omega) (φ := .orList fs)
        rw [ac02ToPKT_imp]
        simp only [ac02ToPKT, ac02ToPKTList_eq_map] at hdO hsO ⊢
        have hax : PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
            ⟨[ac02ToPKT (fs.getD k (.const false))],
              [(fs.map ac02ToPKT).getD k (.const false)]⟩ 2 := by
          rw [getD_map_ac02ToPKT fs k hk]
          exact PKTDerives.ax _ List.mem_cons_self List.mem_cons_self (by pkt_depth) (by pkt_size)
        have hor := PKTDerives.orR k (fs.map ac02ToPKT) (by rw [List.length_map]; exact hk) hax
          (by pkt_depth) (by pkt_size)
        have himp := pkt_impR hor (by pkt_depth) (by pkt_depth) (by pkt_depth) (by pkt_size)
        exact himp.steps_le (by omega)
      else
        simp only [hk, ↓reduceIte, ac02ToPKT]
        exact (PKTDerives.constTrueR List.mem_cons_self (by pkt_depth) (by pkt_size)).steps_le
          (by omega)
  | xorCombine i j =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs ⊢
      rcases hi : prev[i]? with _ | f₁ <;> rcases hj : prev[j]? with _ | f₂
      · simp [hi, hj] at hs
      · simp [hi, hj] at hs
      · simp [hi, hj] at hs
      · simp only [hi, hj] at hs ⊢
        rcases hx1 : asXorEq f₁ with _ | ⟨fs, r₁⟩ <;> rcases hx2 : asXorEq f₂ with _ | ⟨gs, r₂⟩
        · simp [hx1, hx2] at hs
        · simp [hx1, hx2] at hs
        · simp [hx1, hx2] at hs
        · simp only [ac02ToPKT_xorEqFormula]
          obtain ⟨hdf1, hsf1, hav1⟩ := hprev f₁ (List.mem_of_getElem? hi)
          obtain ⟨hdf2, hsf2, hav2⟩ := hprev f₂ (List.mem_of_getElem? hj)
          rw [eq_of_asXorEq hx1] at hdf1 hsf1 hav1
          rw [eq_of_asXorEq hx2] at hdf2 hsf2 hav2
          rw [ac02ToPKT_xorEqFormula] at hav1 hav2
          obtain ⟨hmd_fs, hsum_fs⟩ := xorEq_sub_bounds fs r₁
          obtain ⟨hmd_gs, hsum_gs⟩ := xorEq_sub_bounds gs r₂
          obtain ⟨hdF, hsF, hlenF⟩ := ac02ToPKT_list_bounds hS1 d₀ (by omega) (by omega) (fs := fs)
          obtain ⟨hdG, hsG, hlenG⟩ := ac02ToPKT_list_bounds hS1 d₀ (by omega) (by omega) (fs := gs)
          obtain ⟨_, _, _, hpar_u⟩ := wunit_bounds (n := n) (L := S) (S := ac02E S d₀) hw128
          let Fs := fs.map ac02ToPKT
          let Gs := gs.map ac02ToPKT
          change PKTFormula.depth.maxDepth Fs ≤ 3 * d₀ at hdF
          change PKTFormula.size.sumSize Fs ≤ ac02E S d₀ at hsF
          change PKTFormula.depth.maxDepth Gs ≤ 3 * d₀ at hdG
          change PKTFormula.size.sumSize Gs ≤ ac02E S d₀ at hsG
          change (⟨[], [pktXorEq Fs r₁]⟩ : PKTSequent n) ∈ avail at hav1
          change (⟨[], [pktXorEq Gs r₂]⟩ : PKTSequent n) ∈ avail at hav2
          have hlen_FG : (Fs ++ Gs).length ≤ 2 * S + 2 := by
            rw [List.length_append]; dsimp only [Fs, Gs]
            rw [List.length_map, List.length_map]; omega
          have hsum_FG : PKTFormula.size.sumSize (Fs ++ Gs) ≤ 2 * ac02E S d₀ + 2 := by
            rw [PKTFormula.sumSize_append]; omega
          have hd_FG : PKTFormula.depth.maxDepth (Fs ++ Gs) + 3 ≤ 3 * d₀ + 8 := by
            rw [PKTFormula.maxDepth_append]; omega
          obtain ⟨_, hxF⟩ := hpar_u Fs (by dsimp only [Fs]; rw [List.length_map]; omega) (by omega)
          obtain ⟨_, hxG⟩ := hpar_u Gs (by dsimp only [Gs]; rw [List.length_map]; omega) (by omega)
          obtain ⟨_, hxFG⟩ := hpar_u (Fs ++ Gs) hlen_FG hsum_FG
          have hw_u : 60 * ((S + 4) * (ac02E S d₀ + 4)) + 10 ≤ ac02W S d₀ := by
            dsimp only [ac02W]; omega
          have happ := pkt_xor_append (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8)
            (w := ac02W S d₀) (L := S) (S := ac02E S d₀) Fs Gs r₁ r₂ hlen_FG hsum_FG hd_FG hw128
          have hc1 : PKTDerives cnf avail (3 * d₀ + 8) (ac02W S d₀)
              ⟨[pktXorEq Gs r₂], [pktXorEq (Fs ++ Gs) (xor r₁ r₂)]⟩ _ :=
            PKTDerives.cutGen (pktXorEq Fs r₁) (PKTDerives.avail_mem hav1) happ
              (fun _ hx => by cases hx) (fun _ hx => by cases hx)
              (fun x hx => hx) (fun x hx => hx)
              (Nat.le_trans (depth_pktXorEq_le Fs r₁) (by omega))
              (by have := depth_pktXorEq_le Gs r₂
                  have := depth_pktXorEq_le (Fs ++ Gs) (xor r₁ r₂); pkt_depth)
              (by have := hxF r₁; have := hxG r₂; have := hxFG (xor r₁ r₂); pkt_size)
          have hc2 := PKTDerives.mp0 (PKTDerives.avail_mem hav2) hc1
            (Nat.le_trans (depth_pktXorEq_le Gs r₂) (by omega))
            (by have := depth_pktXorEq_le (Fs ++ Gs) (xor r₁ r₂); pkt_depth)
            (by have := hxG r₂; have := hxFG (xor r₁ r₂); pkt_size)
          rw [List.map_append]
          have hF_bd : Fs.length + 1 ≤ 2 * S + 6 := by rw [List.length_map]; omega
          have hp4 : ((Fs ++ Gs).length + 4) ^ 4 ≤ (2 * S + 6) ^ 5 :=
            Nat.le_trans (Nat.pow_le_pow_left (by omega) 4)
              (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 5))
          have hm : (Fs.length + 1) * (1100 * ((Fs ++ Gs).length + 4) ^ 4) ≤
              (2 * S + 6) * (1100 * (2 * S + 6) ^ 5) :=
            Nat.mul_le_mul hF_bd (Nat.mul_le_mul_left 1100 hp4)
          have heq_p6 : (2 * S + 6) * (1100 * (2 * S + 6) ^ 5) = 1100 * (2 * S + 6) ^ 6 := by
            rw [Nat.mul_left_comm (2 * S + 6) 1100, ← Nat.pow_succ', Nat.succ_eq_add_one]
          rw [heq_p6] at hm
          exact hc2.steps_le (by omega)
  | xorMod2 i gs =>
      dsimp only [AC02Step.isValid, AC02Step.formula] at hs hout_d hout_s ⊢
      rcases hi : prev[i]? with _ | f
      · simp [hi] at hs
      · rcases hxf : asXorEq f with _ | ⟨fs, r⟩
        · simp [hi, hxf] at hs
        · simp only [hi, hxf, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs hout_d hout_s ⊢
          obtain ⟨hdf, hsf, hav⟩ := hprev f (List.mem_of_getElem? hi)
          rw [eq_of_asXorEq hxf] at hdf hsf hav
          rw [ac02ToPKT_xorEqFormula] at hav ⊢
          obtain ⟨hmd_fs, hsum_fs⟩ := xorEq_sub_bounds fs r
          obtain ⟨hmd_gs, hsum_gs⟩ := xorEq_sub_bounds gs r
          obtain ⟨hdF, hsF, hlenF⟩ := ac02ToPKT_list_bounds hS1 d₀ (by omega) (by omega) (fs := fs)
          obtain ⟨hdG, hsG, hlenG⟩ := ac02ToPKT_list_bounds hS1 d₀ (by omega) (by omega) (fs := gs)
          obtain ⟨_, _, _, hpar_u⟩ := wunit_bounds (n := n) (L := S) (S := ac02E S d₀) hw128
          obtain ⟨_, hxF⟩ := hpar_u (fs.map ac02ToPKT) (by rw [List.length_map]; omega) (by omega)
          obtain ⟨_, hxG⟩ := hpar_u (gs.map ac02ToPKT) (by rw [List.length_map]; omega) (by omega)
          have hw_u : 60 * ((S + 4) * (ac02E S d₀ + 4)) + 10 ≤ ac02W S d₀ := by
            dsimp only [ac02W]; omega
          have hmod := pkt_ac02_xor_mod2 (cnf := cnf) (avail := avail) (d := 3 * d₀ + 8)
            (w := ac02W S d₀) (L := S) (E := ac02E S d₀) fs gs r
            (by rw [List.length_append]; omega)
            (by rw [List.map_append, PKTFormula.sumSize_append]; omega)
            (by rw [List.map_append, PKTFormula.maxDepth_append]; omega)
            hw128 hs
          have hmp := PKTDerives.mp0 (PKTDerives.avail_mem hav) hmod
            (Nat.le_trans (depth_pktXorEq_le _ r) (by omega))
            (by have := depth_pktXorEq_le (gs.map ac02ToPKT) r; pkt_depth)
            (by have := hxF r; have := hxG r; pkt_size)
          have hm : (2 * S + 3) * (2200 * (2 * S + 6) ^ 5) ≤
              (2 * S + 6) * (2200 * (2 * S + 6) ^ 5) :=
            Nat.mul_le_mul_right _ (by omega)
          have heq_p6 : (2 * S + 6) * (2200 * (2 * S + 6) ^ 5) = 2200 * (2 * S + 6) ^ 6 := by
            rw [Nat.mul_left_comm (2 * S + 6) 2200, ← Nat.pow_succ', Nat.succ_eq_add_one]
          rw [heq_p6] at hm
          exact hmp.steps_le (by omega)

private theorem ac02Run_mem_prefix {n : Nat} :
    ∀ (ss : List (AC02Step n)) (p : List (AC02Formula n)) {x : AC02Formula n},
      x ∈ p → x ∈ ac02Run p ss
  | [], _, _, hx => hx
  | _ :: ss, _, _, hx => ac02Run_mem_prefix ss _ (List.mem_append_left _ hx)

private theorem ac02Steps_to_pkt {n : Nat} {cnf : CNF n} {d₀ S : Nat} (hS1 : 1 ≤ S) :
    ∀ (steps : List (AC02Step n)) (prev : List (AC02Formula n)) (avail : List (PKTSequent n)),
      ac02StepsValid cnf prev steps = true →
      (∀ φ ∈ ac02Run prev steps, φ.depth ≤ d₀ ∧ φ.size ≤ S) →
      (∀ φ ∈ prev, (⟨[], [ac02ToPKT φ]⟩ : PKTSequent n) ∈ avail) →
      PKTDerivesL cnf avail (3 * d₀ + 8) (ac02W S d₀)
        ((ac02Run prev steps).map fun φ => ⟨[], [ac02ToPKT φ]⟩)
        (steps.length * (2300 * (2 * S + 6) ^ 6))
  | [], prev, avail, _, _, hav => by
      simp only [ac02Run, List.length_nil, Nat.zero_mul]
      exact PKTDerivesL.of_avail fun seq hseq => by
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hseq
        exact hav φ hφ
  | s :: ss, prev, avail, hval, hrun, hav => by
      simp only [ac02StepsValid, Bool.and_eq_true] at hval
      simp only [ac02Run] at hrun ⊢
      have hs_in : s.formula prev ∈ ac02Run (prev ++ [s.formula prev]) ss :=
        ac02Run_mem_prefix ss _ (List.mem_append_right _ List.mem_cons_self)
      have hstep := ac02Step_to_pkt (avail := avail) (d₀ := d₀) hS1 prev s hval.1
        (fun φ hφ => by
          have hin := ac02Run_mem_prefix ss _ (List.mem_append_left [s.formula prev] hφ)
          exact ⟨(hrun φ hin).1, (hrun φ hin).2, hav φ hφ⟩)
        (hrun _ hs_in).1 (hrun _ hs_in).2
      have ih := ac02Steps_to_pkt hS1 ss (prev ++ [s.formula prev])
        (⟨[], [ac02ToPKT (s.formula prev)]⟩ :: avail) hval.2 hrun
        (fun φ hφ => by
          rcases List.mem_append.mp hφ with h1 | h2
          · exact List.mem_cons_of_mem _ (hav φ h1)
          · rw [List.mem_singleton.mp h2]; exact List.mem_cons_self)
      have hch := PKTDerivesL.chain hstep ih
      simp only [List.length_cons]
      exact hch.steps_le (by rw [Nat.succ_mul ss.length, Nat.add_comm])

private theorem foldl_ac02_ge_init {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (acc : Nat),
      acc + fs.length ≤ fs.foldl (fun a φ => a + φ.size) acc
  | [], acc => by simp
  | f :: fs, acc => by
      have hf := ac02_size_pos f
      have ih := foldl_ac02_ge_init fs (acc + f.size)
      simp only [List.foldl_cons, List.length_cons]; omega

private theorem foldl_ac02_mem_size {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (acc : Nat) {φ : AC02Formula n},
      φ ∈ fs → φ.size ≤ fs.foldl (fun a ψ => a + ψ.size) acc
  | [], _, _, h => by cases h
  | f :: fs, acc, φ, h => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hr
      · have hle := foldl_ac02_ge_init fs (acc + φ.size)
        omega
      · exact foldl_ac02_mem_size fs (acc + f.size) hr

private theorem foldl_ac02_ge_depth {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (acc : Nat),
      acc ≤ fs.foldl (fun a ψ => max a ψ.depth) acc
  | [], acc => Nat.le_refl acc
  | f :: fs, acc =>
      Nat.le_trans (Nat.le_max_left acc f.depth) (foldl_ac02_ge_depth fs (max acc f.depth))

private theorem foldl_ac02_mem_depth {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (acc : Nat) {φ : AC02Formula n},
      φ ∈ fs → φ.depth ≤ fs.foldl (fun a ψ => max a ψ.depth) acc
  | [], _, _, h => by cases h
  | f :: fs, acc, φ, h => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_trans (Nat.le_max_right acc φ.depth)
          (foldl_ac02_ge_depth fs (max acc φ.depth))
      · exact foldl_ac02_mem_depth fs (max acc f.depth) hr

/-- **Direct Constant-Depth Translation `AC02BoundedProof cnf d₀ → PKTRefutation cnf (3 * d₀ + 8)`:**
Translates any depth-`d₀` `AC⁰[2]`-Frege refutation `π` into a depth-`(3 * d₀ + 8)` `TC⁰`-Frege
(`PKT`) refutation of explicit polynomial symbol size in `π.proof.symbolSize`. -/
theorem ac02_to_tc0_frege {n : Nat} {cnf : CNF n} {d₀ : Nat}
    (π : AC02BoundedProof cnf d₀) :
    ∃ π' : PKTRefutation cnf (3 * d₀ + 8),
      π'.symbolSize ≤
        2 ^ 38 * 6 ^ (d₀ + 1) * (π.proof.symbolSize + 2) ^ (d₀ + 9) := by
  let S := π.proof.symbolSize
  have hS1 : 1 ≤ S := by dsimp only [S, AC02Proof.symbolSize]; omega
  obtain ⟨hE1, _, hU25, _, hw30, _⟩ := ac02W_props (d₀ := d₀) hS1
  have hlen_run := foldl_ac02_ge_init (ac02Run [] π.proof.steps) 0
  have hsteps_le_S : π.proof.steps.length ≤ S := by
    have hr := ac02Run_length ([] : List (AC02Formula n)) π.proof.steps
    simp only [List.length_nil, Nat.zero_add] at hr hlen_run
    dsimp only [S, AC02Proof.symbolSize]; omega
  have hall_run : ∀ φ ∈ ac02Run [] π.proof.steps, φ.depth ≤ d₀ ∧ φ.size ≤ S := fun φ hφ =>
    ⟨Nat.le_trans (foldl_ac02_mem_depth _ 0 hφ) π.depth_le,
      Nat.le_trans (foldl_ac02_mem_size _ 0 hφ) (Nat.le_succ _)⟩
  have hsim := ac02Steps_to_pkt (d₀ := d₀) hS1 π.proof.steps [] [] π.proof.valid hall_run
    (fun _ h => by cases h)
  have hpos : 0 < π.proof.steps.length := List.length_pos_of_ne_nil π.proof.nonempty
  have hlt : π.proof.steps.length - 1 < (ac02Run [] π.proof.steps).length := by
    rw [ac02Run_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hbot_in : (AC02Formula.orList [] : AC02Formula n) ∈ ac02Run [] π.proof.steps := by
    rw [← π.proof.last_bot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
    exact List.getElem_mem hlt
  have hbot_seq : PKTDerives cnf [] (3 * d₀ + 8) (ac02W S d₀) ⟨[], [.orList []]⟩
      (π.proof.steps.length * (2300 * (2 * S + 6) ^ 6)) := by
    have hsub := hsim.subset (Ts := [⟨[], [ac02ToPKT (.orList [])]⟩]) fun seq hseq => by
      rw [List.mem_singleton.mp hseq]; exact List.mem_map_of_mem hbot_in
    simpa only [ac02ToPKT, ac02ToPKTList] using hsub
  have horL : PKTDerives cnf [] (3 * d₀ + 8) (ac02W S d₀) ⟨[.orList []], []⟩ 1 :=
    PKTDerives.orL [] PKTDerivesL.nil (by pkt_depth) (by pkt_size)
  have href := PKTDerives.cutR1 hbot_seq horL (by pkt_depth) (by pkt_depth) (by pkt_size)
  obtain ⟨π', _, hsz_π'⟩ := href.toRefutation (by omega)
  refine ⟨π', Nat.le_trans hsz_π' ?_⟩
  let Z := S + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hB_le : 2 * S + 6 ≤ 4 * Z := by dsimp only [Z]; omega
  have hB6_le : (2 * S + 6) ^ 6 ≤ 4096 * Z ^ 6 := by
    have hp := Nat.pow_le_pow_left hB_le 6
    rw [Nat.mul_pow] at hp; exact hp
  have hk_le : (π.proof.steps.length * (2300 * (2 * S + 6) ^ 6) + 1 + 3) + 1 ≤
      9500000 * Z ^ 7 := by
    have h1 : π.proof.steps.length ≤ 1 * Z ^ 1 := by
      rw [Nat.pow_one, Nat.one_mul]; dsimp only [Z]; omega
    have h2 : 2300 * (2 * S + 6) ^ 6 ≤ (2300 * 4096) * Z ^ 6 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2300 hB6_le
    have hm := npow_mul_sim h1 h2
    have hc5 : 5 ≤ 5 * Z ^ 0 := by simp
    have htot := npow_add_sim hZ1 (Nat.le_refl 7) (by decide : 0 ≤ 7) hm hc5
    exact Nat.le_trans (by omega) (Nat.le_trans htot (Nat.mul_le_mul_right (Z ^ 7) (by decide)))
  have hE_le : ac02E S d₀ + 4 ≤ 2 * 6 ^ (d₀ + 1) * Z ^ (d₀ + 1) := by
    have h6S : 6 * S ≤ 6 * Z := by dsimp only [Z]; omega
    have hp : ac02E S d₀ ≤ 6 ^ (d₀ + 1) * Z ^ (d₀ + 1) := by
      dsimp only [ac02E]; rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h6S (d₀ + 1)
    have hpos_p : 6 ≤ 6 ^ (d₀ + 1) * Z ^ (d₀ + 1) := by
      have hp1 : 6 ≤ 6 ^ (d₀ + 1) := by
        simpa only [Nat.pow_one] using
          Nat.pow_le_pow_right (by decide : 0 < 6) (by omega : 1 ≤ d₀ + 1)
      have hp2 : 1 ≤ Z ^ (d₀ + 1) := Nat.pow_pos hZ1
      have hm := Nat.mul_le_mul hp1 hp2
      rwa [Nat.mul_one] at hm
    rw [Nat.two_mul, Nat.add_mul]; omega
  have hw_le : ac02W S d₀ ≤ 2048 * 6 ^ (d₀ + 1) * Z ^ (d₀ + 2) := by
    have hS4 : S + 4 ≤ 2 * Z ^ 1 := by rw [Nat.pow_one]; dsimp only [Z]; omega
    have hm1 := npow_mul_sim hS4 hE_le
    have hm2 := Nat.mul_le_mul_left 512 hm1
    dsimp only [ac02W]
    have heq1 : 512 * (2 * (2 * 6 ^ (d₀ + 1)) * Z ^ (1 + (d₀ + 1))) =
        2048 * 6 ^ (d₀ + 1) * Z ^ (d₀ + 2) := by
      rw [show 1 + (d₀ + 1) = d₀ + 2 by omega]
      calc 512 * (2 * (2 * 6 ^ (d₀ + 1)) * Z ^ (d₀ + 2))
          = (512 * (2 * 2) * 6 ^ (d₀ + 1)) * Z ^ (d₀ + 2) := by simp only [Nat.mul_assoc]
        _ = 2048 * 6 ^ (d₀ + 1) * Z ^ (d₀ + 2) := rfl
    rwa [heq1] at hm2
  have hprod := npow_mul_sim hk_le hw_le
  have hc1 : 1 ≤ 6 ^ (d₀ + 1) * Z ^ (7 + (d₀ + 2)) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hZ1)
  have hcoef : 9500000 * (2048 * 6 ^ (d₀ + 1)) + 6 ^ (d₀ + 1) ≤
      2 ^ 38 * 6 ^ (d₀ + 1) := by
    rw [← Nat.mul_assoc 9500000 2048]
    have hsum_c : 9500000 * 2048 * 6 ^ (d₀ + 1) + 1 * 6 ^ (d₀ + 1) =
        (9500000 * 2048 + 1) * 6 ^ (d₀ + 1) := (Nat.add_mul _ _ _).symm
    rw [Nat.one_mul] at hsum_c; rw [hsum_c]
    exact Nat.mul_le_mul_right _ (by decide)
  rw [show 7 + (d₀ + 2) = d₀ + 9 by omega] at hprod hc1
  exact Nat.le_trans (Nat.add_le_add hprod hc1)
    (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hcoef)

/-- **Theorem 2a (`tc0_frege_p_simulates_ac02_frege`):**
For every depth `d`, depth-`(3 * d + 8)` `TC⁰`-Frege polynomially `p`-simulates depth-`d`
`AC⁰[2]`-Frege. -/
theorem tc0_frege_p_simulates_ac02_frege (d : Nat) :
    PSimulates (tc0PKFregeSystem (3 * d + 8)) (ac02FregeSystem d) := by
  refine ⟨2 ^ 38 * 6 ^ (d + 1), d + 9, fun {n cnf} π => ?_⟩
  obtain ⟨π', hπ'⟩ := ac02_to_tc0_frege π
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show π.proof.symbolSize + 2 ≤ (ac02FregeSystem d).size π + cnfSize cnf + n + 2 by
      dsimp only [ac02FregeSystem]; omega) (d + 9))

/-- **Direct Simulation of `Res(⊕)` in Depth-`26` `TC⁰`-Frege (`tc0_frege_p_simulates_resXor`):**
Composing `ac02_p_simulates_resXor` (`d = 6`) with `ac02_to_tc0_frege` (`3 * 6 + 8 = 26`) translates
every `ParityExtendedResProof cnf` into a depth-`26` `PKTRefutation cnf` of size polynomial in
`π.size`, `n`, and `2 ^ maxCNFClauseLen cnf`. -/
theorem tc0_frege_p_simulates_resXor {n : Nat} {cnf : CNF n} {d : Nat} (hd : 26 ≤ d)
    (π : ParityExtendedResProof cnf) :
    ∃ π' : PKTRefutation cnf d,
      let w := maxCNFClauseLen cnf
      let W := max w (2 * n)
      let perStep := 2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8
      π'.symbolSize ≤
        2 ^ 38 * 6 ^ 7 * ((π.size * perStep + 6) * (32 * W + 280) + 3) ^ 15 := by
  obtain ⟨π6, _, hsym6⟩ := ac02_p_simulates_resXor π
  obtain ⟨π26, h26⟩ := ac02_to_tc0_frege π6
  refine ⟨π26.monoDepth hd, ?_⟩
  show π26.symbolSize ≤ _
  exact Nat.le_trans h26 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 15))

/-! ## Section 4: Pure `AC⁰`-Frege Embedding & Depth-`1` `DAGRes` Simulation in `PKT` -/

/-- Translate an XOR-free `AC02Formula n` directly into a threshold-free `PKTFormula n`. -/
def ac02NoXorToPKT {n : Nat} : AC02Formula n → PKTFormula n
  | .var v => .var v
  | .const b => .const b
  | .neg φ => .neg (ac02NoXorToPKT φ)
  | .andList fs => .andList (mapList fs)
  | .orList fs => .orList (mapList fs)
  | .xorList _ => .const false
where
  mapList {n : Nat} : List (AC02Formula n) → List (PKTFormula n)
    | [] => []
    | f :: fs => ac02NoXorToPKT f :: mapList fs

private theorem ac02NoXorToPKT_mapList_eq {n : Nat} :
    ∀ fs : List (AC02Formula n), ac02NoXorToPKT.mapList fs = fs.map ac02NoXorToPKT
  | [] => rfl
  | f :: fs => by simp only [ac02NoXorToPKT.mapList, List.map_cons, ac02NoXorToPKT_mapList_eq fs]

/-- `ac02NoXorToPKT` preserves alternation depth on XOR-free formulas. -/
theorem ac02NoXorToPKT_depth {n : Nat} :
    ∀ (φ : AC02Formula n), φ.hasNoXor = true → (ac02NoXorToPKT φ).depth = φ.depth
  | .var _, _ | .const _, _ => rfl
  | .neg φ, h => ac02NoXorToPKT_depth φ h
  | .andList fs, h => by
      dsimp only [AC02Formula.hasNoXor] at h
      simp only [ac02NoXorToPKT, ac02NoXorToPKT_mapList_eq, PKTFormula.depth, AC02Formula.depth]
      congr 1; exact maxDepth_eq fs h
  | .orList fs, h => by
      dsimp only [AC02Formula.hasNoXor] at h
      simp only [ac02NoXorToPKT, ac02NoXorToPKT_mapList_eq, PKTFormula.depth, AC02Formula.depth]
      congr 1; exact maxDepth_eq fs h
  | .xorList _, h => by cases h
where
  maxDepth_eq {n : Nat} : ∀ (fs : List (AC02Formula n)),
      AC02Formula.hasNoXor.allNoXor fs = true →
      PKTFormula.depth.maxDepth (fs.map ac02NoXorToPKT) = AC02Formula.depth.maxDepth fs
    | [], _ => rfl
    | f :: fs, h => by
        dsimp only [AC02Formula.hasNoXor.allNoXor] at h
        rw [Bool.and_eq_true] at h
        simp only [List.map_cons, PKTFormula.depth.maxDepth, AC02Formula.depth.maxDepth,
          ac02NoXorToPKT_depth f h.1, maxDepth_eq fs h.2]

/-- `ac02NoXorToPKT` preserves symbol size on XOR-free formulas. -/
theorem ac02NoXorToPKT_size {n : Nat} :
    ∀ (φ : AC02Formula n), φ.hasNoXor = true → (ac02NoXorToPKT φ).size = φ.size
  | .var _, _ | .const _, _ => rfl
  | .neg φ, h => by
      simp only [ac02NoXorToPKT, PKTFormula.size, AC02Formula.size, ac02NoXorToPKT_size φ h]
  | .andList fs, h => by
      dsimp only [AC02Formula.hasNoXor] at h
      simp only [ac02NoXorToPKT, ac02NoXorToPKT_mapList_eq, PKTFormula.size, AC02Formula.size]
      congr 1; exact sumSize_eq fs h
  | .orList fs, h => by
      dsimp only [AC02Formula.hasNoXor] at h
      simp only [ac02NoXorToPKT, ac02NoXorToPKT_mapList_eq, PKTFormula.size, AC02Formula.size]
      congr 1; exact sumSize_eq fs h
  | .xorList _, h => by cases h
where
  sumSize_eq {n : Nat} : ∀ (fs : List (AC02Formula n)),
      AC02Formula.hasNoXor.allNoXor fs = true →
      PKTFormula.size.sumSize (fs.map ac02NoXorToPKT) = AC02Formula.size.sumSize fs
    | [], _ => rfl
    | f :: fs, h => by
        dsimp only [AC02Formula.hasNoXor.allNoXor] at h
        rw [Bool.and_eq_true] at h
        simp only [List.map_cons, PKTFormula.size.sumSize, AC02Formula.size.sumSize,
          ac02NoXorToPKT_size f h.1, sumSize_eq fs h.2]

private theorem ac02NoXorToPKT_clause {n : Nat} (c : Clause n) :
    ac02NoXorToPKT (clauseToAC02 c) = clauseToPKT c := by
  simp only [clauseToAC02, clauseToPKT, ac02NoXorToPKT, ac02NoXorToPKT_mapList_eq, List.map_map]
  congr 1; apply List.map_congr_left
  intro l _; dsimp only [Function.comp_apply, litToAC02, litToPKT]
  cases l.sign <;> rfl

/-- Translate an `AC0Sequent n` into a `PKTSequent n`. -/
def ac0SeqToPKT {n : Nat} (S : AC0Sequent n) : PKTSequent n :=
  ⟨S.lhs.map ac02NoXorToPKT, S.rhs.map ac02NoXorToPKT⟩

/-- Translate an `AC0FregeStep n` 1-to-1 into a `PKTStep n`. -/
def ac0StepToPKT {n : Nat} : AC0FregeStep n → PKTStep n
  | .ax φ => .ax (ac02NoXorToPKT φ)
  | .hyp c => .hyp c
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct i (Γ'.map ac02NoXorToPKT) (Δ'.map ac02NoXorToPKT)
  | .cut i j φ Γ Δ => .cut i j (ac02NoXorToPKT φ) (Γ.map ac02NoXorToPKT) (Δ.map ac02NoXorToPKT)
  | .negL i φ Γ Δ => .negL i (ac02NoXorToPKT φ) (Γ.map ac02NoXorToPKT) (Δ.map ac02NoXorToPKT)
  | .negR i φ Γ Δ => .negR i (ac02NoXorToPKT φ) (Γ.map ac02NoXorToPKT) (Δ.map ac02NoXorToPKT)
  | .andL i k fs Γ Δ =>
      .andL i k (fs.map ac02NoXorToPKT) (Γ.map ac02NoXorToPKT) (Δ.map ac02NoXorToPKT)
  | .andR idxs fs Γ Δ =>
      .andR idxs (fs.map ac02NoXorToPKT) (Γ.map ac02NoXorToPKT) (Δ.map ac02NoXorToPKT)
  | .orL idxs fs Γ Δ =>
      .orL idxs (fs.map ac02NoXorToPKT) (Γ.map ac02NoXorToPKT) (Δ.map ac02NoXorToPKT)
  | .orR i k fs Γ Δ =>
      .orR i k (fs.map ac02NoXorToPKT) (Γ.map ac02NoXorToPKT) (Δ.map ac02NoXorToPKT)

private theorem ac0StepToPKT_sequent {n : Nat} (s : AC0FregeStep n) :
    (ac0StepToPKT s).sequent = ac0SeqToPKT s.sequent := by
  cases s <;>
    simp [ac0StepToPKT, PKTStep.sequent, AC0FregeStep.sequent, ac0SeqToPKT, ac02NoXorToPKT,
      ac02NoXorToPKT_mapList_eq, ac02NoXorToPKT_clause]

private theorem ac0StepToPKT_valid {n : Nat} (cnf : CNF n) (prev : List (AC0Sequent n))
    (s : AC0FregeStep n) (hv : s.isValid cnf prev = true) :
    (ac0StepToPKT s).isValid cnf (prev.map ac0SeqToPKT) = true := by
  let pmap := prev.map ac0SeqToPKT
  change (ac0StepToPKT s).isValid cnf pmap = true
  cases s with
  | ax _ | constFalseL | constTrueR => rfl
  | hyp c => exact hv
  | struct i Γ' Δ' =>
      dsimp only [AC0FregeStep.isValid] at hv
      cases hi : prev[i]? with
      | none => simp [hi] at hv
      | some S =>
          simp only [hi, Bool.and_eq_true] at hv
          have hL := (listSubsetBool_ac0_eq_true_iff S.lhs Γ').mp hv.1.1.1
          have hR := (listSubsetBool_ac0_eq_true_iff S.rhs Δ').mp hv.1.1.2
          have hmap : pmap[i]? = some (ac0SeqToPKT S) := by
            dsimp only [pmap]; rw [List.getElem?_map, hi]; rfl
          simp only [ac0StepToPKT, PKTStep.isValid, hmap, ac0SeqToPKT, Bool.and_eq_true]
          refine ⟨(listSubsetBool_eq_true_iff _ _).mpr ?_, (listSubsetBool_eq_true_iff _ _).mpr ?_⟩
          · intro x hx; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
            exact List.mem_map_of_mem (hL f hf)
          · intro x hx; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
            exact List.mem_map_of_mem (hR f hf)
  | cut i j φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have h1 : pmap[i]? = some (ac0SeqToPKT ⟨Γ, φ :: Δ⟩) := by
        dsimp only [pmap]; rw [List.getElem?_map, of_decide_eq_true hv.1]; rfl
      have h2 : pmap[j]? = some (ac0SeqToPKT ⟨φ :: Γ, Δ⟩) := by
        dsimp only [pmap]; rw [List.getElem?_map, of_decide_eq_true hv.2]; rfl
      simp only [ac0StepToPKT, PKTStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1, h2⟩
  | negL i φ Γ Δ =>
      have h1 : pmap[i]? = some (ac0SeqToPKT ⟨Γ, φ :: Δ⟩) := by
        dsimp only [pmap]; rw [List.getElem?_map, of_decide_eq_true hv]; rfl
      exact decide_eq_true h1
  | negR i φ Γ Δ =>
      have h1 : pmap[i]? = some (ac0SeqToPKT ⟨φ :: Γ, Δ⟩) := by
        dsimp only [pmap]; rw [List.getElem?_map, of_decide_eq_true hv]; rfl
      exact decide_eq_true h1
  | andL i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1.1
      have h1 : pmap[i]? =
          some (ac0SeqToPKT ⟨fs.getD k (.const false) :: Γ, Δ⟩) := by
        dsimp only [pmap]; rw [List.getElem?_map, of_decide_eq_true hv.2]; rfl
      have hget : (fs.map ac02NoXorToPKT).getD k (.const false) =
          ac02NoXorToPKT (fs.getD k (.const false)) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      simp only [ac0StepToPKT, PKTStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
        List.length_map, hget]
      exact ⟨hk, h1⟩
  | andR idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hzip := List.all_eq_true.mp hv.2
      simp only [ac0StepToPKT, PKTStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
        List.length_map, List.all_eq_true]
      refine ⟨hlen, fun p hp => ?_⟩
      rw [List.mem_iff_getElem] at hp
      obtain ⟨m, hm, hp_eq⟩ := hp
      simp only [List.length_zip, List.length_map, hlen, Nat.min_self] at hm
      have hpm : (idxs[m]'(by omega), fs[m]'hm) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨m, by simp [hlen, hm], by simp⟩
      have hprev := of_decide_eq_true (hzip _ hpm)
      have heq_p : p = (idxs[m]'(by omega), ac02NoXorToPKT (fs[m]'hm)) := by
        rw [← hp_eq]; simp
      dsimp only [pmap]; rw [heq_p, List.getElem?_map, hprev]; rfl
  | orL idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hzip := List.all_eq_true.mp hv.2
      simp only [ac0StepToPKT, PKTStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
        List.length_map, List.all_eq_true]
      refine ⟨hlen, fun p hp => ?_⟩
      rw [List.mem_iff_getElem] at hp
      obtain ⟨m, hm, hp_eq⟩ := hp
      simp only [List.length_zip, List.length_map, hlen, Nat.min_self] at hm
      have hpm : (idxs[m]'(by omega), fs[m]'hm) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨m, by simp [hlen, hm], by simp⟩
      have hprev := of_decide_eq_true (hzip _ hpm)
      have heq_p : p = (idxs[m]'(by omega), ac02NoXorToPKT (fs[m]'hm)) := by
        rw [← hp_eq]; simp
      dsimp only [pmap]; rw [heq_p, List.getElem?_map, hprev]; rfl
  | orR i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1.1
      have h1 : pmap[i]? =
          some (ac0SeqToPKT ⟨Γ, fs.getD k (.const false) :: Δ⟩) := by
        dsimp only [pmap]; rw [List.getElem?_map, of_decide_eq_true hv.2]; rfl
      have hget : (fs.map ac02NoXorToPKT).getD k (.const false) =
          ac02NoXorToPKT (fs.getD k (.const false)) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      simp only [ac0StepToPKT, PKTStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
        List.length_map, hget]
      exact ⟨hk, h1⟩

private theorem ac0Steps_to_pkt_valid {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid cnf prev steps = true →
      pktStepsValid cnf (prev.map ac0SeqToPKT) (steps.map ac0StepToPKT) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, pktStepsValid, Bool.and_eq_true]
      refine ⟨ac0StepToPKT_valid cnf prev s hv.1, ?_⟩
      have ih := ac0Steps_to_pkt_valid cnf ss (prev ++ [s.sequent]) hv.2
      rwa [List.map_append, List.map_singleton, ← ac0StepToPKT_sequent s] at ih

private theorem ac0SeqToPKT_depth_size {n : Nat} (S : AC0Sequent n) (hx : S.hasNoXor = true) :
    (ac0SeqToPKT S).depth = S.depth ∧ (ac0SeqToPKT S).size = S.size := by
  dsimp only [AC0Sequent.hasNoXor] at hx
  rw [Bool.and_eq_true, ← allNoXor_eq_all, ← allNoXor_eq_all] at hx
  refine ⟨?_, ?_⟩
  · simp only [ac0SeqToPKT, PKTSequent.depth, AC0Sequent.depth,
      ac02NoXorToPKT_depth.maxDepth_eq S.lhs hx.1, ac02NoXorToPKT_depth.maxDepth_eq S.rhs hx.2]
  · simp only [ac0SeqToPKT, PKTSequent.size, AC0Sequent.size,
      ac02NoXorToPKT_size.sumSize_eq S.lhs hx.1, ac02NoXorToPKT_size.sumSize_eq S.rhs hx.2]

/-- **Every depth-`d` pure `AC⁰`-Frege derivation embeds into depth-`d` `TC⁰`-Frege (`PKT`) with
identical step count and identical symbol size.** -/
def ac0FregeDerivation_to_pkt {n : Nat} {cnf : CNF n} {d : Nat} {target : AC0Sequent n}
    (π : AC0FregeDerivation cnf d target) : PKTDerivation cnf d (ac0SeqToPKT target) where
  steps := π.steps.map ac0StepToPKT
  valid := ac0Steps_to_pkt_valid cnf π.steps [] π.valid
  nonempty := by intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
  last_eq := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
    rw [pktRun_nil_eq_map, List.map_map, List.length_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt), Option.getD_some,
      List.getElem_map, Function.comp_apply, ac0StepToPKT_sequent]
    have horig := π.last_eq
    rw [BussFregePHP.ac0FregeRun_nil_eq_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt), Option.getD_some,
      List.getElem_map] at horig
    rw [horig]
  depth_le := by
    have hrun : pktRun [] (π.steps.map ac0StepToPKT) =
        (ac0FregeRun [] π.steps).map ac0SeqToPKT := by
      rw [pktRun_nil_eq_map, BussFregePHP.ac0FregeRun_nil_eq_map, List.map_map, List.map_map]
      congr 1; funext s; exact ac0StepToPKT_sequent s
    rw [hrun]
    have hnx := List.all_eq_true.mp π.no_xor
    have hd_all : ∀ T ∈ (ac0FregeRun [] π.steps).map ac0SeqToPKT, T.depth ≤ d := by
      intro T hT
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
      rw [(ac0SeqToPKT_depth_size S (hnx S hS)).1]
      have hfold := π.depth_le
      have hmem_le : ∀ (l : List (AC0Sequent n)) (acc : Nat), S ∈ l →
          S.depth ≤ l.foldl (fun a U => max a U.depth) acc := by
        intro l
        induction l with
        | nil => intro _ hm; cases hm
        | cons U us ih =>
            intro acc hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp only [List.foldl_cons]
              have hmono : ∀ (xs : List (AC0Sequent n)) (a : Nat),
                  a ≤ xs.foldl (fun b V => max b V.depth) a := by
                intro xs
                induction xs with
                | nil => intro a; exact Nat.le_refl a
                | cons V vs ihv =>
                    intro a; simp only [List.foldl_cons]
                    exact Nat.le_trans (Nat.le_max_left _ _) (ihv _)
              exact Nat.le_trans (Nat.le_max_right _ _) (hmono us _)
            · exact ih _ hm'
      exact Nat.le_trans (hmem_le _ 0 hS) hfold
    exact foldl_max_pktDepth_le _ 0 d (Nat.zero_le d) hd_all

/-- **`TC⁰`-Frege embeds pure `AC⁰`-Frege with identical symbol size and step count.** -/
theorem ac0_frege_embeds_in_tc0_frege {n : Nat} {cnf : CNF n} {d : Nat}
    (π : AC0FregeRefutation cnf d) :
    ∃ π' : PKTRefutation cnf d,
      π'.symbolSize = π.symbolSize ∧ π'.stepCount = π.stepCount := by
  let π' : PKTRefutation cnf d := ac0FregeDerivation_to_pkt π
  refine ⟨π', ?_, List.length_map _⟩
  dsimp only [PKTDerivation.symbolSize, AC0FregeDerivation.symbolSize, π',
    ac0FregeDerivation_to_pkt]
  have hrun : pktRun [] (π.steps.map ac0StepToPKT) =
      (ac0FregeRun [] π.steps).map ac0SeqToPKT := by
    rw [pktRun_nil_eq_map, BussFregePHP.ac0FregeRun_nil_eq_map, List.map_map, List.map_map]
    congr 1; funext s; exact ac0StepToPKT_sequent s
  rw [hrun]
  have hnx := List.all_eq_true.mp π.no_xor
  have hsum : ∀ (l : List (AC0Sequent n)) (acc : Nat),
      (∀ S ∈ l, S.hasNoXor = true) →
      (l.map ac0SeqToPKT).foldl (fun a T => a + T.size) acc =
        l.foldl (fun a S => a + S.size) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons S ss ih =>
        intro acc hall
        simp only [List.map_cons, List.foldl_cons,
          (ac0SeqToPKT_depth_size S (hall S List.mem_cons_self)).2]
        exact ih _ (fun U hU => hall U (List.mem_cons_of_mem _ hU))
  rw [hsum _ 0 hnx]

/-- **`TC⁰`-Frege `p`-simulates `AC⁰`-Frege at the same depth with zero overhead (`c = 1, k = 1`).** -/
theorem tc0_frege_p_simulates_ac0_frege (d : Nat) :
    PSimulates (tc0PKFregeSystem d) (ac0PKFregeSystem d) := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', hsz, _⟩ := ac0_frege_embeds_in_tc0_frege π
  refine ⟨π', ?_⟩
  show π'.symbolSize ≤ 1 * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [hsz, Nat.pow_one, Nat.one_mul]; omega

/-- **`TC⁰`-Frege at depth `d₁` `p`-simulates `AC⁰`-Frege at any depth `d₀ ≤ d₁`.** -/
theorem tc0_frege_p_simulates_ac0_frege_le {d₀ d₁ : Nat} (hd : d₀ ≤ d₁) :
    PSimulates (tc0PKFregeSystem d₁) (ac0PKFregeSystem d₀) :=
  PSimulates.trans (tc0_frege_p_simulates_mono hd) (tc0_frege_p_simulates_ac0_frege d₀)

/-- Negative-literal variables of `c` as `PKTFormula.var`s (duplicate-free, depth `0`). -/
def negVarsPKT {n : Nat} (c : Clause n) : List (PKTFormula n) :=
  ((List.finRange n).filter fun v => decide ((⟨v, false⟩ : Lit n) ∈ c)).map PKTFormula.var

/-- Positive-literal variables of `c` as `PKTFormula.var`s (duplicate-free, depth `0`). -/
def posVarsPKT {n : Nat} (c : Clause n) : List (PKTFormula n) :=
  ((List.finRange n).filter fun v => decide ((⟨v, true⟩ : Lit n) ∈ c)).map PKTFormula.var

/-- Depth-`0` `PKTSequent` representation of a resolution clause `c`. -/
def clSeqPKT {n : Nat} (c : Clause n) : PKTSequent n :=
  ⟨negVarsPKT c, posVarsPKT c⟩

private theorem mem_negVarsPKT {n : Nat} {c : Clause n} {x : PKTFormula n} :
    x ∈ negVarsPKT c ↔ ∃ v : Fin n, (⟨v, false⟩ : Lit n) ∈ c ∧ x = .var v := by
  constructor
  · intro h; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact ⟨v, of_decide_eq_true (List.mem_filter.mp hv).2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)

private theorem mem_posVarsPKT {n : Nat} {c : Clause n} {x : PKTFormula n} :
    x ∈ posVarsPKT c ↔ ∃ v : Fin n, (⟨v, true⟩ : Lit n) ∈ c ∧ x = .var v := by
  constructor
  · intro h; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact ⟨v, of_decide_eq_true (List.mem_filter.mp hv).2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)

private theorem var_list_pkt_bounds {n : Nat} (xs : List (PKTFormula n))
    (hvar : ∀ x ∈ xs, ∃ v : Fin n, x = .var v) :
    PKTFormula.depth.maxDepth xs = 0 ∧ PKTFormula.size.sumSize xs = xs.length := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
      obtain ⟨v, rfl⟩ := hvar x List.mem_cons_self
      obtain ⟨hd, hs⟩ := ih (fun y hy => hvar y (List.mem_cons_of_mem _ hy))
      exact ⟨by simp [PKTFormula.depth.maxDepth, PKTFormula.depth, hd],
        by simp [PKTFormula.size.sumSize, PKTFormula.size, hs]; omega⟩

private theorem clSeqPKT_bounds {n : Nat} (c : Clause n) :
    PKTFormula.depth.maxDepth (negVarsPKT c) = 0 ∧
    PKTFormula.depth.maxDepth (posVarsPKT c) = 0 ∧
    PKTFormula.size.sumSize (negVarsPKT c) ≤ n ∧
    PKTFormula.size.sumSize (posVarsPKT c) ≤ n := by
  obtain ⟨hdN, hsN⟩ := var_list_pkt_bounds (negVarsPKT c) (fun x hx => by
    obtain ⟨v, _, rfl⟩ := mem_negVarsPKT.mp hx; exact ⟨v, rfl⟩)
  obtain ⟨hdP, hsP⟩ := var_list_pkt_bounds (posVarsPKT c) (fun x hx => by
    obtain ⟨v, _, rfl⟩ := mem_posVarsPKT.mp hx; exact ⟨v, rfl⟩)
  have hlN : (negVarsPKT c).length ≤ n := by
    rw [negVarsPKT, List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
  have hlP : (posVarsPKT c).length ≤ n := by
    rw [posVarsPKT, List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
  exact ⟨hdN, hdP, hsN ▸ hlN, hsP ▸ hlP⟩

private theorem sim_pkt_axiom {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    {c : Clause n} (hc : c ∈ cnf) (hd : 1 ≤ d) (hw : 2 * c.length + 2 * n + 6 ≤ w) :
    PKTDerives cnf avail d w (clSeqPKT c) (4 * c.length + 6) := by
  obtain ⟨hdN, hdP, hsN, hsP⟩ := clSeqPKT_bounds c
  have hcl_d := depth_clauseToPKT c
  have hcl_s := size_clauseToPKT_le c
  have hhyp : PKTDerives cnf avail d w ⟨[], [clauseToPKT c]⟩ 1 :=
    PKTDerives.hyp hc hd (by omega)
  have hbranches : PKTDerivesL cnf avail d w
      ((c.map litToPKT).map fun f => ⟨f :: negVarsPKT c, posVarsPKT c⟩) (4 * c.length) := by
    rw [List.map_map]
    exact PKTDerivesL.of_forall_mem c (fun l => ⟨litToPKT l :: negVarsPKT c, posVarsPKT c⟩) 4
      (fun l hl => by
        rcases l with ⟨v, s⟩
        cases s with
        | true =>
            exact (PKTDerives.ax (.var v) List.mem_cons_self
              (mem_posVarsPKT.mpr ⟨v, hl, rfl⟩)
              (by pkt_depth) (by pkt_size)).steps_le (by decide)
        | false =>
            have h0 : PKTDerives cnf avail d w ⟨negVarsPKT c, .var v :: posVarsPKT c⟩ 2 :=
              PKTDerives.ax (.var v) (mem_negVarsPKT.mpr ⟨v, hl, rfl⟩) List.mem_cons_self
                (by pkt_depth) (by pkt_size)
            exact (PKTDerives.negL (.var v) h0
              (by pkt_depth) (by pkt_size)).steps_le (by decide))
  have hor : PKTDerives cnf avail d w ⟨clauseToPKT c :: negVarsPKT c, posVarsPKT c⟩
      (4 * c.length + 1) :=
    PKTDerives.orL (c.map litToPKT) hbranches
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, hdN, hdP]
          change max (max (clauseToPKT c).depth 0) 0 ≤ d; rw [hcl_d]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize]
          change (clauseToPKT c).size + _ + _ + 1 ≤ w; omega)
  exact (PKTDerives.cutGen (clauseToPKT c) hhyp hor
    (fun _ hx => by cases hx) (fun _ hx => by cases hx)
    (fun x hx => hx) (fun x hx => hx)
    (by rw [hcl_d]; omega)
    (by pkt_depth)
    (by pkt_size)).steps_le (by omega)

private theorem sim_pkt_weaken {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    {c₀ c : Clause n} (h₀ : clSeqPKT c₀ ∈ avail) (hsub : ∀ l ∈ c₀, l ∈ c)
    (hw : 2 * n + 2 ≤ w) : PKTDerives cnf avail d w (clSeqPKT c) 1 := by
  obtain ⟨hdN, hdP, hsN, hsP⟩ := clSeqPKT_bounds c
  refine PKTDerives.struct (PKTDerives.avail_mem h₀)
    (fun x hx => ?_) (fun x hx => ?_)
    (by pkt_depth)
    (by pkt_size)
  · obtain ⟨v, hv, rfl⟩ := mem_negVarsPKT.mp hx
    exact mem_negVarsPKT.mpr ⟨v, hsub _ hv, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := mem_posVarsPKT.mp hx
    exact mem_posVarsPKT.mpr ⟨v, hsub _ hv, rfl⟩

private theorem sim_pkt_resolve {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)} {d w : Nat}
    {cL cR c : Clause n} (v : Fin n) (hL : clSeqPKT cL ∈ avail) (hR : clSeqPKT cR ∈ avail)
    (hsL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c) (hsR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (hw : 2 * n + 4 ≤ w) : PKTDerives cnf avail d w (clSeqPKT c) 3 := by
  obtain ⟨hdN, hdP, hsN, hsP⟩ := clSeqPKT_bounds c
  have h₁ : PKTDerives cnf avail d w ⟨negVarsPKT c, .var v :: posVarsPKT c⟩ 1 := by
    refine PKTDerives.struct (PKTDerives.avail_mem hL)
      (fun x hx => ?_) (fun x hx => ?_) (by pkt_depth) (by pkt_size)
    · obtain ⟨u, hu, rfl⟩ := mem_negVarsPKT.mp hx
      rcases hsL _ hu with h | h
      · cases h
      · exact mem_negVarsPKT.mpr ⟨u, h, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := mem_posVarsPKT.mp hx
      rcases hsL _ hu with h | h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_posVarsPKT.mpr ⟨u, h, rfl⟩)
  have h₂ : PKTDerives cnf avail d w ⟨.var v :: negVarsPKT c, posVarsPKT c⟩ 1 := by
    refine PKTDerives.struct (PKTDerives.avail_mem hR)
      (fun x hx => ?_) (fun x hx => ?_) (by pkt_depth) (by pkt_size)
    · obtain ⟨u, hu, rfl⟩ := mem_negVarsPKT.mp hx
      rcases hsR _ hu with h | h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_negVarsPKT.mpr ⟨u, h, rfl⟩)
    · obtain ⟨u, hu, rfl⟩ := mem_posVarsPKT.mp hx
      rcases hsR _ hu with h | h
      · cases h
      · exact mem_posVarsPKT.mpr ⟨u, h, rfl⟩
  exact PKTDerives.cut (.var v) h₁ h₂
    (by pkt_depth)
    (by pkt_size)

private theorem dag_sim_pkt_aux {n : Nat} {cnf : CNF n} {d w : Nat}
    (L : Nat) (hL : ∀ c ∈ cnf, c.length ≤ L) (hd : 1 ≤ d) (hw : 2 * L + 2 * n + 6 ≤ w) :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev steps = true →
      PKTDerivesL cnf (prev.map clSeqPKT) d w (steps.map fun s => clSeqPKT s.clause)
        (steps.length * (4 * L + 6))
  | [], _, _ => PKTDerivesL.nil.steps_le (Nat.zero_le _)
  | s :: ss, prev, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have ih := dag_sim_pkt_aux L hL hd hw ss (prev ++ [s.clause]) hv.2
      have hs : PKTDerives cnf (prev.map clSeqPKT) d w (clSeqPKT s.clause) (4 * L + 6) := by
        have hv₁ := hv.1
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hv₁
            have hlen := hL c hc
            exact (sim_pkt_axiom hc hd (by omega)).steps_le (by omega)
        | weaken idx c =>
            simp only [DAGResStep.isValid] at hv₁
            cases hi : prev[idx]? with
            | none => simp only [hi] at hv₁; cases hv₁
            | some c₀ =>
                simp only [hi] at hv₁
                exact (sim_pkt_weaken (List.mem_map_of_mem (List.mem_of_getElem? hi))
                  (fun l hl => of_decide_eq_true (List.all_eq_true.mp hv₁ l hl))
                  (by omega)).steps_le (by omega)
        | resolve v iL iR c =>
            simp only [DAGResStep.isValid] at hv₁
            cases hiL : prev[iL]? with
            | none => simp only [hiL] at hv₁; cases hv₁
            | some cL =>
                cases hiR : prev[iR]? with
                | none => simp only [hiL, hiR] at hv₁; cases hv₁
                | some cR =>
                    simp only [hiL, hiR, Bool.and_eq_true] at hv₁
                    refine (sim_pkt_resolve v (List.mem_map_of_mem (List.mem_of_getElem? hiL))
                      (List.mem_map_of_mem (List.mem_of_getElem? hiR))
                      (fun l hl => ?_) (fun l hl => ?_) (by omega)).steps_le (by omega)
                    · have h := List.all_eq_true.mp hv₁.1.2 l hl
                      rw [Bool.or_eq_true] at h
                      exact h.elim (fun h => Or.inl (of_decide_eq_true h))
                        (fun h => Or.inr (of_decide_eq_true h))
                    · have h := List.all_eq_true.mp hv₁.2 l hl
                      rw [Bool.or_eq_true] at h
                      exact h.elim (fun h => Or.inl (of_decide_eq_true h))
                        (fun h => Or.inr (of_decide_eq_true h))
      have ih' : PKTDerivesL cnf ([clSeqPKT s.clause] ++ prev.map clSeqPKT) d w
          (ss.map fun s => clSeqPKT s.clause) (ss.length * (4 * L + 6)) :=
        ih.mono (fun A hA => by
          rw [List.map_append] at hA
          rcases List.mem_append.mp hA with h | h
          · exact List.mem_append_right _ h
          · exact List.mem_append_left _ h) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      have hE : (ss.length + 1) * (4 * L + 6) = ss.length * (4 * L + 6) + (4 * L + 6) :=
        Nat.succ_mul _ _
      exact (PKTDerivesL.chain_keep hs ih').steps_le (by simp only [List.length_cons]; omega)

/-- **Depth-`1` `TC⁰`-Frege simulates general DAG Resolution with explicit cubic overhead.** -/
theorem dagRes_to_tc0_frege {n : Nat} {cnf : CNF n} {d : Nat} (hd : 1 ≤ d)
    (π : DAGResProof cnf) (L : Nat) (hL : ∀ c ∈ cnf, c.length ≤ L) :
    ∃ π' : PKTRefutation cnf d,
      π'.symbolSize ≤ (π.size * (4 * L + 6) + 2) * (2 * L + 2 * n + 6) + 1 := by
  let w := 2 * L + 2 * n + 6
  have h := dag_sim_pkt_aux (d := d) (w := w) L hL hd (Nat.le_refl _) π.steps [] π.valid
  have hlast : PKTDerives cnf [] d w (clSeqPKT ([] : Clause n))
      (π.steps.length * (4 * L + 6)) := by
    refine h.subset (fun T hT => ?_)
    rw [List.mem_singleton.mp hT, ← π.last_nil]
    exact List.mem_map_of_mem (f := fun s => clSeqPKT s.clause) (List.getLast_mem π.nonempty)
  have hfin : PKTDerives cnf [] d w ⟨[], []⟩ (π.steps.length * (4 * L + 6) + 1) :=
    PKTDerives.struct hlast
      (fun x hx => by obtain ⟨v, hv, _⟩ := mem_negVarsPKT.mp hx; cases hv)
      (fun x hx => by obtain ⟨v, hv, _⟩ := mem_posVarsPKT.mp hx; cases hv)
      (Nat.zero_le d) (by simp only [PKTSequent.size, PKTFormula.size.sumSize]; dsimp only [w]; omega)
  obtain ⟨π', _, hsz⟩ := hfin.toRefutation (by dsimp only [w]; omega)
  exact ⟨π', hsz⟩

end PNP.TC0Frege
