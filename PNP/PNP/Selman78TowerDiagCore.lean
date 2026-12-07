/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Selman78PolyEnumOperatorCore

/-!
# Selman (1978) Exponential-Time Sparse-Tower Framework & `E`-Level Separations

Provides the `ExpFn` / `CompFn` function combinators, the unified sparse-tower `InE`
diagonalization harness (`tower`, `towerTable`, `towerStageAt`, `towerLang`, `expFn_towerStageAt`,
`towerLang_inE`), and the four unconditional `E`-level reducibility separations from Alan L.
Selman, *"Polynomial Time Enumeration Reducibility"*, *SIAM Journal on Computing*
**7**(4):440–457 (Nov 1978), `doi:10.1137/0207035`:

1. `diagConjA, diagConjB ∈ InE`: `diagConjA ≤_c^p diagConjB` and `diagConjA ≰_m^p diagConjB`.
2. `diagDisjA, diagDisjB ∈ InE`: `diagDisjA ≤_d^p diagDisjB` (hence `≤_{pos}^p`) and
   `diagDisjA ≰_c^p diagDisjB`.
3. `diagExistA, diagExistB ∈ InE`: `diagExistA ≤_e^p diagExistB`, `diagExistA ≰_T^p diagExistB`,
   and `diagExistA ≰_{pos}^p diagExistB`.
4. `diagPosSep ∈ InE`: `diagPosSepᶜ ≤_T^p diagPosSep` and `diagPosSepᶜ ≰_{pos}^p diagPosSep`.
-/

set_option autoImplicit false

namespace PNP.Selman78

/-- Length upper bound on re-encoding any decoded word list: `|encodeWordList (decodeWordList enc)| ≤ 2 * |enc|`. -/
theorem encodeWordList_decode_le_two (enc : Word) :
    (encodeWordList (decodeWordList enc)).length ≤ 2 * enc.length := by
  match enc with
  | [] => simp [encodeWordList]
  | false :: _ => simp [encodeWordList]
  | true :: rest =>
      have : (sndWord rest).length < (true :: rest).length := by
        have := sndWord_length_le rest; simp only [List.length_cons]; omega
      rw [decodeWordList_cons_true, encodeWordList]
      have ih := encodeWordList_decode_le_two (sndWord rest)
      have hpr : 2 * (fstWord rest).length + 2 * (sndWord rest).length + 2 ≤
          2 * (rest.length + 1) := by
        unfold fstWord sndWord
        cases hp : parseUnary rest with
        | none => simp
        | some p =>
            rcases p with ⟨n, tail⟩
            have hlen : n + 1 + tail.length = rest.length := by
              clear ih this; induction rest generalizing n tail with
              | nil => simp [parseUnary] at hp
              | cons bit rs ihr =>
                  cases bit with
                  | false =>
                      simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at hp
                      rcases hp with ⟨rfl, rfl⟩; simp; omega
                  | true =>
                      simp only [parseUnary] at hp
                      cases h' : parseUnary rs with
                      | none => rw [h'] at hp; cases hp
                      | some q =>
                          rw [h'] at hp
                          simp only [Option.some.injEq, Prod.mk.injEq] at hp
                          rcases hp with ⟨rfl, rfl⟩
                          have := ihr q.1 q.2 h'; simp only [List.length_cons]; omega
            simp only [List.length_take, List.length_drop]; omega
      simp only [List.length_cons, pairWord_length]; omega
termination_by enc.length

/-! ## Section 1: `ExpFn` / `CompFn` Combinators & Sparse Towers -/

/-- A total word function computable in `DTIME(2^{O(n)})` by an oracle-free 1-closed `WordProg`. -/
def ExpFn (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (c : Nat),
    oracleFree p = true ∧ closedAt 1 p = true ∧
    ∀ x : Word, ∃ s : Nat, evalProg emptyOracle p [x] (expBound c x.length) = some (f x, s, [])

/-- A total word function computable (in some finite fuel per input) by an oracle-free 1-closed
`WordProg`. -/
def CompFn (f : Word → Word) : Prop :=
  ∃ p : WordProg, oracleFree p = true ∧ closedAt 1 p = true ∧
    ∀ x : Word, ∃ fuel s : Nat, evalProg emptyOracle p [x] fuel = some (f x, s, [])

/-- An `ExpFn` deciding `L` places `L ∈ InE`. -/
theorem expFn_inE {L : Lang} {f : Word → Word} (hf : ExpFn f)
    (hDec : ∀ x : Word, wordToBool (f x) = L x) : InE L := by
  rcases hf with ⟨p, c, hof, hcl, hev⟩
  exact ⟨p, c, hof, hcl, fun x => let ⟨s, hs⟩ := hev x; ⟨f x, s, hs, hDec x⟩⟩

/-- A `CompFn` deciding `L` places `L ∈ InComputable`. -/
theorem compFn_inComputable {L : Lang} {f : Word → Word} (hf : CompFn f)
    (hDec : ∀ x : Word, wordToBool (f x) = L x) : InComputable L := by
  rcases hf with ⟨p, hof, hcl, hev⟩
  exact ⟨p, hof, hcl, fun x => let ⟨fuel, s, hs⟩ := hev x; ⟨fuel, f x, s, hs, hDec x⟩⟩

/-- Every `PolyFn` is an `ExpFn`. -/
theorem polyFn_imp_expFn {f : Word → Word} (hf : PolyFn f) : ExpFn f := by
  rcases hf with ⟨p, c, hof, hcl, hev⟩
  obtain ⟨ce, hce⟩ := polyBound_le_expBound c
  exact ⟨p, ce, hof, hcl, fun x => let ⟨s, hs⟩ := hev x; ⟨s, evalProg_fuel_mono (hce x.length) hs⟩⟩

/-- Every `ExpFn` is a `CompFn`. -/
theorem expFn_imp_compFn {f : Word → Word} (hf : ExpFn f) : CompFn f := by
  rcases hf with ⟨p, c, hof, hcl, hev⟩
  exact ⟨p, hof, hcl, fun x => let ⟨s, hs⟩ := hev x; ⟨expBound c x.length, s, hs⟩⟩

/-- Every `PolyFn` is a `CompFn`. -/
theorem polyFn_imp_compFn {f : Word → Word} (hf : PolyFn f) : CompFn f :=
  expFn_imp_compFn (polyFn_imp_expFn hf)

/-- Extensionality for `ExpFn`. -/
theorem expFn_of_eq {f g : Word → Word} (hf : ExpFn f) (h : ∀ x, f x = g x) : ExpFn g := by
  rcases hf with ⟨p, c, hof, hcl, hev⟩
  exact ⟨p, c, hof, hcl, fun x => by rw [← h x]; exact hev x⟩

/-- Extensionality for `CompFn`. -/
theorem compFn_of_eq {f g : Word → Word} (hf : CompFn f) (h : ∀ x, f x = g x) : CompFn g := by
  rcases hf with ⟨p, hof, hcl, hev⟩
  exact ⟨p, hof, hcl, fun x => by rw [← h x]; exact hev x⟩

/-- Elementary linear-vs-exponential bound `n + 1 ≤ 2 ^ (n + 1)`. -/
theorem lin_le_two_pow : ∀ n : Nat, n + 1 ≤ 2 ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
      have ih := lin_le_two_pow n
      rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := n + 1); omega

/-- Composition of a `PolyFn` on the outside of an `ExpFn` stays in `ExpFn`. -/
theorem expFn_comp_polyFn {f g : Word → Word} (hf : PolyFn f) (hg : ExpFn g) :
    ExpFn (fun x => f (g x)) := by
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩
  rcases hg with ⟨pg, cg, hofg, hclg, hevg⟩
  let cTot := (cg + 3) * (cf + 1) + cg + cf + 4
  refine ⟨.letE pg pf, cTot, by simp [oracleFree, hoff, hofg],
    by simp [closedAt, hclg, closedAt_mono (d₁ := 1) (d₂ := 2) (by omega) pf hclf], fun x => ?_⟩
  obtain ⟨sg, hsg⟩ := hevg x
  have hstg := evalProg_steps_le hsg
  have hleng := evalProg_length_le hsg; simp only [envMaxLen, Nat.max_zero] at hleng
  obtain ⟨sf, hsf⟩ := hevf (g x)
  have hstf := evalProg_steps_le hsf
  have hsf_env : evalProg emptyOracle pf [g x, x] (polyBound cf (g x).length) =
      some (f (g x), sf, []) :=
    evalProg_env_prefix hclf (fun i hi => by cases i with | zero => rfl | succ _ => omega) hsf
  have hbd : expBound cg x.length + polyBound cf (g x).length + 2 ≤ expBound cTot x.length := by
    have h1 : (g x).length + 1 ≤ 2 ^ ((cg + 2) * (x.length + 1)) := by
      have hlin := lin_le_two_pow x.length
      have hge : 2 ^ (x.length + 1) ≤ expBound cg x.length :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      have hmul : (cg + 2) * (x.length + 1) = (cg + 1) * (x.length + 1) + (x.length + 1) := by ring
      have h2 : 2 ≤ 2 ^ (x.length + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [hmul, Nat.pow_add]
      unfold expBound at hge hstg
      have := Nat.one_le_two_pow (n := (cg + 1) * (x.length + 1))
      nlinarith
    have hpow : ((g x).length + 1) ^ (cf + 1) ≤ 2 ^ ((cg + 2) * (cf + 1) * (x.length + 1)) := by
      calc ((g x).length + 1) ^ (cf + 1)
          ≤ (2 ^ ((cg + 2) * (x.length + 1))) ^ (cf + 1) := Nat.pow_le_pow_left h1 _
        _ = 2 ^ ((cg + 2) * (x.length + 1) * (cf + 1)) := (Nat.pow_mul _ _ _).symm
        _ = 2 ^ ((cg + 2) * (cf + 1) * (x.length + 1)) := by
            congr 1; ring
    have hcf : cf + 1 ≤ 2 ^ ((cf + 1) * (x.length + 1)) := by
      calc cf + 1 ≤ 2 ^ (cf + 1) := lin_le_two_pow cf
        _ ≤ 2 ^ ((cf + 1) * (x.length + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hpf : polyBound cf (g x).length ≤
        2 ^ (((cf + 1) + (cg + 2) * (cf + 1)) * (x.length + 1)) := by
      have hexp : ((cf + 1) + (cg + 2) * (cf + 1)) * (x.length + 1) =
          (cf + 1) * (x.length + 1) + (cg + 2) * (cf + 1) * (x.length + 1) := by ring
      unfold polyBound
      rw [hexp, Nat.pow_add 2 ((cf + 1) * (x.length + 1)) ((cg + 2) * (cf + 1) * (x.length + 1))]
      exact Nat.mul_le_mul hcf hpow
    have hbig1 : polyBound cf (g x).length ≤
        2 ^ (((cg + 3) * (cf + 1) + cg + cf + 3) * (x.length + 1)) :=
      hpf.trans (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_right (x.length + 1) (by nlinarith)))
    have hbig2 : expBound cg x.length ≤
        2 ^ (((cg + 3) * (cf + 1) + cg + cf + 3) * (x.length + 1)) := by
      unfold expBound
      exact Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_right (x.length + 1) (by nlinarith))
    have hstep : expBound cTot x.length =
        2 ^ (((cg + 3) * (cf + 1) + cg + cf + 3) * (x.length + 1)) * 2 ^ (2 * (x.length + 1)) := by
      unfold expBound cTot
      rw [← Nat.pow_add]; congr 1; ring
    have h4 : 4 ≤ 2 ^ (2 * (x.length + 1)) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * (x.length + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 2 ^ (((cg + 3) * (cf + 1) + cg + cf + 3) * (x.length + 1)) :=
      Nat.one_le_two_pow
    rw [hstep]; nlinarith
  have hsp : expBound cTot x.length = (expBound cTot x.length - 1) + 1 := by
    have : 1 ≤ expBound cTot x.length := Nat.one_le_two_pow; omega
  refine ⟨sg + sf + 1, ?_⟩
  rw [hsp]; simp only [evalProg,
    evalProg_fuel_mono (f₂ := expBound cTot x.length - 1) (by omega) hsg,
    evalProg_fuel_mono (f₂ := expBound cTot x.length - 1 - sg) (by omega) hsf_env,
    List.append_nil, show sg + sf + 1 ≤ expBound cTot x.length - 1 + 1 by omega, ↓reduceIte]

/-- Composition of two `CompFn`s is a `CompFn`. -/
theorem compFn_comp {f g : Word → Word} (hf : CompFn f) (hg : CompFn g) :
    CompFn (fun x => f (g x)) := by
  rcases hf with ⟨pf, hoff, hclf, hevf⟩
  rcases hg with ⟨pg, hofg, hclg, hevg⟩
  refine ⟨.letE pg pf, by simp [oracleFree, hoff, hofg],
    by simp [closedAt, hclg, closedAt_mono (d₁ := 1) (d₂ := 2) (by omega) pf hclf], fun x => ?_⟩
  obtain ⟨fg, sg, hsg⟩ := hevg x
  obtain ⟨ff, sf, hsf⟩ := hevf (g x)
  have hstg := evalProg_steps_le hsg; have hstf := evalProg_steps_le hsf
  have hsf_env : evalProg emptyOracle pf [g x, x] ff = some (f (g x), sf, []) :=
    evalProg_env_prefix hclf (fun i hi => by cases i with | zero => rfl | succ _ => omega) hsf
  refine ⟨fg + ff + 2, sg + sf + 1, ?_⟩
  have hsp : fg + ff + 2 = (fg + ff + 1) + 1 := rfl
  rw [hsp]; simp only [evalProg,
    evalProg_fuel_mono (f₂ := fg + ff + 1) (by omega) hsg,
    evalProg_fuel_mono (f₂ := fg + ff + 1 - sg) (by omega) hsf_env,
    List.append_nil, show sg + sf + 1 ≤ fg + ff + 1 + 1 by omega, ↓reduceIte]

private theorem evalLoop_doubleOnes (x : Word) :
    ∀ (fuel : Word) (m : Nat), 1 ≤ m →
      ∃ s, s + 9 * m ≤ 10 * m * 2 ^ fuel.length ∧
        evalLoop emptyOracle (.binary .append (.var 1) (.var 1)) [x] fuel
          (List.replicate m true) (10 * m * 2 ^ fuel.length - 9 * m) =
          some (List.replicate (m * 2 ^ fuel.length) true, s, [])
  | [], m, hm => by
      refine ⟨1, by simp; omega, ?_⟩
      have hsp : 10 * m * 2 ^ ([] : Word).length - 9 * m = (m - 1) + 1 := by simp; omega
      rw [hsp]; simp only [evalLoop, List.length_nil, Nat.pow_zero, Nat.mul_one]
  | b :: bs, m, hm => by
      obtain ⟨s2, hs2le, hev2⟩ := evalLoop_doubleOnes x bs (2 * m) (by omega)
      set E := 10 * (2 * m) * 2 ^ bs.length
      have hs2E : s2 + 18 * m ≤ E := by
        have h18 : 9 * (2 * m) = 18 * m := by omega
        simpa [E, h18] using hs2le
      set T := 10 * m * 2 ^ (b :: bs).length - 9 * m
      have hpow1 : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
      have hTpow : 10 * m * 2 ^ (b :: bs).length = E := by
        simp only [E, List.length_cons, Nat.pow_succ]; ring
      have hTeq : T = E - 9 * m := by
        change 10 * m * 2 ^ (b :: bs).length - 9 * m = E - 9 * m; rw [hTpow]
      have hEge : 20 * m ≤ E := by dsimp [E]; nlinarith
      have hTge : 11 * m ≤ T := by omega
      have hstep : evalProg emptyOracle (.binary .append (.var 1) (.var 1))
          [b :: bs, List.replicate m true, x] (T - 1) =
          some (List.replicate (2 * m) true,
            1 + 1 + binaryCost (List.replicate m true) (List.replicate m true) + 1, []) := by
        have hT1 : T - 1 = (T - 2) + 1 := by omega
        have hv1 : ∀ k, 1 ≤ k →
            evalProg emptyOracle (.var 1) [b :: bs, List.replicate m true, x] k =
              some (List.replicate m true, 1, []) := fun k hk => by
          have hk' : k = (k - 1) + 1 := by omega
          rw [hk']; simp only [evalProg]; simp
        have hcost : binaryCost (List.replicate m true) (List.replicate m true) = 3 * m + 2 := by
          unfold binaryCost; simp; omega
        have hle : 1 + 1 + binaryCost (List.replicate m true) (List.replicate m true) + 1 ≤
            T - 2 + 1 := by rw [hcost]; omega
        rw [hT1]; simp only [evalProg, hv1 (T - 2) (by omega), hv1 (T - 2 - 1) (by omega),
          List.append_nil, evalBin, hle, ↓reduceIte, ← List.replicate_add]
        have h2m : m + m = 2 * m := by omega
        rw [h2m]
      set s1 := 1 + 1 + binaryCost (List.replicate m true) (List.replicate m true) + 1
      have hs1 : s1 = 3 * m + 5 := by unfold s1 binaryCost; simp; omega
      have hTsp : T = (T - 1) + 1 := by omega
      have hrec : s1 + s2 + 1 + 9 * m ≤ 10 * m * 2 ^ (b :: bs).length := by rw [hTpow]; omega
      have hfuel2 : E - 9 * (2 * m) ≤ T - 1 - s1 := by omega
      have hev2' : evalLoop emptyOracle (.binary .append (.var 1) (.var 1)) [x] bs
          (List.replicate (2 * m) true) (T - 1 - s1) =
          some (List.replicate (2 * m * 2 ^ bs.length) true, s2, []) :=
        evalLoop_fuel_mono hfuel2 (by simpa [E] using hev2)
      refine ⟨s1 + s2 + 1, hrec, ?_⟩
      have hmul : 2 * m * 2 ^ bs.length = m * 2 ^ (b :: bs).length := by
        simp only [List.length_cons, Nat.pow_succ]; ring
      rw [hmul] at hev2'
      rw [hTsp]; simp only [evalLoop, hstep, hev2', List.append_nil,
        show s1 + s2 + 1 ≤ T - 1 + 1 by omega, ↓reduceIte]

/-- Exponential unary budget builder: `x ↦ List.replicate (2 ^ x.length) true` is in `ExpFn`. -/
theorem expFn_pow2 : ExpFn (fun x => List.replicate (2 ^ x.length) true) := by
  let p : WordProg := .loopBits (.var 0) (.const [true]) (.binary .append (.var 1) (.var 1))
  refine ⟨p, 6, rfl, rfl, fun x => ?_⟩
  obtain ⟨sL, hsL, hevL⟩ := evalLoop_doubleOnes x x 1 (Nat.le_refl 1)
  have hrep1 : List.replicate 1 true = [true] := rfl
  simp only [Nat.one_mul, hrep1] at hevL hsL
  have hpow : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have hExp : 10 * 2 ^ x.length + 10 ≤ expBound 6 x.length := by
    unfold expBound
    have hmul : (6 + 1) * (x.length + 1) = x.length + (6 * x.length + 7) := by ring
    have hge : 128 ≤ 2 ^ (6 * x.length + 7) := by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ (6 * x.length + 7) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hmul, Nat.pow_add]; nlinarith
  set F := expBound 6 x.length
  have hF1 : F = (F - 1) + 1 := by omega
  have hv0 : evalProg emptyOracle (.var 0) [x] (F - 1) = some (x, 1, []) := by
    have hk : F - 1 = (F - 2) + 1 := by omega
    rw [hk]; simp only [evalProg]; simp
  have hc : evalProg emptyOracle (.const [true]) [x] (F - 1 - 1) = some ([true], 2, []) := by
    have hk : F - 1 - 1 = (F - 3) + 1 := by omega
    rw [hk]; simp only [evalProg, List.length_singleton, show 2 ≤ F - 3 + 1 by omega, ↓reduceIte]
  refine ⟨1 + 2 + sL + 1, ?_⟩
  dsimp only [p]; rw [hF1]
  simp only [evalProg, hv0, hc,
    evalLoop_fuel_mono (f₂ := F - 1 - 1 - 2) (by omega) hevL, List.append_nil,
    show 1 + 2 + sL + 1 ≤ F - 1 + 1 by omega, ↓reduceIte]

/-- Pairing `x` with any `ExpFn` result stays in `ExpFn`. -/
theorem expFn_pair_id {f : Word → Word} (hf : ExpFn f) : ExpFn (fun x => pairWord x (f x)) := by
  rcases hf with ⟨p2, c2, hof2, hcl2, hev2⟩
  let p : WordProg := .binary .pair (.var 0) p2
  refine ⟨p, c2 + 4, by simp [p, oracleFree, hof2], by simp [p, closedAt, hcl2], fun x => ?_⟩
  obtain ⟨s2, hs2⟩ := hev2 x
  have hst2 := evalProg_steps_le hs2
  have hlen2 := evalProg_length_le hs2; simp only [envMaxLen, Nat.max_zero] at hlen2
  have hbc : binaryCost x (f x) ≤ 3 * x.length + expBound c2 x.length + 2 := by
    unfold binaryCost; omega
  have hExp : 2 * expBound c2 x.length + 3 * x.length + 10 ≤ expBound (c2 + 4) x.length := by
    unfold expBound
    have hlin := lin_le_two_pow x.length
    have hle1 : 2 ^ (x.length + 1) ≤ 2 ^ ((c2 + 1) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hmul : (c2 + 5) * (x.length + 1) = (c2 + 1) * (x.length + 1) + 4 * (x.length + 1) := by
      ring
    have h16 : 16 ≤ 2 ^ (4 * (x.length + 1)) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (4 * (x.length + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 2 ^ ((c2 + 1) * (x.length + 1)) := Nat.one_le_two_pow
    rw [hmul, Nat.pow_add]; nlinarith
  set F := expBound (c2 + 4) x.length
  have hF1 : F = (F - 1) + 1 := by omega
  have hv0 : evalProg emptyOracle (.var 0) [x] (F - 1) = some (x, 1, []) := by
    have hk : F - 1 = (F - 2) + 1 := by omega
    rw [hk]; simp only [evalProg]; simp
  refine ⟨1 + s2 + binaryCost x (f x) + 1, ?_⟩
  dsimp only [p]; rw [hF1]
  simp only [evalProg, hv0, evalProg_fuel_mono (f₂ := F - 1 - 1) (by omega) hs2,
    List.append_nil, evalBin,
    show 1 + s2 + binaryCost x (f x) + 1 ≤ F - 1 + 1 by omega, ↓reduceIte]

/-- Pairing `x` with its exponential unary budget `List.replicate (2 ^ x.length) true` is `ExpFn`. -/
theorem expFn_pow2Pair : ExpFn (fun x => pairWord x (List.replicate (2 ^ x.length) true)) :=
  expFn_pair_id expFn_pow2

/-- Pairing `x` with any `CompFn` result stays in `CompFn`. -/
theorem compFn_pair_id {f : Word → Word} (hf : CompFn f) : CompFn (fun x => pairWord x (f x)) := by
  rcases hf with ⟨p2, hof2, hcl2, hev2⟩
  let p : WordProg := .binary .pair (.var 0) p2
  refine ⟨p, by simp [p, oracleFree, hof2], by simp [p, closedAt, hcl2], fun x => ?_⟩
  obtain ⟨f2, s2, hs2⟩ := hev2 x
  have hst2 := evalProg_steps_le hs2
  set F := f2 + binaryCost x (f x) + 6
  have hF1 : F = (F - 1) + 1 := by omega
  have hv0 : evalProg emptyOracle (.var 0) [x] (F - 1) = some (x, 1, []) := by
    have hk : F - 1 = (F - 2) + 1 := by omega
    rw [hk]; simp only [evalProg]; simp
  refine ⟨F, 1 + s2 + binaryCost x (f x) + 1, ?_⟩
  dsimp only [p]; rw [hF1]
  simp only [evalProg, hv0, evalProg_fuel_mono (f₂ := F - 1 - 1) (by omega) hs2,
    List.append_nil, evalBin,
    show 1 + s2 + binaryCost x (f x) + 1 ≤ F - 1 + 1 by omega, ↓reduceIte]

/-- Sparse diagonalization tower: `tower 0 = 4`, `tower (k + 1) = 2 ^ (tower k) + tower k + 4`. -/
def tower : Nat → Nat
  | 0 => 4
  | k + 1 => 2 ^ (tower k) + tower k + 4

/-- `4 ≤ tower k` for all `k`. -/
theorem tower_ge_four : ∀ k : Nat, 4 ≤ tower k
  | 0 => Nat.le_refl 4
  | k + 1 => by simp only [tower]; exact Nat.le_add_left 4 _

/-- `tower k < tower (k + 1)` for all `k`. -/
theorem tower_lt_succ (k : Nat) : tower k < tower (k + 1) := by
  simp only [tower]; have := Nat.one_le_two_pow (n := tower k); omega

/-- `tower` is strictly monotone. -/
theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ tower_lt_succ

/-- `tower` is injective. -/
theorem tower_injective : Function.Injective tower :=
  tower_strictMono.injective

/-- `k ≤ tower k` for all `k`. -/
theorem le_tower : ∀ k : Nat, k ≤ tower k
  | 0 => by simp [tower]
  | k + 1 => by
      have ih := le_tower k
      have hlt := tower_lt_succ k
      omega

/-- `2 ^ (tower k) + tower k + 2 < tower (k + 1)`. -/
theorem two_pow_tower_lt_succ (k : Nat) : 2 ^ (tower k) + tower k + 2 < tower (k + 1) := by
  simp only [tower]; omega

/-- Eventually `polyBound c n ≤ 2 ^ (n - 2)` for every polynomial degree `c`. -/
theorem exists_polyBound_le_two_pow_sub2 (c : Nat) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → polyBound c n ≤ 2 ^ (n - 2) := by
  let B := 2 * (c + 2)
  refine ⟨B * (B + 4), fun n hn => ?_⟩
  let k := n / B
  have hBpos : 1 ≤ B := by omega
  have hk_ge : B + 4 ≤ k := by
    have : B * (B + 4) / B ≤ n / B := Nat.div_le_div_right hn
    simpa [Nat.mul_div_cancel_left _ hBpos] using this
  have hBk_le : B * k ≤ n := Nat.mul_div_le n B
  have hn_lt : n < B * (k + 1) := by
    have := Nat.lt_mul_div_succ n hBpos
    simpa [k] using this
  have h1 : n + 1 ≤ 2 ^ (2 * k) := by
    have hB2 : B ≤ 2 ^ k := by
      have hlin := lin_le_two_pow B
      have hle : 2 ^ (B + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hk2 : k + 1 ≤ 2 ^ k := by
      have hstep : ∀ m : Nat, 2 ≤ m → m + 1 ≤ 2 ^ m := by
        intro m; induction m with
        | zero => omega
        | succ m ih =>
            intro hm
            cases m with
            | zero => omega
            | succ m' =>
                cases m' with
                | zero => norm_num
                | succ m'' =>
                    have hih := ih (by omega)
                    simp only [Nat.pow_succ] at hih ⊢; omega
      exact hstep k (by omega)
    have hmul : B * (k + 1) ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hB2 hk2
    have hpow : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add]; congr 1; omega
    omega
  have hpow : (n + 1) ^ (c + 1) ≤ 2 ^ (2 * (c + 1) * k) := by
    calc (n + 1) ^ (c + 1)
        ≤ (2 ^ (2 * k)) ^ (c + 1) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (2 * k * (c + 1)) := (Nat.pow_mul _ _ _).symm
      _ = 2 ^ (2 * (c + 1) * k) := by congr 1; ring
  have hc1 : c + 1 ≤ 2 ^ (2 * k - 2) := by
    have hlin := lin_le_two_pow c
    exact hlin.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hprod : (c + 1) * (n + 1) ^ (c + 1) ≤ 2 ^ (2 * k - 2 + 2 * (c + 1) * k) := by
    rw [Nat.pow_add (a := 2)]; exact Nat.mul_le_mul hc1 hpow
  have hexp : 2 * k - 2 + 2 * (c + 1) * k ≤ n - 2 := by
    have hEq : 2 * k + 2 * (c + 1) * k = B * k := by dsimp [B]; ring
    omega
  exact hprod.trans (Nat.pow_le_pow_right (by omega) hexp)

/-- For any code `code` and polynomial degree `c`, there exists a stage `k` decoding to `code`
with `polyBound c (tower k) ≤ 2 ^ (tower k - 2)`. -/
theorem exists_tower_stage_for (code : Word) (c : Nat) :
    ∃ k : Nat, fstWord (natToWord k) = code ∧
      polyBound c (tower k) ≤ 2 ^ (tower k - 2) := by
  obtain ⟨N₀, hN₀⟩ := exists_polyBound_le_two_pow_sub2 c
  let w := pairWord code (List.replicate N₀ true)
  let k := wordToNat w
  have hk_dec : natToWord k = w := natToWord_wordToNat w
  have hk_ge : N₀ ≤ k := by
    have h1 : N₀ ≤ w.length := by simp [w, pairWord_length]
    have h2 : w.length = (natToWord k).length := by rw [hk_dec]
    have h3 := natToWord_length_le k
    omega
  refine ⟨k, by rw [hk_dec]; simp [w], hN₀ (tower k) (hk_ge.trans (le_tower k))⟩

/-- Capped unary power of 2: `List.replicate (min cap.length (2 ^ t.length)) true`. -/
def pow2Cap (cap t : Word) : Word :=
  bitFold (fun c _ acc => (acc ++ acc).take c.length) cap t ([true].take cap.length)

/-- Exact specification of `pow2Cap`: `List.replicate (min cap.length (2 ^ t.length)) true`. -/
theorem pow2Cap_eq (cap t : Word) :
    pow2Cap cap t = List.replicate (min cap.length (2 ^ t.length)) true := by
  have haux : ∀ (rem : Word) (m : Nat), m ≤ cap.length →
      bitFold (fun c _ acc => (acc ++ acc).take c.length) cap rem (List.replicate m true) =
        List.replicate (min cap.length (m * 2 ^ rem.length)) true := by
    intro rem
    induction rem with
    | nil =>
        intro m hm; simp [bitFold, Nat.min_eq_right hm]
    | cons _ bs ih =>
        intro m hm
        rw [bitFold]
        have hstep : (List.replicate m true ++ List.replicate m true).take cap.length =
            List.replicate (min cap.length (2 * m)) true := by
          rw [← List.replicate_add, List.take_replicate]; congr 1; omega
        rw [hstep, ih (min cap.length (2 * m)) (Nat.min_le_left _ _)]
        congr 1
        simp only [List.length_cons, Nat.pow_succ]
        have hpow : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
        by_cases hle : 2 * m ≤ cap.length
        · rw [Nat.min_eq_right hle]; congr 1; ring
        · have hmin1 : min cap.length (2 * m) = cap.length := Nat.min_eq_left (by omega)
          have h1 : cap.length ≤ cap.length * 2 ^ bs.length := Nat.le_mul_of_pos_right _ hpow
          have h2 : cap.length ≤ m * (2 ^ bs.length * 2) := by nlinarith
          rw [hmin1, Nat.min_eq_left h1, Nat.min_eq_left h2]
  unfold pow2Cap
  have hinit : ([true] : Word).take cap.length = List.replicate (min cap.length 1) true := by
    cases cap with
    | nil => rfl
    | cons _ _ => simp
  rw [hinit, haux t (min cap.length 1) (Nat.min_le_left _ _)]
  cases cap with
  | nil => simp
  | cons _ _ => simp

/-- `pow2Cap` preserves `PolyFn`. -/
theorem polyFn_pow2Cap {u v : Word → Word} (hu : PolyFn u) (hv : PolyFn v) :
    PolyFn (fun x => pow2Cap (u x) (v x)) := by
  obtain ⟨cu, hcu⟩ := polyFn_length_bound hu
  have hStep : PolyFn (fun z =>
      (sndWord (sndWord z) ++ sndWord (sndWord z)).take (u (fstWord z)).length) :=
    polyFn_takeLen (polyFn_comp hu (polyFn_fst polyFn_id))
      (polyFn_append (polyFn_snd (polyFn_snd polyFn_id)) (polyFn_snd (polyFn_snd polyFn_id)))
  have hInit : PolyFn (fun x => ([true] : Word).take (u x).length) :=
    polyFn_takeLen hu (polyFn_const [true])
  have hbd : ∀ (x rem acc : Word), acc.length ≤ (u x).length →
      bitFoldBound (fun x _ acc => (acc ++ acc).take (u x).length) x
        (polyBound cu x.length) rem acc := by
    intro x rem
    induction rem with
    | nil => intro acc hacc; exact hacc.trans (hcu x)
    | cons _ bs ih =>
        intro acc hacc
        refine ⟨hacc.trans (hcu x), ih _ ?_⟩
        simp only [List.length_take]; exact Nat.min_le_left _ _
  have hbf := polyFn_bitFold (cAcc := cu) hv hInit hStep fun x =>
    hbd x (v x) ([true].take (u x).length) (by simp)
  exact polyFn_of_eq hbf fun x => by
    unfold pow2Cap
    generalize ([true].take (u x).length) = acc
    generalize (v x) = rem
    induction rem generalizing acc with
    | nil => rfl
    | cons _ bs ih => simp only [bitFold]; exact ih _

/-- Capped next-tower step: `List.replicate (min cap.length (2 ^ m + m + 4)) true` on `1^m`. -/
def nextTowerCap (cap t : Word) : Word :=
  (pow2Cap cap t ++ (t ++ [true, true, true, true])).take cap.length

private theorem nextTowerCap_replicate (cap : Word) (m : Nat) :
    nextTowerCap cap (List.replicate m true) =
      List.replicate (min cap.length (2 ^ m + m + 4)) true := by
  unfold nextTowerCap
  rw [pow2Cap_eq]
  simp only [List.length_replicate, show [true, true, true, true] = List.replicate 4 true from rfl,
    ← List.replicate_add, List.take_replicate]
  congr 1; omega

private theorem polyFn_nextTowerCap {u v : Word → Word} (hu : PolyFn u) (hv : PolyFn v) :
    PolyFn (fun x => nextTowerCap (u x) (v x)) :=
  polyFn_takeLen hu (polyFn_append (polyFn_pow2Cap hu hv)
    (polyFn_append hv (polyFn_const [true, true, true, true])))

/-! ## Section 2: Unified Sparse-Tower `InE` Framework & `E`-Level Separations -/

/-- Recursive prefix table accumulating all stage outputs strictly before stage `k`. -/
def towerTable (stageAdd : Word → Word → Word → Word → Word) : Nat → Word
  | 0 => []
  | k + 1 =>
      let cur := stageAdd (fstWord (natToWord k)) (List.replicate (tower k) true)
        (List.replicate (2 ^ (tower k)) true) (towerTable stageAdd k)
      revAppendWordList cur (towerTable stageAdd k)

/-- Exact stage index `k` if `n = tower k`, else `none` (bounded search `k ≤ n`). -/
def stageOfLen (n : Nat) : Option Nat :=
  (List.range (n + 1)).find? (fun k => tower k == n)

/-- `stageOfLen (tower k) = some k`. -/
theorem stageOfLen_tower (k : Nat) : stageOfLen (tower k) = some k := by
  unfold stageOfLen
  cases h : (List.range (tower k + 1)).find? (fun j => tower j == tower k) with
  | none =>
      have hmem : k ∈ List.range (tower k + 1) := List.mem_range.mpr (by have := le_tower k; omega)
      have hfalse := List.find?_eq_none.mp h k hmem
      simp at hfalse
  | some j =>
      have hj := List.find?_some h
      simp only [beq_iff_eq] at hj
      rw [tower_injective hj]

/-- If `stageOfLen n = some k`, then `tower k = n`. -/
theorem tower_eq_of_stageOfLen {n k : Nat} (h : stageOfLen n = some k) : tower k = n := by
  have hj := List.find?_some h
  simpa only [beq_iff_eq] using hj

/-- If `∀ k, tower k ≠ n`, then `stageOfLen n = none`. -/
theorem stageOfLen_eq_none {n : Nat} (h : ∀ k, tower k ≠ n) : stageOfLen n = none := by
  unfold stageOfLen
  apply List.find?_eq_none.mpr
  intro k _; simp [h k]

/-- Encoded stage output at `x` (empty if `x.length` is not a tower length). -/
def towerStageAt (stageAdd : Word → Word → Word → Word → Word) (x : Word) : Word :=
  match stageOfLen x.length with
  | some k =>
      stageAdd (fstWord (natToWord k)) (List.replicate (tower k) true)
        (List.replicate (2 ^ (tower k)) true) (towerTable stageAdd k)
  | none => []

/-- Language defined by `stageAdd` across all tower stages. -/
def towerLang (stageAdd : Word → Word → Word → Word → Word) (x : Word) : Bool :=
  tableOracle (towerStageAt stageAdd x) x

/-- At a tower length `x.length = tower k`, `towerStageAt` equals stage `k`'s output. -/
theorem towerStageAt_at_stage (stageAdd : Word → Word → Word → Word → Word) {x : Word} {k : Nat}
    (hx : x.length = tower k) :
    towerStageAt stageAdd x =
      stageAdd (fstWord (natToWord k)) (List.replicate (tower k) true)
        (List.replicate (2 ^ (tower k)) true) (towerTable stageAdd k) := by
  unfold towerStageAt; rw [hx, stageOfLen_tower]

/-- At a non-tower length, `towerStageAt` returns `[]`. -/
theorem towerStageAt_non_tower (stageAdd : Word → Word → Word → Word → Word) {x : Word}
    (hx : ∀ k, tower k ≠ x.length) : towerStageAt stageAdd x = [] := by
  unfold towerStageAt; rw [stageOfLen_eq_none hx]

/-- At a tower length `x.length = tower k`, `towerLang` reads stage `k`'s output table. -/
theorem towerLang_at_stage (stageAdd : Word → Word → Word → Word → Word) {x : Word} {k : Nat}
    (hx : x.length = tower k) :
    towerLang stageAdd x =
      tableOracle (stageAdd (fstWord (natToWord k)) (List.replicate (tower k) true)
        (List.replicate (2 ^ (tower k)) true) (towerTable stageAdd k)) x := by
  unfold towerLang; rw [towerStageAt_at_stage stageAdd hx]

/-- At a non-tower length, `towerLang` returns `false`. -/
theorem towerLang_non_tower (stageAdd : Word → Word → Word → Word → Word) {x : Word}
    (hx : ∀ k, tower k ≠ x.length) : towerLang stageAdd x = false := by
  unfold towerLang; rw [towerStageAt_non_tower stageAdd hx, tableOracle_nil]; rfl

/-- Characterization of `tableOracle (towerTable stageAdd k) x` whenever stage outputs only emit
words of length `u.length`. -/
theorem tableOracle_towerTable_iff (stageAdd : Word → Word → Word → Word → Word)
    (hLen : ∀ code u bud tbl w, w ∈ decodeWordList (stageAdd code u bud tbl) → w.length = u.length) :
    ∀ (k : Nat) (x : Word),
      tableOracle (towerTable stageAdd k) x = true ↔
        ∃ j < k, x.length = tower j ∧
          tableOracle (stageAdd (fstWord (natToWord j)) (List.replicate (tower j) true)
            (List.replicate (2 ^ (tower j)) true) (towerTable stageAdd j)) x = true
  | 0, x => by simp [towerTable, tableOracle_nil, emptyOracle]
  | k + 1, x => by
      rw [towerTable, tableOracle_iff_mem_decode, mem_decodeWordList_revAppend,
        ← tableOracle_iff_mem_decode, ← tableOracle_iff_mem_decode,
        tableOracle_towerTable_iff stageAdd hLen k x]
      constructor
      · rintro (hcur | ⟨j, hj, hxj, htj⟩)
        · have hxlen := hLen _ _ _ _ x ((tableOracle_iff_mem_decode _ x).mp hcur)
          simp only [List.length_replicate] at hxlen
          exact ⟨k, Nat.lt_succ_self k, hxlen, hcur⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, hxj, htj⟩
      · rintro ⟨j, hj, hxj, htj⟩
        by_cases hjk : j = k
        · subst hjk; exact Or.inl htj
        · exact Or.inr ⟨j, by omega, hxj, htj⟩

/-- `towerTable stageAdd k` agrees with `towerLang stageAdd` on all words of length `< tower k`. -/
theorem towerLang_eq_towerTable_of_lt (stageAdd : Word → Word → Word → Word → Word)
    (hLen : ∀ code u bud tbl w, w ∈ decodeWordList (stageAdd code u bud tbl) → w.length = u.length)
    {k : Nat} {x : Word} (hx : x.length < tower k) :
    towerLang stageAdd x = tableOracle (towerTable stageAdd k) x := by
  apply Bool.eq_iff_iff.mpr
  rw [tableOracle_towerTable_iff stageAdd hLen k x]
  cases hst : stageOfLen x.length with
  | none =>
      have hne : ∀ j, tower j ≠ x.length := fun j heq => by
        have := stageOfLen_tower j; rw [heq, hst] at this; cases this
      rw [towerLang_non_tower stageAdd hne]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j _ hxj; exact absurd hxj.symm (hne j)
  | some j =>
      have hxj : x.length = tower j := (tower_eq_of_stageOfLen hst).symm
      rw [towerLang_at_stage stageAdd hxj]
      have hjk : j < k := by
        by_contra hge
        have hle : tower k ≤ tower j := tower_strictMono.monotone (by omega)
        omega
      constructor
      · intro h; exact ⟨j, hjk, hxj, h⟩
      · rintro ⟨j', _, hxj', h'⟩
        have : j' = j := tower_injective (by omega)
        subst this; exact h'

/-- Every prefix table is oracle-below the full `towerLang`. -/
theorem towerTable_oracleLe_towerLang (stageAdd : Word → Word → Word → Word → Word)
    (hLen : ∀ code u bud tbl w, w ∈ decodeWordList (stageAdd code u bud tbl) → w.length = u.length)
    (k : Nat) : OracleLe (tableOracle (towerTable stageAdd k)) (towerLang stageAdd) := by
  intro x hx
  rcases (tableOracle_towerTable_iff stageAdd hLen k x).mp hx with ⟨j, _, hxj, htj⟩
  rw [towerLang_at_stage stageAdd hxj]; exact htj

/-- `revAppendWordList` is `PolyFn`. -/
theorem revAppend_polyFn : PolyFn (fun p => revAppendWordList (fstWord p) (sndWord p)) := by
  have hIndep : ∀ (p : Word) (qs : List Word) (acc : Word),
      wordListFold (fun _ q a => true :: pairWord q a) p qs acc =
        wordListFold (fun _ q a => true :: pairWord q a) [] qs acc := by
    intro p qs; induction qs with
    | nil => intro _; rfl
    | cons q qs ih => intro acc; simp only [wordListFold]; exact ih _
  have hLen : ∀ (qs : List Word) (acc : Word),
      (wordListFold (fun _ q a => true :: pairWord q a) [] qs acc).length ≤
        (encodeWordList qs).length + acc.length := by
    intro qs; induction qs with
    | nil => intro acc; simp [wordListFold, encodeWordList]
    | cons q qs ih =>
        intro acc
        have := ih (true :: pairWord q acc)
        simp only [wordListFold, encodeWordList, List.length_cons, pairWord_length] at this ⊢; omega
  have hPrefLen : ∀ {pref ws : List Word}, pref <+: ws →
      (encodeWordList pref).length ≤ (encodeWordList ws).length := by
    intro pref ws hp; induction pref generalizing ws with
    | nil => simp [encodeWordList]
    | cons a ps ih =>
        cases ws with
        | nil => cases hp with | intro t ht => cases ht
        | cons c cs =>
            rcases List.cons_prefix_cons.mp hp with ⟨rfl, htl⟩
            have := ih htl; simp only [encodeWordList, List.length_cons, pairWord_length]; omega
  have hFold := polyFn_wordListFold (cAcc := 4) (polyFn_fst polyFn_id) (polyFn_snd polyFn_id)
    (polyFn_consTrue (polyFn_pair (polyFn_fst (polyFn_snd polyFn_id))
      (polyFn_snd (polyFn_snd polyFn_id))))
    fun p pref hpref => by
      rw [hIndep]
      have h1 := hLen pref (sndWord p)
      have h2 := (hPrefLen hpref).trans (encodeWordList_decode_le_two (fstWord p))
      have hf := fstWord_length_le p; have hs := sndWord_length_le p
      have h4 := polyBound_ge_linear 4 p.length; omega
  exact polyFn_of_eq hFold fun p => hIndep p _ _

/-- Length upper bound for `revAppendWordList`. -/
theorem revAppend_length_le (enc1 enc2 : Word) :
    (revAppendWordList enc1 enc2).length ≤ 2 * enc1.length + enc2.length := by
  have hLen : ∀ (qs : List Word) (acc : Word),
      (wordListFold (fun _ q a => true :: pairWord q a) [] qs acc).length ≤
        (encodeWordList qs).length + acc.length := by
    intro qs; induction qs with
    | nil => intro acc; simp [wordListFold, encodeWordList]
    | cons q qs ih =>
        intro acc
        have := ih (true :: pairWord q acc)
        simp only [wordListFold, encodeWordList, List.length_cons, pairWord_length] at this ⊢; omega
  have h1 := hLen (decodeWordList enc1) enc2
  have h2 := encodeWordList_decode_le_two enc1
  unfold revAppendWordList; omega

/-- Master `ExpFn` builder for `towerStageAt`: if `stageAdd` is a `PolyFn` outputting encoded lists
of length `≤ 6 * u.length + 10`, then `towerStageAt stageAdd` is computable in `ExpFn`. -/
theorem expFn_towerStageAt (stageAdd : Word → Word → Word → Word → Word)
    (hPoly : PolyFn (fun z =>
      stageAdd (fstWord z) (fstWord (sndWord z))
        (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))))
    (hOutLen : ∀ code u bud tbl, (stageAdd code u bud tbl).length ≤ 6 * u.length + 10) :
    ExpFn (towerStageAt stageAdd) := by
  let capOf : Word → Word := fun inp => true :: List.replicate (fstWord inp).length true
  let stepSt : Word → Word → Word → Word := fun inp _ st =>
    let cap := capOf inp
    let kw := fstWord st
    let tw := fstWord (sndWord st)
    let tbl := sndWord (sndWord st)
    let nt := nextTowerCap cap tw
    if wordToBool [nt == cap] then st
    else
      let budJ := pow2Cap cap tw
      let cur := stageAdd (fstWord kw) tw budJ tbl
      pairWord (succWord kw) (pairWord nt (revAppendWordList cur tbl))
  have hStepPoly : PolyFn (fun z =>
      stepSt (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    let gInp := fun z => fstWord z
    let gSt := fun z => sndWord (sndWord z)
    let gCap := fun z => capOf (gInp z)
    let gKw := fun z => fstWord (gSt z)
    let gTw := fun z => fstWord (sndWord (gSt z))
    let gTbl := fun z => sndWord (sndWord (gSt z))
    have hInp : PolyFn gInp := polyFn_fst polyFn_id
    have hSt : PolyFn gSt := polyFn_snd (polyFn_snd polyFn_id)
    have hCap : PolyFn gCap := polyFn_consTrue (polyFn_lenUnary (polyFn_fst hInp))
    have hKw : PolyFn gKw := polyFn_fst hSt
    have hTw : PolyFn gTw := polyFn_fst (polyFn_snd hSt)
    have hTbl : PolyFn gTbl := polyFn_snd (polyFn_snd hSt)
    have hNt := polyFn_nextTowerCap hCap hTw
    have hBud := polyFn_pow2Cap hCap hTw
    have hCur : PolyFn (fun z => stageAdd (fstWord (gKw z)) (gTw z) (pow2Cap (gCap z) (gTw z))
        (gTbl z)) :=
      polyFn_of_eq (polyFn_comp hPoly
        (polyFn_pair (polyFn_fst hKw) (polyFn_pair hTw (polyFn_pair hBud hTbl))))
        (fun _ => by simp)
    have hTbl' : PolyFn (fun z => revAppendWordList
        (stageAdd (fstWord (gKw z)) (gTw z) (pow2Cap (gCap z) (gTw z)) (gTbl z)) (gTbl z)) :=
      polyFn_of_eq (polyFn_comp revAppend_polyFn (polyFn_pair hCur hTbl)) (fun _ => by simp)
    have hSucc : PolyFn (fun z => succWord (gKw z)) := polyFn_unary .succWord hKw
    exact polyFn_of_eq
      (polyFn_ite (polyFn_eqWord hNt hCap) hSt (polyFn_pair hSucc (polyFn_pair hNt hTbl')))
      (fun _ => rfl)
  have hTableLen : ∀ j, (towerTable stageAdd j).length ≤ j * (12 * tower j + 20) := by
    intro j; induction j with
    | zero => simp [towerTable]
    | succ j ih =>
        simp only [towerTable]
        have h1 := revAppend_length_le
          (stageAdd (fstWord (natToWord j)) (List.replicate (tower j) true)
            (List.replicate (2 ^ (tower j)) true) (towerTable stageAdd j))
          (towerTable stageAdd j)
        have h2 := hOutLen (fstWord (natToWord j)) (List.replicate (tower j) true)
          (List.replicate (2 ^ (tower j)) true) (towerTable stageAdd j)
        simp only [List.length_replicate] at h2
        have hlt := tower_lt_succ j
        have hmul : (j + 1) * (12 * tower (j + 1) + 20) =
            j * (12 * tower (j + 1) + 20) + (12 * tower (j + 1) + 20) := by ring
        have hmono : j * (12 * tower j + 20) ≤ j * (12 * tower (j + 1) + 20) :=
          Nat.mul_le_mul_left j (by omega)
        omega
  have hStLen : ∀ (n j : Nat), tower j ≤ n →
      (pairWord (natToWord j) (pairWord (List.replicate (tower j) true)
        (towerTable stageAdd j))).length ≤ 20 * (n + 1) * (n + 1) := by
    intro n j htj
    have h1 := natToWord_length_le j
    have h2 := le_tower j
    have h3 := hTableLen j
    have h3' : (towerTable stageAdd j).length ≤ n * (12 * n + 20) :=
      h3.trans (Nat.mul_le_mul (by omega) (by omega))
    simp only [pairWord_length, List.length_replicate]
    nlinarith
  have hSuccNat : ∀ j : Nat, succWord (natToWord j) = natToWord (j + 1) := fun j => by
    rw [← natToWord_wordToNat (succWord (natToWord j)), wordToNat_succWord, wordToNat_natToWord]
  have hInv : ∀ (inp rem : Word) (j : Nat),
      tower j ≤ (fstWord inp).length →
      bitFoldBound stepSt inp (polyBound 25 inp.length) rem
        (pairWord (natToWord j) (pairWord (List.replicate (tower j) true)
          (towerTable stageAdd j))) ∧
      ∃ k, j ≤ k ∧ tower k ≤ (fstWord inp).length ∧
        (tower (k + 1) ≤ (fstWord inp).length → k = j + rem.length) ∧
        bitFold stepSt inp rem
          (pairWord (natToWord j) (pairWord (List.replicate (tower j) true)
            (towerTable stageAdd j))) =
          pairWord (natToWord k) (pairWord (List.replicate (tower k) true)
            (towerTable stageAdd k)) := by
    intro inp rem
    induction rem with
    | nil =>
        intro j htj
        have hle : (pairWord (natToWord j) (pairWord (List.replicate (tower j) true)
            (towerTable stageAdd j))).length ≤ polyBound 25 inp.length := by
          have hs := hStLen (fstWord inp).length j htj
          have hf := fstWord_length_le inp
          have hsq : ((fstWord inp).length + 1) * ((fstWord inp).length + 1) ≤ (inp.length + 1) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
          have hpow : (inp.length + 1) ^ 2 ≤ (inp.length + 1) ^ 26 :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
          have hmul : 20 * ((fstWord inp).length + 1) * ((fstWord inp).length + 1) ≤
              20 * (inp.length + 1) ^ 26 := by
            calc 20 * ((fstWord inp).length + 1) * ((fstWord inp).length + 1)
                = 20 * (((fstWord inp).length + 1) * ((fstWord inp).length + 1)) := Nat.mul_assoc ..
              _ ≤ 20 * (inp.length + 1) ^ 26 := Nat.mul_le_mul_left 20 (hsq.trans hpow)
          have h26 : 20 * (inp.length + 1) ^ 26 ≤ polyBound 25 inp.length :=
            Nat.mul_le_mul_right _ (by omega)
          exact (hs.trans hmul).trans h26
        exact ⟨hle, j, Nat.le_refl j, htj, fun _ => by simp, by simp [bitFold]⟩
    | cons bit0 bs ih =>
        intro j htj
        set n := (fstWord inp).length
        have hcurLe : (pairWord (natToWord j) (pairWord (List.replicate (tower j) true)
            (towerTable stageAdd j))).length ≤ polyBound 25 inp.length := by
          have hs := hStLen n j htj
          have hf := fstWord_length_le inp
          have hsq : (n + 1) * (n + 1) ≤ (inp.length + 1) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
          have hpow : (inp.length + 1) ^ 2 ≤ (inp.length + 1) ^ 26 :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
          have hmul : 20 * (n + 1) * (n + 1) ≤ 20 * (inp.length + 1) ^ 26 := by
            calc 20 * (n + 1) * (n + 1) = 20 * ((n + 1) * (n + 1)) := Nat.mul_assoc ..
              _ ≤ 20 * (inp.length + 1) ^ 26 := Nat.mul_le_mul_left 20 (hsq.trans hpow)
          have h26 : 20 * (inp.length + 1) ^ 26 ≤ polyBound 25 inp.length :=
            Nat.mul_le_mul_right _ (by omega)
          exact (hs.trans hmul).trans h26
        have hcapLen : (capOf inp).length = n + 1 := by simp [capOf, n]
        have hnt : nextTowerCap (capOf inp) (List.replicate (tower j) true) =
            List.replicate (min (n + 1) (tower (j + 1))) true := by
          rw [nextTowerCap_replicate, hcapLen]; rfl
        have hcapRep : capOf inp = List.replicate (n + 1) true := by
          simp [capOf, n, List.replicate_succ]
        by_cases hnext : tower (j + 1) ≤ n
        · have hnt' : nextTowerCap (capOf inp) (List.replicate (tower j) true) =
              List.replicate (tower (j + 1)) true := by
            rw [hnt, Nat.min_eq_right (by omega)]
          have hne : (List.replicate (tower (j + 1)) true == capOf inp) = false := by
            rw [hcapRep]; simp only [beq_eq_false_iff_ne]
            intro heq; have := congrArg List.length heq; simp at this; omega
          have hbud : pow2Cap (capOf inp) (List.replicate (tower j) true) =
              List.replicate (2 ^ (tower j)) true := by
            rw [pow2Cap_eq, hcapLen, List.length_replicate]
            have h2lt : 2 ^ (tower j) ≤ n + 1 := by simp only [tower] at hnext; omega
            rw [Nat.min_eq_right h2lt]
          have hstepEq' : ∀ bit, stepSt inp bit
              (pairWord (natToWord j) (pairWord (List.replicate (tower j) true)
                (towerTable stageAdd j))) =
              pairWord (natToWord (j + 1)) (pairWord (List.replicate (tower (j + 1)) true)
                (towerTable stageAdd (j + 1))) := fun _ => by
            simp only [stepSt, fstWord_pairWord, sndWord_pairWord, hnt', hne, wordToBool_singleton,
              Bool.false_eq_true, ↓reduceIte, hbud, hSuccNat]
            rfl
          obtain ⟨hbd, k, hjk, htk, hsat, hfold⟩ := ih (j + 1) hnext
          refine ⟨⟨hcurLe, by simpa only [hstepEq'] using hbd⟩, k, by omega, htk,
            fun htk1 => by have := hsat htk1; simp only [List.length_cons]; omega, ?_⟩
          rw [bitFold, hstepEq' (bit0 :: bs)]; exact hfold
        · have hnt' : nextTowerCap (capOf inp) (List.replicate (tower j) true) = capOf inp := by
            rw [hnt, hcapRep, Nat.min_eq_left (by omega)]
          have hstepEq' : ∀ bit, stepSt inp bit
              (pairWord (natToWord j) (pairWord (List.replicate (tower j) true)
                (towerTable stageAdd j))) =
              pairWord (natToWord j) (pairWord (List.replicate (tower j) true)
                (towerTable stageAdd j)) := fun _ => by
            simp only [stepSt, fstWord_pairWord, sndWord_pairWord, hnt', beq_self_eq_true,
              wordToBool_singleton, ↓reduceIte]
          obtain ⟨hbd, k, hjk, htk, hsat, hfold⟩ := ih j htj
          have hkj : k = j := by
            by_contra hne
            have hle : tower (j + 1) ≤ tower k := tower_strictMono.monotone (by omega)
            omega
          rcases hkj with rfl
          refine ⟨⟨hcurLe, by simpa only [hstepEq'] using hbd⟩, k, Nat.le_refl k, htk,
            fun htk1 => absurd htk1 hnext, ?_⟩
          rw [bitFold, hstepEq' (bit0 :: bs)]; exact hfold
  let initW : Word := pairWord [] (pairWord [true, true, true, true] [])
  have hInitEq : pairWord (natToWord 0) (pairWord (List.replicate (tower 0) true)
      (towerTable stageAdd 0)) = initW := by
    simp [initW, natToWord, tower, towerTable]
  let runStages : Word → Word := fun inp =>
    let x := fstWord inp
    let bud := sndWord inp
    let xOnes := List.replicate x.length true
    let finSt := bitFold stepSt inp x initW
    let kw := fstWord finSt
    let tw := fstWord (sndWord finSt)
    let tbl := sndWord (sndWord finSt)
    if wordToBool [tw == xOnes] then
      stageAdd (fstWord kw) xOnes bud tbl
    else []
  have hRunPoly : PolyFn runStages := by
    let gX := fun inp => fstWord inp
    let gBud := fun inp => sndWord inp
    let gXOnes := fun inp => List.replicate (gX inp).length true
    have hX : PolyFn gX := polyFn_fst polyFn_id
    have hBud : PolyFn gBud := polyFn_snd polyFn_id
    have hXOnes : PolyFn gXOnes := polyFn_lenUnary hX
    have hInit : PolyFn (fun _ => initW) := polyFn_const initW
    have hFold : PolyFn (fun inp => bitFold stepSt inp (gX inp) initW) :=
      polyFn_bitFold (cAcc := 25) hX hInit hStepPoly fun inp => by
        by_cases h4 : 4 ≤ (fstWord inp).length
        · rw [← hInitEq]; exact (hInv inp (fstWord inp) 0 h4).1
        · have hfix : ∀ rem, bitFoldBound stepSt inp (polyBound 25 inp.length) rem initW := by
            intro rem; induction rem with
            | nil =>
                have h25 := const_le_polyBound 25 inp.length
                have hilen : initW.length = 10 := by decide
                change initW.length ≤ polyBound 25 inp.length; omega
            | cons _ bs ih =>
                have h25 := const_le_polyBound 25 inp.length
                have hilen : initW.length = 10 := by decide
                refine ⟨by omega, ?_⟩
                have hcap : (capOf inp).length = (fstWord inp).length + 1 := by simp [capOf]
                have hnt : nextTowerCap (capOf inp) [true, true, true, true] = capOf inp := by
                  have hrep : ([true, true, true, true] : Word) = List.replicate 4 true := rfl
                  rw [hrep, nextTowerCap_replicate, hcap, Nat.min_eq_left (by omega)]
                  simp [capOf, List.replicate_succ]
                simpa [stepSt, initW, hnt] using ih
          exact hfix (fstWord inp)
    let gKw := fun inp => fstWord (bitFold stepSt inp (gX inp) initW)
    let gTw := fun inp => fstWord (sndWord (bitFold stepSt inp (gX inp) initW))
    let gTbl := fun inp => sndWord (sndWord (bitFold stepSt inp (gX inp) initW))
    have hKw : PolyFn gKw := polyFn_fst hFold
    have hTw : PolyFn gTw := polyFn_fst (polyFn_snd hFold)
    have hTbl : PolyFn gTbl := polyFn_snd (polyFn_snd hFold)
    have hCall : PolyFn (fun inp => stageAdd (fstWord (gKw inp)) (gXOnes inp) (gBud inp) (gTbl inp)) :=
      polyFn_of_eq (polyFn_comp hPoly
        (polyFn_pair (polyFn_fst hKw) (polyFn_pair hXOnes (polyFn_pair hBud hTbl))))
        (fun _ => by simp)
    exact polyFn_of_eq
      (polyFn_ite (polyFn_eqWord hTw hXOnes) hCall (polyFn_const [])) (fun _ => rfl)
  refine expFn_of_eq (expFn_comp_polyFn hRunPoly expFn_pow2Pair) fun x => ?_
  set inp := pairWord x (List.replicate (2 ^ x.length) true)
  by_cases h4 : 4 ≤ x.length
  · have h4' : tower 0 ≤ (fstWord inp).length := by simpa [inp, tower] using h4
    obtain ⟨_, k, _, htk, hsat, hfold⟩ := hInv inp x 0 h4'
    rw [hInitEq] at hfold
    have htk1_gt : x.length < tower (k + 1) := by
      by_contra hle
      have hkx := hsat (by simpa [inp] using Nat.not_lt.mp hle)
      have h4k : ∀ m, m + 4 ≤ tower m := by
        intro m; induction m with
        | zero => simp [tower]
        | succ m ihm => simp only [tower]; have := Nat.one_le_two_pow (n := tower m); omega
      have := h4k (k + 1); omega
    simp only [runStages, inp, fstWord_pairWord, sndWord_pairWord, hfold]
    by_cases hEq : tower k = x.length
    · rw [towerStageAt_at_stage stageAdd hEq.symm]
      simp [hEq]
    · have hneAll : ∀ j, tower j ≠ x.length := fun j hj => by
        by_cases hjk : j < k
        · have : tower j < tower k := tower_strictMono hjk
          have : tower k ≤ x.length := by simpa [inp] using htk
          omega
        · by_cases hjk' : j = k
          · subst hjk'; exact hEq hj
          · have : tower (k + 1) ≤ tower j := tower_strictMono.monotone (by omega)
            omega
      rw [towerStageAt_non_tower stageAdd hneAll]
      have hne : List.replicate (tower k) true ≠ List.replicate x.length true := fun h => by
        have := congrArg List.length h; simp at this; exact hEq this
      simp [hne]
  · have hneAll : ∀ j, tower j ≠ x.length := fun j hj => by
      have := tower_ge_four j; omega
    rw [towerStageAt_non_tower stageAdd hneAll]
    have hfix : ∀ rem, bitFold stepSt inp rem initW = initW := by
      intro rem; induction rem with
      | nil => rfl
      | cons _ bs ih =>
          rw [bitFold]
          have hcap : (capOf inp).length = x.length + 1 := by simp [capOf, inp]
          have hnt : nextTowerCap (capOf inp) [true, true, true, true] = capOf inp := by
            have hrep : ([true, true, true, true] : Word) = List.replicate 4 true := rfl
            rw [hrep, nextTowerCap_replicate, hcap, Nat.min_eq_left (by omega)]
            simp [capOf, inp, List.replicate_succ]
          simpa [stepSt, initW, hnt] using ih
    have hne : [true, true, true, true] ≠ List.replicate x.length true := fun h => by
      have := congrArg List.length h; simp at this; omega
    simp [runStages, inp, hfix, initW, hne]

/-- Any `towerLang` generated by a `PolyFn` `stageAdd` with output length `≤ 6 * u.length + 10`
belongs to `InE`. -/
theorem towerLang_inE (stageAdd : Word → Word → Word → Word → Word)
    (hPoly : PolyFn (fun z =>
      stageAdd (fstWord z) (fstWord (sndWord z))
        (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))))
    (hOutLen : ∀ code u bud tbl, (stageAdd code u bud tbl).length ≤ 6 * u.length + 10) :
    InE (towerLang stageAdd) :=
  expFn_inE
    (expFn_comp_polyFn (polyFn_tableMem (polyFn_snd polyFn_id) (polyFn_fst polyFn_id))
      (expFn_pair_id (expFn_towerStageAt stageAdd hPoly hOutLen)))
    fun x => by simp [towerLang]

/-- Every `List.replicate n true` satisfies `isAllTrue`. -/
theorem isAllTrue_replicate (n : Nat) : isAllTrue (List.replicate n true) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, isAllTrue, ih]

/-- `isAllTrue w = true` iff `w = List.replicate w.length true`. -/
theorem isAllTrue_iff_eq_replicate {w : Word} :
    isAllTrue w = true ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [isAllTrue]
  | cons b bs ih =>
      cases b with
      | false => simp [isAllTrue, List.replicate_succ]
      | true => simp [isAllTrue, List.replicate_succ, ih]

/-! ### 3.1: `≤_m^p ⊊ ≤_c^p` inside `E` (`diagConjA`, `diagConjB`) -/

/-- Stage-`k` constructor for `diagConjB` separating `≤_c^p` from `≤_m^p` inside `E`. -/
def diagConjStage (code u bud tbl : Word) : Word :=
  if wordToBool u then
    let u0 := false :: evalUnary .tail u
    let u1 := true :: evalUnary .tail u
    let sim :=
      match evalProg (tableOracle []) (decodeProg code) [u] bud.length with
      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
      | none => [false]
    if wordToBool (fstWord sim) then
      let y := fstWord (sndWord sim)
      if wordToBool [y == u0] then encodeWordList [u0]
      else if wordToBool [y == u1] then encodeWordList [u1]
      else if tableOracle tbl y then []
      else encodeWordList [u0, u1]
    else []
  else []

private theorem diagConjStage_len_and_mem (code u bud tbl : Word) :
    (diagConjStage code u bud tbl).length ≤ 6 * u.length + 10 ∧
      ∀ w ∈ decodeWordList (diagConjStage code u bud tbl), w.length = u.length := by
  unfold diagConjStage
  cases u with
  | nil => simp [wordToBool]
  | cons b us =>
      cases b with
      | false => simp [wordToBool]
      | true =>
          dsimp only
          rw [show wordToBool (true :: us) = true from rfl]
          simp only [↓reduceIte]
          split_ifs
          · constructor
            · simp only [evalUnary, encodeWordList, List.length_cons, List.length_nil,
                pairWord_length]; omega
            · intro w hw; simp [evalUnary, decodeWordList_encodeWordList] at hw; subst hw; simp
          · constructor
            · simp only [evalUnary, encodeWordList, List.length_cons, List.length_nil,
                pairWord_length]; omega
            · intro w hw; simp [evalUnary, decodeWordList_encodeWordList] at hw; subst hw; simp
          · simp
          · constructor
            · simp only [evalUnary, encodeWordList, List.length_cons, List.length_nil,
                pairWord_length]; omega
            · intro w hw; simp [evalUnary, decodeWordList_encodeWordList] at hw
              rcases hw with rfl | rfl <;> simp
          · simp

private theorem diagConjStage_polyFn :
    PolyFn (fun z =>
      diagConjStage (fstWord z) (fstWord (sndWord z))
        (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))) := by
  let gC := fun z => fstWord z
  let gU := fun z => fstWord (sndWord z)
  let gB := fun z => fstWord (sndWord (sndWord z))
  let gT := fun z => sndWord (sndWord (sndWord z))
  have hC : PolyFn gC := polyFn_fst polyFn_id
  have hU : PolyFn gU := polyFn_fst (polyFn_snd polyFn_id)
  have hB : PolyFn gB := polyFn_fst (polyFn_snd (polyFn_snd polyFn_id))
  have hT : PolyFn gT := polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))
  have hU0 : PolyFn (fun z => false :: evalUnary .tail (gU z)) := polyFn_consFalse (polyFn_tail hU)
  have hU1 : PolyFn (fun z => true :: evalUnary .tail (gU z)) := polyFn_consTrue (polyFn_tail hU)
  have hSim := polyFn_simProg hC hU (polyFn_const []) hB
  have hY := polyFn_fst (polyFn_snd hSim)
  have hE0 : PolyFn (fun z => encodeWordList [false :: evalUnary .tail (gU z)]) :=
    polyFn_of_eq (polyFn_consTrue (polyFn_pair hU0 (polyFn_const []))) (fun _ => rfl)
  have hE1 : PolyFn (fun z => encodeWordList [true :: evalUnary .tail (gU z)]) :=
    polyFn_of_eq (polyFn_consTrue (polyFn_pair hU1 (polyFn_const []))) (fun _ => rfl)
  have hE01 : PolyFn (fun z => encodeWordList
      [false :: evalUnary .tail (gU z), true :: evalUnary .tail (gU z)]) :=
    polyFn_of_eq (polyFn_consTrue (polyFn_pair hU0 hE1)) (fun _ => rfl)
  exact polyFn_of_eq
    (polyFn_ite hU
      (polyFn_ite (polyFn_fst hSim)
        (polyFn_ite (polyFn_eqWord hY hU0) hE0
          (polyFn_ite (polyFn_eqWord hY hU1) hE1
            (polyFn_ite (polyFn_tableMem hT hY) (polyFn_const []) hE01)))
        (polyFn_const []))
      (polyFn_const []))
    (fun z => by
      dsimp only [diagConjStage, gC, gU, gB, gT]
      simp only [wordToBool_singleton]; rfl)

/-- `E`-computable oracle separating `≤_c^p` from `≤_m^p`. -/
def diagConjB : Lang := towerLang diagConjStage

/-- `E`-computable language conjunctive-reducible to `diagConjB` (`diagConjA ≤_c^p diagConjB`)
yet not many-one reducible (`diagConjA ≰_m^p diagConjB`). -/
def diagConjA (x : Word) : Bool :=
  isAllTrue x && decide (4 ≤ x.length) &&
    diagConjB (false :: evalUnary .tail x) && diagConjB (true :: evalUnary .tail x)

/-- `diagConjB ∈ InE`. -/
theorem diagConjB_inE : InE diagConjB :=
  towerLang_inE diagConjStage diagConjStage_polyFn
    fun c u b t => (diagConjStage_len_and_mem c u b t).1

/-- `diagConjA ∈ InE`. -/
theorem diagConjA_inE : InE diagConjA := by
  have hSt := expFn_pair_id (expFn_towerStageAt diagConjStage diagConjStage_polyFn
    fun c u b t => (diagConjStage_len_and_mem c u b t).1)
  have hPost : PolyFn (fun p =>
      let x := fstWord p
      let st := sndWord p
      let u0 := false :: evalUnary .tail x
      let u1 := true :: evalUnary .tail x
      let ge4 := [x.take 4 == [true, true, true, true]]
      [isAllTrue x && wordToBool ge4 && tableOracle st u0 && tableOracle st u1]) := by
    let gX := fun p => fstWord p
    let gS := fun p => sndWord p
    have hX : PolyFn gX := polyFn_fst polyFn_id
    have hS : PolyFn gS := polyFn_snd polyFn_id
    have hU0 := polyFn_consFalse (polyFn_tail hX)
    have hU1 := polyFn_consTrue (polyFn_tail hX)
    have hGe4 := polyFn_eqWord (polyFn_takeLen (polyFn_const [true, true, true, true]) hX)
      (polyFn_const [true, true, true, true])
    exact polyFn_of_eq
      (polyFn_andBit (polyFn_andBit (polyFn_andBit (polyFn_isAllTrue hX) hGe4)
        (polyFn_tableMem hS hU0)) (polyFn_tableMem hS hU1))
      (fun p => by dsimp only [gX, gS]; simp only [wordToBool_singleton, List.length_cons,
        List.length_nil])
  refine expFn_inE (expFn_comp_polyFn hPost hSt) fun x => ?_
  simp only [wordToBool_singleton, fstWord_pairWord, sndWord_pairWord, diagConjA]
  cases hx : isAllTrue x with
  | false => simp
  | true =>
      have hrep : x = List.replicate x.length true := isAllTrue_iff_eq_replicate.mp hx
      by_cases h4 : 4 ≤ x.length
      · have htk : x.take 4 = [true, true, true, true] := by
          rw [hrep, List.take_replicate, Nat.min_eq_left h4]; rfl
        have hlen0 : (false :: evalUnary .tail x).length = x.length := by
          cases x with
          | nil => simp at h4
          | cons _ _ => simp [evalUnary]
        have hlen1 : (true :: evalUnary .tail x).length = x.length := by
          cases x with
          | nil => simp at h4
          | cons _ _ => simp [evalUnary]
        have hst0 : towerStageAt diagConjStage (false :: evalUnary .tail x) =
            towerStageAt diagConjStage x := by unfold towerStageAt; rw [hlen0]
        have hst1 : towerStageAt diagConjStage (true :: evalUnary .tail x) =
            towerStageAt diagConjStage x := by unfold towerStageAt; rw [hlen1]
        simp [htk, h4, diagConjB, towerLang, hst0, hst1]
      · have hne : x.take 4 ≠ [true, true, true, true] := fun h => by
          have := congrArg List.length h; simp at this; omega
        simp [h4, hne]

/-- `diagConjA ≤_c^p diagConjB`. -/
theorem diagConjA_conjRed_diagConjB : PolyConjRed diagConjA diagConjB := by
  let Q : Word → Word := fun x =>
    if wordToBool [isAllTrue x && wordToBool [x.take 4 == [true, true, true, true]]] then
      encodeWordList [false :: evalUnary .tail x, true :: evalUnary .tail x]
    else encodeWordList [[]]
  have hQ : PolyFn Q := by
    have hU0 := polyFn_consFalse (polyFn_tail polyFn_id)
    have hU1 := polyFn_consTrue (polyFn_tail polyFn_id)
    have hGe4 := polyFn_eqWord (polyFn_takeLen (polyFn_const [true, true, true, true]) polyFn_id)
      (polyFn_const [true, true, true, true])
    have hCond := polyFn_andBit (polyFn_isAllTrue polyFn_id) hGe4
    have hList : PolyFn (fun x =>
        encodeWordList [false :: evalUnary .tail x, true :: evalUnary .tail x]) :=
      polyFn_of_eq (polyFn_consTrue (polyFn_pair hU0
        (polyFn_consTrue (polyFn_pair hU1 (polyFn_const []))))) (fun _ => rfl)
    exact polyFn_of_eq (polyFn_ite hCond hList (polyFn_const (encodeWordList [[]])))
      (fun _ => by simp [Q, wordToBool_singleton])
  have hNil : diagConjB [] = false :=
    towerLang_non_tower diagConjStage fun k hk => by have := tower_ge_four k; simp at hk; omega
  refine ⟨Q, hQ, fun x => ?_⟩
  cases hx : isAllTrue x with
  | false => simp [Q, diagConjA, hx, decodeWordList_encodeWordList, hNil]
  | true =>
      have hrep : x = List.replicate x.length true := isAllTrue_iff_eq_replicate.mp hx
      by_cases h4 : 4 ≤ x.length
      · have htk : x.take 4 = [true, true, true, true] := by
          rw [hrep, List.take_replicate, Nat.min_eq_left h4]; rfl
        simp [Q, diagConjA, hx, h4, htk, decodeWordList_encodeWordList]
      · have hne : x.take 4 ≠ [true, true, true, true] := fun h => by
          have := congrArg List.length h; simp at this; omega
        simp [Q, diagConjA, hx, h4, hne, decodeWordList_encodeWordList, hNil]

/-- `diagConjA ≰_m^p diagConjB`. -/
theorem diagConjA_not_manyOneRed_diagConjB : ¬ PolyManyOneRed diagConjA diagConjB := by
  rintro ⟨f, ⟨p, c, hof, hcl, hev⟩, hEq⟩
  obtain ⟨k, hcode, hbd⟩ := exists_tower_stage_for (encodeProg p) c
  let u := List.replicate (tower k) true
  have h4 : 4 ≤ tower k := tower_ge_four k
  have htk_pow : polyBound c u.length ≤ 2 ^ tower k := by
    simp only [u, List.length_replicate]
    exact hbd.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨s, hs⟩ := hev u
  have hs_full := evalProg_fuel_mono htk_pow hs
  have hylen : (f u).length < tower (k + 1) := by
    have hl := evalProg_length_le hs_full
    have hst := evalProg_steps_le hs_full
    simp only [envMaxLen, Nat.max_zero, u, List.length_replicate] at hl hst ⊢
    have := two_pow_tower_lt_succ k; omega
  have hu0_len : (false :: evalUnary .tail u).length = tower k := by
    have : ∃ m, tower k = m + 1 := ⟨tower k - 1, by omega⟩
    rcases this with ⟨m, hm⟩; simp [u, hm, List.replicate_succ, evalUnary]
  have hu1_len : (true :: evalUnary .tail u).length = tower k := by
    have : ∃ m, tower k = m + 1 := ⟨tower k - 1, by omega⟩
    rcases this with ⟨m, hm⟩; simp [u, hm, List.replicate_succ, evalUnary]
  have hA_eq := hEq u
  have hAt0 := towerLang_at_stage diagConjStage hu0_len
  have hAt1 := towerLang_at_stage diagConjStage hu1_len
  have hA_def : diagConjA u = (diagConjB (false :: evalUnary .tail u) &&
      diagConjB (true :: evalUnary .tail u)) := by
    simp [diagConjA, u, h4]
  have hstage : diagConjStage (fstWord (natToWord k)) (List.replicate (tower k) true)
      (List.replicate (2 ^ tower k) true) (towerTable diagConjStage k) =
      let u0 := false :: evalUnary .tail u
      let u1 := true :: evalUnary .tail u
      if wordToBool [f u == u0] then encodeWordList [u0]
      else if wordToBool [f u == u1] then encodeWordList [u1]
      else if tableOracle (towerTable diagConjStage k) (f u) then []
      else encodeWordList [u0, u1] := by
    have hu_t : wordToBool u = true := by
      have : ∃ m, tower k = m + 1 := ⟨tower k - 1, by omega⟩
      rcases this with ⟨m, hm⟩; simp [u, hm, List.replicate_succ, wordToBool]
    simp only [diagConjStage, show List.replicate (tower k) true = u from rfl, hu_t, ↓reduceIte,
      hcode, decodeProg_encodeProg, tableOracle_nil, List.length_replicate, hs_full,
      fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
    rfl
  have hLen := fun c u b t => (diagConjStage_len_and_mem c u b t).2
  by_cases h0 : f u = false :: evalUnary .tail u
  · have hS : diagConjStage (fstWord (natToWord k)) (List.replicate (tower k) true)
        (List.replicate (2 ^ tower k) true) (towerTable diagConjStage k) =
        encodeWordList [false :: evalUnary .tail u] := by
      rw [hstage]; simp [h0]
    have hB0 : diagConjB (false :: evalUnary .tail u) = true := by
      rw [diagConjB, hAt0, hS, tableOracle_encodeWordList_iff]; simp
    have hB1 : diagConjB (true :: evalUnary .tail u) = false := by
      rw [diagConjB, hAt1, hS]
      apply Bool.eq_false_iff.mpr; intro h
      rw [tableOracle_encodeWordList_iff] at h; simp at h
    rw [hA_def, h0, hB0, hB1] at hA_eq; cases hA_eq
  · by_cases h1 : f u = true :: evalUnary .tail u
    · have hS : diagConjStage (fstWord (natToWord k)) (List.replicate (tower k) true)
          (List.replicate (2 ^ tower k) true) (towerTable diagConjStage k) =
          encodeWordList [true :: evalUnary .tail u] := by
        rw [hstage]; simp [h1]
      have hB1 : diagConjB (true :: evalUnary .tail u) = true := by
        rw [diagConjB, hAt1, hS, tableOracle_encodeWordList_iff]; simp
      have hB0 : diagConjB (false :: evalUnary .tail u) = false := by
        rw [diagConjB, hAt0, hS]
        apply Bool.eq_false_iff.mpr; intro h
        rw [tableOracle_encodeWordList_iff] at h; simp at h
      rw [hA_def, h1, hB0, hB1] at hA_eq; cases hA_eq
    · cases htbl : tableOracle (towerTable diagConjStage k) (f u) with
      | true =>
          have hS : diagConjStage (fstWord (natToWord k)) (List.replicate (tower k) true)
              (List.replicate (2 ^ tower k) true) (towerTable diagConjStage k) = [] := by
            rw [hstage]; simp [h0, h1, htbl]
          have hBfu : diagConjB (f u) = true :=
            towerTable_oracleLe_towerLang diagConjStage hLen k (f u) htbl
          have hB0 : diagConjB (false :: evalUnary .tail u) = false := by
            rw [diagConjB, hAt0, hS, tableOracle_nil]; rfl
          rw [hA_def, hBfu, hB0] at hA_eq; cases hA_eq
      | false =>
          have hS : diagConjStage (fstWord (natToWord k)) (List.replicate (tower k) true)
              (List.replicate (2 ^ tower k) true) (towerTable diagConjStage k) =
              encodeWordList [false :: evalUnary .tail u, true :: evalUnary .tail u] := by
            rw [hstage]; simp [h0, h1, htbl]
          have hBfu : diagConjB (f u) = false := by
            by_cases hlt : (f u).length < tower k
            · rw [diagConjB, towerLang_eq_towerTable_of_lt diagConjStage hLen hlt, htbl]
            · by_cases heqL : (f u).length = tower k
              · rw [diagConjB, towerLang_at_stage diagConjStage heqL, hS]
                apply Bool.eq_false_iff.mpr; intro h
                rw [tableOracle_encodeWordList_iff] at h; simp [h0, h1] at h
              · have hneAll : ∀ j, tower j ≠ (f u).length := fun j hj => by
                  by_cases hjk : j < k
                  · have := tower_strictMono hjk; omega
                  · by_cases hjk' : j = k
                    · subst hjk'; exact heqL hj.symm
                    · have := tower_strictMono.monotone (show k + 1 ≤ j by omega); omega
                exact towerLang_non_tower diagConjStage hneAll
          rw [hA_def, hBfu] at hA_eq
          have hB0 : diagConjB (false :: evalUnary .tail u) = true := by
            rw [diagConjB, hAt0, hS, tableOracle_encodeWordList_iff]; simp
          have hB1 : diagConjB (true :: evalUnary .tail u) = true := by
            rw [diagConjB, hAt1, hS, tableOracle_encodeWordList_iff]; simp
          rw [hB0, hB1] at hA_eq; cases hA_eq

/-! ### 3.2: `≤_c^p ⊊ ≤_{pos}^p` inside `E` (`diagDisjA`, `diagDisjB`) -/

/-- Helper checking whether every query in `decodeWordList qenc` belongs to `tableOracle tbl`. -/
def allInTable (tbl qenc : Word) : Word :=
  wordListFold (fun t q acc => [wordToBool acc && tableOracle t q]) tbl (decodeWordList qenc) [true]

/-- Specification of `allInTable`: `wordToBool (allInTable tbl qenc) = (decodeWordList qenc).all (tableOracle tbl)`. -/
theorem allInTable_eq (tbl qenc : Word) :
    wordToBool (allInTable tbl qenc) = (decodeWordList qenc).all (tableOracle tbl) := by
  have haux : ∀ (qs : List Word) (b : Bool),
      wordToBool (wordListFold (fun t q acc => [wordToBool acc && tableOracle t q]) tbl qs [b]) =
        (b && qs.all (tableOracle tbl)) := by
    intro qs; induction qs with
    | nil => intro b; simp [wordListFold]
    | cons q qs ih =>
        intro b; simp only [wordListFold, wordToBool_singleton, ih, List.all_cons, Bool.and_assoc]
  simpa [allInTable] using haux (decodeWordList qenc) true

/-- `allInTable` preserves `PolyFn`. -/
theorem polyFn_allInTable {u v : Word → Word} (hu : PolyFn u) (hv : PolyFn v) :
    PolyFn (fun x => allInTable (u x) (v x)) := by
  have hStep : PolyFn (fun z =>
      [wordToBool (sndWord (sndWord z)) && tableOracle (u (fstWord z)) (fstWord (sndWord z))]) :=
    polyFn_andBit (polyFn_snd (polyFn_snd polyFn_id))
      (polyFn_tableMem (polyFn_comp hu (polyFn_fst polyFn_id)) (polyFn_fst (polyFn_snd polyFn_id)))
  have hLen : ∀ (x : Word) (qs : List Word) (b : Bool),
      (wordListFold (fun x q acc => [wordToBool acc && tableOracle (u x) q]) x qs [b]).length = 1 := by
    intro x qs; induction qs with
    | nil => intro _; rfl
    | cons q qs ih => intro b; simp only [wordListFold]; exact ih _
  have hF := polyFn_wordListFold (cAcc := 1) hv (polyFn_const [true]) hStep
    fun x pref _ => by rw [hLen]; exact const_le_polyBound 1 x.length
  exact polyFn_of_eq hF fun x => by
    unfold allInTable
    generalize ([true] : Word) = acc; generalize decodeWordList (v x) = qs
    induction qs generalizing acc with
    | nil => rfl
    | cons q qs ih => simp only [wordListFold]; exact ih _

/-- Stage-`k` constructor for `diagDisjB` separating `≤_d^p ⊆ ≤_{pos}^p` from `≤_c^p` inside `E`. -/
def diagDisjStage (code u bud tbl : Word) : Word :=
  if wordToBool u then
    let u0 := false :: evalUnary .tail u
    let u1 := true :: evalUnary .tail u
    let sim :=
      match evalProg (tableOracle []) (decodeProg code) [u] bud.length with
      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
      | none => [false]
    if wordToBool (fstWord sim) then
      let qenc := fstWord (sndWord sim)
      if tableOracle qenc u0 then encodeWordList [u1]
      else if tableOracle qenc u1 then encodeWordList [u0]
      else if wordToBool (allInTable tbl qenc) then []
      else encodeWordList [u0]
    else []
  else []

private theorem diagDisjStage_len_and_mem (code u bud tbl : Word) :
    (diagDisjStage code u bud tbl).length ≤ 6 * u.length + 10 ∧
      ∀ w ∈ decodeWordList (diagDisjStage code u bud tbl), w.length = u.length := by
  unfold diagDisjStage
  cases u with
  | nil => simp [wordToBool]
  | cons b us =>
      cases b with
      | false => simp [wordToBool]
      | true =>
          dsimp only
          rw [show wordToBool (true :: us) = true from rfl]
          simp only [↓reduceIte]
          split_ifs
          · constructor
            · simp only [evalUnary, encodeWordList, List.length_cons, List.length_nil,
                pairWord_length]; omega
            · intro w hw; simp [evalUnary, decodeWordList_encodeWordList] at hw; subst hw; simp
          · constructor
            · simp only [evalUnary, encodeWordList, List.length_cons, List.length_nil,
                pairWord_length]; omega
            · intro w hw; simp [evalUnary, decodeWordList_encodeWordList] at hw; subst hw; simp
          · simp
          · constructor
            · simp only [evalUnary, encodeWordList, List.length_cons, List.length_nil,
                pairWord_length]; omega
            · intro w hw; simp [evalUnary, decodeWordList_encodeWordList] at hw; subst hw; simp
          · simp

private theorem diagDisjStage_polyFn :
    PolyFn (fun z =>
      diagDisjStage (fstWord z) (fstWord (sndWord z))
        (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))) := by
  let gC := fun z => fstWord z
  let gU := fun z => fstWord (sndWord z)
  let gB := fun z => fstWord (sndWord (sndWord z))
  let gT := fun z => sndWord (sndWord (sndWord z))
  have hC : PolyFn gC := polyFn_fst polyFn_id
  have hU : PolyFn gU := polyFn_fst (polyFn_snd polyFn_id)
  have hB : PolyFn gB := polyFn_fst (polyFn_snd (polyFn_snd polyFn_id))
  have hT : PolyFn gT := polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))
  have hU0 := polyFn_consFalse (polyFn_tail hU)
  have hU1 := polyFn_consTrue (polyFn_tail hU)
  have hSim := polyFn_simProg hC hU (polyFn_const []) hB
  have hQ := polyFn_fst (polyFn_snd hSim)
  have hE0 : PolyFn (fun z => encodeWordList [false :: evalUnary .tail (gU z)]) :=
    polyFn_of_eq (polyFn_consTrue (polyFn_pair hU0 (polyFn_const []))) (fun _ => rfl)
  have hE1 : PolyFn (fun z => encodeWordList [true :: evalUnary .tail (gU z)]) :=
    polyFn_of_eq (polyFn_consTrue (polyFn_pair hU1 (polyFn_const []))) (fun _ => rfl)
  exact polyFn_of_eq
    (polyFn_ite hU
      (polyFn_ite (polyFn_fst hSim)
        (polyFn_ite (polyFn_tableMem hQ hU0) hE1
          (polyFn_ite (polyFn_tableMem hQ hU1) hE0
            (polyFn_ite (polyFn_allInTable hT hQ) (polyFn_const []) hE0)))
        (polyFn_const []))
      (polyFn_const []))
    (fun z => by
      dsimp only [diagDisjStage, gC, gU, gB, gT]
      simp only [wordToBool_singleton]; rfl)

/-- `E`-computable oracle separating `≤_d^p` / `≤_{pos}^p` from `≤_c^p`. -/
def diagDisjB : Lang := towerLang diagDisjStage

/-- `E`-computable language disjunctive-reducible to `diagDisjB` (`diagDisjA ≤_d^p diagDisjB`)
yet not conjunctive-reducible (`diagDisjA ≰_c^p diagDisjB`). -/
def diagDisjA (x : Word) : Bool :=
  isAllTrue x && decide (4 ≤ x.length) &&
    (diagDisjB (false :: evalUnary .tail x) || diagDisjB (true :: evalUnary .tail x))

/-- `diagDisjB ∈ InE`. -/
theorem diagDisjB_inE : InE diagDisjB :=
  towerLang_inE diagDisjStage diagDisjStage_polyFn
    fun c u b t => (diagDisjStage_len_and_mem c u b t).1

/-- `diagDisjA ∈ InE`. -/
theorem diagDisjA_inE : InE diagDisjA := by
  have hSt := expFn_pair_id (expFn_towerStageAt diagDisjStage diagDisjStage_polyFn
    fun c u b t => (diagDisjStage_len_and_mem c u b t).1)
  have hPost : PolyFn (fun p =>
      let x := fstWord p
      let st := sndWord p
      let u0 := false :: evalUnary .tail x
      let u1 := true :: evalUnary .tail x
      let ge4 := [x.take 4 == [true, true, true, true]]
      [isAllTrue x && wordToBool ge4 && (tableOracle st u0 || tableOracle st u1)]) := by
    let gX := fun p => fstWord p
    let gS := fun p => sndWord p
    have hX : PolyFn gX := polyFn_fst polyFn_id
    have hS : PolyFn gS := polyFn_snd polyFn_id
    have hU0 := polyFn_consFalse (polyFn_tail hX)
    have hU1 := polyFn_consTrue (polyFn_tail hX)
    have hGe4 := polyFn_eqWord (polyFn_takeLen (polyFn_const [true, true, true, true]) hX)
      (polyFn_const [true, true, true, true])
    exact polyFn_of_eq
      (polyFn_andBit (polyFn_andBit (polyFn_isAllTrue hX) hGe4)
        (polyFn_orBit (polyFn_tableMem hS hU0) (polyFn_tableMem hS hU1)))
      (fun p => by dsimp only [gX, gS]; simp only [wordToBool_singleton, List.length_cons,
        List.length_nil])
  refine expFn_inE (expFn_comp_polyFn hPost hSt) fun x => ?_
  simp only [wordToBool_singleton, fstWord_pairWord, sndWord_pairWord, diagDisjA]
  cases hx : isAllTrue x with
  | false => simp
  | true =>
      have hrep : x = List.replicate x.length true := isAllTrue_iff_eq_replicate.mp hx
      by_cases h4 : 4 ≤ x.length
      · have htk : x.take 4 = [true, true, true, true] := by
          rw [hrep, List.take_replicate, Nat.min_eq_left h4]; rfl
        have hlen0 : (false :: evalUnary .tail x).length = x.length := by
          cases x with | nil => simp at h4 | cons _ _ => simp [evalUnary]
        have hlen1 : (true :: evalUnary .tail x).length = x.length := by
          cases x with | nil => simp at h4 | cons _ _ => simp [evalUnary]
        have hst0 : towerStageAt diagDisjStage (false :: evalUnary .tail x) =
            towerStageAt diagDisjStage x := by unfold towerStageAt; rw [hlen0]
        have hst1 : towerStageAt diagDisjStage (true :: evalUnary .tail x) =
            towerStageAt diagDisjStage x := by unfold towerStageAt; rw [hlen1]
        simp [htk, h4, diagDisjB, towerLang, hst0, hst1]
      · have hne : x.take 4 ≠ [true, true, true, true] := fun h => by
          have := congrArg List.length h; simp at this; omega
        simp [h4, hne]

/-- `diagDisjA ≤_d^p diagDisjB` (hence `diagDisjA ≤_{pos}^p diagDisjB`). -/
theorem diagDisjA_disjRed_diagDisjB : PolyDisjRed diagDisjA diagDisjB := by
  let Q : Word → Word := fun x =>
    if wordToBool [isAllTrue x && wordToBool [x.take 4 == [true, true, true, true]]] then
      encodeWordList [false :: evalUnary .tail x, true :: evalUnary .tail x]
    else []
  have hQ : PolyFn Q := by
    have hU0 := polyFn_consFalse (polyFn_tail polyFn_id)
    have hU1 := polyFn_consTrue (polyFn_tail polyFn_id)
    have hGe4 := polyFn_eqWord (polyFn_takeLen (polyFn_const [true, true, true, true]) polyFn_id)
      (polyFn_const [true, true, true, true])
    have hCond := polyFn_andBit (polyFn_isAllTrue polyFn_id) hGe4
    have hList : PolyFn (fun x =>
        encodeWordList [false :: evalUnary .tail x, true :: evalUnary .tail x]) :=
      polyFn_of_eq (polyFn_consTrue (polyFn_pair hU0
        (polyFn_consTrue (polyFn_pair hU1 (polyFn_const []))))) (fun _ => rfl)
    exact polyFn_of_eq (polyFn_ite hCond hList (polyFn_const []))
      (fun _ => by simp [Q, wordToBool_singleton])
  refine ⟨Q, hQ, fun x => ?_⟩
  cases hx : isAllTrue x with
  | false => simp [Q, diagDisjA, hx]
  | true =>
      have hrep : x = List.replicate x.length true := isAllTrue_iff_eq_replicate.mp hx
      by_cases h4 : 4 ≤ x.length
      · have htk : x.take 4 = [true, true, true, true] := by
          rw [hrep, List.take_replicate, Nat.min_eq_left h4]; rfl
        simp [Q, diagDisjA, hx, h4, htk, decodeWordList_encodeWordList]
      · have hne : x.take 4 ≠ [true, true, true, true] := fun h => by
          have := congrArg List.length h; simp at this; omega
        simp [Q, diagDisjA, hx, h4, hne]

/-- `diagDisjA ≤_{pos}^p diagDisjB`. -/
theorem diagDisjA_posRed_diagDisjB : PolyPosRed diagDisjA diagDisjB :=
  polyDisjRed_imp_pos diagDisjA_disjRed_diagDisjB

/-- `diagDisjA ≰_c^p diagDisjB`. -/
theorem diagDisjA_not_conjRed_diagDisjB : ¬ PolyConjRed diagDisjA diagDisjB := by
  rintro ⟨Q, ⟨p, c, hof, hcl, hev⟩, hSpec⟩
  obtain ⟨k, hcode, hbd⟩ := exists_tower_stage_for (encodeProg p) c
  let u := List.replicate (tower k) true
  have h4 : 4 ≤ tower k := tower_ge_four k
  have htk_pow : polyBound c u.length ≤ 2 ^ tower k := by
    simp only [u, List.length_replicate]
    exact hbd.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨s, hs⟩ := hev u
  have hs_full := evalProg_fuel_mono htk_pow hs
  have hqenc_lt : (Q u).length < tower (k + 1) := by
    have hl := evalProg_length_le hs_full; have hst := evalProg_steps_le hs_full
    simp only [envMaxLen, Nat.max_zero, u, List.length_replicate] at hl hst ⊢
    have := two_pow_tower_lt_succ k; omega
  have hu0_len : (false :: evalUnary .tail u).length = tower k := by
    have : ∃ m, tower k = m + 1 := ⟨tower k - 1, by omega⟩
    rcases this with ⟨m, hm⟩; simp [u, hm, List.replicate_succ, evalUnary]
  have hu1_len : (true :: evalUnary .tail u).length = tower k := by
    have : ∃ m, tower k = m + 1 := ⟨tower k - 1, by omega⟩
    rcases this with ⟨m, hm⟩; simp [u, hm, List.replicate_succ, evalUnary]
  have hAt0 := towerLang_at_stage diagDisjStage hu0_len
  have hAt1 := towerLang_at_stage diagDisjStage hu1_len
  have hA_def : diagDisjA u = (diagDisjB (false :: evalUnary .tail u) ||
      diagDisjB (true :: evalUnary .tail u)) := by
    simp [diagDisjA, u, h4]
  have hstage : diagDisjStage (fstWord (natToWord k)) (List.replicate (tower k) true)
      (List.replicate (2 ^ tower k) true) (towerTable diagDisjStage k) =
      let u0 := false :: evalUnary .tail u
      let u1 := true :: evalUnary .tail u
      if tableOracle (Q u) u0 then encodeWordList [u1]
      else if tableOracle (Q u) u1 then encodeWordList [u0]
      else if wordToBool (allInTable (towerTable diagDisjStage k) (Q u)) then []
      else encodeWordList [u0] := by
    have hu_t : wordToBool u = true := by
      have : ∃ m, tower k = m + 1 := ⟨tower k - 1, by omega⟩
      rcases this with ⟨m, hm⟩; simp [u, hm, List.replicate_succ, wordToBool]
    simp only [diagDisjStage, show List.replicate (tower k) true = u from rfl, hu_t, ↓reduceIte,
      hcode, decodeProg_encodeProg, tableOracle_nil, List.length_replicate, hs_full,
      fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
  have hLen := fun c u b t => (diagDisjStage_len_and_mem c u b t).2
  have hEqU := hSpec u
  rw [hA_def] at hEqU
  cases hq0 : tableOracle (Q u) (false :: evalUnary .tail u) with
  | true =>
      have hS : diagDisjStage (fstWord (natToWord k)) (List.replicate (tower k) true)
          (List.replicate (2 ^ tower k) true) (towerTable diagDisjStage k) =
          encodeWordList [true :: evalUnary .tail u] := by
        rw [hstage]; simp [hq0]
      have hB1 : diagDisjB (true :: evalUnary .tail u) = true := by
        rw [diagDisjB, hAt1, hS, tableOracle_encodeWordList_iff]; simp
      have hB0 : diagDisjB (false :: evalUnary .tail u) = false := by
        rw [diagDisjB, hAt0, hS]; apply Bool.eq_false_iff.mpr; intro h
        rw [tableOracle_encodeWordList_iff] at h; simp at h
      have hall := hEqU.mp (by simp [hB1])
      have hmem0 := (tableOracle_iff_mem_decode (Q u) _).mp hq0
      have := hall _ hmem0; rw [hB0] at this; cases this
  | false =>
      cases hq1 : tableOracle (Q u) (true :: evalUnary .tail u) with
      | true =>
          have hS : diagDisjStage (fstWord (natToWord k)) (List.replicate (tower k) true)
              (List.replicate (2 ^ tower k) true) (towerTable diagDisjStage k) =
              encodeWordList [false :: evalUnary .tail u] := by
            rw [hstage]; simp [hq0, hq1]
          have hB0 : diagDisjB (false :: evalUnary .tail u) = true := by
            rw [diagDisjB, hAt0, hS, tableOracle_encodeWordList_iff]; simp
          have hB1 : diagDisjB (true :: evalUnary .tail u) = false := by
            rw [diagDisjB, hAt1, hS]; apply Bool.eq_false_iff.mpr; intro h
            rw [tableOracle_encodeWordList_iff] at h; simp at h
          have hall := hEqU.mp (by simp [hB0])
          have hmem1 := (tableOracle_iff_mem_decode (Q u) _).mp hq1
          have := hall _ hmem1; rw [hB1] at this; cases this
      | false =>
          cases hallT : wordToBool (allInTable (towerTable diagDisjStage k) (Q u)) with
          | true =>
              have hS : diagDisjStage (fstWord (natToWord k)) (List.replicate (tower k) true)
                  (List.replicate (2 ^ tower k) true) (towerTable diagDisjStage k) = [] := by
                rw [hstage]; simp [hq0, hq1, hallT]
              rw [allInTable_eq, List.all_eq_true] at hallT
              have hallB : ∀ q ∈ decodeWordList (Q u), diagDisjB q = true := fun q hq =>
                towerTable_oracleLe_towerLang diagDisjStage hLen k q (hallT q hq)
              have hdisj := hEqU.mpr hallB
              have hB0 : diagDisjB (false :: evalUnary .tail u) = false := by
                rw [diagDisjB, hAt0, hS, tableOracle_nil]; rfl
              have hB1 : diagDisjB (true :: evalUnary .tail u) = false := by
                rw [diagDisjB, hAt1, hS, tableOracle_nil]; rfl
              rw [hB0, hB1] at hdisj; cases hdisj
          | false =>
              have hS : diagDisjStage (fstWord (natToWord k)) (List.replicate (tower k) true)
                  (List.replicate (2 ^ tower k) true) (towerTable diagDisjStage k) =
                  encodeWordList [false :: evalUnary .tail u] := by
                rw [hstage]; simp [hq0, hq1, hallT]
              have hB0 : diagDisjB (false :: evalUnary .tail u) = true := by
                rw [diagDisjB, hAt0, hS, tableOracle_encodeWordList_iff]; simp
              have hallB := hEqU.mp (by simp [hB0])
              rw [allInTable_eq] at hallT
              have hnotAll : ¬ ∀ q ∈ decodeWordList (Q u),
                  tableOracle (towerTable diagDisjStage k) q = true := by
                intro h; have := List.all_eq_true.mpr h; rw [this] at hallT; cases hallT
              have hex : ∃ q ∈ decodeWordList (Q u),
                  tableOracle (towerTable diagDisjStage k) q = false := by
                by_contra hnone; push Not at hnone
                apply hnotAll; intro q hq
                cases ht : tableOracle (towerTable diagDisjStage k) q with
                | true => rfl
                | false => exact absurd ht (hnone q hq)
              rcases hex with ⟨q, hq, hqF⟩
              have hq_ne0 : q ≠ false :: evalUnary .tail u := fun heq => by
                subst heq; have := (tableOracle_iff_mem_decode (Q u) _).mpr hq
                rw [hq0] at this; cases this
              have hq_lt : q.length < tower (k + 1) :=
                (mem_decodeWordList_length_le (Q u) q hq).trans_lt hqenc_lt
              have hBqF : diagDisjB q = false := by
                by_cases hlt : q.length < tower k
                · rw [diagDisjB, towerLang_eq_towerTable_of_lt diagDisjStage hLen hlt, hqF]
                · by_cases heqL : q.length = tower k
                  · rw [diagDisjB, towerLang_at_stage diagDisjStage heqL, hS]
                    apply Bool.eq_false_iff.mpr; intro h
                    rw [tableOracle_encodeWordList_iff] at h; simp [hq_ne0] at h
                  · have hneAll : ∀ j, tower j ≠ q.length := fun j hj => by
                      by_cases hjk : j < k
                      · have := tower_strictMono hjk; omega
                      · by_cases hjk' : j = k
                        · subst hjk'; exact heqL hj.symm
                        · have := tower_strictMono.monotone (show k + 1 ≤ j by omega); omega
                    exact towerLang_non_tower diagDisjStage hneAll
              have := hallB q hq; rw [hBqF] at this; cases this

/-! ### 3.3: `≤_{pos}^p ⊊ ≤_e^p` & `≤_e^p ⊈ ≤_T^p` inside `E` (`diagExistA`, `diagExistB`) -/

/-- Build `List.replicate u.length false`. -/
def falseRep (u : Word) : Word :=
  bitFold (fun _ _ acc => false :: acc) u u []

private theorem falseRep_eq (u : Word) : falseRep u = List.replicate u.length false := by
  have haux : ∀ (rem acc : Word),
      bitFold (fun _ _ a => false :: a) u rem acc = List.replicate rem.length false ++ acc := by
    intro rem; induction rem with
    | nil => intro acc; simp [bitFold]
    | cons _ bs ih =>
        intro acc; rw [bitFold, ih]
        rw [show List.replicate bs.length false ++ false :: acc =
          (List.replicate bs.length false ++ [false]) ++ acc by simp [List.append_assoc],
          ← List.replicate_succ']
        simp [List.length_cons]
  simpa [falseRep] using haux u []

private theorem polyFn_falseRep : PolyFn falseRep := by
  have hbd : ∀ (x rem acc : Word), rem.length + acc.length ≤ x.length →
      bitFoldBound (fun _ _ a => false :: a) x (polyBound 1 x.length) rem acc := by
    intro x rem; induction rem with
    | nil =>
        intro acc h; have := le_polyBound 1 x.length
        change acc.length ≤ polyBound 1 x.length; simp at h; omega
    | cons _ bs ih =>
        intro acc h
        have := le_polyBound 1 x.length
        refine ⟨by simp at h; omega, ih (false :: acc) (by simp at h ⊢; omega)⟩
  exact polyFn_bitFold (cAcc := 1) polyFn_id (polyFn_const [])
    (polyFn_consFalse (polyFn_snd (polyFn_snd polyFn_id)))
    fun x => hbd x x [] (by simp)

/-- Delimited fixed-length padding `(w ++ true :: false^{|u|}).take |u|` (injective for `|w| < |u|`). -/
def padDelim (u w : Word) : Word :=
  (w ++ true :: falseRep u).take u.length

private theorem padDelim_length (u w : Word) : (padDelim u w).length = u.length := by
  simp only [padDelim, List.length_take, List.length_append, List.length_cons, falseRep_eq,
    List.length_replicate]
  omega

private theorem padDelim_inj {u w₁ w₂ : Word} (h₁ : w₁.length < u.length)
    (h₂ : w₂.length < u.length) (hEq : padDelim u w₁ = padDelim u w₂) : w₁ = w₂ := by
  have hform : ∀ w : Word, w.length < u.length →
      padDelim u w = w ++ true :: List.replicate (u.length - 1 - w.length) false := fun w hw => by
    unfold padDelim; rw [falseRep_eq]
    have h1 : (w ++ true :: List.replicate u.length false).take u.length =
        w ++ (true :: List.replicate u.length false).take (u.length - w.length) := by
      rw [List.take_append]; simp [List.take_of_length_le (Nat.le_of_lt hw)]
    have h2 : (true :: List.replicate u.length false).take (u.length - w.length) =
        true :: List.replicate (u.length - 1 - w.length) false := by
      have hpos : u.length - w.length = (u.length - 1 - w.length) + 1 := by omega
      rw [hpos, List.take_succ_cons, List.take_replicate]
      congr 2; omega
    rw [h1, h2]
  have hdrop : ∀ (k : Nat) (w : Word),
      (List.replicate k false ++ true :: w).dropWhile (fun b => !b) = true :: w := by
    intro k w; induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]
  rw [hform w₁ h₁, hform w₂ h₂] at hEq
  have hrev := congrArg (fun l => l.reverse.dropWhile (fun b => !b)) hEq
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.singleton_append, hdrop, List.cons.injEq, true_and] at hrev
  exact List.reverse_injective hrev

private theorem wordToNat_ge_two_pow_len : ∀ w : Word, 2 ^ w.length ≤ wordToNat w + 1
  | [] => by simp [wordToNat]
  | false :: bs => by
      have ih := wordToNat_ge_two_pow_len bs
      simp only [wordToNat, List.length_cons, Nat.pow_succ]; omega
  | true :: bs => by
      have ih := wordToNat_ge_two_pow_len bs
      simp only [wordToNat, List.length_cons, Nat.pow_succ]; omega

private theorem nodup_length_le_of_subset {xs qs : List Word} (hnd : xs.Nodup)
    (hsub : ∀ w ∈ xs, w ∈ qs) : xs.length ≤ qs.length := by
  induction xs generalizing qs with
  | nil => simp
  | cons a xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_tl⟩
      have ha_mem : a ∈ qs := hsub a (List.mem_cons_self ..)
      have hsub' : ∀ w ∈ xs, w ∈ qs.erase a := fun w hw =>
        (List.mem_erase_of_ne (fun h => by subst h; exact ha_not hw)).mpr
          (hsub w (List.mem_cons_of_mem _ hw))
      have hlen_er := List.length_erase_of_mem ha_mem
      have hpos : 1 ≤ qs.length := List.length_pos_of_mem ha_mem
      have htl := ih hnd_tl hsub'
      simp only [List.length_cons]; omega

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, hinj => by
      rcases List.nodup_cons.mp hnd with ⟨ha, hndl⟩
      refine List.nodup_cons.mpr ⟨fun hmem => ?_,
        nodup_map_of_inj_on hndl fun x hx y hy hxy =>
          hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy⟩
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      exact ha (hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb ▸ hb)

/-- First unqueried word finder: iterates `succWord` over `fuel` steps looking for
`padDelim u cur ∉ decodeWordList qenc`. -/
def findUnqueried (u qenc fuel : Word) : Word :=
  sndWord (bitFold (fun inp _ st =>
    let u0 := fstWord inp
    let q0 := sndWord inp
    let cur := fstWord st
    let found := wordToBool (fstWord (sndWord st))
    if found then st
    else
      let cand := padDelim u0 cur
      if tableOracle q0 cand then pairWord (succWord cur) (pairWord [false] [])
      else pairWord cur (pairWord [true] cand))
    (pairWord u qenc) fuel (pairWord [] (pairWord [false] [])))

private theorem findUnqueried_spec (u qenc fuel : Word) :
    (wordToBool (fstWord (findUnqueried u qenc fuel)) = true →
      (sndWord (findUnqueried u qenc fuel)).length = u.length ∧
      tableOracle qenc (sndWord (findUnqueried u qenc fuel)) = false) ∧
    (4 ≤ u.length → fuel.length ≤ 2 ^ (u.length - 2) + 1 →
      (decodeWordList qenc).length < fuel.length →
      wordToBool (fstWord (findUnqueried u qenc fuel)) = true) := by
  let inp := pairWord u qenc
  let stepF : Word → Word → Word → Word := fun inp _ st =>
    let u0 := fstWord inp; let q0 := sndWord inp
    let cur := fstWord st; let found := wordToBool (fstWord (sndWord st))
    if found then st
    else
      let cand := padDelim u0 cur
      if tableOracle q0 cand then pairWord (succWord cur) (pairWord [false] [])
      else pairWord cur (pairWord [true] cand)
  have hSuccNat : ∀ j : Nat, succWord (natToWord j) = natToWord (j + 1) := fun j => by
    rw [← natToWord_wordToNat (succWord (natToWord j)), wordToNat_succWord, wordToNat_natToWord]
  have hKeep : ∀ (rem cur chosen : Word),
      bitFold stepF inp rem (pairWord cur (pairWord [true] chosen)) =
        pairWord cur (pairWord [true] chosen) := by
    intro rem; induction rem with
    | nil => intro _ _; rfl
    | cons _ bs ih =>
        intro cur chosen; rw [bitFold]
        simpa [stepF] using ih cur chosen
  have hRun : ∀ (rem : Word) (j : Nat),
      let res := bitFold stepF inp rem (pairWord (natToWord j) (pairWord [false] []))
      (wordToBool (fstWord (sndWord res)) = true →
        (sndWord (sndWord res)).length = u.length ∧
        tableOracle qenc (sndWord (sndWord res)) = false) ∧
      (wordToBool (fstWord (sndWord res)) = false →
        ∀ i < rem.length, tableOracle qenc (padDelim u (natToWord (j + i))) = true) := by
    intro rem; induction rem with
    | nil => intro j; simp [bitFold]
    | cons bit0 bs ih =>
        intro j
        rw [bitFold]
        cases hq : tableOracle qenc (padDelim u (natToWord j)) with
        | false =>
            have hst : stepF inp (bit0 :: bs) (pairWord (natToWord j) (pairWord [false] [])) =
                pairWord (natToWord j) (pairWord [true] (padDelim u (natToWord j))) := by
              simp [stepF, inp, hq]
            rw [hst, hKeep]
            simp only [fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
            exact ⟨fun _ => ⟨padDelim_length u _, hq⟩, fun h => by cases h⟩
        | true =>
            have hst : stepF inp (bit0 :: bs) (pairWord (natToWord j) (pairWord [false] [])) =
                pairWord (natToWord (j + 1)) (pairWord [false] []) := by
              simp [stepF, inp, hq, hSuccNat]
            rw [hst]
            obtain ⟨h1, h2⟩ := ih (j + 1)
            refine ⟨h1, fun hf i hi => ?_⟩
            cases i with
            | zero => simpa using hq
            | succ i' =>
                simp only [List.length_cons] at hi
                simpa [Nat.add_assoc, Nat.add_comm 1 i'] using h2 hf i' (by omega)
  have hnat0 : natToWord 0 = [] := by simp [natToWord]
  obtain ⟨hSound, hMiss⟩ := hRun fuel 0
  rw [hnat0] at hSound hMiss
  refine ⟨hSound, fun h4 hflen hlt => ?_⟩
  cases hf : wordToBool (fstWord (findUnqueried u qenc fuel)) with
  | true => rfl
  | false =>
      have hall := hMiss hf
      let cands : List Word := (List.range fuel.length).map (fun i => padDelim u (natToWord i))
      have hnd : cands.Nodup := by
        apply nodup_map_of_inj_on List.nodup_range
        intro i hi j hj heq
        simp only [List.mem_range] at hi hj
        have hlen_lt : ∀ m, m < fuel.length → (natToWord m).length < u.length := fun m hm => by
          have hge := wordToNat_ge_two_pow_len (natToWord m)
          rw [wordToNat_natToWord] at hge
          have hpow4 : 4 ≤ 2 ^ (u.length - 2) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (u.length - 2) := Nat.pow_le_pow_right (by omega) (by omega)
          have hpow_lt : 2 ^ (u.length - 2) + 2 ≤ 2 ^ (u.length - 1) := by
            have hsp : u.length - 1 = (u.length - 2) + 1 := by omega
            rw [hsp, Nat.pow_succ]; omega
          have h2lt : 2 ^ (natToWord m).length < 2 ^ u.length := by
            have hsp : u.length = (u.length - 1) + 1 := by omega
            have hlt1 : 2 ^ (u.length - 1) < 2 ^ u.length :=
              Nat.pow_lt_pow_right (by omega) (by omega)
            omega
          by_contra hnot
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.not_lt.mp hnot)
          omega
        exact natToWord_injective (padDelim_inj (hlen_lt i hi) (hlen_lt j hj) heq)
      have hsub : ∀ w ∈ cands, w ∈ decodeWordList qenc := fun w hw => by
        rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
        simp only [List.mem_range] at hi
        exact (tableOracle_iff_mem_decode qenc _).mp (by simpa using hall i hi)
      have hle := nodup_length_le_of_subset hnd hsub
      simp only [cands, List.length_map, List.length_range] at hle
      omega

private theorem polyFn_findUnqueried {gu gq gfl : Word → Word}
    (hu : PolyFn gu) (hq : PolyFn gq) (hfl : PolyFn gfl) :
    PolyFn (fun x => findUnqueried (gu x) (gq x) (gfl x)) := by
  let stepF : Word → Word → Word → Word := fun inp _ st =>
    let u0 := fstWord inp; let q0 := sndWord inp
    let cur := fstWord st; let found := wordToBool (fstWord (sndWord st))
    if found then st
    else
      let cand := padDelim u0 cur
      if tableOracle q0 cand then pairWord (succWord cur) (pairWord [false] [])
      else pairWord cur (pairWord [true] cand)
  have hStepPoly : PolyFn (fun z =>
      stepF (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    let gI := fun z => fstWord z
    let gSt := fun z => sndWord (sndWord z)
    have hI : PolyFn gI := polyFn_fst polyFn_id
    have hSt : PolyFn gSt := polyFn_snd (polyFn_snd polyFn_id)
    have hU0 := polyFn_fst hI
    have hQ0 := polyFn_snd hI
    have hCur := polyFn_fst hSt
    have hFound := polyFn_fst (polyFn_snd hSt)
    have hCand : PolyFn (fun z => padDelim (fstWord (gI z)) (fstWord (gSt z))) :=
      polyFn_takeLen hU0 (polyFn_append hCur (polyFn_consTrue (polyFn_comp polyFn_falseRep hU0)))
    exact polyFn_of_eq
      (polyFn_ite hFound hSt
        (polyFn_ite (polyFn_tableMem hQ0 hCand)
          (polyFn_pair (polyFn_unary .succWord hCur) (polyFn_const (pairWord [false] [])))
          (polyFn_pair hCur (polyFn_pair (polyFn_const [true]) hCand))))
      (fun _ => rfl)
  obtain ⟨cu, hcu⟩ := polyFn_length_bound hu
  obtain ⟨cfl, hcfl⟩ := polyFn_length_bound hfl
  obtain ⟨cS1, hcS1⟩ := polyBound_add_le cu cfl
  obtain ⟨cS2, hcS2⟩ := polyBound_add_le cS1 cS1
  obtain ⟨cS3, hcS3⟩ := polyBound_add_le cS2 cS1
  obtain ⟨cAcc, hcAcc⟩ := polyBound_add_le cS3 12
  have hStepBd : ∀ (x rem cur chosen : Word) (fb : Bool),
      rem.length + cur.length ≤ (gfl x).length → chosen.length ≤ (gu x).length →
      bitFoldBound (fun x r st => stepF (pairWord (gu x) (gq x)) r st) x
        (polyBound cAcc x.length) rem (pairWord cur (pairWord [fb] chosen)) := by
    intro x rem; induction rem with
    | nil =>
        intro cur chosen fb h1 h2
        simp only [bitFoldBound, pairWord_length, List.length_singleton]
        have := hcu x; have := hcfl x; have := hcS1 x.length; have := hcS2 x.length
        have := hcS3 x.length; have := hcAcc x.length; have := const_le_polyBound 12 x.length
        omega
    | cons _ bs ih =>
        intro cur chosen fb h1 h2
        have hcur : (pairWord cur (pairWord [fb] chosen)).length ≤ polyBound cAcc x.length := by
          simp only [pairWord_length, List.length_singleton]
          have := hcu x; have := hcfl x; have := hcS1 x.length; have := hcS2 x.length
          have := hcS3 x.length; have := hcAcc x.length; have := const_le_polyBound 12 x.length
          omega
        refine ⟨hcur, ?_⟩
        cases fb with
        | true =>
            simpa [stepF] using ih cur chosen true (by simp at h1; omega) h2
        | false =>
            cases hq' : tableOracle (gq x) (padDelim (gu x) cur) with
            | true =>
                have hsl := succWord_length_le cur
                simpa [stepF, hq'] using ih (succWord cur) [] false (by simp at h1; omega) (by simp)
            | false =>
                simpa [stepF, hq'] using ih cur (padDelim (gu x) cur) true
                  (by simp at h1; omega) (by rw [padDelim_length])
  have hWrapStep : PolyFn (fun z =>
      stepF (pairWord (gu (fstWord z)) (gq (fstWord z))) (fstWord (sndWord z))
        (sndWord (sndWord z))) :=
    polyFn_of_eq (polyFn_comp hStepPoly
      (polyFn_pair (polyFn_pair (polyFn_comp hu (polyFn_fst polyFn_id))
        (polyFn_comp hq (polyFn_fst polyFn_id))) (polyFn_snd polyFn_id)))
      (fun _ => by simp)
  have hFold := polyFn_bitFold (cAcc := cAcc) hfl
    (polyFn_const (pairWord [] (pairWord [false] []))) hWrapStep
    fun x => hStepBd x (gfl x) [] [] false (by simp) (by simp)
  exact polyFn_of_eq (polyFn_snd hFold) fun x => by
    unfold findUnqueried
    generalize (pairWord [] (pairWord [false] [])) = st
    generalize (gfl x) = rem
    induction rem generalizing st with
    | nil => rfl
    | cons _ bs ih => simp only [bitFold]; exact ih _

/-- Stage-`k` constructor for `diagExistB` separating `≤_e^p` from `≤_T^p` (and `≤_{pos}^p`) in `E`. -/
def diagExistStage (code u bud tbl : Word) : Word :=
  let budSmall := pow2Cap bud (evalUnary .tail (evalUnary .tail u))
  let sim :=
    match evalProg (tableOracle tbl) (decodeProg code) [u] budSmall.length with
    | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
    | none => [false]
  if wordToBool (fstWord sim) then
    if wordToBool (fstWord (sndWord sim)) then []
    else
      let res := findUnqueried u (sndWord (sndWord sim)) (true :: budSmall)
      if wordToBool (fstWord res) then encodeWordList [sndWord res] else []
  else []

private theorem diagExistStage_len_and_mem (code u bud tbl : Word) :
    (diagExistStage code u bud tbl).length ≤ 6 * u.length + 10 ∧
      ∀ w ∈ decodeWordList (diagExistStage code u bud tbl), w.length = u.length := by
  unfold diagExistStage; dsimp only
  split_ifs with h1 h2 h3
  · simp
  · have hlen := (findUnqueried_spec u _ _).1 h3 |>.1
    constructor
    · simp only [encodeWordList, List.length_cons, List.length_nil, pairWord_length, hlen]; omega
    · intro w hw; simp [decodeWordList_encodeWordList] at hw; subst hw; exact hlen
  · simp
  · simp

private theorem diagExistStage_polyFn :
    PolyFn (fun z =>
      diagExistStage (fstWord z) (fstWord (sndWord z))
        (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))) := by
  let gC := fun z => fstWord z
  let gU := fun z => fstWord (sndWord z)
  let gB := fun z => fstWord (sndWord (sndWord z))
  let gT := fun z => sndWord (sndWord (sndWord z))
  have hC : PolyFn gC := polyFn_fst polyFn_id
  have hU : PolyFn gU := polyFn_fst (polyFn_snd polyFn_id)
  have hB : PolyFn gB := polyFn_fst (polyFn_snd (polyFn_snd polyFn_id))
  have hT : PolyFn gT := polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))
  have hBudS := polyFn_pow2Cap hB (polyFn_tail (polyFn_tail hU))
  have hSim := polyFn_simProg hC hU hT hBudS
  have hRes := polyFn_findUnqueried hU (polyFn_snd (polyFn_snd hSim)) (polyFn_consTrue hBudS)
  have hEnc : PolyFn (fun z => encodeWordList [sndWord
      (findUnqueried (gU z) (sndWord (sndWord
        (match evalProg (tableOracle (gT z)) (decodeProg (gC z)) [gU z]
            (pow2Cap (gB z) (evalUnary .tail (evalUnary .tail (gU z)))).length with
        | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
        | none => [false])))
        (true :: pow2Cap (gB z) (evalUnary .tail (evalUnary .tail (gU z)))))]) :=
    polyFn_of_eq (polyFn_consTrue (polyFn_pair (polyFn_snd hRes) (polyFn_const [])))
      (fun _ => rfl)
  exact polyFn_of_eq
    (polyFn_ite (polyFn_fst hSim)
      (polyFn_ite (polyFn_fst (polyFn_snd hSim)) (polyFn_const [])
        (polyFn_ite (polyFn_fst hRes) hEnc (polyFn_const [])))
      (polyFn_const []))
    (fun z => by dsimp only [diagExistStage, gC, gU, gB, gT]; rfl)

/-- `E`-computable Baker–Gill–Solovay diagonal oracle separating `≤_e^p` from `≤_T^p`. -/
def diagExistB : Lang := towerLang diagExistStage

/-- `E`-computable tally language `1^n ∈ diagExistA ↔ ∃ w ∈ {0,1}^n, w ∈ diagExistB`. -/
def diagExistA (x : Word) : Bool :=
  isAllTrue x && wordToBool (towerStageAt diagExistStage x)

/-- `diagExistB ∈ InE`. -/
theorem diagExistB_inE : InE diagExistB :=
  towerLang_inE diagExistStage diagExistStage_polyFn
    fun c u b t => (diagExistStage_len_and_mem c u b t).1

/-- `diagExistA ∈ InE`. -/
theorem diagExistA_inE : InE diagExistA :=
  expFn_inE
    (expFn_comp_polyFn
      (polyFn_andBit (polyFn_isAllTrue (polyFn_fst polyFn_id)) (polyFn_snd polyFn_id))
      (expFn_pair_id (expFn_towerStageAt diagExistStage diagExistStage_polyFn
        fun c u b t => (diagExistStage_len_and_mem c u b t).1)))
    fun x => by simp [diagExistA]

/-- `diagExistA x = true ↔ isAllTrue x = true ∧ ∃ w, w.length = x.length ∧ diagExistB w = true`. -/
theorem diagExistA_iff (x : Word) :
    diagExistA x = true ↔
      isAllTrue x = true ∧ ∃ w : Word, w.length = x.length ∧ diagExistB w = true := by
  have hStageForm : ∀ y : Word,
      wordToBool (towerStageAt diagExistStage y) = true ↔
        ∃ w ∈ decodeWordList (towerStageAt diagExistStage y), True := fun y => by
    cases hst : towerStageAt diagExistStage y with
    | nil => simp [wordToBool]
    | cons b bs =>
        cases b with
        | false =>
            have hne : ∀ c u b' t, diagExistStage c u b' t ≠ false :: bs := fun c u b' t => by
              unfold diagExistStage; dsimp only; split_ifs <;> simp [encodeWordList]
            unfold towerStageAt at hst
            cases hs : stageOfLen y.length with
            | none => rw [hs] at hst; exact absurd hst (by simp)
            | some k => rw [hs] at hst; exact absurd hst (hne _ _ _ _)
        | true =>
            rw [decodeWordList_cons_true]; simp [wordToBool]
  simp only [diagExistA, Bool.and_eq_true, hStageForm]
  constructor
  · rintro ⟨hall, w, hw, _⟩
    have hwlen : w.length = x.length := by
      unfold towerStageAt at hw
      cases hs : stageOfLen x.length with
      | none => rw [hs] at hw; simp at hw
      | some k =>
          rw [hs] at hw
          have h1 := (diagExistStage_len_and_mem _ _ _ _).2 w hw
          have h2 := tower_eq_of_stageOfLen hs
          simp only [List.length_replicate] at h1; omega
    refine ⟨hall, w, hwlen, ?_⟩
    unfold diagExistB towerLang towerStageAt
    rw [hwlen]
    exact (tableOracle_iff_mem_decode _ w).mpr hw
  · rintro ⟨hall, w, hwlen, hBw⟩
    refine ⟨hall, w, ?_, trivial⟩
    have hstEq : towerStageAt diagExistStage w = towerStageAt diagExistStage x := by
      unfold towerStageAt; rw [hwlen]
    rw [← hstEq]
    exact (tableOracle_iff_mem_decode _ w).mp hBw

/-- `diagExistA ≤_e^p diagExistB`. -/
theorem diagExistA_enumRed_diagExistB : PolyEnumRed diagExistA diagExistB := by
  let V : Word → Word := fun pr =>
    let x := fstWord pr; let w := sndWord pr
    [isAllTrue x && wordToBool [List.replicate w.length true == List.replicate x.length true]]
  have hV : PolyFn V :=
    polyFn_andBit (polyFn_isAllTrue (polyFn_fst polyFn_id))
      (polyFn_eqWord (polyFn_lenUnary (polyFn_snd polyFn_id))
        (polyFn_lenUnary (polyFn_fst polyFn_id)))
  let E : PolyEnumOp :=
    { verify := V
      queries := fun pr => encodeWordList [sndWord pr]
      bound := 0
      verify_poly := hV
      queries_poly := polyFn_of_eq
        (polyFn_consTrue (polyFn_pair (polyFn_snd polyFn_id) (polyFn_const []))) (fun _ => rfl) }
  refine ⟨E, fun x => ?_⟩
  rw [diagExistA_iff]; unfold evalEnumOp; dsimp only [E, V]
  simp only [fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.and_eq_true,
    beq_iff_eq, decodeWordList_encodeWordList, List.mem_singleton, forall_eq]
  constructor
  · rintro ⟨hall, w, hwlen, hBw⟩
    exact ⟨w, hwlen ▸ le_polyBound 0 x.length, ⟨hall, by rw [hwlen]⟩, hBw⟩
  · rintro ⟨w, _, ⟨hall, hrep⟩, hBw⟩
    have hwlen : w.length = x.length := by
      have := congrArg List.length hrep; simpa using this
    exact ⟨hall, w, hwlen, hBw⟩

/-- `diagExistA ≰_T^p diagExistB`. -/
theorem diagExistA_not_turingRed_diagExistB : ¬ PolyTuringRed diagExistA diagExistB := by
  rintro ⟨p, c, _, hHalt, hDec⟩
  obtain ⟨k, hcode, hbd⟩ := exists_tower_stage_for (encodeProg p) c
  let u := List.replicate (tower k) true
  have h4 : 4 ≤ tower k := tower_ge_four k
  have hbudS : pow2Cap (List.replicate (2 ^ tower k) true)
      (evalUnary .tail (evalUnary .tail u)) = List.replicate (2 ^ (tower k - 2)) true := by
    rw [pow2Cap_eq]
    have htlen : (evalUnary .tail (evalUnary .tail u)).length = tower k - 2 := by
      have hsp : ∃ m, tower k = m + 2 := ⟨tower k - 2, by omega⟩
      rcases hsp with ⟨m, hm⟩
      simp [u, hm, List.replicate_succ, evalUnary]
    rw [htlen, List.length_replicate, Nat.min_eq_right (Nat.pow_le_pow_right (by omega) (by omega))]
  obtain ⟨out, s, qs, hev⟩ := hHalt (tableOracle (towerTable diagExistStage k)) u
  have hev_full := evalProg_fuel_mono (f₂ := 2 ^ (tower k - 2)) (by simpa [u] using hbd) hev
  have hst := evalProg_steps_le hev_full
  have hqlen := evalProg_queries_len_le hev_full
  have hqmax := evalProg_query_length_le hev_full
  have hLen := fun c u b t => (diagExistStage_len_and_mem c u b t).2
  have hstage : diagExistStage (fstWord (natToWord k)) (List.replicate (tower k) true)
      (List.replicate (2 ^ tower k) true) (towerTable diagExistStage k) =
      if wordToBool out then []
      else
        let res := findUnqueried u (encodeWordList qs) (true :: List.replicate (2 ^ (tower k - 2)) true)
        if wordToBool (fstWord res) then encodeWordList [sndWord res] else [] := by
    simp only [diagExistStage, show List.replicate (tower k) true = u from rfl, hbudS, hcode,
      decodeProg_encodeProg, List.length_replicate, hev_full, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton, ↓reduceIte]
  have hAtU : towerStageAt diagExistStage u =
      diagExistStage (fstWord (natToWord k)) (List.replicate (tower k) true)
        (List.replicate (2 ^ tower k) true) (towerTable diagExistStage k) :=
    towerStageAt_at_stage diagExistStage (k := k) (by simp [u])
  have hAgree : ∀ q ∈ qs, tableOracle (towerTable diagExistStage k) q = diagExistB q := by
    intro q hq
    have hq_lt : q.length < tower (k + 1) := by
      have h1 := hqmax q hq; simp only [envMaxLen, Nat.max_zero, u, List.length_replicate] at h1
      have h2 : 2 ^ (tower k - 2) ≤ 2 ^ tower k := Nat.pow_le_pow_right (by omega) (by omega)
      have := two_pow_tower_lt_succ k; omega
    by_cases hlt : q.length < tower k
    · exact (towerLang_eq_towerTable_of_lt diagExistStage hLen hlt).symm
    · have htblF : tableOracle (towerTable diagExistStage k) q = false := by
        apply Bool.eq_false_iff.mpr; intro h
        rw [tableOracle_towerTable_iff diagExistStage hLen k q] at h
        rcases h with ⟨j, hj, hqj, _⟩
        have := tower_strictMono hj; omega
      rw [htblF]
      by_cases heqL : q.length = tower k
      · rw [diagExistB, towerLang_at_stage diagExistStage heqL, hstage]
        cases hout : wordToBool out with
        | true => simp [tableOracle_nil, emptyOracle]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs with hf
            · have hnotQ := (findUnqueried_spec u (encodeWordList qs) _).1 hf |>.2
              apply Eq.symm; apply Bool.eq_false_iff.mpr; intro h
              rw [tableOracle_encodeWordList_iff] at h; simp only [List.mem_singleton] at h
              rw [h] at hq
              have hqIn : tableOracle (encodeWordList qs)
                  (sndWord (findUnqueried u (encodeWordList qs)
                    (true :: List.replicate (2 ^ (tower k - 2)) true))) = true :=
                (tableOracle_encodeWordList_iff qs _).mpr hq
              rw [hqIn] at hnotQ; cases hnotQ
            · simp [tableOracle_nil, emptyOracle]
      · have hneAll : ∀ j, tower j ≠ q.length := fun j hj => by
          by_cases hjk : j < k
          · have := tower_strictMono hjk; omega
          · by_cases hjk' : j = k
            · subst hjk'; exact heqL hj.symm
            · have := tower_strictMono.monotone (show k + 1 ≤ j by omega); omega
        exact (towerLang_non_tower diagExistStage hneAll).symm
  have hevB := evalProg_oracle_ext hev hAgree
  have hRes := hDec u out s qs hevB
  cases hout : wordToBool out with
  | true =>
      rw [hout] at hRes
      have hA_false : diagExistA u = false := by
        rw [diagExistA, hAtU, hstage, hout]; simp [wordToBool]
      rw [hA_false] at hRes; cases hRes
  | false =>
      rw [hout] at hRes
      have hFound : wordToBool (fstWord (findUnqueried u (encodeWordList qs)
          (true :: List.replicate (2 ^ (tower k - 2)) true))) = true :=
        (findUnqueried_spec u (encodeWordList qs) _).2 (by simp [u, h4])
          (by simp [u]) (by simp only [decodeWordList_encodeWordList, List.length_cons,
            List.length_replicate]; omega)
      have hA_true : diagExistA u = true := by
        simp only [diagExistA, hAtU, hstage, hout, Bool.false_eq_true, ↓reduceIte, hFound,
          encodeWordList, show wordToBool (true :: pairWord (sndWord (findUnqueried u
            (encodeWordList qs) (true :: List.replicate (2 ^ (tower k - 2)) true))) []) = true
            from rfl, Bool.and_true]
        exact isAllTrue_replicate (tower k)
      rw [hA_true] at hRes; cases hRes

/-- `diagExistA ≰_{pos}^p diagExistB`. -/
theorem diagExistA_not_posRed_diagExistB : ¬ PolyPosRed diagExistA diagExistB :=
  fun h => diagExistA_not_turingRed_diagExistB (polyPosRed_imp_turing h)

/-! ### 3.4: `≤_{pos}^p ⊊ ≤_T^p` inside `E` (`diagPosSep`) -/

/-- Stage-`k` constructor for `diagPosSep` separating `≤_T^p` from `≤_{pos}^p` inside `E`. -/
def diagPosStage (code u bud tbl : Word) : Word :=
  let sim :=
    match evalProg (tableOracle tbl) (decodeProg code) [u] bud.length with
    | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
    | none => [false]
  if wordToBool (fstWord sim) && wordToBool (fstWord (sndWord sim)) then
    encodeWordList [u]
  else []

private theorem diagPosStage_len_and_mem (code u bud tbl : Word) :
    (diagPosStage code u bud tbl).length ≤ 6 * u.length + 10 ∧
      ∀ w ∈ decodeWordList (diagPosStage code u bud tbl), w.length = u.length := by
  unfold diagPosStage; dsimp only
  split_ifs
  · constructor
    · simp only [encodeWordList, List.length_cons, List.length_nil, pairWord_length]; omega
    · intro w hw; simp [decodeWordList_encodeWordList] at hw; subst hw; rfl
  · simp

private theorem diagPosStage_polyFn :
    PolyFn (fun z =>
      diagPosStage (fstWord z) (fstWord (sndWord z))
        (fstWord (sndWord (sndWord z))) (sndWord (sndWord (sndWord z)))) := by
  let gC := fun z => fstWord z
  let gU := fun z => fstWord (sndWord z)
  let gB := fun z => fstWord (sndWord (sndWord z))
  let gT := fun z => sndWord (sndWord (sndWord z))
  have hC : PolyFn gC := polyFn_fst polyFn_id
  have hU : PolyFn gU := polyFn_fst (polyFn_snd polyFn_id)
  have hB : PolyFn gB := polyFn_fst (polyFn_snd (polyFn_snd polyFn_id))
  have hT : PolyFn gT := polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))
  have hSim := polyFn_simProg hC hU hT hB
  have hEnc : PolyFn (fun z => encodeWordList [gU z]) :=
    polyFn_of_eq (polyFn_consTrue (polyFn_pair hU (polyFn_const []))) (fun _ => rfl)
  exact polyFn_of_eq
    (polyFn_ite (polyFn_andBit (polyFn_fst hSim) (polyFn_fst (polyFn_snd hSim)))
      hEnc (polyFn_const []))
    (fun z => by dsimp only [diagPosStage, gC, gU, gB, gT]; simp only [wordToBool_singleton]; rfl)

/-- `E`-computable tally language satisfying `diagPosSepᶜ ≤_T^p diagPosSep` yet
`diagPosSepᶜ ≰_{pos}^p diagPosSep`. -/
def diagPosSep : Lang := towerLang diagPosStage

/-- `diagPosSep ∈ InE`. -/
theorem diagPosSep_inE : InE diagPosSep :=
  towerLang_inE diagPosStage diagPosStage_polyFn
    fun c u b t => (diagPosStage_len_and_mem c u b t).1

/-- `diagPosSepᶜ ≤_T^p diagPosSep`. -/
theorem diagPosSep_compl_turingRed : PolyTuringRed (compLang diagPosSep) diagPosSep :=
  compLang_polyTuringRed_self diagPosSep

/-- `diagPosSepᶜ ≰_{pos}^p diagPosSep`. -/
theorem diagPosSep_compl_not_posRed : ¬ PolyPosRed (compLang diagPosSep) diagPosSep := by
  rintro ⟨p, c, _, hHalt, hMono, hDec⟩
  obtain ⟨k, hcode, hbd⟩ := exists_tower_stage_for (encodeProg p) c
  let u := List.replicate (tower k) true
  have htk_pow : polyBound c u.length ≤ 2 ^ tower k := by
    simp only [u, List.length_replicate]
    exact hbd.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨out₁, s₁, qs₁, hev₁⟩ := hHalt (tableOracle (towerTable diagPosStage k)) u
  have hev₁_full := evalProg_fuel_mono htk_pow hev₁
  have hst₁ := evalProg_steps_le hev₁_full
  have hLen := fun c u b t => (diagPosStage_len_and_mem c u b t).2
  have hstage : diagPosStage (fstWord (natToWord k)) (List.replicate (tower k) true)
      (List.replicate (2 ^ tower k) true) (towerTable diagPosStage k) =
      if wordToBool out₁ then encodeWordList [u] else [] := by
    simp only [diagPosStage, hcode, decodeProg_encodeProg, List.length_replicate,
      show List.replicate (tower k) true = u from rfl, hev₁_full,
      fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.true_and]
  have hAtU : diagPosSep u = tableOracle (if wordToBool out₁ then encodeWordList [u] else []) u := by
    rw [diagPosSep, towerLang_at_stage diagPosStage (k := k) (by simp [u]), hstage]
  cases hout : wordToBool out₁ with
  | true =>
      obtain ⟨out₂, s₂, qs₂, hev₂⟩ := hHalt diagPosSep u
      have hLe := towerTable_oracleLe_towerLang diagPosStage hLen k
      have hout₂ := hMono _ _ u out₁ out₂ s₁ s₂ qs₁ qs₂ hLe hev₁ hev₂ hout
      have hDec₂ := hDec u out₂ s₂ qs₂ hev₂
      have hIn : diagPosSep u = true := by
        rw [hAtU, hout]; simp [tableOracle_encodeWordList_iff]
      simp [compLang, hIn, hout₂] at hDec₂
  | false =>
      have hqmax := evalProg_query_length_le hev₁_full
      have hAgree : ∀ q ∈ qs₁, tableOracle (towerTable diagPosStage k) q = diagPosSep q := by
        intro q hq
        have hq_lt : q.length < tower (k + 1) := by
          have h1 := hqmax q hq; simp only [envMaxLen, Nat.max_zero, u, List.length_replicate] at h1
          have := two_pow_tower_lt_succ k; omega
        by_cases hlt : q.length < tower k
        · exact (towerLang_eq_towerTable_of_lt diagPosStage hLen hlt).symm
        · have htblF : tableOracle (towerTable diagPosStage k) q = false := by
            apply Bool.eq_false_iff.mpr; intro h
            rw [tableOracle_towerTable_iff diagPosStage hLen k q] at h
            rcases h with ⟨j, hj, hqj, _⟩
            have := tower_strictMono hj; omega
          rw [htblF]
          by_cases heqL : q.length = tower k
          · rw [diagPosSep, towerLang_at_stage diagPosStage heqL, hstage, hout]
            simp [tableOracle_nil, emptyOracle]
          · have hneAll : ∀ j, tower j ≠ q.length := fun j hj => by
              by_cases hjk : j < k
              · have := tower_strictMono hjk; omega
              · by_cases hjk' : j = k
                · subst hjk'; exact heqL hj.symm
                · have := tower_strictMono.monotone (show k + 1 ≤ j by omega); omega
            exact (towerLang_non_tower diagPosStage hneAll).symm
      have hevB := evalProg_oracle_ext hev₁ hAgree
      have hDec₁ := hDec u out₁ s₁ qs₁ hevB
      have hOut : diagPosSep u = false := by
        rw [hAtU, hout]; simp [tableOracle_nil, emptyOracle]
      simp [compLang, hOut, hout] at hDec₁

end PNP.Selman78

