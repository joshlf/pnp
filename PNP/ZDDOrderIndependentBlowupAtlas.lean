/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Bryant86OrderingSeparationTheorem
import PNP.NakamuraND24ZDDCore
import PNP.NakamuraND24PermChebyshevLB
import PNP.NakamuraND24FamilyAlgebraBlowupTheorem

/-!
# Complete Order-Independent ZDD & OBDD Blow-Up Atlas (Bryant 1986/1991; Nakamura et al. 2024)

This module is the unified synthesis and re-export atlas for the formalization of
Nakamura, Nishino, and Denzumi (*ISAAC 2024*, `arXiv:2403.05074v2`) built atop
Bryant's OBDD ordering-separation and Hidden Weighted Bit lower-bound theory:

1. **Bryant (`1986`, `1991`) Foundations:** Ordering-sensitive linear vs. exponential separation
   for `innerProd` (`interleavedOrder` vs. `separatedOrder`) and order-independent exponential
   lower bounds `2^(n/6)` / `2^(n/5)` for `hwb` / `shiftedHWB`.
2. **Core ZDD–OBDD Infrastructure:** Repaired `Lemma 2` (`obddSize ≤ 1 + (n + 1) * zddSize` plus
   strict `n = 1` `+1` separation witness `{∅}`), `Lemma 8` (`zddApply` subset bound),
   `Lemma 14` (conditioning), projection transfers (`condZDD_transfer_zddSize`,
   `condFun_transfer_obdd`), `Lemma 15` (`LinearNetwork` compilation), and exact-cardinality ZDDs
   (`exactCardNet_spec`, `C_{N,c}`).
3. **Order-Independent Base Lower Bounds (`Theorems 4, 6`, `evalPair`):** Exponential OBDD and ZDD
   size lower bounds under **every** variable ordering `π` for `H_m` (`evalHW m`),
   complementary-paired `evalPair m`, and `P_m` (`evalPermMat m`, via Chebyshev second moment).
4. **All 15 Family-Algebra Operations (`Theorems 7–12`) & BDD Transfers (`Sec 3.5`):**
   Every one of the 15 non-trivial ZDD family-algebra operations (`Join`, `DisjointJoin`,
   `JointJoin`, `Meet`, `Delta`, `Quotient`, `Remainder`, `Restrict`, `Permit`, `Nonsuperset`,
   `Nonsubset`, `Maximal`, `Minimal`, `Closure`, and repaired `MinimalHittingSet` via
   `F_m^♯ ∩ C_m = P_m`) blows up from `poly(m)` ZDDs/OBDDs to `2^Ω(m)` under **every** ordering.
5. **Ground-Truth Refutation & Sanity Witnesses (`m = 3`, `m = 2`, `n = 1`):** Explicit `m = 3`
   refutation of unguarded `F_m^♯ = P_m`, `m = 2` equality `F_2^♯ = P_2`, `decide` matrix/HW checks,
   and the `n = 1` `Lemma 2` `+1` strict gap witness.
-/

namespace PNP.ZDDOrderIndependentBlowupAtlas

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem
open PNP.NakamuraND24ZDDCore
open PNP.NakamuraND24PermChebyshevLB
open PNP.NakamuraND24FamilyAlgebraBlowupTheorem

/-! ## Section 1: Bryant (`1986`, `1991`) OBDD Separation & HWB Lower Bounds -/

/-- Specification bundling Bryant (`1986`) ordering separation on `innerProd n` together with
Bryant (`1991`) order-independent `hwb n` and `shiftedHWB n` OBDD exponential lower bounds. -/
def BryantFoundationsSpec (n : Nat) : Prop :=
  ((∃ G : OBDD (2 * n),
      IsReduced (interleavedOrder n) G ∧
      (∀ z, evalOBDD G z = innerProd n z) ∧
      G.size ≤ 2 * n + 2) ∧
    (∀ G : OBDD (2 * n),
      WellOrdered (separatedOrder n) G →
      (∀ z, evalOBDD G z = innerProd n z) →
      2 ^ n ≤ G.size)) ∧
  (∀ π : Equiv.Perm (Fin n), ∀ G : OBDD n, WellOrdered π G →
    (∀ x, evalOBDD G x = hwb n x) → 2 ^ (n / 6) ≤ G.size) ∧
  (∀ π : Equiv.Perm (Fin n), ∀ G : OBDD n, WellOrdered π G →
    (∀ x, evalOBDD G x = shiftedHWB n x) → 2 ^ (n / 5) ≤ G.size)

/-- Unified Bryant (`1986`, `1991`) pillar across all variable orderings. -/
theorem atlas_bryant_foundations (n : Nat) : BryantFoundationsSpec n :=
  ⟨bryant86_ordering_separation n,
   fun π G hwo hev => bryant91_hwb_exp_lb n π G hwo hev,
   fun π G hwo hev => bryant86_order_independent_exp_lb n π G hwo hev⟩

/-! ## Section 2: Core ZDD–OBDD Conversions, Conditioning, Projection & Linear Networks -/

/-- Specification bundling repaired `Lemma 2`, `Lemma 8`, conditioning `Lemma 14`, ZDD/OBDD
projection transfers (`condZDD_transfer_zddSize`, `condFun_transfer_obdd`), `Lemma 15`
(`LinearNetwork`), and exact-cardinality family ZDD compilation `C_{N,c}` (`exactCardNet_spec`). -/
def ZDDCoreLemmasSpec : Prop :=
  (∀ {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool),
    (obddSize π f ≤ 1 + (n + 1) * zddSize π f ∧
      obddSize π f ≤ (n + 1) * (zddSize π f + 1)) ∧
    (zddSize π f ≤ (n + 1) * obddSize π f ∧
      zddSize π f ≤ (n + 1) * (obddSize π f + 1))) ∧
  (∀ {n : Nat} (π : Equiv.Perm (Fin n)) (f g : (Fin n → Bool) → Bool),
    (∀ x, g x = true → f x = true) →
      zddSize π g ≤ (zddSize π f + 1) * ((zddSize π fun x => f x && !g x) + 1)) ∧
  (∀ {n : Nat} (π : Equiv.Perm (Fin n)) (Y Y' : Finset (Fin n))
    (f : (Fin n → Bool) → Bool),
    zddSize π (condFun Y Y' f) ≤ zddSize π f + 1 ∧
    zddSize π (condFun Y Y' f) ≤ (n + 1) * zddSize π f) ∧
  (∀ {n N : Nat}, 0 < n → ∀ (emb : Fin n → Fin N) (hemb : Function.Injective emb)
    (Y Y' : Finset (Fin N)),
    (∀ j : Fin N, (j ∈ Y ∨ j ∈ Y') ↔ ∀ i : Fin n, emb i ≠ j) →
    ∀ (πN : Equiv.Perm (Fin N)) (f : (Fin N → Bool) → Bool),
      zddSize (restrictOrder emb hemb πN) (fun x => condFun Y Y' f (padZero emb x)) ≤
        zddSize πN f + 1) ∧
  (∀ {n N : Nat}, 0 < n → ∀ (emb : Fin n → Fin N) (hemb : Function.Injective emb)
    (Y Y' : Finset (Fin N)), Disjoint Y Y' →
    (∀ j : Fin N, (j ∈ Y ∨ j ∈ Y') ↔ ∀ i : Fin n, emb i ≠ j) →
    ∀ (πN : Equiv.Perm (Fin N)) (F : SetFamily N) (G : OBDD N),
      WellOrdered πN G → (∀ y, evalOBDD G y = familyToBool F y) →
      ∃ Gp : OBDD n, WellOrdered (restrictOrder emb hemb πN) Gp ∧
        (∀ x, evalOBDD Gp x = condFun Y Y' (familyToBool F) (padZero emb x)) ∧
        Gp.size ≤ G.size) ∧
  (∀ {n : Nat} (π : Equiv.Perm (Fin n)) (net : LinearNetwork n π),
    WellOrderedZDD π (linearNetworkToZDD net) ∧
    (∀ x, evalZDD π (linearNetworkToZDD net) x = net.eval x) ∧
    (linearNetworkToZDD net).size = 2 + ∑ k : Fin n, net.cap k.castSucc ∧
    zddSize π net.eval ≤ 2 + ∑ k : Fin n, net.cap k.castSucc) ∧
  (∀ (N c : Nat) (π : Equiv.Perm (Fin N)),
    (∀ x, (exactCardNet N c π).eval x = decide ((supportSet x).card = c)) ∧
    zddSize π (fun x => decide ((supportSet x).card = c)) ≤ 2 + N * (c + 2))

/-- Unified ZDD infrastructure pillar (`Lemmas 2, 8, 14, 15`, projections, `exactCardNet_spec`). -/
theorem atlas_zdd_core_lemmas : ZDDCoreLemmasSpec :=
  ⟨fun π f => ⟨nakamura24_lemma2_obdd_le_zdd π f, nakamura24_lemma2_zdd_le_obdd π f⟩,
   fun π f g hsub => nakamura24_lemma8 π f g hsub,
   fun π Y Y' f => nakamura24_lemma14 π Y Y' f,
   fun hn emb hemb Y Y' hrest πN f =>
     condZDD_transfer_zddSize hn emb hemb Y Y' hrest πN f,
   fun hn emb hemb Y Y' hdisj hrest πN F G hwo heval =>
     condFun_transfer_obdd hn emb hemb Y Y' hdisj hrest πN F G hwo heval,
   fun π net => nakamura24_lemma15 π net,
   fun N c π => exactCardNet_spec N c π⟩

/-! ## Section 3: Order-Independent Base Exponential Lower Bounds (`H_m`, `evalPair`, `P_m`) -/

/-- Specification bundling order-independent OBDD and ZDD lower bounds for `evalHW m`
(`Theorem 4`), complementary-paired `evalPair m`, and permutation matrices `evalPermMat m`
(`Theorem 6`, Chebyshev second moment). -/
def BaseLowerBoundsSpec (m : Nat) : Prop :=
  (∀ π : Equiv.Perm (Fin m),
    (∀ G : OBDD m, WellOrdered π G → (∀ x, evalOBDD G x = evalHW m x) →
      2 ^ (m / 6) ≤ G.size ∧ 2 ^ (m / 5) ≤ (m / 5 + 1) * G.size) ∧
    (2 ^ (m / 6) ≤ 1 + (m + 1) * zddSize π (evalHW m) ∧
     2 ^ (m / 6) ≤ (m + 1) * (zddSize π (evalHW m) + 1) ∧
     (84 ≤ m → 2 ^ (m / 12) ≤ zddSize π (evalHW m)))) ∧
  (∀ π : Equiv.Perm (Fin (2 * m)),
    (∀ G : OBDD (2 * m), WellOrdered π G → (∀ z, evalOBDD G z = evalPair m z) →
      2 ^ (m / 72) ≤ G.size) ∧
    (2 ^ (m / 72) ≤ 1 + (2 * m + 1) * zddSize π (evalPair m) ∧
     (1872 ≤ m → 2 ^ (m / 144) ≤ zddSize π (evalPair m)))) ∧
  (∀ π : Equiv.Perm (Fin (m * m)),
    (∀ G : OBDD (m * m), WellOrdered π G → (∀ x, evalOBDD G x = evalPermMat m x) →
      2 ^ (m / 3) ≤ G.size) ∧
    (2 ^ (m / 3) ≤ 1 + (m * m + 1) * zddSize π (evalPermMat m) ∧
     2 ^ (m / 3) ≤ (m * m + 1) * (zddSize π (evalPermMat m) + 1) ∧
     (96 ≤ m → 2 ^ (m / 6) ≤ zddSize π (evalPermMat m))))

/-- Unified base lower-bound pillar (`Theorems 4, 6`, `evalPair`). -/
theorem atlas_base_lower_bounds (m : Nat) : BaseLowerBoundsSpec m :=
  ⟨fun π => ⟨fun G hwo hev => nakamura24_theorem4_obdd m π G hwo hev,
             nakamura24_theorem4_zdd m π⟩,
   fun π => ⟨fun G hwo hev => evalPair_obdd_lb m π G hwo hev,
             evalPair_zdd_lb m π⟩,
   fun π => ⟨fun G hwo hev => nakamura24_theorem6_obdd m π G hwo hev,
             nakamura24_theorem6_zdd m π⟩⟩

/-! ## Section 4: All 15 Family-Algebra Operations (`Theorems 7–12`) & BDD Transfers -/

/-- Specification bundling unconditional order-independent exponential blow-up for all **15**
non-trivial ZDD family-algebra operations (`Theorems 7–12`, including repaired
`F_m^♯ ∩ C_m = P_m`) and `Sec 3.5` OBDD polynomial/intersection transfer lemmas. -/
def AllFifteenOperationsSpec (m : Nat) : Prop :=
  (let E := boolToFamily (evalSelectorSpec m false 0)
   (zddSize (Equiv.refl _) (familyToBool E) ≤ 2 + 4 * m * (m + 2) * (m + 1) ∧
    zddSize (Equiv.refl _) (familyToBool (yAllMinusSingFamily m)) ≤ 2 + m * (2 * m) ∧
    zddSize (Equiv.refl _) (familyToBool (yAllSingleFamily m)) ≤ 2 + 1 * (2 * m) ∧
    zddSize (Equiv.refl _) (familyToBool (yAllMinusSingPlusXFamily m)) ≤ 2 + m * (2 * m) ∧
    zddSize (Equiv.refl _) (familyToBool (ySingFamily m)) ≤ 2 + m * (2 * m) ∧
    obddSize (Equiv.refl _) (familyToBool E) ≤ 1 + (2 * m + 1) * (2 + 4 * m * (m + 2) * (m + 1)) ∧
    obddSize (Equiv.refl _) (familyToBool (yAllMinusSingFamily m)) ≤
      1 + (2 * m + 1) * (2 + m * (2 * m)) ∧
    obddSize (Equiv.refl _) (familyToBool (yAllSingleFamily m)) ≤ 1 + (2 * m + 1) * (2 + 2 * m) ∧
    obddSize (Equiv.refl _) (familyToBool (yAllMinusSingPlusXFamily m)) ≤
      1 + (2 * m + 1) * (2 + m * (2 * m)) ∧
    obddSize (Equiv.refl _) (familyToBool (ySingFamily m)) ≤ 1 + (2 * m + 1) * (2 + m * (2 * m))) ∧
   ∀ Out ∈ [famJoin E (yAllMinusSingFamily m), famDisjointJoin E (yAllMinusSingFamily m),
       famJointJoin E (yAllSingleFamily m), famMeet E (yAllMinusSingPlusXFamily m),
       famDelta E (ySingFamily m)],
     ∀ π : Equiv.Perm (Fin (2 * m)),
       (∀ G : OBDD (2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
         2 ^ (m / 6) ≤ G.size) ∧
       (84 ≤ m → 2 ^ (m / 12) ≤ zddSize π (familyToBool Out))) ∧
  (let Fq := boolToFamily (evalSelectorSpec m false 1)
   let Fr := boolToFamily (evalSelectorSpec m false 2)
   (zddSize (Equiv.refl _) (familyToBool Fq) ≤ 2 + 4 * m * (m + 2) * (m + 1) ∧
    zddSize (Equiv.refl _) (familyToBool Fr) ≤ 2 + 4 * m * (m + 2) * (m + 1) ∧
    zddSize (Equiv.refl _) (familyToBool (ySingFamily m)) ≤ 2 + m * (2 * m) ∧
    zddSize (Equiv.refl _) (familyToBool (yEmptySingFamily m)) ≤ 2 + (m + 1) * (2 * m) ∧
    obddSize (Equiv.refl _) (familyToBool Fq) ≤ 1 + (2 * m + 1) * (2 + 4 * m * (m + 2) * (m + 1)) ∧
    obddSize (Equiv.refl _) (familyToBool Fr) ≤ 1 + (2 * m + 1) * (2 + 4 * m * (m + 2) * (m + 1)) ∧
    obddSize (Equiv.refl _) (familyToBool (ySingFamily m)) ≤ 1 + (2 * m + 1) * (2 + m * (2 * m)) ∧
    obddSize (Equiv.refl _) (familyToBool (yEmptySingFamily m)) ≤
      1 + (2 * m + 1) * (2 + (m + 1) * (2 * m))) ∧
   ∀ Out ∈ [famQuotient Fq (ySingFamily m), famRemainder Fr (yEmptySingFamily m)],
     ∀ π : Equiv.Perm (Fin (2 * m)),
       (∀ G : OBDD (2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
         2 ^ (m / 6) ≤ G.size) ∧
       (84 ≤ m → 2 ^ (m / 12) ≤ zddSize π (familyToBool Out))) ∧
  (let Ft := boolToFamily (evalPairBaseSpec m true)
   let Ff := boolToFamily (evalPairBaseSpec m false)
   let G0 := boolToFamily (evalPairNetSpec m 0 0 false)
   (zddSize (Equiv.refl _) (familyToBool Ft) ≤ 2 + 12 * m ∧
    zddSize (Equiv.refl _) (familyToBool Ff) ≤ 2 + 12 * m ∧
    zddSize (Equiv.refl _) (familyToBool G0) ≤ 2 + 12 * m * (m + 2) * (m + 1) ∧
    obddSize (Equiv.refl _) (familyToBool Ft) ≤ 1 + (m + 2 * m + 1) * (2 + 12 * m) ∧
    obddSize (Equiv.refl _) (familyToBool Ff) ≤ 1 + (m + 2 * m + 1) * (2 + 12 * m) ∧
    obddSize (Equiv.refl _) (familyToBool G0) ≤
      1 + (m + 2 * m + 1) * (2 + 12 * m * (m + 2) * (m + 1))) ∧
   ∀ Out ∈ [famRestrict Ft G0, famPermit Ff G0],
     ∀ π : Equiv.Perm (Fin (m + 2 * m)),
       (∀ G : OBDD (m + 2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
         2 ^ (m / 72) ≤ G.size) ∧
       (1872 ≤ m → 2 ^ (m / 144) ≤ zddSize π (familyToBool Out))) ∧
  (let Ft := boolToFamily (evalPairBaseSpec m true)
   let Ff := boolToFamily (evalPairBaseSpec m false)
   let G1 := boolToFamily (evalPairNetSpec m 0 1 false)
   (zddSize (Equiv.refl _) (familyToBool Ft) ≤ 2 + 12 * m ∧
    zddSize (Equiv.refl _) (familyToBool Ff) ≤ 2 + 12 * m ∧
    zddSize (Equiv.refl _) (familyToBool G1) ≤ 2 + 12 * m * (m + 2) * (m + 1) ∧
    obddSize (Equiv.refl _) (familyToBool Ft) ≤ 1 + (m + 2 * m + 1) * (2 + 12 * m) ∧
    obddSize (Equiv.refl _) (familyToBool Ff) ≤ 1 + (m + 2 * m + 1) * (2 + 12 * m) ∧
    obddSize (Equiv.refl _) (familyToBool G1) ≤
      1 + (m + 2 * m + 1) * (2 + 12 * m * (m + 2) * (m + 1))) ∧
   ∀ Out ∈ [famNonsuperset Ft G1, famNonsubset Ff G1],
     ∀ π : Equiv.Perm (Fin (m + 2 * m)),
       (∀ G : OBDD (m + 2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
         2 ^ (m / 72) ≤ G.size) ∧
       (1872 ≤ m → 2 ^ (m / 144) ≤ zddSize π (familyToBool Out))) ∧
  (let Fmax := boolToFamily (evalPairNetSpec m 1 1 false)
   let Fmin := boolToFamily (evalPairNetSpec m 2 1 false)
   let G0 := boolToFamily (evalPairNetSpec m 0 0 false)
   let Fcl := G0 ∪ pairsYAllMinusSingFamily m
   (zddSize (Equiv.refl _) (familyToBool Fmax) ≤ 2 + 12 * m * (m + 2) * (m + 1) ∧
    zddSize (Equiv.refl _) (familyToBool Fmin) ≤ 2 + 12 * m * (m + 2) * (m + 1) ∧
    zddSize (Equiv.refl _) (familyToBool Fcl) ≤
      (3 + 12 * m * (m + 2) * (m + 1)) * (3 + m * (m + 2 * m)) ∧
    obddSize (Equiv.refl _) (familyToBool Fmax) ≤
      1 + (m + 2 * m + 1) * (2 + 12 * m * (m + 2) * (m + 1)) ∧
    obddSize (Equiv.refl _) (familyToBool Fmin) ≤
      1 + (m + 2 * m + 1) * (2 + 12 * m * (m + 2) * (m + 1)) ∧
    obddSize (Equiv.refl _) (familyToBool Fcl) ≤
      1 + (m + 2 * m + 1) * ((3 + 12 * m * (m + 2) * (m + 1)) * (3 + m * (m + 2 * m)))) ∧
   ∀ Out ∈ [famMaximal Fmax, famMinimal Fmin, famClosure Fcl],
     ∀ π : Equiv.Perm (Fin (m + 2 * m)),
       (∀ G : OBDD (m + 2 * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool Out y) →
         2 ^ (m / 72) ≤ G.size) ∧
       (1872 ≤ m → 2 ^ (m / 144) ≤ zddSize π (familyToBool Out))) ∧
  (let F := paperRowColFamily m
   let F_sh := famMinHit F
   let C := exactCardFamily (m * m) m
   zddSize (Equiv.refl _) (familyToBool F) ≤ 2 + (2 * m) * (m * m) ∧
   obddSize (Equiv.refl _) (familyToBool F) ≤ 1 + (m * m + 1) * (2 + (2 * m) * (m * m)) ∧
   (∀ π : Equiv.Perm (Fin (m * m)), zddSize π (familyToBool C) ≤ 2 + m * m * (m + 2)) ∧
   (∀ π : Equiv.Perm (Fin (m * m)), obddSize π (familyToBool C) ≤
     1 + (m * m + 1) * (2 + m * m * (m + 2))) ∧
   F_sh ∩ C = permMat m ∧
   ∀ π : Equiv.Perm (Fin (m * m)),
     (∀ G : OBDD (m * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool F_sh y) →
       2 ^ (m / 3) ≤ G.size * (1 + (m * m + 1) * (2 + m * m * (m + 2))) ∧
       (312 ≤ m → 2 ^ (m / 6) ≤ G.size)) ∧
     2 ^ (m / 3) ≤
       1 + (m * m + 1) * ((zddSize π (familyToBool F_sh) + 1) * (3 + m * m * (m + 2))) ∧
     (312 ≤ m → 2 ^ (m / 12) ≤ zddSize π (familyToBool F_sh)) ∧
     (∀ G : OBDD (m * m), WellOrdered π G → (∀ y, evalOBDD G y = familyToBool (F_sh ∩ C) y) →
       2 ^ (m / 3) ≤ G.size) ∧
     (96 ≤ m → 2 ^ (m / 6) ≤ zddSize π (familyToBool (F_sh ∩ C)))) ∧
  (∀ {N : Nat} (π : Equiv.Perm (Fin N)) (F : SetFamily N) {B : Nat},
    zddSize π (familyToBool F) ≤ B →
    obddSize π (familyToBool F) ≤ 1 + (N + 1) * B ∧
    ∃ G : OBDD N, WellOrdered π G ∧ (∀ x, evalOBDD G x = familyToBool F x) ∧
      G.size ≤ 1 + (N + 1) * B) ∧
  (∀ {N : Nat} (π : Equiv.Perm (Fin N)) (F G : SetFamily N),
    obddSize π (familyToBool (F ∩ G)) ≤ obddSize π (familyToBool F) * obddSize π (familyToBool G))

/-- Unified `Theorems 7–12` + `Sec 3.5` OBDD transfer pillar covering all **15** ZDD operations. -/
theorem atlas_all_fifteen_operations (m : Nat) : AllFifteenOperationsSpec m :=
  ⟨nakamura24_theorem7_algebra_blowup m,
   nakamura24_theorem8_quotient_remainder_blowup m,
   nakamura24_theorem9_restrict_permit_blowup m,
   nakamura24_theorem10_nonsuperset_nonsubset_blowup m,
   nakamura24_theorem11_maximal_minimal_closure_blowup m,
   nakamura24_theorem12_minhit_blowup m,
   fun {_} π F {_} hB => bdd_poly_input_transfer π F hB,
   fun π F G => bdd_size_inter_poly_transfer π F G⟩

/-! ## Section 5: Concrete Refutations, `m = 2` Ground Truth & `Lemma 2` `+1` Negative Control -/

/-- Specification bundling the `m = 3` refutation of unguarded `F_m^♯ = P_m`, `m = 2` equality
`F_2^♯ = P_2`, `m = 2` `decide` sanity checks, and the `n = 1` `Lemma 2` `+1` separation witness. -/
def GroundTruthWitnessesSpec : Prop :=
  (witnessMinHitM3 ∈ famMinHit (paperRowColFamily 3) ∧
    witnessMinHitM3 ∉ permMat 3 ∧
    famMinHit (paperRowColFamily 3) ≠ permMat 3) ∧
  (famMinHit (paperRowColFamily 2) = permMat 2) ∧
  (evalPermMat 2 (fun idx : Fin 4 => decide (idx.val = 0 ∨ idx.val = 3)) = true ∧
    evalPermMat 2 (fun idx : Fin 4 => decide (idx.val = 1 ∨ idx.val = 2)) = true ∧
    evalPermMat 2 (fun _ : Fin 4 => false) = false ∧
    evalHW 2 (fun i : Fin 2 => decide (i.val = 0)) = true ∧
    evalHW 2 (fun i : Fin 2 => decide (i.val = 1)) = false) ∧
  (let f := familyToBool ({∅} : SetFamily 1);
    zddSize (Equiv.refl (Fin 1)) f = 1 ∧
    3 ≤ obddSize (Equiv.refl (Fin 1)) f ∧
    ¬ (obddSize (Equiv.refl (Fin 1)) f ≤ (1 + 1) * zddSize (Equiv.refl (Fin 1)) f) ∧
    obddSize (Equiv.refl (Fin 1)) f ≤ 1 + (1 + 1) * zddSize (Equiv.refl (Fin 1)) f)

/-- Unified concrete witness pillar (`m = 3` refutation, `m = 2` ground truth, `n = 1` `+1`). -/
theorem atlas_ground_truth_witnesses : GroundTruthWitnessesSpec :=
  ⟨nakamura24_minhit_m3_refutation,
   paperRowCol_minHit_eq_permMat_m2,
   witness_family_eval_decide,
   lemma2_plus_one_negative_control⟩

/-! ## Section 6: Flagship Unified Order-Independent Blow-Up Atlas -/

/-- **Nakamura–Nishino–Denzumi (`2024`) & Bryant (`1986`, `1991`) Complete Order-Independent
Blow-Up Atlas:** Bundles the Bryant OBDD foundations, ZDD–OBDD `Lemma 2`/`8`/`14`/`15` &
exact-cardinality `exactCardNet` toolkit, base exponential lower bounds (`H_m`, `evalPair`, `P_m`),
unconditional exponential blow-up theorems for all **15** ZDD family-algebra operations
(`Theorems 7–12`) plus `Sec 3.5` OBDD transfers, and the concrete `m = 3`/`m = 2`/`n = 1`
ground-truth witnesses. -/
theorem nakamura24_complete_order_independent_blowup_atlas (m : Nat) :
    (∀ n : Nat, BryantFoundationsSpec n) ∧
    ZDDCoreLemmasSpec ∧
    BaseLowerBoundsSpec m ∧
    AllFifteenOperationsSpec m ∧
    GroundTruthWitnessesSpec :=
  ⟨atlas_bryant_foundations,
   atlas_zdd_core_lemmas,
   atlas_base_lower_bounds m,
   atlas_all_fifteen_operations m,
   atlas_ground_truth_witnesses⟩

end PNP.ZDDOrderIndependentBlowupAtlas
