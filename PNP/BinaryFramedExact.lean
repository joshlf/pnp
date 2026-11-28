import PNP.BinaryFramedCall
import PNP.BinaryFramedWeighted

/-!
# Exact Complete Returning-Call Step Ledger (`PNP.BinaryFramedExact`)

This module combines entry (`BinaryFramedEntry.enters`), exact opcode-weighted
simulation (`BinaryFramedWeighted.simulates_exact`), terminal entry
(`BinaryFramedCall.terminal_entry`), and full scratch cleanup
(`BinaryFramedReturn.cleans`) to obtain the exact step count `totalCost` of a
framed returning call (`returns_exact`, `actual_moves_exact`), together with
its linear upper bounds `4 * H + 10 * max n 1 + 15 * t + 11 ≤ 20 * (H + n + 2)`
(`ledger_bound`, `external_bound`).

**Scope boundary:** `returns_exact` requires the source program `p` to halt
within `t ≤ H` steps from `initial x`; no timeout handling or input-layout
validation is performed by the framed-call wrapper.
-/
namespace PNP.BinaryFramedExact
open PNP.BinaryMachine PNP.ClockedSearch PNP.FramedCallCandidate PNP.FramedCallLayout
open PNP.BinaryFramedWeighted
open PNP.BinaryCounter (executes_trans)

/-- Exact total step count of a framed returning call: entry (`2 * H + 4`),
weighted source simulation (`k`), terminal entry + fixed cleanup overhead (`9`),
left-edge search (`2 * c.2.1.length`), interval sweep (`8 * width c`), and
anchor return (`2 * lg`). -/
def totalCost (H k : Nat) (c : Config) (lg : Nat) : Nat :=
  2*H+4+k+2*c.2.1.length+8*width c+2*lg+9

/-- Intermediate linear bound on `totalCost` before substituting `t ≤ H`:
`totalCost ≤ 4 * H + 10 * max n 1 + 15 * t + 11`. -/
theorem ledger_bound (H t n k lg : Nat) (c : Config) (hk : k≤5*t)
    (hlg : lg≤H) (hw : width c≤max n 1+t) :
    totalCost H k c lg≤4*H+10*max n 1+15*t+11 := by
  have hl : c.2.1.length+1≤width c := by unfold width; omega
  unfold totalCost
  omega

/-- Coarse external bound when `t ≤ H`:
`4 * H + 10 * max n 1 + 15 * t + 11 ≤ 20 * (H + n + 2)`. -/
theorem external_bound (H t n : Nat) (ht : t≤H) :
    4*H+10*max n 1+15*t+11≤20*(H+n+2) := by
  have hn : max n 1≤n+1 := by omega
  omega

/-- Complete exact-ledger returning-call theorem for `compile p fr tr`: when
`p` halts on `x` in `t ≤ H` steps at `c`, the compiled call finishes at
`finished p H x (decide (haltOutput p c = some true)) L R` in exact step count
`totalCost H (traceWeight p (initial x) t) c lg`, preserving caller exit rows
`fr, tr` and exterior frames `L, R`. -/
theorem returns_exact (p : Program) (fr tr : Row) (x : Word) (H t : Nat)
    (c : Config) (old : Symbol) (L R : List Symbol) (hp : 0<p.length) (ht : t≤H)
    (he : Executes (step p) (initial x) t c) (hs : step p c=none) :
    ∃ lg rg, lg≤H ∧ rg≤H+1 ∧ H≤t+lg ∧ H+1≤t+rg ∧
      width c≤max x.length 1+t ∧ width c+lg+rg=2*H+max x.length 1+1 ∧
      totalCost H (traceWeight p (initial x) t) c lg≤4*H+10*max x.length 1+15*t+11 ∧
      totalCost H (traceWeight p (initial x) t) c lg≤20*(H+x.length+2) ∧
      Executes (step (compile p fr tr)) (prepared H x old L R)
        (totalCost H (traceWeight p (initial x) t) c lg)
        (finished p H x (decide (haltOutput p c=some true)) L R) := by
  obtain ⟨lg,rg,hlg,hrg,hleft,hright,hw,hsize,hrun⟩ :=
    simulates_exact p fr tr he H (H+1) old L R ht (by omega)
  rw [width_initial] at hw hsize
  have hsize' : width c+lg+rg=2*H+max x.length 1+1 := by omega
  have hq : c.1<p.length := PNP.BinaryBooleanize.final_label_lt p he hp
  have henter := PNP.BinaryFramedEntry.enters p fr tr H x old L R
  have hterm := PNP.BinaryFramedCall.terminal_entry p fr tr c lg rg old L R hq hs
  have hclean := PNP.BinaryFramedReturn.cleans p fr tr
    (decide (haltOutput p c=some true)) c lg rg old L R (by omega)
  have h := executes_trans henter (executes_trans hrun (Executes.next hterm hclean))
  have hb := ledger_bound H t x.length (traceWeight p (initial x) t) lg c
    (traceWeight_le p (initial x) t) hlg hw
  refine ⟨lg,rg,hlg,hrg,hleft,hright,hw,hsize',hb,
    hb.trans (external_bound H t x.length ht),?_⟩
  have hc : (2*H+4)+(traceWeight p (initial x) t+
      (2*c.2.1.length+8*width c+2*lg+8+1))=
      totalCost H (traceWeight p (initial x) t) c lg := by unfold totalCost; omega
  rw [hc] at h
  simpa only [hsize',finished,blanks,List.singleton_append,List.cons_append,List.nil_append] using h

/-- Lifts `returns_exact` directly to Mathlib's `Turing.TM0.step` semantics,
halting at the caller exit row before executing it. -/
theorem actual_moves_exact (p : Program) (fr tr : Row) (x : Word) (H t : Nat)
    (c : Config) (old : Symbol) (L R : List Symbol) (hp : 0<p.length) (ht : t≤H)
    (he : Executes (step p) (initial x) t c) (hs : step p c=none) :
    ∃ lg, totalCost H (traceWeight p (initial x) t) c lg≤20*(H+x.length+2) ∧
      Executes (Turing.TM0.step (machine (compile p fr tr)))
        (toConfig (prepared H x old L R))
        (totalCost H (traceWeight p (initial x) t) c lg)
        (toConfig (finished p H x (decide (haltOutput p c=some true)) L R)) := by
  obtain ⟨lg,_,_,_,_,_,_,_,_,hb,h⟩ := returns_exact p fr tr x H t c old L R hp ht he hs
  exact ⟨lg,hb,executes_toTM0 _ h⟩

end PNP.BinaryFramedExact
