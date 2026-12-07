import PNP.BinaryUnaryUnpair
import PNP.BinarySubroutineComposition
import PNP.SelectedListDecoder

/-!
# Promotion and Optional-Selector Machine Tables

Defines the concrete three-symbol `TM0` transition tables for the unary
promotion subroutines (`tailPromotion`, `headPromotion`), the six-state
prepared-source predecessor (`preparedPred`), and the assembled 265-state
optional list selector (`selector`), together with their closed-form step-cost
expressions (`tailCost`, `headCost`, `predCost`).

## Scope and modeling boundaries
- This file supplies only the literal finite transition tables and cost
  definitions; execution and runtime correctness theorems are proved separately
  in `PNP.BinaryUnaryPromotion`, `PNP.BinaryPreparedPredecessor`, and
  `PNP.BinaryOptionalSelector`.
-/


namespace PNP.PromotionSelectorCandidate

open PNP.BinaryMachine

/-- Single three-symbol state transition row (`List Instruction`). -/
abbrev Row := List PNP.BinaryMachine.Instruction

/-- Sentinel halt instruction `(0, 0)` used in unreachable transition cells. -/
def bad : PNP.BinaryMachine.Instruction := (0, 0)

/-- Builds a uniform transition row applying `(q, op)` on all three tape symbols. -/
def same (q op : Nat) : Row :=
  [(q, op), (q, op), (q, op)]

/-- Standard halting row `(0, 0)` across all three tape symbols. -/
def haltRow : Row := same 0 0

/-- Sixteen-state tail-promotion subroutine with caller-owned exit row `15`:
rewrites `B 1^n B 1^h B 1^t B R` into `B 1^t B B B B^(n+h) R` in `tailCost n h t`
steps. -/
def tailPromotion (exitRow : Row) : Program :=
  [ [(1,2), bad, bad],             -- 0: enter
    [(3,4), bad, (2,4)],           -- 1: mark source field
    same 1 2,                     -- 2: advance
    same 4 2,                     -- 3: cross marked separator
    [(6,4), bad, (5,4)],           -- 4: mark head field
    same 4 2,                     -- 5: advance
    same 7 2,                     -- 6: reach tail field
    [(12,1), (7,2), (8,4)],        -- 7: find/mark next source one
    same 9 1,                     -- 8: start returning across gap
    [(10,2), (9,1), (10,2)],       -- 9: return to left edge of gap
    [bad, (11,5), bad],            -- 10: fill first gap position
    same 7 2,                     -- 11: advance to next gap position
    [(15,3), (13,3), (14,1)],      -- 12: erase gap / start output return
    same 12 1,                    -- 13: move after erasing
    [(15,3), bad, (14,1)],         -- 14: return across output ones
    exitRow ]

/-- Nineteen-state head-promotion subroutine with caller-owned exit row `18`:
rewrites `B 1^n B 1^h B 1^t B R` into `B 1^h B B B B^(n+t) R` in `headCost n h t`
steps. -/
def headPromotion (exitRow : Row) : Program :=
  [ [(1,2), bad, bad],             -- 0: enter
    [(3,4), bad, (2,4)],           -- 1: mark source and separator
    same 1 2,                     -- 2: advance
    same 4 2,                     -- 3: reach head field
    [(5,2), bad, (4,2)],           -- 4: scan preserved head field
    [(7,1), bad, (6,4)],           -- 5: mark tail field
    same 5 2,                     -- 6: advance
    [(9,1), (8,3), bad],           -- 7: erase tail markers
    same 7 1,                     -- 8: move after erasing
    [bad, (10,2), (9,1)],          -- 9: return over head to marked gap
    [(15,1), (10,2), (11,4)],      -- 10: find/mark next source one
    same 12 1,                    -- 11: start returning across gap
    [(13,2), (12,1), (13,2)],      -- 12: return to left edge of gap
    [bad, (14,5), bad],            -- 13: fill first gap position
    same 10 2,                    -- 14: advance
    [(18,3), (16,3), (17,1)],      -- 15: erase gap / output return
    same 15 1,                    -- 16: move after erasing
    [(18,3), bad, (17,1)],         -- 17: return across output ones
    exitRow ]

/-- Exact physical step count for `tailPromotion` on fields of lengths `n`, `h`, `t`. -/
def tailCost (n h t : Nat) : Nat :=
  (2*n + 2*h + 10)*t + 4*n + 4*h + 11

/-- Exact physical step count for `headPromotion` on fields of lengths `n`, `h`, `t`. -/
def headCost (n h t : Nat) : Nat :=
  (2*n + 10)*h + 4*n + 4*t + 11

/-- Six-state prepared-source unary predecessor with caller-owned exit row `5`:
for `c > 0`, rewrites `B 1^c B R` into `B 1^(c-1) B B R` in `predCost c` steps
without shifting `R`. -/
def preparedPred (exitRow : Row) : Program :=
  [ [(1,2), bad, bad],
    [(2,1), bad, (1,2)],
    [bad, bad, (3,3)],
    same 4 1,
    [(5,3), bad, (4,1)],
    exitRow ]

/-- Exact physical step count `2 * c + 4` of `preparedPred` on positive `c`. -/
def predCost (c : Nat) : Nat := 2*c + 4

end PNP.PromotionSelectorCandidate

namespace PNP.PromotionSelectorCandidate

open PNP.BinaryMachine
open PNP.BinarySubroutineComposition

/-- Relocates subroutine `p` by `offset` states and installs a single global
continuation instruction `(next, op)` at local port `port`. -/
def plug (offset : Nat) (p : Program)
    (port next op : Nat) : Program :=
  (relocate offset p).set port [(next, op)]

/-- Unary unpairing block (`BinaryUnaryUnpair.programWithExit []`) with empty
exit port `8` ready to be plugged into `selector`. -/
def unpairBlock : Program :=
  PNP.BinaryUnaryUnpair.programWithExit []

/-- Sixteen-state selector driver loop controlling index marking, mode
selection (`tail` vs `head`), index restoration, and caller exit ports `12`
(present) and `15` (absent). -/
def selectorDriver (presentRow absentRow : Row) : Program :=
  [ [(1,2), bad, bad],             -- 0: loop anchor
    [(4,2), (1,2), (2,4)],         -- 1: scan index; select mode
    same 3 2,                     -- 2: advance after marking
    [(5,2), bad, (3,2)],           -- 3: tail-mode scan to code
    [(11,1), bad, (139,1)],        -- 4: head-mode code test
    [(11,1), bad, (16,1)],         -- 5: tail-mode code test
    [],                           -- 6: unused
    [(0,3), (7,1), (7,1)],         -- 7: return to loop, keep markers
    [],                           -- 8: unused
    [(12,3), (10,5), (9,1)],       -- 9: restore index; present exit
    same 9 1,                     -- 10: move after restoration
    same 13 1,                    -- 11: start absent return
    presentRow,                   -- 12
    [(15,3), (14,5), (13,1)],      -- 13: restore index; absent exit
    same 13 1,                    -- 14: move after restoration
    absentRow ]                   -- 15

/-- Fixed 265-row optional list selector assembled from `selectorDriver` (0..15),
tail predecessor (16), tail unpairer (22), tail promotion (123), head
predecessor (139), head unpairer (145), and head promotion (246). -/
def selector (presentRow absentRow : Row) : Program :=
  selectorDriver presentRow absentRow ++
  plug 16  (preparedPred [])   5  22  3 ++
  plug 22  unpairBlock         8  123 3 ++
  plug 123 (tailPromotion [])  15 7   1 ++
  plug 139 (preparedPred [])   5  145 3 ++
  plug 145 unpairBlock         8  246 3 ++
  plug 246 (headPromotion [])  18 9   1

/-- Standalone 265-state selector with halting rows installed at ports `12` and `15`. -/
def selectorProgram : Program :=
  selector haltRow haltRow

/-- Natural-number program code of `selectorProgram` under `Encodable`. -/
def selectorCode : Nat :=
  Encodable.encode selectorProgram

end PNP.PromotionSelectorCandidate
