import PNP.BinaryUnaryUnpair
import PNP.BinarySubroutineComposition
import PNP.SelectedListDecoder

/-! Literal candidate tables from source/selector-response.txt. Execution theorems
are proved separately; this file only supplies the proposed numerical tables. -/


namespace PNP.PromotionSelectorCandidate

open PNP.BinaryMachine

abbrev Row := List PNP.BinaryMachine.Instruction

def bad : PNP.BinaryMachine.Instruction := (0, 0)

def same (q op : Nat) : Row :=
  [(q, op), (q, op), (q, op)]

def haltRow : Row := same 0 0

/--
Input:  B 1^n B 1^h B 1^t B R
Output: B 1^t B B B B^(n+h) R
Entry 0; caller-owned exit 15.
-/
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

/--
Input:  B 1^n B 1^h B 1^t B R
Output: B 1^h B B B B^(n+t) R
Entry 0; caller-owned exit 18.
-/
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

def tailCost (n h t : Nat) : Nat :=
  (2*n + 2*h + 10)*t + 4*n + 4*h + 11

def headCost (n h t : Nat) : Nat :=
  (2*n + 10)*h + 4*n + 4*t + 11

/--
For c > 0:
  B 1^c B R  ->  B 1^(c-1) B B R.
Entry 0; caller-owned exit 5.
No following data moves; one cell becomes blank reserve.
-/
def preparedPred (exitRow : Row) : Program :=
  [ [(1,2), bad, bad],
    [(2,1), bad, (1,2)],
    [bad, bad, (3,3)],
    same 4 1,
    [(5,3), bad, (4,1)],
    exitRow ]

def predCost (c : Nat) : Nat := 2*c + 4

end PNP.PromotionSelectorCandidate

namespace PNP.PromotionSelectorCandidate

open PNP.BinaryMachine
open PNP.BinarySubroutineComposition

/-- Relocate a source table, then install one global continuation row. -/
def plug (offset : Nat) (p : Program)
    (port next op : Nat) : Program :=
  (relocate offset p).set port [(next, op)]

def unpairBlock : Program :=
  PNP.BinaryUnaryUnpair.programWithExit []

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

/--
One fixed 265-row table.

Block starts:
  tail predecessor 16, tail unpairer 22, tail promotion 123;
  head predecessor 139, head unpairer 145, head promotion 246.
-/
def selector (presentRow absentRow : Row) : Program :=
  selectorDriver presentRow absentRow ++
  plug 16  (preparedPred [])   5  22  3 ++
  plug 22  unpairBlock         8  123 3 ++
  plug 123 (tailPromotion [])  15 7   1 ++
  plug 139 (preparedPred [])   5  145 3 ++
  plug 145 unpairBlock         8  246 3 ++
  plug 246 (headPromotion [])  18 9   1

def selectorProgram : Program :=
  selector haltRow haltRow

def selectorCode : Nat :=
  Encodable.encode selectorProgram

end PNP.PromotionSelectorCandidate
