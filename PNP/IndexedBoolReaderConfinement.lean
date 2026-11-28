import PNP.IndexedBoolReaderConfinementForward
import PNP.IndexedBoolReaderConfinementCapture
import PNP.IndexedBoolReaderRestoreConfinement
import PNP.IndexedBoolReader

/-!
# End-to-End Trace Confinement for the Indexed Boolean Reader

Combines forward, capture, and restoration confinement into a single theorem
(`intended_read_confined`, `every_prefix`) showing that the entire physical
execution of `PNP.IndexedBoolReaderCandidate` on index `i` and word `xs` stays
strictly inside `[L.length, L.length + i + 3 + min i xs.length]` and preserves
the exact represented tape `span` at every intermediate step.
-/
namespace PNP.IndexedBoolReaderConfinement
open PNP.BinaryMachine PNP.ClockedSearch PNP.IndexedBoolReaderCandidate
open PNP.IndexedBoolReaderCore PNP.IndexedBoolReaderLayout
open PNP.IndexedBoolReaderConfinementCore

/-- Confined word-exhausted capture from `checkpoint j (m + 1)` when the suffix
is empty (`[]`): seeks to the gap and probes the right delimiter within
`[L.length, L.length + j + m + u.length + 4]`. -/
 theorem word_ended (ar fr tr : Row) (j m : Nat) (u : Word) (L R : List Symbol) :
    Confined (programWithExits ar fr tr) L.length (L.length+j+m+u.length+4)
      (checkpoint j (m+1) u [] L R) (j+m+u.length+4)
      (gap (base none) j (m+1) u [] L R) := by
  have hs := (PNP.IndexedBoolReaderConfinementForward.seek_one ar fr tr j m u [] L R).mono
    (Nat.le_refl _) (show L.length+j+m+u.length+3≤L.length+j+m+u.length+4 by omega)
  have hc := PNP.IndexedBoolReaderConfinementCapture.word_ended_at_gap ar fr tr j (m+1) u L R
  have he : L.length+j+(m+1)+u.length+3=L.length+j+m+u.length+4 := by omega
  rw [he] at hc
  convert hs.trans hc using 1

/-- Unified confined capture from checkpoint `k = min i xs.length`: handles both
`i ≤ xs.length` (index exhausted) and `xs.length < i` (word exhausted) in
`i + k + 3` steps within `[L.length, L.length + i + k + 3]`. -/
 theorem capture_at (ar fr tr : Row) (i : Nat) (xs : Word) (L R : List Symbol) :
    let k := min i xs.length
    Confined (programWithExits ar fr tr) L.length (L.length+i+k+3)
      (checkpoint k (i-k) (xs.take k) (xs.drop k) L R) (i+k+3)
      (gap (base xs[i]?) k (i-k) (xs.take k) (xs.drop k) L R) := by
  dsimp only
  by_cases hi : i≤xs.length
  · simpa only [Nat.min_eq_left hi,Nat.sub_self,List.length_take,List.head?_drop] using
      PNP.IndexedBoolReaderConfinementCapture.index_ended ar fr tr i (xs.take i) (xs.drop i) L R
  · have hlen : xs.length≤i := by omega
    have hr : i-xs.length-1+1=i-xs.length := by omega
    have hnone : xs[i]?=none := List.getElem?_eq_none hlen
    have h := word_ended ar fr tr xs.length (i-xs.length-1) xs L R
    rw [hr] at h
    have hc : xs.length+(i-xs.length-1)+xs.length+4=i+xs.length+3 := by omega
    have hb : L.length+xs.length+(i-xs.length-1)+xs.length+4=L.length+i+xs.length+3 := by omega
    rw [hc,hb] at h
    simpa only [Nat.min_eq_right hlen,List.take_length,List.drop_length,hnone] using h

/-- End-to-end `Confined` trace certificate for `programWithExits ar fr tr` from
`initial i xs L R` to `final i xs L R` in `cost i xs.length` steps, certifying
both head confinement and exact span preservation. -/
theorem intended_read_confined (ar fr tr : Row) (i : Nat) (xs : Word) (L R : List Symbol) :
    Confined (programWithExits ar fr tr) L.length (L.length+i+3+min i xs.length)
      (IndexedBoolReaderCandidate.initial i xs L R) (cost i xs.length)
      (IndexedBoolReaderCandidate.final i xs L R) := by
  let k := min i xs.length
  have hki : k≤i := Nat.min_le_left _ _
  have hkx : k≤xs.length := Nat.min_le_right _ _
  have hu : (xs.take k).length=k := by simp only [List.length_take,Nat.min_eq_left hkx]
  have ha := PNP.IndexedBoolReaderConfinementForward.arrives ar fr tr i k xs L R hki hkx
  have hc := capture_at ar fr tr i xs L R
  have hr := (PNP.IndexedBoolReaderRestoreConfinement.restores ar fr tr xs[i]? k (i-k)
    (xs.take k) (xs.drop k) L R hu).mono (Nat.le_refl _)
      (show L.length+(k+(i-k))+k+2≤L.length+i+k+3 by omega)
  rw [show k+(i-k)=i by omega,List.take_append_drop] at hr
  have h := ha.trans (hc.trans hr)
  change Confined _ _ _ _ _ (IndexedBoolReaderCandidate.final i xs L R) at h
  convert h using 1
  · dsimp only [k]; omega
  · unfold cost
    dsimp only [k]
    ring

/-- Explicit prefix quantification: every configuration `c` reached at any step
`t ≤ cost i xs.length` keeps `c.2.1.length` inside
`[L.length, L.length + i + 3 + min i xs.length]`. -/
theorem every_prefix (ar fr tr : Row) (i : Nat) (xs : Word) (L R : List Symbol)
    (t : Nat) (c : Config) (ht : t≤cost i xs.length)
    (hc : Executes (step (programWithExits ar fr tr))
      (IndexedBoolReaderCandidate.initial i xs L R) t c) :
    L.length≤c.2.1.length ∧ c.2.1.length≤L.length+i+3+min i xs.length :=
  ((intended_read_confined ar fr tr i xs L R).prefix_bounds ht hc).1

end PNP.IndexedBoolReaderConfinement
