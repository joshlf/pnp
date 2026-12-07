import PNP.IndexedBoolReaderForward
import PNP.IndexedBoolReaderCapture
import PNP.IndexedBoolReaderRestore
import PNP.IndexedBoolReaderBounds

/-! The literal restoring reader: exact execution on all prepared unary indices
and Boolean words, with arbitrary caller exits and exterior frames. -/
namespace PNP.IndexedBoolReader
open PNP.BinaryMachine PNP.ClockedSearch PNP.IndexedBoolReaderCandidate
open PNP.IndexedBoolReaderCore PNP.IndexedBoolReaderLayout
open PNP.BinaryCounter (executes_trans)

/-- Execution lemma for the out-of-bounds case when the indexed reader reaches the end of the word while `m + 1` index markers remain, entering the `none` return path. -/
 theorem word_ended (ar fr tr : Row) (j m : Nat) (u : Word) (L R : List Symbol) :
    Executes (step (programWithExits ar fr tr)) (checkpoint j (m+1) u [] L R)
      (j+m+u.length+4) (gap (base none) j (m+1) u [] L R) := by
  have h := executes_trans (PNP.IndexedBoolReaderForward.seek_one ar fr tr j m u [] L R)
    (PNP.IndexedBoolReaderCapture.word_ended_at_gap ar fr tr j (m+1) u L R)
  convert h using 1

/-- At min(index,length), either capture path returns exactly the optional
indexed value, including equality, out-of-range and empty-word cases. -/
theorem capture_at (ar fr tr : Row) (i : Nat) (xs : Word) (L R : List Symbol) :
    let k := min i xs.length
    Executes (step (programWithExits ar fr tr))
      (checkpoint k (i-k) (xs.take k) (xs.drop k) L R) (i+k+3)
      (gap (base xs[i]?) k (i-k) (xs.take k) (xs.drop k) L R) := by
  dsimp only
  by_cases hi : i≤xs.length
  · simpa only [Nat.min_eq_left hi,Nat.sub_self,List.length_take,List.head?_drop] using
      PNP.IndexedBoolReaderCapture.index_ended ar fr tr i (xs.take i) (xs.drop i) L R
  · have hlen : xs.length≤i := by omega
    have hr : i-xs.length-1+1=i-xs.length := by omega
    have hnone : xs[i]?=none := List.getElem?_eq_none hlen
    have h := word_ended ar fr tr xs.length (i-xs.length-1) xs L R
    rw [hr] at h
    have hc : xs.length+(i-xs.length-1)+xs.length+4=i+xs.length+3 := by omega
    rw [hc] at h
    simpa only [Nat.min_eq_right hlen,List.take_length,List.drop_length,hnone] using h

/-- The unchanged proposed execution contract is fully discharged. -/
theorem intended_read : IntendedRead := by
  intro ar fr tr i xs L R
  let k := min i xs.length
  have hki : k≤i := Nat.min_le_left _ _
  have hkx : k≤xs.length := Nat.min_le_right _ _
  have hu : (xs.take k).length=k := by simp only [List.length_take,Nat.min_eq_left hkx]
  have ha := PNP.IndexedBoolReaderForward.arrives ar fr tr i k xs L R hki hkx
  have hc := capture_at ar fr tr i xs L R
  have hr := PNP.IndexedBoolReaderRestore.restores ar fr tr xs[i]? k (i-k)
    (xs.take k) (xs.drop k) L R hu
  rw [show k+(i-k)=i by omega,List.take_append_drop] at hr
  have h := executes_trans ha (executes_trans hc hr)
  change Executes _ _ _ (IndexedBoolReaderCandidate.final i xs L R) at h
  convert h using 1
  unfold cost
  dsimp only [k]
  ring

/-- Re-exports the explicit quadratic step-count bound `IntendedBound` for `IndexedBoolReader`. -/
 theorem intended_bound : IntendedBound := PNP.IndexedBoolReaderBounds.intended_bound

/-- Exactly the same number of ordinary Mathlib TM0 moves and writes. -/
theorem actual_moves (ar fr tr : Row) (i : Nat) (xs : Word) (L R : List Symbol) :
    Executes (Turing.TM0.step (machine (programWithExits ar fr tr)))
      (toConfig (IndexedBoolReaderCandidate.initial i xs L R)) (cost i xs.length)
      (toConfig (IndexedBoolReaderCandidate.final i xs L R)) :=
  executes_toTM0 _ (intended_read ar fr tr i xs L R)

/-- Empty standalone ports are absorbing; larger budgets preserve the exact
physical count and the optional answer's label, not a Boolean tape output. -/
theorem prepared_run (i : Nat) (xs : Word) (L R : List Symbol)
    (fuel : Nat) (hf : cost i xs.length≤fuel) :
    boundedRun program fuel (IndexedBoolReaderCandidate.initial i xs L R)=
      (IndexedBoolReaderCandidate.final i xs L R,cost i xs.length) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (intended_read [] [] [] i xs L R)
    (standalone_exit xs[i]? _).1 fuel hf

/-- Numeric decoding of this actual finite table has the same prepared run.
This is not an ordinary-input initializer for the prepared reader layout. -/
theorem code_prepared_run (i : Nat) (xs : Word) (L R : List Symbol)
    (fuel : Nat) (hf : cost i xs.length≤fuel) :
    boundedRun (decodeProgram code) fuel (IndexedBoolReaderCandidate.initial i xs L R)=
      (IndexedBoolReaderCandidate.final i xs L R,cost i xs.length) := by
  rw [code,decodeProgram_encode]
  exact prepared_run i xs L R fuel hf

end PNP.IndexedBoolReader
