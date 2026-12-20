import AdmittedRow

open A398589 A398589.Certificate

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def packedData : ℕ := 0x3845376435893465374835643a7534963845376435a8346537493564378534963745386435973465384736543

private def data (index : ℕ) : ℕ := (packedData >>> (4 * index)) &&& 15


theorem A398589.row3NoPeriod :
    ∀ p, 0 < p → ∃ j, row 3 (j + p) ≠ row 3 j := by
  apply noPeriod data (cut := 57) (period := 32) (bound := 10) (t := 2) (u := 2)
  · decide
  · decide +kernel
  · decide
  · decide +kernel

#print axioms A398589.row3NoPeriod
