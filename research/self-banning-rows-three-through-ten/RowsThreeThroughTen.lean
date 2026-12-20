import Row3
import Row4
import Row5
import Row6
import Row7
import Row8
import Row9
import Row10

theorem A398589.rowsThreeThroughTenNoPeriod (k : ℕ) (hlo : 3 ≤ k) (hhi : k ≤ 10) :
    ∀ p, 0 < p → ∃ j, row k (j + p) ≠ row k j := by
  interval_cases k
  · exact row3NoPeriod
  · exact row4NoPeriod
  · exact row5NoPeriod
  · exact row6NoPeriod
  · exact row7NoPeriod
  · exact row8NoPeriod
  · exact row9NoPeriod
  · exact row10NoPeriod

#print axioms A398589.rowsThreeThroughTenNoPeriod
