import AdmittedRow

open A398589 A398589.Certificate

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def packedData : ℕ := 0x1aa3a4c55a1ec394ca72505598ed61548324e57adc6414ed524c562ce8794ca724e54196d615473212583d663950c524c53b5c8594ca3b12541a0d3956a321253b1e67150a3a4c55b588394cf4b945598e86152d328e543d66494ec520c56b8eb494c8628e5799a941567329c562506395ed52cc53a12e614ca3ad05499ed3954832d253b986415aa3a4c55a1ec394ca6a505598ee61548324e57ada6414ee524c562ce8794ca6a4e54196e61547321257b5663950c524c53b968694ca3b125419eb395ca3250569d865954941cc5

private def data (index : ℕ) : ℕ := (packedData >>> (5 * index)) &&& 31


theorem A398589.row5NoPeriod :
    ∀ p, 0 < p → ∃ j, row 5 (j + p) ≠ row 5 j := by
  apply noPeriod data (cut := 114) (period := 216) (bound := 16) (t := 2) (u := 1)
  · decide
  · decide +kernel
  · decide
  · decide +kernel

#print axioms A398589.row5NoPeriod
