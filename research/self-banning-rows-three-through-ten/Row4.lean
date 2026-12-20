import AdmittedRow

open A398589 A398589.Certificate

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def packedData : ℕ := 0x64a5894675d4c86547b9a456874c5964a7584b69547a8645c97465a84b7564c9854a67b45986475ca468574b9654ca78456b9475864ac57496854ba7645c89465b74a8564c9754b6a8459764c58a467594b86547da9456874b5c6497584a6b54798645ca7465b8497564ac854b67945a86475c9468574ba654c978456ba475864c9574a6854b97645c8a465b7498564da754c69845b764a5894675d4b86547c9a456874b5964a7584c69547a8645b97465a84c7564b9854a67c45986475ba468574d9654ba78456c9475864ab57496854ca7645b894657c4a85647b95486a745c96485b746a59487654

private def data (index : ℕ) : ℕ := (packedData >>> (4 * index)) &&& 15


theorem A398589.row4NoPeriod :
    ∀ p, 0 < p → ∃ j, row 4 (j + p) ≠ row 4 j := by
  apply noPeriod data (cut := 167) (period := 300) (bound := 13) (t := 3) (u := 1)
  · decide
  · decide +kernel
  · decide
  · decide +kernel

#print axioms A398589.row4NoPeriod
