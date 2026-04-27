import Mathlib

import Crypto.Primes.P224
import Crypto.Curves.Decidable
import Crypto.Curves.PointMult
import Crypto.Curves.NistCurve

import Crypto.Tactic.NormPoint

open WeierstrassCurve Affine Point

section P224_curve_demo

open NIST
open FIPS

abbrev p224Param : ECCurveParam (ZMod p224) where
  a           := -3
  b           := 18958286285566608000408668544493926415504680968679321075787234672564
  basePoint   := (19277929113566293071110308034699488026831934219452440156649784352033,
                  19926808758034470970197974370888749184205991990603949537637343198772)
  orderOfBase := order_p224

#check (Nonsingular ⟨0, 0, 0, p224Param.a, p224Param.b⟩ p224Param.basePoint.1 p224Param.basePoint.2)

#eval smult p224Param.orderOfBase (Point.some
  p224Param.basePoint.1
  p224Param.basePoint.2
  (show Nonsingular ⟨0, 0, 0, p224Param.a, p224Param.b⟩
      p224Param.basePoint.1 p224Param.basePoint.2 by
    rw [nonsingular_iff, equation_iff]
    decide))

instance curve_p224 : ECCurve p224Param where
  isValidOrder := by
    apply addOrderOf_eq_prime
    · rw [← smult_eq_nsmul]
      simp only [order_p224]
      norm_point
    · simp

end P224_curve_demo
