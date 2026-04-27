import Mathlib

import Crypto.Primes.P521
import Crypto.Curves.Decidable
import Crypto.Curves.PointMult
import Crypto.Curves.NistCurve

import Crypto.Tactic.NormPoint

open WeierstrassCurve Affine Point

section P521_curve_demo

open NIST
open FIPS

set_option linter.style.longLine false
set_option maxRecDepth 768
set_option exponentiation.threshold 768

abbrev p521Param : ECCurveParam (ZMod p521) where
  a           := -3
  b           := 1093849038073734274511112390766805569936207598951683748994586394495953116150735016013708737573759623248592132296706313309438452531591012912142327488478985984
  basePoint   := (2661740802050217063228768716723360960729859168756973147706671368418802944996427808491545080627771902352094241225065558662157113545570916814161637315895999846,
                  3757180025770020463545507224491183603594455134769762486694567779615544477440556316691234405012945539562144444537289428522585666729196580810124344277578376784)
  orderOfBase := order_p521

#check (Nonsingular ⟨0, 0, 0, p521Param.a, p521Param.b⟩ p521Param.basePoint.1 p521Param.basePoint.2)

#eval smult p521Param.orderOfBase (Point.some
  p521Param.basePoint.1
  p521Param.basePoint.2
  (show Nonsingular ⟨0, 0, 0, p521Param.a, p521Param.b⟩
      p521Param.basePoint.1 p521Param.basePoint.2 by
    rw [nonsingular_iff, equation_iff]
    decide))

instance curve_p521 : ECCurve p521Param where
  isValidOrder := by
    apply addOrderOf_eq_prime
    · rw [← smult_eq_nsmul]
      simp only [order_p521]
      norm_point
    · simp

end P521_curve_demo
