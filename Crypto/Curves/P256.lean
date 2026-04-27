import Mathlib

import Crypto.Primes.P256
import Crypto.Curves.Decidable
import Crypto.Curves.PointMult
import Crypto.Curves.NistCurve

import Crypto.Tactic.NormPoint

open WeierstrassCurve Affine Point

section P256_curve_demo

open NIST
open FIPS

abbrev p256Param : ECCurveParam (ZMod p256) where
  a           := -3
  b           := 41058363725152142129326129780047268409114441015993725554835256314039467401291
  basePoint   := (48439561293906451759052585252797914202762949526041747995844080717082404635286,
                  36134250956749795798585127919587881956611106672985015071877198253568414405109)
  orderOfBase := order_p256

#check (Nonsingular ⟨0, 0, 0, p256Param.a, p256Param.b⟩ p256Param.basePoint.1 p256Param.basePoint.2)

#eval smult p256Param.orderOfBase (Point.some
  p256Param.basePoint.1
  p256Param.basePoint.2
  (show Nonsingular ⟨0, 0, 0, p256Param.a, p256Param.b⟩
      p256Param.basePoint.1 p256Param.basePoint.2 by
    rw [nonsingular_iff, equation_iff]
    decide))

instance curve_p256 : ECCurve p256Param where
  isValidOrder := by
    apply addOrderOf_eq_prime
    · rw [← smult_eq_nsmul]
      simp only [order_p256]
      norm_point
    · simp

end P256_curve_demo
