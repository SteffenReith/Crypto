import Mathlib

import Crypto.Primes.P384
import Crypto.Curves.Decidable
import Crypto.Curves.PointMult
import Crypto.Curves.NistCurve

import Crypto.Tactic.NormPoint

open WeierstrassCurve Affine Point

section P384_curve_demo

open NIST
open FIPS

set_option linter.style.longLine false
set_option exponentiation.threshold 768

abbrev p384Param : ECCurveParam (ZMod p384) where
  a           := -3
  b           := 27580193559959705877849011840389048093056905856361568521428707301988689241309860865136260764883745107765439761230575
  basePoint   := (26247035095799689268623156744566981891852923491109213387815615900925518854738050089022388053975719786650872476732087,
                  8325710961489029985546751289520108179287853048861315594709205902480503199884419224438643760392947333078086511627871)
  orderOfBase := order_p384

#check (Nonsingular ⟨0, 0, 0, p384Param.a, p384Param.b⟩ p384Param.basePoint.1 p384Param.basePoint.2)

#eval smult p384Param.orderOfBase (Point.some
  p384Param.basePoint.1
  p384Param.basePoint.2
  (show Nonsingular ⟨0, 0, 0, p384Param.a, p384Param.b⟩
      p384Param.basePoint.1 p384Param.basePoint.2 by
    rw [nonsingular_iff, equation_iff]
    decide))

instance curve_p384 : ECCurve p384Param where
  isValidOrder := by
    apply addOrderOf_eq_prime
    · rw [← smult_eq_nsmul]
      simp only [order_p384]
      norm_point
    · simp

end P384_curve_demo
