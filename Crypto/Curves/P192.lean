import Mathlib

import Crypto.Primes.P192
import Crypto.Curves.Decidable
import Crypto.Curves.PointMult
import Crypto.Curves.NistCurve

import Crypto.Tactic.NormPoint

open WeierstrassCurve Affine Point

section P192_curve_demo

open NIST
open FIPS

abbrev p192Param : ECCurveParam (ZMod p192) where
  a           := -3
  b           := 2455155546008943817740293915197451784769108058161191238065
  basePoint   := (602046282375688656758213480587526111916698976636884684818,
                  174050332293622031404857552280219410364023488927386650641)
  orderOfBase := order_p192

#check (Nonsingular ⟨0, 0, 0, p192Param.a, p192Param.b⟩ p192Param.basePoint.1 p192Param.basePoint.2)

#eval smult order_p192 (Point.some
  p192Param.basePoint.1
  p192Param.basePoint.2
  (show Nonsingular ⟨0, 0, 0, p192Param.a, p192Param.b⟩
      p192Param.basePoint.1 p192Param.basePoint.2 by
    rw [nonsingular_iff, equation_iff]
    decide))

instance curve_p192 : ECCurve p192Param where
  isValidOrder := by
    apply addOrderOf_eq_prime
    · rw [← smult_eq_nsmul]
      simp only [order_p192]
      norm_point
    · simp

end P192_curve_demo
