import Mathlib

import Crypto.Primes.P29
import Crypto.Curves.NistCurve

open WeierstrassCurve Affine Point

section hankerson_demo_curve

-- Parameters for a tiny example curve (see example 3.5 of [1])

open NIST

abbrev hankersonParam : ECCurveParam (ZMod 29) where
  a           := 4
  b           := 20
  basePoint   := (1, 5)
  orderOfBase := 37

instance hankerson : ECCurve hankersonParam := {}

end hankerson_demo_curve
