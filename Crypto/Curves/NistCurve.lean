import Mathlib

open WeierstrassCurve Affine Point

--
-- For information about elliptic curve arithmetic see [1].
--
-- [1] D. Hankerson, A. Menezes, S. Vanstone,  Guide to Elliptic Curve Cryptography, Springer, 2004
--

structure CurveParam (𝔽 : Type*) [Field 𝔽] where

  -- BasePoint
  basePoint : 𝔽 × 𝔽

  -- Order of basepoint
  orderOfBase : ℕ

namespace NIST

structure ECCurveParam (𝔽 : Type*) [Field 𝔽] extends CurveParam 𝔽 where

  -- Curve parameters for affine representation
  a : 𝔽
  b : 𝔽

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

set_option quotPrecheck false in
notation "𝔽ₚ" => ZMod p

set_option quotPrecheck false in
notation "𝔸ₚ" => Affine 𝔽ₚ

structure ECCurve (param : ECCurveParam 𝔽ₚ) where

  curve : 𝔸ₚ := ⟨0, 0, 0, param.a, param.b⟩
  basePoint : 𝔽ₚ × 𝔽ₚ := param.basePoint

  isShortNF : IsShortNF curve := by
    rw [isShortNF_iff]
    exact ⟨rfl, rfl, rfl⟩

  isValidBase : Equation curve basePoint.1 basePoint.2 := by
    rw [equation_iff]
    rfl

  isNonSingular : curve.Nonsingular basePoint.1 basePoint.2 := by
    rw [nonsingular_iff, equation_iff]
    decide

  isValidOrder : addOrderOf (.some basePoint.1 basePoint.2 isNonSingular : curve.Point) =
      param.orderOfBase := by
    apply addOrderOf_eq_prime
    · rfl -- only works if Lean can compute smult n G = 0 by reduction
    · simp

end NIST
