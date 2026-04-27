import Mathlib

open WeierstrassCurve Affine Point

--
-- Provide an instance of DecidableEq for points on a Weierstrass-Curves
-- to make the tactic "decide" work
--
-- Two points are equal if they are componentwise equal. This is
-- enough for affine coordinate. Handle special cases where the point
-- at infinity is involved seperately.
--
instance {𝔽 : Type*} [Field 𝔽] {W : Affine 𝔽} [DecidableEq 𝔽] : DecidableEq W.Point
  | .zero,       .zero       => .isTrue  (rfl)
  | .zero,       .some _ _ _ => .isFalse (not_eq_of_beq_eq_false rfl)
  | .some _ _ _, .zero       => .isFalse (not_eq_of_beq_eq_false rfl)
  | .some (x := x1) (y := y1) _, .some (x := x2) (y := y2) _ =>
      match decEq x1 x2, decEq y1 y2 with
      | .isTrue hx,  .isTrue hy  => .isTrue (by congr)
      | .isFalse hx, _           => .isFalse (by rw [some.injEq]; tauto)
      | _,           .isFalse hy => .isFalse (by rw [some.injEq]; tauto)
