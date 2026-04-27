import Mathlib

import Crypto.Curves.PointMult
import Crypto.Curves.Decidable
import Crypto.Curves.P29
import Crypto.Primes.P29
import Crypto.Tactic.NormPoint

open WeierstrassCurve Affine Point

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {W : Affine 𝔽}

section hankerson_certificate

open GUIDEEX35

-- The curve  y² = x³ + 4x + 20  (Weierstrass coefficients a₁=a₂=a₃=0, a₄=4, a₆=20)
abbrev HC := hankerson.curve
abbrev bP := hankerson.basePoint

-- Check if the intermediate points are nonsingular and on the curve
private lemma hNS_G :   HC.Nonsingular  bP.1 bP.2   := by rw [nonsingular_iff, equation_iff]; decide
private lemma hNS_2G :  HC.Nonsingular     4   19   := by rw [nonsingular_iff, equation_iff]; decide
private lemma hNS_4G :  HC.Nonsingular    15   27   := by rw [nonsingular_iff, equation_iff]; decide
private lemma hNS_8G :  HC.Nonsingular     8   10   := by rw [nonsingular_iff, equation_iff]; decide
private lemma hNS_9G :  HC.Nonsingular    14   23   := by rw [nonsingular_iff, equation_iff]; decide
private lemma hNS_18G : HC.Nonsingular     2   23   := by rw [nonsingular_iff, equation_iff]; decide

private def G : HC.Point := Point.some bP.1 bP.2 hNS_G

private lemma cert_1G : smult 1 G = Point.some 1 5 hNS_G := smult_one

private lemma cert_2G : smult 2 G = Point.some 4 19 hNS_2G := by
  have h : smult 2 G = 2 • Point.some 1 5 hNS_G := smult_even_step' cert_1G
  rw [h]; decide

private lemma cert_4G : smult 4 G = Point.some 15 27 hNS_4G := by
  have h : smult 4 G = 2 • Point.some 4 19 hNS_2G := smult_even_step' cert_2G
  rw [h]; decide

private lemma cert_8G : smult 8 G = Point.some 8 10 hNS_8G := by
  have h : smult 8 G = 2 • Point.some 15 27 hNS_4G := smult_even_step' cert_4G
  rw [h]; decide

private lemma cert_9G : smult 9 G = Point.some 14 23 hNS_9G := by
  have h : smult 9 G = 2 • Point.some 15 27 hNS_4G + G := smult_odd_step' cert_4G
  rw [h]; decide

private lemma cert_18G : smult 18 G = Point.some 2 23 hNS_18G := by
  have h : smult 18 G = 2 • Point.some 14 23 hNS_9G := smult_even_step' cert_9G
  rw [h]; decide

private lemma cert_37 : smult 37 G = 0 := by
  have h : smult 37 G = 2 • Point.some 2 23 hNS_18G + G := smult_odd_step' cert_18G
  rw [h]; decide

theorem base_37_G_eq_zero : smult 37 G = 0 := cert_37

-- Automatic proof via the norm_num extension:
theorem base_37_G_eq_zero' : smult 37 G = 0 := by norm_num

end hankerson_certificate
