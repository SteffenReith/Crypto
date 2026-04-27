import Mathlib

open WeierstrassCurve Affine Point

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {curve : Affine 𝔽}
variable (P : curve.Point) {Q : curve.Point}

def smult : ℕ → curve.Point → curve.Point
  | 0, _ => 0
  | n + 1, P =>
    let Q := smult ((n + n % 2) / 2) P
    2 • Q + ((n + 1) % 2) • P

lemma smult_zero : smult 0 P = 0 := by
  unfold smult
  rfl

lemma smult_zero' : smult 0 P = 0 • P := by
  rw [smult_zero]
  rfl

lemma smult_one : smult 1 P = P := by
  simp [smult, smult_zero]

lemma smult_two : smult 2 P = P + P := by
  unfold smult
  rw [smult_one]
  norm_num
  rw[two_nsmul]

lemma smult_two' : smult 2 P = 2 • P := by
  rw [smult_two, two_nsmul]

lemma smult_three : smult 3 P = P + P + P := by
  unfold smult
  rw [smult_one]
  norm_num
  rw [two_nsmul]

lemma smult_three' : smult 3 P = 3 • P := by
  rw [smult_three, three'_nsmul]

lemma smult_eq_nsmul {n : ℕ} : smult n P = n • P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact smult_zero' P
    | succ n =>
      unfold smult
      by_cases hzero : n = 0
      · rw [hzero]
        norm_num
        rw [smult_zero, nsmul_zero]
      · by_cases hone : n = 1
        · rw [hone]
          norm_num
          rw [smult_one]
        · rw [ih ((n + n % 2) / 2) (by grind)]
          by_cases hneven : n % 2 = 0
          · have hneven' : (n + 1) % 2 = 1 := Nat.succ_mod_two_eq_one_iff.mpr hneven
            rw [hneven, hneven']
            norm_num
            rw [← mul_nsmul']
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hneven
            rw [hk, mul_div_cancel_left₀ k (by decide), add_nsmul, one_nsmul]
          · have hnodd  : n % 2 = 1 := Nat.mod_two_ne_zero.mp hneven
            have hnodd' : (n + 1) % 2 = 0 := Nat.even_iff.mp (Odd.add_one (Nat.odd_iff.mpr hnodd))
            rw [hnodd, hnodd']
            norm_num
            rw [← mul_nsmul']
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hnodd'
            rw [hk, mul_div_cancel_left₀ k (by decide)]

lemma smult_succ {n : ℕ} : smult (n + 1) P = smult n P + P := by
  rw [smult_eq_nsmul, smult_eq_nsmul, add_nsmul, one_nsmul]

lemma smult_succ' {n : ℕ} (h : smult n P = Q) : smult (n + 1) P = Q + P := by
  rw [smult_succ, h]

lemma smult_add {a b : ℕ} : smult a P + smult b P = smult (a + b) P := by
  rw [smult_eq_nsmul, smult_eq_nsmul, smult_eq_nsmul, add_nsmul]

lemma smult_odd_step {n : ℕ} : smult (2 * n + 1) P = 2 • n • P + P := by
  rw [smult_eq_nsmul, add_nsmul, one_nsmul, mul_comm, mul_nsmul]

lemma smult_odd_step' {n : ℕ} (h : smult n P = Q) : smult (2 * n + 1) P = 2 • Q + P := by
  rw [smult_eq_nsmul] at h
  rw [smult_odd_step, h]

lemma smult_even_step {n : ℕ} : smult (2 * n) P = 2 • n • P := by
  rw [smult_eq_nsmul, mul_comm, mul_nsmul]

lemma smult_even_step' {n : ℕ} (h : smult n P = Q) : smult (2 * n) P = 2 • Q := by
  rw [smult_eq_nsmul] at h
  rw [smult_even_step, ← smult_eq_nsmul, h, smult_eq_nsmul]
