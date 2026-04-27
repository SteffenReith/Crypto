import Mathlib

namespace PrattPrimes

-- Pratt certificates are based on a theorem by Lucas
--
-- theorem [Lucas]: Suppose we have an integer a such that
--                  * a ^ (p - 1) = 1 (mod p)
--                  * for all prime factors q of p - 1 we have
--                    not a ^ (p - 1) / q ≠ 1 (mod p)
-- then p is a prime.
--
-- Using this theorem we can create a proof tree as follows (cf. [1]).
-- If p - 1 = q ^ k is a prime power then we simply check whether
-- a ^ (p - 1) = 1 (mod p) and a ^ (p - 1) / q ≠ 1 (mod p).
-- If (p - 1) is not a prime power we split it into two factors
-- l and r. Now we need a proof for (p, a, l) and (p, a, r). If
-- we have both proofs we have a proof (p, a, q)
--
-- Using this fact we build an inductive type tnode having two
-- constructors. The constructor 'prime' handles the case that
-- p - 1 = q ^ k, i.e. p - 1 is a prime power. Hence we check whether
-- a ^ (p - 1) / q ≠ 1 (mod p) and p - 1 = q ^ k to make a new
-- type tnode p a qk
-- The constructor handles the case that p - 1 isn't a prime power.
-- Therefore we can split p - 1 at least into two factors l and r,
-- i.e. p - 1 = l * r. If we have have proofs tnode p a l and
-- pnode p a r and q = l * r, then we make a new type tnode p a q
--
-- Using the inductive data structure the number p is checked to be
-- prime, a is a base and the third natural number holds all prime
-- factors to be used as a prime divisor q.

--
-- [1] Vaughan R. Pratt, Every Prime has a succinct certificate, SIAM
-- J. Comp., Vol 4, 1975
--

inductive ptnode : (p : ℕ) → (a : ZMod p) → (_divs : ℕ) → Prop
  | prime : {p : ℕ} → {a : ZMod p} → (q k qk : ℕ) → q.Prime →
            a ^ ((p - 1) / q) ≠ 1 → q ^ k = qk → ptnode p a qk
  | split : {p : ℕ} → {a : ZMod p} → {q : ℕ} → (l r : ℕ) →
                ptnode p a l → ptnode p a r → l * r = q → ptnode p a q

#check ptnode
#check ptnode.prime
#check ptnode.split

structure cert (p : ℕ) : Type where

  -- The used base for the certificate
  a : ZMod p

  -- The p - 1 is at least a multiple of the order of
  pow_eq_one : a ^ (p - 1) = 1

  -- Give a proof that p is a prime
  cert_root : ptnode p a (p - 1)

#check PrattPrimes.cert

theorem cert_tree_eval {p : ℕ} {a : ZMod p} {n : ℕ} (croot : ptnode p a n) :
    ∀ q : ℕ, q.Prime → q ∣ n → a ^ ((p - 1) / q) ≠ 1 := by
  induction croot with
  | prime _ _ nk hprime k hnk => intro q hq hdiv
                                 subst hnk
                                 have hqq' := hq.dvd_of_dvd_pow hdiv
                                 have heq  := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hqq'
                                 rwa [heq]
  | split _ _ _ _ hlr ih₁ ih₂ => intro q hq hdiv
                                 subst hlr
                                 rcases hq.dvd_mul.mp hdiv with (hdivl | hdivr)
                                 · exact ih₁ q hq hdivl
                                 · exact ih₂ q hq hdivr

theorem check_prime_cert {p : ℕ} (c : cert p) : Nat.Prime p :=
  lucas_primality p c.a c.pow_eq_one (cert_tree_eval c.cert_root)

end PrattPrimes
