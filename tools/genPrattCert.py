#!/usr/bin/env python3

import sys
import sympy as sp

# Indent by i and print d
def inprint(i, d):
    print(' ' * i + str(d))

# The list l holds the prime factors and its exponents of a number. 
# Compute the value of this number 
def calcValue(l):
    val = 1
    for (prime, exponent) in l:
        val *= pow(prime, exponent)
    return val

# Generate a split tree for a composite number
def gentree(l, ind):
    n = len(l)
    if (n == 1):
        (prime, exponent) = l[0]
        if (prime == 2):
            inprint(ind, "· exact .prime 2 " + str(exponent) + " _ (by decide) (by reduce_mod_char; decide) (by norm_num)")
        elif (prime == 3):
            inprint(ind, "· exact .prime 3 " + str(exponent) + " _ (by decide) (by reduce_mod_char; decide) (by norm_num)")
        else:
            inprint(ind, "· refine .prime " + str(prime) + " " + str(exponent) + " " + str (pow (prime, exponent)) + " ?_ (by reduce_mod_char; decide) (by norm_num)")
            genCert(prime, ind + 2)
    else:
        ll = l[0 : (n // 2)]
        lv = calcValue (ll)
        lr = l[(n // 2) : n]
        rv = calcValue (lr)
        inprint(ind, "· refine .split " + str(lv) + " " + str(rv) + " ?_ ?_ (by norm_num)")
        gentree(ll, ind + 2)
        gentree(lr, ind + 2)

def genCert(p, ind):
    if not sp.isprime(p):
        raise ValueError("p is " + str(p) + " but must be a prime number")

    # Factor p - 1
    p_minus_1 = p - 1
    factors = sp.factorint(p_minus_1)

    # Search of an usable base a for our Pratt certificate
    a = 1
    found = False
    while ((a < p) and (not found)):
        a += 1
        found = True
        for q in factors.keys():
            if(pow(a, p_minus_1 // q, p) == 1):
                found = False
                break

    if a == p :
        raise ValueError("No valid a found (maybe " + str(p) + "isn't prime?)")

    # Create the root of the certificate
    inprint(ind, "refine check_prime_cert ⟨" + str(a) + ", (by reduce_mod_char), ?_⟩")

    # Check if p - 1 is a prime power
    if len(factors) == 1:
        (prime, exponent), *rest = factors.items()
        # Small values can be handled by Lean
        if (prime < 20):
            inprint(ind, "· exact .prime " + str(prime) + " " + str(exponent) + " " + str(pow(prime , exponent)) + " (by decide) (by reduce_mod_char; decide) (by norm_num)")
        else:
            inprint(ind, "· refine .prime " + str(prime) + " " + str(exponent) + " " + str(pow(prime , exponent)) + " ?_ (by reduce_mod_char; decide) (by norm_num)")
            genCert(prime, ind + 2)
    else:
        gentree(list(factors.items()), ind)

if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("Usage: python genPrattCert.py <prime_number>")
        sys.exit(1)

    try:
        # The first argument is the prime to be converted
        p = int(sys.argv[1])

        # Small primes don't need a certificate but can be handle with "by decide"
        if (p > 10):
           # Generate the certificate
           f = genCert(p, 2)
        else:
           raise ValueError("Primality can be proven by the Lean tactics >by decide<")

    except ValueError as e:
        print(f"Error: {e}")
