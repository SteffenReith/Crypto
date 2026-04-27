import Mathlib
import Crypto.Primes.PrattPrimes

set_option exponentiation.threshold 1024
set_option linter.style.longLine false

namespace FIPS

-- Prime P-192 according to NIST (cf. [2, 3, 4])
def p192 := 2 ^ 192 - 2 ^ 64 - 1

-- Order of base point for P-192
def order_p192 := 0xffffffffffffffffffffffff99def836146bc9b1b4d22831

--
-- [2] FIPS 186-5, Digital Signature Standard, 2023
-- [3] Recommended Elliptic Curves for federal Government use, 1999
-- [4] J. Solinas, Generalized mersenne numbers, 1999
--

open PrattPrimes

theorem prime_p192 : Nat.Prime p192 := by
  unfold p192
  refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
  · refine .split 17618462 356279778302253667989623011543667456108479202122769 ?_ ?_ (by norm_num)
    · refine .split 2 8809231 ?_ ?_ (by norm_num)
      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 59 149309 ?_ ?_ (by norm_num)
        · refine .prime 59 1 59 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · refine .split 2 29 ?_ ?_ (by norm_num)
            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 29 1 29 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
              · refine .split 4 7 ?_ ?_ (by norm_num)
                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · refine .split 2 3 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 149309 1 149309 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · refine .split 4 37327 ?_ ?_ (by norm_num)
            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 163 229 ?_ ?_ (by norm_num)
              · refine .prime 163 1 163 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 2 81 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 229 1 229 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                · refine .split 4 57 ?_ ?_ (by norm_num)
                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 3 19 ?_ ?_ (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 2 9 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
    · refine .split 11393611 31270137123538241562716421645751066638002579 ?_ ?_ (by norm_num)
      · refine .prime 11393611 1 11393611 ?_ (by reduce_mod_char; decide) (by norm_num)
        refine check_prime_cert ⟨10, (by reduce_mod_char), ?_⟩
        · refine .split 6 1898935 ?_ ?_ (by norm_num)
          · refine .split 2 3 ?_ ?_ (by norm_num)
            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .split 5 379787 ?_ ?_ (by norm_num)
            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 379787 1 379787 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
              · refine .split 22 17263 ?_ ?_ (by norm_num)
                · refine .split 2 11 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 2 5 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 61 283 ?_ ?_ (by norm_num)
                  · refine .prime 61 1 61 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 4 15 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 3 5 ?_ ?_ (by norm_num)
                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 283 1 283 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                    · refine .split 2 141 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 3 47 ?_ ?_ (by norm_num)
                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 47 1 47 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                          · refine .split 2 23 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 23 1 23 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                              · refine .split 2 11 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · refine .split 2 5 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 108341181769254293 288626509448065367648032903 ?_ ?_ (by norm_num)
        · refine .prime 108341181769254293 1 108341181769254293 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · refine .split 2924 37052387745983 ?_ ?_ (by norm_num)
            · refine .split 4 731 ?_ ?_ (by norm_num)
              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 17 43 ?_ ?_ (by norm_num)
                · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 43 1 43 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · refine .split 2 21 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 3 7 ?_ ?_ (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 2 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 2477 14958573979 ?_ ?_ (by norm_num)
              · refine .prime 2477 1 2477 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 4 619 ?_ ?_ (by norm_num)
                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 619 1 619 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 2 309 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 3 103 ?_ ?_ (by norm_num)
                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 103 1 103 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                          · refine .split 2 51 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 3 17 ?_ ?_ (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 54251 275729 ?_ ?_ (by norm_num)
                · refine .prime 54251 1 54251 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 250 217 ?_ ?_ (by norm_num)
                    · refine .split 2 125 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 5 3 125 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 7 31 ?_ ?_ (by norm_num)
                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 2 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 2 15 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 3 5 ?_ ?_ (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 275729 1 275729 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · refine .split 16 17233 ?_ ?_ (by norm_num)
                    · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 19 907 ?_ ?_ (by norm_num)
                      · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 2 9 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 907 1 907 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 2 453 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 3 151 ?_ ?_ (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 151 1 151 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                              · refine .split 2 75 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 3 25 ?_ ?_ (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 288626509448065367648032903 1 288626509448065367648032903 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
          · refine .split 2166 133253236125607279615897 ?_ ?_ (by norm_num)
            · refine .split 2 1083 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 3 361 ?_ ?_ (by norm_num)
                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 19 2 361 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 2 9 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 37 3601438814205602151781 ?_ ?_ (by norm_num)
              · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 4 9 ?_ ?_ (by norm_num)
                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 607 5933177618131140283 ?_ ?_ (by norm_num)
                · refine .prime 607 1 607 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · refine .split 2 303 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 3 101 ?_ ?_ (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 101 1 101 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 25 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 5933177618131140283 1 5933177618131140283 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 18 329620978785063349 ?_ ?_ (by norm_num)
                    · refine .split 2 9 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 723127 455827231987 ?_ ?_ (by norm_num)
                      · refine .prime 723127 1 723127 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 6 120521 ?_ ?_ (by norm_num)
                          · refine .split 2 3 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 191 631 ?_ ?_ (by norm_num)
                            · refine .prime 191 1 191 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨19, (by reduce_mod_char), ?_⟩
                              · refine .split 2 95 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 5 19 ?_ ?_ (by norm_num)
                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 9 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 631 1 631 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 18 35 ?_ ?_ (by norm_num)
                                · refine .split 2 9 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 5 7 ?_ ?_ (by norm_num)
                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 3 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 455827231987 1 455827231987 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 6 75971205331 ?_ ?_ (by norm_num)
                          · refine .split 2 3 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 7 10853029333 ?_ ?_ (by norm_num)
                            · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 43 252396031 ?_ ?_ (by norm_num)
                              · refine .prime 43 1 43 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 2 21 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 3 7 ?_ ?_ (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 252396031 1 252396031 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 6 42066005 ?_ ?_ (by norm_num)
                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 5 8413201 ?_ ?_ (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 8413201 1 8413201 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨29, (by reduce_mod_char), ?_⟩
                                      · refine .split 432 19475 ?_ ?_ (by norm_num)
                                        · refine .split 16 27 ?_ ?_ (by norm_num)
                                          · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .split 25 779 ?_ ?_ (by norm_num)
                                          · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 19 41 ?_ ?_ (by norm_num)
                                            · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · refine .split 2 9 ?_ ?_ (by norm_num)
                                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                              · refine .split 8 5 ?_ ?_ (by norm_num)
                                                · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)

instance : Fact (Nat.Prime p192) := ⟨prime_p192⟩

theorem prime_order_p192 : Nat.Prime order_p192 := by
  unfold order_p192
  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
  · refine .split 80 78463771692333509547947367789700737672089934664785528551 ?_ ?_ (by norm_num)
    · refine .split 16 5 ?_ ?_ (by norm_num)
      · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
    · refine .split 2389 32843772160876312075323301711888127949807423467888459 ?_ ?_ (by norm_num)
      · refine .prime 2389 1 2389 ?_ (by reduce_mod_char; decide) (by norm_num)
        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
        · refine .split 4 597 ?_ ?_ (by norm_num)
          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .split 3 199 ?_ ?_ (by norm_num)
            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 199 1 199 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
              · refine .split 2 99 ?_ ?_ (by norm_num)
                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 9 11 ?_ ?_ (by norm_num)
                  · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 2 5 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 9564682313913860059195669 3433859179316188682119986911 ?_ ?_ (by norm_num)
        · refine .prime 9564682313913860059195669 1 9564682313913860059195669 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · refine .split 12 797056859492821671599639 ?_ ?_ (by norm_num)
            · refine .split 4 3 ?_ ?_ (by norm_num)
              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 7 113865265641831667371377 ?_ ?_ (by norm_num)
              · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · refine .split 2 3 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 15716741 7244839476697597 ?_ ?_ (by norm_num)
                · refine .prime 15716741 1 15716741 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 20 785837 ?_ ?_ (by norm_num)
                    · refine .split 4 5 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 13 60449 ?_ ?_ (by norm_num)
                      · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 60449 1 60449 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 32 1889 ?_ ?_ (by norm_num)
                          · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 1889 1 1889 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 32 59 ?_ ?_ (by norm_num)
                              · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 59 1 59 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 2 29 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 29 1 29 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 4 7 ?_ ?_ (by norm_num)
                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 3 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 7244839476697597 1 7244839476697597 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 12 603736623058133 ?_ ?_ (by norm_num)
                    · refine .split 4 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 239 2526094657147 ?_ ?_ (by norm_num)
                      · refine .prime 239 1 239 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                        · refine .split 2 119 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 7 17 ?_ ?_ (by norm_num)
                            · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 54623 46245989 ?_ ?_ (by norm_num)
                        · refine .prime 54623 1 54623 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                          · refine .split 2 27311 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 31 881 ?_ ?_ (by norm_num)
                              · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 2 15 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 3 5 ?_ ?_ (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 881 1 881 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 16 55 ?_ ?_ (by norm_num)
                                  · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 5 11 ?_ ?_ (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 5 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 46245989 1 46245989 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 4 11561497 ?_ ?_ (by norm_num)
                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 1693 6829 ?_ ?_ (by norm_num)
                              · refine .prime 1693 1 1693 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 4 423 ?_ ?_ (by norm_num)
                                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 9 47 ?_ ?_ (by norm_num)
                                    · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 47 1 47 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 23 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 23 1 23 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                          · refine .split 2 11 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · refine .split 2 5 ?_ ?_ (by norm_num)
                                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 6829 1 6829 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 4 1707 ?_ ?_ (by norm_num)
                                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 3 569 ?_ ?_ (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 569 1 569 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                      · refine .split 8 71 ?_ ?_ (by norm_num)
                                        · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 71 1 71 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                          · refine .split 2 35 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .split 5 7 ?_ ?_ (by norm_num)
                                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 3433859179316188682119986911 1 3433859179316188682119986911 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨13, (by reduce_mod_char), ?_⟩
          · refine .split 10 343385917931618868211998691 ?_ ?_ (by norm_num)
            · refine .split 2 5 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 439 782200268636945030095669 ?_ ?_ (by norm_num)
              · refine .prime 439 1 439 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨15, (by reduce_mod_char), ?_⟩
                · refine .split 2 219 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 3 73 ?_ ?_ (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 73 1 73 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                      · refine .split 8 9 ?_ ?_ (by norm_num)
                        · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 103840547 7532705587894727 ?_ ?_ (by norm_num)
                · refine .prime 103840547 1 103840547 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 2 51920273 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 51920273 1 51920273 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · refine .split 16 3245017 ?_ ?_ (by norm_num)
                        · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 61 53197 ?_ ?_ (by norm_num)
                          · refine .prime 61 1 61 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 4 15 ?_ ?_ (by norm_num)
                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 3 5 ?_ ?_ (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 53197 1 53197 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 12 4433 ?_ ?_ (by norm_num)
                              · refine .split 4 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 11 403 ?_ ?_ (by norm_num)
                                · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · refine .split 2 5 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 13 31 ?_ ?_ (by norm_num)
                                  · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 4 3 ?_ ?_ (by norm_num)
                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 15 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .split 3 5 ?_ ?_ (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 7532705587894727 1 7532705587894727 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                  · refine .split 107242 70240256503 ?_ ?_ (by norm_num)
                    · refine .split 2 53621 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 29 1849 ?_ ?_ (by norm_num)
                        · refine .prime 29 1 29 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 4 7 ?_ ?_ (by norm_num)
                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 43 2 1849 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                          · refine .split 2 21 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 3 7 ?_ ?_ (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 331 212206213 ?_ ?_ (by norm_num)
                      · refine .prime 331 1 331 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 6 55 ?_ ?_ (by norm_num)
                          · refine .split 2 3 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 5 11 ?_ ?_ (by norm_num)
                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 2 5 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 4127 51419 ?_ ?_ (by norm_num)
                        · refine .prime 4127 1 4127 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                          · refine .split 2 2063 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 2063 1 2063 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                              · refine .split 2 1031 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 1031 1 1031 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨14, (by reduce_mod_char), ?_⟩
                                  · refine .split 2 515 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 5 103 ?_ ?_ (by norm_num)
                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 103 1 103 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 51 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 3 17 ?_ ?_ (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                              · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 51419 1 51419 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 2 25709 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 47 547 ?_ ?_ (by norm_num)
                              · refine .prime 47 1 47 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                · refine .split 2 23 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 23 1 23 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 11 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 5 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 547 1 547 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 6 91 ?_ ?_ (by norm_num)
                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 7 13 ?_ ?_ (by norm_num)
                                    · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 4 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)

instance : Fact (Nat.Prime order_p192) := ⟨prime_order_p192⟩

end FIPS
