import Mathlib
import Crypto.Primes.PrattPrimes

set_option exponentiation.threshold 1024
set_option linter.style.longLine false

namespace FIPS

-- Prime P-256 according to NIST (cf. [2, 3, 4])
def p256 := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

-- Order of base point for P-256
def order_p256 := 115792089210356248762697446949407573529996955224135760342422259061068512044369

--
-- [2] FIPS 186-5, Digital Signature Standard, 2023
-- [3] Recommended Elliptic Curves for federal Government use, 1999
-- [4] J. Solinas, Generalized mersenne numbers, 1999
--

open PrattPrimes

theorem prime_p256 : Nat.Prime p256 := by
  unfold p256
  refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
  · refine .split 655350 176687402472505148031887460058606200549456234707088295102668240343125197 ?_ ?_ (by norm_num)
    · refine .split 6 109225 ?_ ?_ (by norm_num)
      · refine .split 2 3 ?_ ?_ (by norm_num)
        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 25 4369 ?_ ?_ (by norm_num)
        · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .split 17 257 ?_ ?_ (by norm_num)
          · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
            · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .prime 257 1 257 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
            · exact .prime 2 8 256 (by decide) (by reduce_mod_char; decide) (by norm_num)
    · refine .split 64316111227 2747171728851845000120088806851926127717346027269135518977111 ?_ ?_ (by norm_num)
      · refine .split 641 100337147 ?_ ?_ (by norm_num)
        · refine .prime 641 1 641 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
          · refine .split 128 5 ?_ ?_ (by norm_num)
            · exact .prime 2 7 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .split 1531 65537 ?_ ?_ (by norm_num)
          · refine .prime 1531 1 1531 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
            · refine .split 18 85 ?_ ?_ (by norm_num)
              · refine .split 2 9 ?_ ?_ (by norm_num)
                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 5 17 ?_ ?_ (by norm_num)
                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .prime 65537 1 65537 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
            · exact .prime 2 16 65536 (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 490463 5601180372121536181363505110175336626243663695873359497 ?_ ?_ (by norm_num)
        · refine .prime 490463 1 490463 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨14, (by reduce_mod_char), ?_⟩
          · refine .split 14 35033 ?_ ?_ (by norm_num)
            · refine .split 2 7 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · refine .split 2 3 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 53 661 ?_ ?_ (by norm_num)
              · refine .prime 53 1 53 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 4 13 ?_ ?_ (by norm_num)
                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 4 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 661 1 661 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 12 55 ?_ ?_ (by norm_num)
                  · refine .split 4 3 ?_ ?_ (by norm_num)
                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
        · refine .split 6700417 835945042244614951780389953367877943453916927241 ?_ ?_ (by norm_num)
          · refine .prime 6700417 1 6700417 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
            · refine .split 128 52347 ?_ ?_ (by norm_num)
              · exact .prime 2 7 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 3 17449 ?_ ?_ (by norm_num)
                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 17449 1 17449 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨14, (by reduce_mod_char), ?_⟩
                  · refine .split 8 2181 ?_ ?_ (by norm_num)
                    · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 3 727 ?_ ?_ (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 727 1 727 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                        · refine .split 2 363 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 3 121 ?_ ?_ (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 11 2 121 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 2 5 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .prime 835945042244614951780389953367877943453916927241 1 835945042244614951780389953367877943453916927241 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
            · refine .split 216 3870115936317661813798101635962397886360726515 ?_ ?_ (by norm_num)
              · refine .split 8 27 ?_ ?_ (by norm_num)
                · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 5 774023187263532362759620327192479577272145303 ?_ ?_ (by norm_num)
                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 774023187263532362759620327192479577272145303 1 774023187263532362759620327192479577272145303 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · refine .split 43398 17835457561720179795373527056373095010649 ?_ ?_ (by norm_num)
                    · refine .split 2 21699 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 9 2411 ?_ ?_ (by norm_num)
                        · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 2411 1 2411 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                          · refine .split 2 1205 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 5 241 ?_ ?_ (by norm_num)
                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 241 1 241 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                · refine .split 16 15 ?_ ?_ (by norm_num)
                                  · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 3 5 ?_ ?_ (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 11290956913871 1579623206232345666090060119 ?_ ?_ (by norm_num)
                      · refine .prime 11290956913871 1 11290956913871 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨13, (by reduce_mod_char), ?_⟩
                        · refine .split 10 1129095691387 ?_ ?_ (by norm_num)
                          · refine .split 2 5 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 17 66417393611 ?_ ?_ (by norm_num)
                            · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 66417393611 1 66417393611 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                              · refine .split 530 125315837 ?_ ?_ (by norm_num)
                                · refine .split 2 265 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 5 53 ?_ ?_ (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 53 1 53 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 4 13 ?_ ?_ (by norm_num)
                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                          · refine .split 4 3 ?_ ?_ (by norm_num)
                                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 173 724369 ?_ ?_ (by norm_num)
                                  · refine .prime 173 1 173 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 4 43 ?_ ?_ (by norm_num)
                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                  · refine .split 197 3677 ?_ ?_ (by norm_num)
                                    · refine .prime 197 1 197 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 4 49 ?_ ?_ (by norm_num)
                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 7 2 49 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                          · refine .split 2 3 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 3677 1 3677 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 4 919 ?_ ?_ (by norm_num)
                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 919 1 919 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                          · refine .split 2 459 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .split 27 17 ?_ ?_ (by norm_num)
                                              · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 34282281433 46076956964474543 ?_ ?_ (by norm_num)
                        · refine .prime 34282281433 1 34282281433 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
                          · refine .split 24 1428428393 ?_ ?_ (by norm_num)
                            · refine .split 8 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 7 204061199 ?_ ?_ (by norm_num)
                              · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 204061199 1 204061199 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
                                · refine .split 22 9275509 ?_ ?_ (by norm_num)
                                  · refine .split 2 11 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 5 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 23 403283 ?_ ?_ (by norm_num)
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
                                    · refine .split 107 3769 ?_ ?_ (by norm_num)
                                      · refine .prime 107 1 107 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 53 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 53 1 53 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · refine .split 4 13 ?_ ?_ (by norm_num)
                                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                · refine .split 4 3 ?_ ?_ (by norm_num)
                                                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 3769 1 3769 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                        · refine .split 8 471 ?_ ?_ (by norm_num)
                                          · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 3 157 ?_ ?_ (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 157 1 157 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                              · refine .split 4 39 ?_ ?_ (by norm_num)
                                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .split 3 13 ?_ ?_ (by norm_num)
                                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                    · refine .split 4 3 ?_ ?_ (by norm_num)
                                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 46076956964474543 1 46076956964474543 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                          · refine .split 46 1001672977488577 ?_ ?_ (by norm_num)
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
                            · refine .split 18169 55130881033 ?_ ?_ (by norm_num)
                              · refine .prime 18169 1 18169 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
                                · refine .split 8 2271 ?_ ?_ (by norm_num)
                                  · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 3 757 ?_ ?_ (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 757 1 757 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 4 189 ?_ ?_ (by norm_num)
                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .split 27 7 ?_ ?_ (by norm_num)
                                          · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                            · refine .split 2 3 ?_ ?_ (by norm_num)
                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 704251 78283 ?_ ?_ (by norm_num)
                                · refine .prime 704251 1 704251 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · refine .split 18 39125 ?_ ?_ (by norm_num)
                                    · refine .split 2 9 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 125 313 ?_ ?_ (by norm_num)
                                      · refine .prime 5 3 125 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 313 1 313 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨10, (by reduce_mod_char), ?_⟩
                                        · refine .split 8 39 ?_ ?_ (by norm_num)
                                          · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 3 13 ?_ ?_ (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · refine .split 4 3 ?_ ?_ (by norm_num)
                                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 78283 1 78283 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                  · refine .split 2 39141 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 9 4349 ?_ ?_ (by norm_num)
                                      · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 4349 1 4349 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 4 1087 ?_ ?_ (by norm_num)
                                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 1087 1 1087 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                            · refine .split 2 543 ?_ ?_ (by norm_num)
                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .split 3 181 ?_ ?_ (by norm_num)
                                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .prime 181 1 181 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                  · refine .split 4 45 ?_ ?_ (by norm_num)
                                                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · refine .split 9 5 ?_ ?_ (by norm_num)
                                                      · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)

instance : Fact (Nat.Prime p256) := ⟨prime_p256⟩

theorem prime_order_p256 : Nat.Prime order_p256 := by
  unfold order_p256
  refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
  · refine .split 567351029328 204092498690813001402189723515050404917940886313350018849870549681 ?_ ?_ (by norm_num)
    · refine .split 3408 166476241 ?_ ?_ (by norm_num)
      · refine .split 16 213 ?_ ?_ (by norm_num)
        · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .split 3 71 ?_ ?_ (by norm_num)
          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
      · refine .split 131 1270811 ?_ ?_ (by norm_num)
        · refine .prime 131 1 131 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · refine .split 2 65 ?_ ?_ (by norm_num)
            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 5 13 ?_ ?_ (by norm_num)
              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 4 3 ?_ ?_ (by norm_num)
                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .split 373 3407 ?_ ?_ (by norm_num)
          · refine .prime 373 1 373 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
            · refine .split 4 93 ?_ ?_ (by norm_num)
              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 3 31 ?_ ?_ (by norm_num)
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
          · refine .prime 3407 1 3407 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
            · refine .split 2 1703 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 13 131 ?_ ?_ (by norm_num)
                · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 4 3 ?_ ?_ (by norm_num)
                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 131 1 131 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 2 65 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 5 13 ?_ ?_ (by norm_num)
                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
    · refine .split 667911172957011374659 305568325481431890438502579901175799804107259 ?_ ?_ (by norm_num)
      · refine .split 17449 38277905493553291 ?_ ?_ (by norm_num)
        · refine .prime 17449 1 17449 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨14, (by reduce_mod_char), ?_⟩
          · refine .split 8 2181 ?_ ?_ (by norm_num)
            · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 3 727 ?_ ?_ (by norm_num)
              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 727 1 727 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                · refine .split 2 363 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 3 121 ?_ ?_ (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 11 2 121 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 2 5 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .split 38189 1002328039319 ?_ ?_ (by norm_num)
          · refine .prime 38189 1 38189 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
            · refine .split 4 9547 ?_ ?_ (by norm_num)
              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 9547 1 9547 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 6 1591 ?_ ?_ (by norm_num)
                  · refine .split 2 3 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 37 43 ?_ ?_ (by norm_num)
                    · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 4 9 ?_ ?_ (by norm_num)
                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
          · refine .prime 1002328039319 1 1002328039319 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨19, (by reduce_mod_char), ?_⟩
            · refine .split 2 501164019659 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 126241 3969899 ?_ ?_ (by norm_num)
                · refine .prime 126241 1 126241 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                  · refine .split 96 1315 ?_ ?_ (by norm_num)
                    · refine .split 32 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 5 263 ?_ ?_ (by norm_num)
                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 263 1 263 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                        · refine .split 2 131 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 131 1 131 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 2 65 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 5 13 ?_ ?_ (by norm_num)
                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · refine .split 4 3 ?_ ?_ (by norm_num)
                                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 3969899 1 3969899 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 2 1984949 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 19 104471 ?_ ?_ (by norm_num)
                      · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 2 9 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 104471 1 104471 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
                        · refine .split 10 10447 ?_ ?_ (by norm_num)
                          · refine .split 2 5 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 31 337 ?_ ?_ (by norm_num)
                            · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 15 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 3 5 ?_ ?_ (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 337 1 337 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨10, (by reduce_mod_char), ?_⟩
                              · refine .split 16 21 ?_ ?_ (by norm_num)
                                · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 3 7 ?_ ?_ (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 3 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 187019741 1633882732633192398862869668401346999 ?_ ?_ (by norm_num)
        · refine .prime 187019741 1 187019741 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · refine .split 4 46754935 ?_ ?_ (by norm_num)
            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 5 9350987 ?_ ?_ (by norm_num)
              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 9350987 1 9350987 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 34 275029 ?_ ?_ (by norm_num)
                  · refine .split 2 17 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 229 1201 ?_ ?_ (by norm_num)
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
                    · refine .prime 1201 1 1201 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
                      · refine .split 16 75 ?_ ?_ (by norm_num)
                        · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 3 25 ?_ ?_ (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .split 622491383 2624747550333869278416773953 ?_ ?_ (by norm_num)
          · refine .prime 622491383 1 622491383 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
            · refine .split 2 311245691 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 311245691 1 311245691 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 70 4446367 ?_ ?_ (by norm_num)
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
                  · refine .split 17 261551 ?_ ?_ (by norm_num)
                    · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 841 311 ?_ ?_ (by norm_num)
                      · refine .prime 29 2 841 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 7 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 2 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 311 1 311 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
                        · refine .split 2 155 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 5 31 ?_ ?_ (by norm_num)
                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 15 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 3 5 ?_ ?_ (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .prime 2624747550333869278416773953 1 2624747550333869278416773953 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
            · refine .split 576 4556853385996300830584677 ?_ ?_ (by norm_num)
              · refine .split 64 9 ?_ ?_ (by norm_num)
                · exact .prime 2 6 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 1297 3513379634538396939541 ?_ ?_ (by norm_num)
                · refine .prime 1297 1 1297 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨10, (by reduce_mod_char), ?_⟩
                  · refine .split 16 81 ?_ ?_ (by norm_num)
                    · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 16879 208150935158385979 ?_ ?_ (by norm_num)
                  · refine .prime 16879 1 16879 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                    · refine .split 6 2813 ?_ ?_ (by norm_num)
                      · refine .split 2 3 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 29 97 ?_ ?_ (by norm_num)
                        · refine .prime 29 1 29 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 4 7 ?_ ?_ (by norm_num)
                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 97 1 97 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                          · refine .split 32 3 ?_ ?_ (by norm_num)
                            · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 208150935158385979 1 208150935158385979 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 66 3153802047854333 ?_ ?_ (by norm_num)
                      · refine .split 2 33 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 3 11 ?_ ?_ (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 2 5 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 5461 577513650953 ?_ ?_ (by norm_num)
                        · refine .split 43 127 ?_ ?_ (by norm_num)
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
                          · refine .prime 127 1 127 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 2 63 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 9 7 ?_ ?_ (by norm_num)
                                · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 3023 191039911 ?_ ?_ (by norm_num)
                          · refine .prime 3023 1 3023 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                            · refine .split 2 1511 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 1511 1 1511 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
                                · refine .split 2 755 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 5 151 ?_ ?_ (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 151 1 151 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 75 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .split 3 25 ?_ ?_ (by norm_num)
                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 191039911 1 191039911 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 6 31839985 ?_ ?_ (by norm_num)
                              · refine .split 2 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 5 6367997 ?_ ?_ (by norm_num)
                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 41 155317 ?_ ?_ (by norm_num)
                                  · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                    · refine .split 8 5 ?_ ?_ (by norm_num)
                                      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 155317 1 155317 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                    · refine .split 12 12943 ?_ ?_ (by norm_num)
                                      · refine .split 4 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .split 7 1849 ?_ ?_ (by norm_num)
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

instance : Fact (Nat.Prime order_p256) := ⟨prime_order_p256⟩

end FIPS
