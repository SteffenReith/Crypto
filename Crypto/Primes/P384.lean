import Mathlib
import Crypto.Primes.PrattPrimes

set_option exponentiation.threshold 768
set_option linter.style.longLine false

namespace FIPS

-- Prime P-384 according to NIST (cf. [2, 3, 4])
def p384 := 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1

-- Order of base point for P-384
def order_p384 := 39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643

--
-- [2] FIPS 186-5, Digital Signature Standard, 2023
-- [3] Recommended Elliptic Curves for federal Government use, 1999
-- [4] J. Solinas, Generalized mersenne numbers, 1999
--

open PrattPrimes

theorem prime_p384 : Nat.Prime p384 := by
  unfold p384
  refine check_prime_cert ⟨19, (by reduce_mod_char), ?_⟩
  · refine .split 38 1036894899905117874007343160530095100133677349222774912314428773795940046618338692869664897059445736891094920345061 ?_ ?_ (by norm_num)
    · refine .split 2 19 ?_ ?_ (by norm_num)
      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
        · refine .split 2 9 ?_ ?_ (by norm_num)
          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
          · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
    · refine .split 67 15476043282165938418020047172090971643786229092877237497230280205909552934602070042830819359096205028225297318583 ?_ ?_ (by norm_num)
      · refine .prime 67 1 67 ?_ (by reduce_mod_char; decide) (by norm_num)
        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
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
      · refine .split 807145746439 19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097 ?_ ?_ (by norm_num)
        · refine .prime 807145746439 1 807145746439 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
          · refine .split 6 134524291073 ?_ ?_ (by norm_num)
            · refine .split 2 3 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 47 2862218959 ?_ ?_ (by norm_num)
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
              · refine .prime 2862218959 1 2862218959 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · refine .split 6 477036493 ?_ ?_ (by norm_num)
                  · refine .split 2 3 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 157 3038449 ?_ ?_ (by norm_num)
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
                    · refine .split 1373 2213 ?_ ?_ (by norm_num)
                      · refine .prime 1373 1 1373 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 343 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 7 3 343 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 2 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 2213 1 2213 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 553 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 7 79 ?_ ?_ (by norm_num)
                            · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 79 1 79 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 39 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 3 13 ?_ ?_ (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 4 3 ?_ ?_ (by norm_num)
                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097 1 19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
          · refine .split 6888290716208 2783533838505332202548685817932368799879351932612643171685096337515198750205240078477087 ?_ ?_ (by norm_num)
            · refine .split 21296 323454673 ?_ ?_ (by norm_num)
              · refine .split 16 1331 ?_ ?_ (by norm_num)
                · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 11 3 1331 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 2 5 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 8389 38557 ?_ ?_ (by norm_num)
                · refine .prime 8389 1 8389 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                  · refine .split 4 2097 ?_ ?_ (by norm_num)
                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 9 233 ?_ ?_ (by norm_num)
                      · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 233 1 233 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 8 29 ?_ ?_ (by norm_num)
                          · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 29 1 29 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 4 7 ?_ ?_ (by norm_num)
                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 38557 1 38557 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 324 119 ?_ ?_ (by norm_num)
                    · refine .split 4 81 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 7 17 ?_ ?_ (by norm_num)
                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 2 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 423867317605027118778469 6566993308738930588330512200382809924575610638753396583902076723 ?_ ?_ (by norm_num)
              · refine .split 312289 1357291859799823621 ?_ ?_ (by norm_num)
                · refine .prime 312289 1 312289 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨14, (by reduce_mod_char), ?_⟩
                  · refine .split 32 9759 ?_ ?_ (by norm_num)
                    · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 3 3253 ?_ ?_ (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 3253 1 3253 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 813 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 3 271 ?_ ?_ (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 271 1 271 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                              · refine .split 2 135 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 27 5 ?_ ?_ (by norm_num)
                                  · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 1357291859799823621 1 1357291859799823621 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 60 22621530996663727 ?_ ?_ (by norm_num)
                    · refine .split 4 15 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 3 5 ?_ ?_ (by norm_num)
                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 67 337634790994981 ?_ ?_ (by norm_num)
                      · refine .prime 67 1 67 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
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
                      · refine .split 6317 53448597593 ?_ ?_ (by norm_num)
                        · refine .prime 6317 1 6317 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 4 1579 ?_ ?_ (by norm_num)
                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 1579 1 1579 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 789 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 3 263 ?_ ?_ (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                        · refine .prime 53448597593 1 53448597593 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                          · refine .split 8 6681074699 ?_ ?_ (by norm_num)
                            · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 13 513928823 ?_ ?_ (by norm_num)
                              · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 4 3 ?_ ?_ (by norm_num)
                                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 513928823 1 513928823 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                · refine .split 22 23360401 ?_ ?_ (by norm_num)
                                  · refine .split 2 11 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 5 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 59 395939 ?_ ?_ (by norm_num)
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
                                    · refine .split 599 661 ?_ ?_ (by norm_num)
                                      · refine .prime 599 1 599 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 299 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 13 23 ?_ ?_ (by norm_num)
                                            · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · refine .split 4 3 ?_ ?_ (by norm_num)
                                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
              · refine .split 529709925838459440593 12397338596863679689524759770405177749801411 ?_ ?_ (by norm_num)
                · refine .prime 529709925838459440593 1 529709925838459440593 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · refine .split 112 4729552909271959291 ?_ ?_ (by norm_num)
                    · refine .split 16 7 ?_ ?_ (by norm_num)
                      · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 2 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 181 26130126570563311 ?_ ?_ (by norm_num)
                      · refine .prime 181 1 181 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 45 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 9 5 ?_ ?_ (by norm_num)
                            · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 105957871 246608641 ?_ ?_ (by norm_num)
                        · refine .prime 105957871 1 105957871 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                          · refine .split 30 3531929 ?_ ?_ (by norm_num)
                            · refine .split 2 15 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 3 5 ?_ ?_ (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 19 185891 ?_ ?_ (by norm_num)
                              · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 2 9 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 211 881 ?_ ?_ (by norm_num)
                                · refine .prime 211 1 211 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · refine .split 6 35 ?_ ?_ (by norm_num)
                                    · refine .split 2 3 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 5 7 ?_ ?_ (by norm_num)
                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 3 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                        · refine .prime 246608641 1 246608641 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨19, (by reduce_mod_char), ?_⟩
                          · refine .split 2304 107035 ?_ ?_ (by norm_num)
                            · refine .split 256 9 ?_ ?_ (by norm_num)
                              · exact .prime 2 8 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 5 21407 ?_ ?_ (by norm_num)
                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 21407 1 21407 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                · refine .split 14 1529 ?_ ?_ (by norm_num)
                                  · refine .split 2 7 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 11 139 ?_ ?_ (by norm_num)
                                    · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 5 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 139 1 139 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 69 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .split 3 23 ?_ ?_ (by norm_num)
                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                · refine .prime 12397338596863679689524759770405177749801411 1 12397338596863679689524759770405177749801411 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 6 2066223099477279948254126628400862958300235 ?_ ?_ (by norm_num)
                    · refine .split 2 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 5 413244619895455989650825325680172591660047 ?_ ?_ (by norm_num)
                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 413244619895455989650825325680172591660047 1 413244619895455989650825325680172591660047 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                        · refine .split 34 12154253526336940872083097814122723284119 ?_ ?_ (by norm_num)
                          · refine .split 2 17 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 97 125301582745741658475083482619821889527 ?_ ?_ (by norm_num)
                            · refine .prime 97 1 97 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                              · refine .split 32 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 6051631 20705423504133292078628634597817 ?_ ?_ (by norm_num)
                              · refine .prime 6051631 1 6051631 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                · refine .split 30 201721 ?_ ?_ (by norm_num)
                                  · refine .split 2 15 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 3 5 ?_ ?_ (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 13 15517 ?_ ?_ (by norm_num)
                                    · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 4 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 59 263 ?_ ?_ (by norm_num)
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
                              · refine .prime 20705423504133292078628634597817 1 20705423504133292078628634597817 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                · refine .split 8 2588177938016661509828579324727 ?_ ?_ (by norm_num)
                                  · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 3 862725979338887169942859774909 ?_ ?_ (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 862725979338887169942859774909 1 862725979338887169942859774909 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 4 215681494834721792485714943727 ?_ ?_ (by norm_num)
                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .split 9 23964610537191310276190549303 ?_ ?_ (by norm_num)
                                          · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 23964610537191310276190549303 1 23964610537191310276190549303 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                            · refine .split 2 11982305268595655138095274651 ?_ ?_ (by norm_num)
                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .split 336757 35581458644053887931343 ?_ ?_ (by norm_num)
                                                · refine .prime 336757 1 336757 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                  · refine .split 12 28063 ?_ ?_ (by norm_num)
                                                    · refine .split 4 3 ?_ ?_ (by norm_num)
                                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · refine .split 7 4009 ?_ ?_ (by norm_num)
                                                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                        · refine .split 2 3 ?_ ?_ (by norm_num)
                                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · refine .split 19 211 ?_ ?_ (by norm_num)
                                                        · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                          · refine .split 2 9 ?_ ?_ (by norm_num)
                                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                            · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · refine .prime 211 1 211 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                          · refine .split 6 35 ?_ ?_ (by norm_num)
                                                            · refine .split 2 3 ?_ ?_ (by norm_num)
                                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                            · refine .split 5 7 ?_ ?_ (by norm_num)
                                                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                              · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .prime 35581458644053887931343 1 35581458644053887931343 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                  refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                  · refine .split 34 1046513489530996703863 ?_ ?_ (by norm_num)
                                                    · refine .split 2 17 ?_ ?_ (by norm_num)
                                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                        · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · refine .split 41 25524719256853578143 ?_ ?_ (by norm_num)
                                                      · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                                        · refine .split 8 5 ?_ ?_ (by norm_num)
                                                          · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                          · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · refine .split 568151 44925942675193 ?_ ?_ (by norm_num)
                                                        · refine .prime 568151 1 568151 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                          refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
                                                          · refine .split 50 11363 ?_ ?_ (by norm_num)
                                                            · refine .split 2 25 ?_ ?_ (by norm_num)
                                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                              · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                            · refine .split 11 1033 ?_ ?_ (by norm_num)
                                                              · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                · refine .split 2 5 ?_ ?_ (by norm_num)
                                                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                              · refine .prime 1033 1 1033 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                                · refine .split 8 129 ?_ ?_ (by norm_num)
                                                                  · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                  · refine .split 3 43 ?_ ?_ (by norm_num)
                                                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                                        · refine .prime 44925942675193 1 44925942675193 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                          · refine .split 24 1871914278133 ?_ ?_ (by norm_num)
                                                            · refine .split 8 3 ?_ ?_ (by norm_num)
                                                              · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                            · refine .split 3517 532247449 ?_ ?_ (by norm_num)
                                                              · refine .prime 3517 1 3517 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                · refine .split 4 879 ?_ ?_ (by norm_num)
                                                                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                  · refine .split 3 293 ?_ ?_ (by norm_num)
                                                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                    · refine .prime 293 1 293 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                      · refine .split 4 73 ?_ ?_ (by norm_num)
                                                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                        · refine .prime 73 1 73 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                                          · refine .split 8 9 ?_ ?_ (by norm_num)
                                                                            · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                            · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                              · refine .prime 532247449 1 532247449 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                                                · refine .split 24 22176977 ?_ ?_ (by norm_num)
                                                                  · refine .split 8 3 ?_ ?_ (by norm_num)
                                                                    · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                  · refine .split 61 363557 ?_ ?_ (by norm_num)
                                                                    · refine .prime 61 1 61 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                      · refine .split 4 15 ?_ ?_ (by norm_num)
                                                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                        · refine .split 3 5 ?_ ?_ (by norm_num)
                                                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                          · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                    · refine .prime 363557 1 363557 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                      · refine .split 4 90889 ?_ ?_ (by norm_num)
                                                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                        · refine .split 97 937 ?_ ?_ (by norm_num)
                                                                          · refine .prime 97 1 97 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                            refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                                            · refine .split 32 3 ?_ ?_ (by norm_num)
                                                                              · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                          · refine .prime 937 1 937 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                            refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                                            · refine .split 8 117 ?_ ?_ (by norm_num)
                                                                              · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                              · refine .split 9 13 ?_ ?_ (by norm_num)
                                                                                · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                                · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                                  · refine .split 4 3 ?_ ?_ (by norm_num)
                                                                                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)

instance : Fact (Nat.Prime p384) := ⟨prime_p384⟩

theorem prime_order_p384 : Nat.Prime order_p384 := by
  unfold order_p384
  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
  · refine .split 882 44673476413145668041132698526239924949069999172863318217626876734271722674731591348524893773415300355503893031681 ?_ ?_ (by norm_num)
    · refine .split 2 441 ?_ ?_ (by norm_num)
      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 9 49 ?_ ?_ (by norm_num)
        · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 7 2 49 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
          · refine .split 2 3 ?_ ?_ (by norm_num)
            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
    · refine .split 13 3436421262549666772394822963556917303774615320989486016740528979559363282671660872963453367185792335038761002437 ?_ ?_ (by norm_num)
      · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
        · refine .split 4 3 ?_ ?_ (by norm_num)
          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 1124679999981664229965379347 3055465788140352002733946906144561090641249606160407884365391979704929268480326390471 ?_ ?_ (by norm_num)
        · refine .prime 1124679999981664229965379347 1 1124679999981664229965379347 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · refine .split 6 187446666663610704994229891 ?_ ?_ (by norm_num)
            · refine .split 2 3 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 1553 120699720968197491947347 ?_ ?_ (by norm_num)
              · refine .prime 1553 1 1553 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · refine .split 16 97 ?_ ?_ (by norm_num)
                  · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 97 1 97 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                    · refine .split 32 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 120699720968197491947347 1 120699720968197491947347 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · refine .split 78 1547432320105096050607 ?_ ?_ (by norm_num)
                  · refine .split 2 39 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 3 13 ?_ ?_ (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 34429 44945607485117083 ?_ ?_ (by norm_num)
                    · refine .prime 34429 1 34429 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 12 2869 ?_ ?_ (by norm_num)
                        · refine .split 4 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 19 151 ?_ ?_ (by norm_num)
                          · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 2 9 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 151 1 151 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                            · refine .split 2 75 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 3 25 ?_ ?_ (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 290064143 154950581 ?_ ?_ (by norm_num)
                      · refine .prime 290064143 1 290064143 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                        · refine .split 158 1835849 ?_ ?_ (by norm_num)
                          · refine .split 2 79 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 79 1 79 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 39 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 3 13 ?_ ?_ (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 4 3 ?_ ?_ (by norm_num)
                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 491 3739 ?_ ?_ (by norm_num)
                            · refine .prime 491 1 491 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 2 245 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 5 49 ?_ ?_ (by norm_num)
                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 7 2 49 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 3 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 3739 1 3739 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                              · refine .split 6 623 ?_ ?_ (by norm_num)
                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 7 89 ?_ ?_ (by norm_num)
                                  · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 3 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 89 1 89 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 8 11 ?_ ?_ (by norm_num)
                                      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 5 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 154950581 1 154950581 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 20 7747529 ?_ ?_ (by norm_num)
                          · refine .split 4 5 ?_ ?_ (by norm_num)
                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 17 455737 ?_ ?_ (by norm_num)
                            · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 455737 1 455737 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
                              · refine .split 24 18989 ?_ ?_ (by norm_num)
                                · refine .split 8 3 ?_ ?_ (by norm_num)
                                  · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 17 1117 ?_ ?_ (by norm_num)
                                  · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 1117 1 1117 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 4 279 ?_ ?_ (by norm_num)
                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .split 9 31 ?_ ?_ (by norm_num)
                                        · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                          · refine .split 2 15 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .split 3 5 ?_ ?_ (by norm_num)
                                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 3055465788140352002733946906144561090641249606160407884365391979704929268480326390471 1 3055465788140352002733946906144561090641249606160407884365391979704929268480326390471 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨12, (by reduce_mod_char), ?_⟩
          · refine .split 4530 674495758971380133053851414159947260627207418578456486614876816711904915779321499 ?_ ?_ (by norm_num)
            · refine .split 6 755 ?_ ?_ (by norm_num)
              · refine .split 2 3 ?_ ?_ (by norm_num)
                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
            · refine .split 443114489 1522170400010052781311448866118993596319093548255553626491497588362327091 ?_ ?_ (by norm_num)
              · refine .split 347 1276987 ?_ ?_ (by norm_num)
                · refine .prime 347 1 347 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 2 173 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                · refine .prime 1276987 1 1276987 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 6 212831 ?_ ?_ (by norm_num)
                    · refine .split 2 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 29 7339 ?_ ?_ (by norm_num)
                      · refine .prime 29 1 29 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 7 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 2 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 41 179 ?_ ?_ (by norm_num)
                        · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                          · refine .split 8 5 ?_ ?_ (by norm_num)
                            · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 179 1 179 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 2 89 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 89 1 89 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 8 11 ?_ ?_ (by norm_num)
                                · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · refine .split 2 5 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 1436833069313 1059392654943455286185473617842338478315215895509773412096307 ?_ ?_ (by norm_num)
                · refine .prime 1436833069313 1 1436833069313 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · refine .split 256 5612629177 ?_ ?_ (by norm_num)
                    · exact .prime 2 8 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 16979 330563 ?_ ?_ (by norm_num)
                      · refine .prime 16979 1 16979 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 2 8489 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 13 653 ?_ ?_ (by norm_num)
                            · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 4 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 653 1 653 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 4 163 ?_ ?_ (by norm_num)
                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 163 1 163 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · refine .split 2 81 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 330563 1 330563 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 2 165281 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 19 8699 ?_ ?_ (by norm_num)
                            · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 2 9 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 8699 1 8699 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 2 4349 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                · refine .prime 1059392654943455286185473617842338478315215895509773412096307 1 1059392654943455286185473617842338478315215895509773412096307 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 124712362 8494688401005950686632601969661503791542460686533813 ?_ ?_ (by norm_num)
                    · refine .split 2 62356181 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 251 248431 ?_ ?_ (by norm_num)
                        · refine .prime 251 1 251 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                          · refine .split 2 125 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 5 3 125 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 248431 1 248431 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                          · refine .split 6 41405 ?_ ?_ (by norm_num)
                            · refine .split 2 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 5 8281 ?_ ?_ (by norm_num)
                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 49 169 ?_ ?_ (by norm_num)
                                · refine .prime 7 2 49 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 13 2 169 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · refine .split 4 3 ?_ ?_ (by norm_num)
                                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 8463023 1003741618214431260157582222057236969761568731 ?_ ?_ (by norm_num)
                      · refine .prime 8463023 1 8463023 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                        · refine .split 2 4231511 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 113 37447 ?_ ?_ (by norm_num)
                            · refine .prime 113 1 113 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 16 7 ?_ ?_ (by norm_num)
                                · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 37447 1 37447 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 18723 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 3 6241 ?_ ?_ (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 79 2 6241 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 39 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .split 3 13 ?_ ?_ (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                          · refine .split 4 3 ?_ ?_ (by norm_num)
                                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 55942463741690639 17942392077136950785977011829 ?_ ?_ (by norm_num)
                        · refine .prime 55942463741690639 1 55942463741690639 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                          · refine .split 14 3995890267263617 ?_ ?_ (by norm_num)
                            · refine .split 2 7 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 107 37344768852931 ?_ ?_ (by norm_num)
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
                              · refine .prime 37344768852931 1 37344768852931 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 30 1244825628431 ?_ ?_ (by norm_num)
                                  · refine .split 2 15 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 3 5 ?_ ?_ (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 847 1469687873 ?_ ?_ (by norm_num)
                                    · refine .split 7 121 ?_ ?_ (by norm_num)
                                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 3 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 11 2 121 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 5 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 149 9863677 ?_ ?_ (by norm_num)
                                      · refine .prime 149 1 149 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 4 37 ?_ ?_ (by norm_num)
                                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · refine .split 4 9 ?_ ?_ (by norm_num)
                                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 9863677 1 9863677 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                        · refine .split 36 273991 ?_ ?_ (by norm_num)
                                          · refine .split 4 9 ?_ ?_ (by norm_num)
                                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 311 881 ?_ ?_ (by norm_num)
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
                        · refine .prime 17942392077136950785977011829 1 17942392077136950785977011829 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                          · refine .split 4 4485598019284237696494252957 ?_ ?_ (by norm_num)
                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 3 1495199339761412565498084319 ?_ ?_ (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 1495199339761412565498084319 1 1495199339761412565498084319 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                · refine .split 54 27688876662248380842557117 ?_ ?_ (by norm_num)
                                  · refine .split 2 27 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 64901 426632512014427833817 ?_ ?_ (by norm_num)
                                    · refine .prime 64901 1 64901 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 100 649 ?_ ?_ (by norm_num)
                                        · refine .split 4 25 ?_ ?_ (by norm_num)
                                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .split 11 59 ?_ ?_ (by norm_num)
                                          · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · refine .split 2 5 ?_ ?_ (by norm_num)
                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                    · refine .prime 426632512014427833817 1 426632512014427833817 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
                                      · refine .split 312 1367411897482140493 ?_ ?_ (by norm_num)
                                        · refine .split 8 39 ?_ ?_ (by norm_num)
                                          · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 3 13 ?_ ?_ (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · refine .split 4 3 ?_ ?_ (by norm_num)
                                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .split 89 15364178623394837 ?_ ?_ (by norm_num)
                                          · refine .prime 89 1 89 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                            · refine .split 8 11 ?_ ?_ (by norm_num)
                                              · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                · refine .split 2 5 ?_ ?_ (by norm_num)
                                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 659 23314383343543 ?_ ?_ (by norm_num)
                                            · refine .prime 659 1 659 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · refine .split 2 329 ?_ ?_ (by norm_num)
                                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .split 7 47 ?_ ?_ (by norm_num)
                                                  · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                    · refine .split 2 3 ?_ ?_ (by norm_num)
                                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                            · refine .prime 23314383343543 1 23314383343543 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                              · refine .split 6 3885730557257 ?_ ?_ (by norm_num)
                                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .split 17 228572385721 ?_ ?_ (by norm_num)
                                                  · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                    · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .prime 228572385721 1 228572385721 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                    refine check_prime_cert ⟨23, (by reduce_mod_char), ?_⟩
                                                    · refine .split 24 9523849405 ?_ ?_ (by norm_num)
                                                      · refine .split 8 3 ?_ ?_ (by norm_num)
                                                        · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · refine .split 5 1904769881 ?_ ?_ (by norm_num)
                                                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · refine .split 7 272109983 ?_ ?_ (by norm_num)
                                                          · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                            · refine .split 2 3 ?_ ?_ (by norm_num)
                                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                          · refine .prime 272109983 1 272109983 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                            refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                            · refine .split 38 7160789 ?_ ?_ (by norm_num)
                                                              · refine .split 2 19 ?_ ?_ (by norm_num)
                                                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                  · refine .split 2 9 ?_ ?_ (by norm_num)
                                                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                    · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                              · refine .split 73 98093 ?_ ?_ (by norm_num)
                                                                · refine .prime 73 1 73 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                  refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                                  · refine .split 8 9 ?_ ?_ (by norm_num)
                                                                    · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                    · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                · refine .split 233 421 ?_ ?_ (by norm_num)
                                                                  · refine .prime 233 1 233 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                                    · refine .split 8 29 ?_ ?_ (by norm_num)
                                                                      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                      · refine .prime 29 1 29 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                        · refine .split 4 7 ?_ ?_ (by norm_num)
                                                                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                          · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                                            · refine .split 2 3 ?_ ?_ (by norm_num)
                                                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                  · refine .prime 421 1 421 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                    · refine .split 12 35 ?_ ?_ (by norm_num)
                                                                      · refine .split 4 3 ?_ ?_ (by norm_num)
                                                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                      · refine .split 5 7 ?_ ?_ (by norm_num)
                                                                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                        · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                                          · refine .split 2 3 ?_ ?_ (by norm_num)
                                                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)

instance : Fact (Nat.Prime order_p384) := ⟨prime_order_p384⟩

end FIPS
