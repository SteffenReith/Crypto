import Mathlib
import Crypto.Primes.PrattPrimes

set_option exponentiation.threshold 1024
set_option linter.style.longLine false

namespace RFC7748

-- Prime according to RFC7748 (cf. [5])
def p25519 := 2 ^ 255 - 19

--
-- [5] RFC 7748, Elliptic curves for security, 2016
--

open PrattPrimes

theorem prime_p25519 : Nat.Prime p25519 := by
  unfold p25519
  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
  · refine .split 12 4824670384888174809315457708695329493886249361068356834977399333663047068329 ?_ ?_ (by norm_num)
    · refine .split 4 3 ?_ ?_ (by norm_num)
      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
    · refine .split 65147 74058212732561358302231226437062788676166966415465897661863160754340907 ?_ ?_ (by norm_num)
      · refine .prime 65147 1 65147 ?_ (by reduce_mod_char; decide) (by norm_num)
        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
        · refine .split 2 32573 ?_ ?_ (by norm_num)
          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .prime 32573 1 32573 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
            · refine .split 4 8143 ?_ ?_ (by norm_num)
              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 17 479 ?_ ?_ (by norm_num)
                · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 479 1 479 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨13, (by reduce_mod_char), ?_⟩
                  · refine .split 2 239 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
      · refine .prime 74058212732561358302231226437062788676166966415465897661863160754340907 1 74058212732561358302231226437062788676166966415465897661863160754340907 ?_ (by reduce_mod_char; decide) (by norm_num)
        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
        · refine .split 121715106 608455393635046074743025129822939058001288405528446877102199301 ?_ ?_ (by norm_num)
          · refine .split 6 20285851 ?_ ?_ (by norm_num)
            · refine .split 2 3 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 353 57467 ?_ ?_ (by norm_num)
              · refine .prime 353 1 353 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · refine .split 32 11 ?_ ?_ (by norm_num)
                  · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 2 5 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 57467 1 57467 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 2 28733 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 59 487 ?_ ?_ (by norm_num)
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
                    · refine .prime 487 1 487 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · refine .split 2 243 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .split 253947789517 2395986178073482737347378734667165195040796357129753 ?_ ?_ (by norm_num)
            · refine .split 132049 1923133 ?_ ?_ (by norm_num)
              · refine .prime 132049 1 132049 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨26, (by reduce_mod_char), ?_⟩
                · refine .split 144 917 ?_ ?_ (by norm_num)
                  · refine .split 16 9 ?_ ?_ (by norm_num)
                    · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 7 131 ?_ ?_ (by norm_num)
                    · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · refine .split 2 3 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
              · refine .prime 1923133 1 1923133 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 12 160261 ?_ ?_ (by norm_num)
                  · refine .split 4 3 ?_ ?_ (by norm_num)
                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 43 3727 ?_ ?_ (by norm_num)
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
                    · refine .prime 3727 1 3727 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · refine .split 2 1863 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 81 23 ?_ ?_ (by norm_num)
                          · exact .prime 3 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
            · refine .split 31757755568855353 75445702479781427272750846543864801 ?_ ?_ (by norm_num)
              · refine .prime 31757755568855353 1 31757755568855353 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨10, (by reduce_mod_char), ?_⟩
                · refine .split 744 42685155334483 ?_ ?_ (by norm_num)
                  · refine .split 8 93 ?_ ?_ (by norm_num)
                    · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                  · refine .split 23861 1788908903 ?_ ?_ (by norm_num)
                    · refine .split 107 223 ?_ ?_ (by norm_num)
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
                      · refine .prime 223 1 223 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 2 111 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 3 37 ?_ ?_ (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 4 9 ?_ ?_ (by norm_num)
                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 4153 430751 ?_ ?_ (by norm_num)
                      · refine .prime 4153 1 4153 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                        · refine .split 8 519 ?_ ?_ (by norm_num)
                          · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 3 173 ?_ ?_ (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                      · refine .prime 430751 1 430751 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
                        · refine .split 2 215375 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 125 1723 ?_ ?_ (by norm_num)
                            · refine .prime 5 3 125 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 1723 1 1723 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 6 287 ?_ ?_ (by norm_num)
                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 7 41 ?_ ?_ (by norm_num)
                                  · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 3 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                    · refine .split 8 5 ?_ ?_ (by norm_num)
                                      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 75445702479781427272750846543864801 1 75445702479781427272750846543864801 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                · refine .split 7200 10478569788858531565659839797759 ?_ ?_ (by norm_num)
                  · refine .split 32 225 ?_ ?_ (by norm_num)
                    · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 9 25 ?_ ?_ (by norm_num)
                      · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 75707 138409523410761641138333837 ?_ ?_ (by norm_num)
                    · refine .prime 75707 1 75707 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 2 37853 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 37853 1 37853 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 4 9463 ?_ ?_ (by norm_num)
                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 9463 1 9463 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 6 1577 ?_ ?_ (by norm_num)
                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 19 83 ?_ ?_ (by norm_num)
                                  · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 9 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 83 1 83 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 41 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                        · refine .split 8 5 ?_ ?_ (by norm_num)
                                          · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 1919519569386763 72106336199 ?_ ?_ (by norm_num)
                      · refine .prime 1919519569386763 1 1919519569386763 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 42 45702846890161 ?_ ?_ (by norm_num)
                          · refine .split 2 21 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 3 7 ?_ ?_ (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 41971 1088914891 ?_ ?_ (by norm_num)
                            · refine .split 19 2209 ?_ ?_ (by norm_num)
                              · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 2 9 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 47 2 2209 ?_ (by reduce_mod_char; decide) (by norm_num)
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
                            · refine .split 127 8574133 ?_ ?_ (by norm_num)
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
                              · refine .prime 8574133 1 8574133 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 12 714511 ?_ ?_ (by norm_num)
                                  · refine .split 4 3 ?_ ?_ (by norm_num)
                                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 7 102073 ?_ ?_ (by norm_num)
                                    · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 103 991 ?_ ?_ (by norm_num)
                                      · refine .prime 103 1 103 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 51 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 3 17 ?_ ?_ (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                              · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 991 1 991 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                        · refine .split 18 55 ?_ ?_ (by norm_num)
                                          · refine .split 2 9 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                      · refine .prime 72106336199 1 72106336199 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                        · refine .split 2 36053168099 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 13 2773320623 ?_ ?_ (by norm_num)
                            · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 4 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 2773320623 1 2773320623 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                              · refine .split 2 1386660311 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 2437 569003 ?_ ?_ (by norm_num)
                                  · refine .prime 2437 1 2437 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 12 203 ?_ ?_ (by norm_num)
                                      · refine .split 4 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .split 7 29 ?_ ?_ (by norm_num)
                                        · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                          · refine .split 2 3 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 29 1 29 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                          · refine .split 4 7 ?_ ?_ (by norm_num)
                                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                              · refine .split 2 3 ?_ ?_ (by norm_num)
                                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 569003 1 569003 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 14 40643 ?_ ?_ (by norm_num)
                                      · refine .split 2 7 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                          · refine .split 2 3 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .split 97 419 ?_ ?_ (by norm_num)
                                        · refine .prime 97 1 97 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                          · refine .split 32 3 ?_ ?_ (by norm_num)
                                            · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 419 1 419 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                          · refine .split 2 209 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .split 11 19 ?_ ?_ (by norm_num)
                                              · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                · refine .split 2 5 ?_ ?_ (by norm_num)
                                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                · refine .split 2 9 ?_ ?_ (by norm_num)
                                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)

instance : Fact (Nat.Prime p25519) := ⟨prime_p25519⟩

end RFC7748
