import Mathlib
import Crypto.Primes.PrattPrimes

set_option exponentiation.threshold 1024
set_option linter.style.longLine false

namespace RFC7748

-- Prime according to RFC7748 (cf. [5])
def p448 := 2 ^ 448 - 2 ^ 224 - 1

--
-- [5] RFC 7748, Elliptic curves for security, 2016
--

open PrattPrimes

theorem prime_p448 : Nat.Prime p448 := by
  unfold p448
  refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
  · refine .split 6761967981954577442 107489228910177546931169663782028731649001922190454892002222678308885110586306152157308349837258769435926628360890639 ?_ ?_ (by norm_num)
    · refine .split 1282 5274546007764881 ?_ ?_ (by norm_num)
      · refine .split 2 641 ?_ ?_ (by norm_num)
        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 641 1 641 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
          · refine .split 128 5 ?_ ?_ (by norm_num)
            · exact .prime 2 7 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 18287 288431454463 ?_ ?_ (by norm_num)
        · refine .prime 18287 1 18287 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
          · refine .split 2 9143 ?_ ?_ (by norm_num)
            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 41 223 ?_ ?_ (by norm_num)
              · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                · refine .split 8 5 ?_ ?_ (by norm_num)
                  · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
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
        · refine .split 196687 1466449 ?_ ?_ (by norm_num)
          · refine .prime 196687 1 196687 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
            · refine .split 18 10927 ?_ ?_ (by norm_num)
              · refine .split 2 9 ?_ ?_ (by norm_num)
                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 49 223 ?_ ?_ (by norm_num)
                · refine .prime 7 2 49 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · refine .split 2 3 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
          · refine .prime 1466449 1 1466449 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
            · refine .split 48 30551 ?_ ?_ (by norm_num)
              · refine .split 16 3 ?_ ?_ (by norm_num)
                · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 137 223 ?_ ?_ (by norm_num)
                · refine .prime 137 1 137 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · refine .split 8 17 ?_ ?_ (by norm_num)
                    · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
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
    · refine .split 28719890385933275048174522729092873 3742675458219183635390415897129183832288399365441851410848587625271384772254182743 ?_ ?_ (by norm_num)
      · refine .split 2916841 9846231037596247120831928353 ?_ ?_ (by norm_num)
        · refine .prime 2916841 1 2916841 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨13, (by reduce_mod_char), ?_⟩
          · refine .split 24 121535 ?_ ?_ (by norm_num)
            · refine .split 8 3 ?_ ?_ (by norm_num)
              · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 5 24307 ?_ ?_ (by norm_num)
              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 109 223 ?_ ?_ (by norm_num)
                · refine .prime 109 1 109 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                  · refine .split 4 27 ?_ ?_ (by norm_num)
                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
        · refine .split 6700417 1469495262398780123809 ?_ ?_ (by norm_num)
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
          · refine .prime 1469495262398780123809 1 1469495262398780123809 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
            · refine .split 4704 312392700339876727 ?_ ?_ (by norm_num)
              · refine .split 32 147 ?_ ?_ (by norm_num)
                · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 3 49 ?_ ?_ (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 7 2 49 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                    · refine .split 2 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 223 1400864127084649 ?_ ?_ (by norm_num)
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
                · refine .split 411743 3402277943 ?_ ?_ (by norm_num)
                  · refine .prime 411743 1 411743 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨10, (by reduce_mod_char), ?_⟩
                    · refine .split 58 7099 ?_ ?_ (by norm_num)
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
                      · refine .split 31 229 ?_ ?_ (by norm_num)
                        · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                          · refine .split 2 15 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 3 5 ?_ ?_ (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                  · refine .prime 3402277943 1 3402277943 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                    · refine .split 14 243019853 ?_ ?_ (by norm_num)
                      · refine .split 2 7 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                          · refine .split 2 3 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 151 1609403 ?_ ?_ (by norm_num)
                        · refine .prime 151 1 151 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                          · refine .split 2 75 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 3 25 ?_ ?_ (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 1609403 1 1609403 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 46 34987 ?_ ?_ (by norm_num)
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
                            · refine .split 59 593 ?_ ?_ (by norm_num)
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
                              · refine .prime 593 1 593 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 16 37 ?_ ?_ (by norm_num)
                                  · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 4 9 ?_ ?_ (by norm_num)
                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 167773885276849215533569 22307854717933434971084553887143117809550719256493041545047 ?_ ?_ (by norm_num)
        · refine .prime 167773885276849215533569 1 167773885276849215533569 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
          · refine .split 13824 12136421099309115707 ?_ ?_ (by norm_num)
            · refine .split 512 27 ?_ ?_ (by norm_num)
              · exact .prime 2 9 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 49 247682063251206443 ?_ ?_ (by norm_num)
              · refine .prime 7 2 49 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · refine .split 2 3 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 2531 97859369123353 ?_ ?_ (by norm_num)
                · refine .prime 2531 1 2531 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 10 253 ?_ ?_ (by norm_num)
                    · refine .split 2 5 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 11 23 ?_ ?_ (by norm_num)
                      · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 2 5 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                · refine .prime 97859369123353 1 97859369123353 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                  · refine .split 4824 20285938873 ?_ ?_ (by norm_num)
                    · refine .split 8 603 ?_ ?_ (by norm_num)
                      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 9 67 ?_ ?_ (by norm_num)
                        · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                    · refine .split 197 102974309 ?_ ?_ (by norm_num)
                      · refine .prime 197 1 197 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 49 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 7 2 49 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 2 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 271 379979 ?_ ?_ (by norm_num)
                        · refine .prime 271 1 271 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                          · refine .split 2 135 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 27 5 ?_ ?_ (by norm_num)
                              · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 379979 1 379979 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 2 189989 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 189989 1 189989 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 4 47497 ?_ ?_ (by norm_num)
                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 47497 1 47497 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                  · refine .split 8 5937 ?_ ?_ (by norm_num)
                                    · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 3 1979 ?_ ?_ (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 1979 1 1979 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 989 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 23 43 ?_ ?_ (by norm_num)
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
        · refine .split 596242599987116128415063 37414057161322375957408148834323969 ?_ ?_ (by norm_num)
          · refine .prime 596242599987116128415063 1 596242599987116128415063 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
            · refine .split 74 8057332432258326059663 ?_ ?_ (by norm_num)
              · refine .split 2 37 ?_ ?_ (by norm_num)
                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 4 9 ?_ ?_ (by norm_num)
                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 223 36131535570665139281 ?_ ?_ (by norm_num)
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
                · refine .prime 36131535570665139281 1 36131535570665139281 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · refine .split 80 451644194633314241 ?_ ?_ (by norm_num)
                    · refine .split 16 5 ?_ ?_ (by norm_num)
                      · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 13 34741861125639557 ?_ ?_ (by norm_num)
                      · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 34741861125639557 1 34741861125639557 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨13, (by reduce_mod_char), ?_⟩
                        · refine .split 1372 25322056214023 ?_ ?_ (by norm_num)
                          · refine .split 4 343 ?_ ?_ (by norm_num)
                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 7 3 343 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 31 816840523033 ?_ ?_ (by norm_num)
                            · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 15 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 3 5 ?_ ?_ (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 463 1764234391 ?_ ?_ (by norm_num)
                              · refine .prime 463 1 463 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 6 77 ?_ ?_ (by norm_num)
                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 7 11 ?_ ?_ (by norm_num)
                                    · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 5 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 1764234391 1 1764234391 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 6 294039065 ?_ ?_ (by norm_num)
                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 5 58807813 ?_ ?_ (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 271 217003 ?_ ?_ (by norm_num)
                                      · refine .prime 271 1 271 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 135 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 27 5 ?_ ?_ (by norm_num)
                                            · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 217003 1 217003 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                        · refine .split 6 36167 ?_ ?_ (by norm_num)
                                          · refine .split 2 3 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 59 613 ?_ ?_ (by norm_num)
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
                                            · refine .prime 613 1 613 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · refine .split 4 153 ?_ ?_ (by norm_num)
                                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .split 9 17 ?_ ?_ (by norm_num)
                                                  · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                    · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .prime 37414057161322375957408148834323969 1 37414057161322375957408148834323969 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨23, (by reduce_mod_char), ?_⟩
            · refine .split 32256 1159910006241393103838298264953 ?_ ?_ (by norm_num)
              · refine .split 512 63 ?_ ?_ (by norm_num)
                · exact .prime 2 9 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 9 7 ?_ ?_ (by norm_num)
                  · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                    · refine .split 2 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 36753053 31559555235898174332301 ?_ ?_ (by norm_num)
                · refine .prime 36753053 1 36753053 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 28 1312609 ?_ ?_ (by norm_num)
                    · refine .split 4 7 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 2 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 443 2963 ?_ ?_ (by norm_num)
                      · refine .prime 443 1 443 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 2 221 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 13 17 ?_ ?_ (by norm_num)
                            · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 4 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 2963 1 2963 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 2 1481 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 1481 1 1481 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 8 185 ?_ ?_ (by norm_num)
                              · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 5 37 ?_ ?_ (by norm_num)
                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · refine .split 4 9 ?_ ?_ (by norm_num)
                                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 1255525949 25136521679249 ?_ ?_ (by norm_num)
                  · refine .prime 1255525949 1 1255525949 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 4 313881487 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 2683 116989 ?_ ?_ (by norm_num)
                        · refine .prime 2683 1 2683 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 2 1341 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 9 149 ?_ ?_ (by norm_num)
                              · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 149 1 149 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 4 37 ?_ ?_ (by norm_num)
                                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 4 9 ?_ ?_ (by norm_num)
                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 116989 1 116989 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨10, (by reduce_mod_char), ?_⟩
                          · refine .split 4 29247 ?_ ?_ (by norm_num)
                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 3 9749 ?_ ?_ (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 9749 1 9749 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 4 2437 ?_ ?_ (by norm_num)
                                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                  · refine .prime 25136521679249 1 25136521679249 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                    · refine .split 16 1571032604953 ?_ ?_ (by norm_num)
                      · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 49 32061889897 ?_ ?_ (by norm_num)
                        · refine .prime 7 2 49 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                          · refine .split 2 3 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 32061889897 1 32061889897 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨10, (by reduce_mod_char), ?_⟩
                          · refine .split 8 4007736237 ?_ ?_ (by norm_num)
                            · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 3 1335912079 ?_ ?_ (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 1335912079 1 1335912079 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                · refine .split 114 11718527 ?_ ?_ (by norm_num)
                                  · refine .split 2 57 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 3 19 ?_ ?_ (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 9 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 31 378017 ?_ ?_ (by norm_num)
                                    · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                      · refine .split 2 15 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .split 3 5 ?_ ?_ (by norm_num)
                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 61 6197 ?_ ?_ (by norm_num)
                                      · refine .prime 61 1 61 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 4 15 ?_ ?_ (by norm_num)
                                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 3 5 ?_ ?_ (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 6197 1 6197 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 4 1549 ?_ ?_ (by norm_num)
                                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 1549 1 1549 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · refine .split 4 387 ?_ ?_ (by norm_num)
                                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .split 9 43 ?_ ?_ (by norm_num)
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

instance : Fact (Nat.Prime p448) := ⟨prime_p448⟩

end RFC7748
