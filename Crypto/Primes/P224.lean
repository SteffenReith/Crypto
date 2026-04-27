import Mathlib
import Crypto.Primes.PrattPrimes

set_option exponentiation.threshold 1024
set_option linter.style.longLine false

namespace FIPS

-- Prime P-224 according to NIST (cf. [2, 3, 4])
def p224 := 2 ^ 224 - 2 ^ 96 + 1

-- Order of base point for P-224
def order_p224 := 0xffffffffffffffffffffffffffff16a2e0b8f03e13dd29455c5c2a3d

--
-- [2] FIPS 186-5, Digital Signature Standard, 2023
-- [3] Recommended Elliptic Curves for federal Government use, 1999
-- [4] J. Solinas, Generalized mersenne numbers, 1999
--

open PrattPrimes

theorem prime_p224 : Nat.Prime p224 := by
  unfold p224
  refine check_prime_cert ⟨22, (by reduce_mod_char), ?_⟩
  · refine .split 5192217630372313364192902785269760 5192376087906286159508272029171713 ?_ ?_ (by norm_num)
    · refine .split 237684487542793012780631851008 21845 ?_ ?_ (by norm_num)
      · refine .split 79228162514264337593543950336 3 ?_ ?_ (by norm_num)
        · exact .prime 2 96 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 5 4369 ?_ ?_ (by norm_num)
        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .split 17 257 ?_ ?_ (by norm_num)
          · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
            · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .prime 257 1 257 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
            · exact .prime 2 8 256 (by decide) (by reduce_mod_char; decide) (by norm_num)
    · refine .split 42009217 123600877586132732716924289 ?_ ?_ (by norm_num)
      · refine .split 641 65537 ?_ ?_ (by norm_num)
        · refine .prime 641 1 641 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
          · refine .split 128 5 ?_ ?_ (by norm_num)
            · exact .prime 2 7 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 65537 1 65537 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
          · exact .prime 2 16 65536 (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 274177 450806878717517270657 ?_ ?_ (by norm_num)
        · refine .prime 274177 1 274177 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
          · refine .split 2304 119 ?_ ?_ (by norm_num)
            · refine .split 256 9 ?_ ?_ (by norm_num)
              · exact .prime 2 8 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 7 17 ?_ ?_ (by norm_num)
              · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · refine .split 2 3 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .split 6700417 67280421310721 ?_ ?_ (by norm_num)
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
          · refine .prime 67280421310721 1 67280421310721 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
            · refine .split 1280 52562829149 ?_ ?_ (by norm_num)
              · refine .split 256 5 ?_ ?_ (by norm_num)
                · exact .prime 2 8 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 47 1118358067 ?_ ?_ (by norm_num)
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
                · refine .split 373 2998279 ?_ ?_ (by norm_num)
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
                  · refine .prime 2998279 1 2998279 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                    · refine .split 2 1499139 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 9 166571 ?_ ?_ (by norm_num)
                        · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 166571 1 166571 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 2 83285 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 5 16657 ?_ ?_ (by norm_num)
                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 16657 1 16657 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                · refine .split 16 1041 ?_ ?_ (by norm_num)
                                  · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 3 347 ?_ ?_ (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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

instance : Fact (Nat.Prime p224) := ⟨prime_p224⟩

theorem prime_order_p224 : Nat.Prime order_p224 := by
  unfold order_p224
  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
  · refine .split 14580 1849104709681113840512140952470481888920288594953661983654507707 ?_ ?_ (by norm_num)
    · refine .split 4 3645 ?_ ?_ (by norm_num)
      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 729 5 ?_ ?_ (by norm_num)
        · exact .prime 3 6 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
    · refine .split 17 108770865275359637677184761910028346407075799703156587273794571 ?_ ?_ (by norm_num)
      · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
        · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 2153 50520606258875818707470860153287666700917696099933389351507 ?_ ?_ (by norm_num)
        · refine .prime 2153 1 2153 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
          · refine .split 8 269 ?_ ?_ (by norm_num)
            · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 269 1 269 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
              · refine .split 4 67 ?_ ?_ (by norm_num)
                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
        · refine .prime 50520606258875818707470860153287666700917696099933389351507 1 50520606258875818707470860153287666700917696099933389351507 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · refine .split 112318 449799731644757017641614524415389044506826119588430967 ?_ ?_ (by norm_num)
            · refine .split 2 56159 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 89 631 ?_ ?_ (by norm_num)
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
            · refine .split 85999 5230290255058279952576361636942162635691416407033 ?_ ?_ (by norm_num)
              · refine .prime 85999 1 85999 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · refine .split 6 14333 ?_ ?_ (by norm_num)
                  · refine .split 2 3 ?_ ?_ (by norm_num)
                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 11 1303 ?_ ?_ (by norm_num)
                    · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 2 5 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 1303 1 1303 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                      · refine .split 6 217 ?_ ?_ (by norm_num)
                        · refine .split 2 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
              · refine .split 13928737 375503554633724504423937478103159147573209 ?_ ?_ (by norm_num)
                · refine .prime 13928737 1 13928737 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨15, (by reduce_mod_char), ?_⟩
                  · refine .split 32 435273 ?_ ?_ (by norm_num)
                    · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 3 145091 ?_ ?_ (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 145091 1 145091 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 10 14509 ?_ ?_ (by norm_num)
                          · refine .split 2 5 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 11 1319 ?_ ?_ (by norm_num)
                            · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 2 5 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 1319 1 1319 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨13, (by reduce_mod_char), ?_⟩
                              · refine .split 2 659 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                · refine .prime 375503554633724504423937478103159147573209 1 375503554633724504423937478103159147573209 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨19, (by reduce_mod_char), ?_⟩
                  · refine .split 24 15645981443071854350997394920964964482217 ?_ ?_ (by norm_num)
                    · refine .split 8 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 2707 5779823215024696841890430336521966931 ?_ ?_ (by norm_num)
                      · refine .prime 2707 1 2707 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 6 451 ?_ ?_ (by norm_num)
                          · refine .split 2 3 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 11 41 ?_ ?_ (by norm_num)
                            · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 2 5 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                              · refine .split 8 5 ?_ ?_ (by norm_num)
                                · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 166823 34646440928557194402992574983797 ?_ ?_ (by norm_num)
                        · refine .prime 166823 1 166823 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                          · refine .split 2 83411 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 239 349 ?_ ?_ (by norm_num)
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
                              · refine .prime 349 1 349 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 4 87 ?_ ?_ (by norm_num)
                                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 3 29 ?_ ?_ (by norm_num)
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
                        · refine .prime 34646440928557194402992574983797 1 34646440928557194402992574983797 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 12 2887203410713099533582714581983 ?_ ?_ (by norm_num)
                            · refine .split 4 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 61 47331203454313107107913353803 ?_ ?_ (by norm_num)
                              · refine .prime 61 1 61 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 4 15 ?_ ?_ (by norm_num)
                                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 3 5 ?_ ?_ (by norm_num)
                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 347 136401162692544977256234449 ?_ ?_ (by norm_num)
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
                                · refine .prime 136401162692544977256234449 1 136401162692544977256234449 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                  · refine .split 496 275002344138195518661763 ?_ ?_ (by norm_num)
                                    · refine .split 16 31 ?_ ?_ (by norm_num)
                                      · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 15 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 3 5 ?_ ?_ (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 30859 8911576659587009257 ?_ ?_ (by norm_num)
                                      · refine .prime 30859 1 30859 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 6 5143 ?_ ?_ (by norm_num)
                                          · refine .split 2 3 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 37 139 ?_ ?_ (by norm_num)
                                            · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · refine .split 4 9 ?_ ?_ (by norm_num)
                                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                      · refine .split 20599 432621809776543 ?_ ?_ (by norm_num)
                                        · refine .prime 20599 1 20599 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                          · refine .split 2 10299 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .split 3 3433 ?_ ?_ (by norm_num)
                                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .prime 3433 1 3433 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                · refine .split 24 143 ?_ ?_ (by norm_num)
                                                  · refine .split 8 3 ?_ ?_ (by norm_num)
                                                    · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .split 11 13 ?_ ?_ (by norm_num)
                                                    · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                      · refine .split 2 5 ?_ ?_ (by norm_num)
                                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                      · refine .split 4 3 ?_ ?_ (by norm_num)
                                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 432621809776543 1 432621809776543 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                          · refine .split 6 72103634962757 ?_ ?_ (by norm_num)
                                            · refine .split 2 3 ?_ ?_ (by norm_num)
                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .split 87739 821796863 ?_ ?_ (by norm_num)
                                              · refine .prime 87739 1 87739 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                                · refine .split 6 14623 ?_ ?_ (by norm_num)
                                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .split 7 2089 ?_ ?_ (by norm_num)
                                                    · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                      · refine .split 2 3 ?_ ?_ (by norm_num)
                                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · refine .prime 2089 1 2089 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                      refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                                      · refine .split 8 261 ?_ ?_ (by norm_num)
                                                        · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · refine .split 9 29 ?_ ?_ (by norm_num)
                                                          · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                          · refine .prime 29 1 29 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                            · refine .split 4 7 ?_ ?_ (by norm_num)
                                                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                              · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .prime 821796863 1 821796863 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                · refine .split 2 410898431 ?_ ?_ (by norm_num)
                                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .split 37 11105363 ?_ ?_ (by norm_num)
                                                    · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                      · refine .split 4 9 ?_ ?_ (by norm_num)
                                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · refine .prime 11105363 1 11105363 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                      · refine .split 2 5552681 ?_ ?_ (by norm_num)
                                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · refine .split 509 10909 ?_ ?_ (by norm_num)
                                                          · refine .prime 509 1 509 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                            · refine .split 4 127 ?_ ?_ (by norm_num)
                                                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                                          · refine .prime 10909 1 10909 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                            · refine .split 4 2727 ?_ ?_ (by norm_num)
                                                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                              · refine .split 27 101 ?_ ?_ (by norm_num)
                                                                · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                · refine .prime 101 1 101 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                  · refine .split 4 25 ?_ ?_ (by norm_num)
                                                                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                    · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)

instance : Fact (Nat.Prime order_p224) := ⟨prime_order_p224⟩

end FIPS
