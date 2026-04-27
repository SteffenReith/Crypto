import Mathlib
import Crypto.Primes.PrattPrimes

set_option exponentiation.threshold 1024
set_option linter.style.longLine false

namespace FIPS

-- Prime P-521 according to NIST (cf. [2, 3, 4])
def p521 := 2 ^ 521 - 1

-- Order of base point for P-521
def order_p521 := 6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449

--
-- [2] FIPS 186-5, Digital Signature Standard, 2023
-- [3] Recommended Elliptic Curves for federal Government use, 1999
-- [4] J. Solinas, Generalized mersenne numbers, 1999
--

open PrattPrimes

theorem prime_p521 : Nat.Prime p521 := by
  unfold p521
  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
  · refine .split 730560102213557943499888650 9396622727316535401890680500164187961712451187166296795453294826217581147292948203105138032866530715876816879399204768154384080691 ?_ ?_ (by norm_num)
    · refine .split 35651550 20491678544510910283 ?_ ?_ (by norm_num)
      · refine .split 150 237677 ?_ ?_ (by norm_num)
        · refine .split 2 75 ?_ ?_ (by norm_num)
          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .split 3 25 ?_ ?_ (by norm_num)
            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .split 187 1271 ?_ ?_ (by norm_num)
          · refine .split 11 17 ?_ ?_ (by norm_num)
            · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
              · refine .split 2 5 ?_ ?_ (by norm_num)
                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
              · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .split 31 41 ?_ ?_ (by norm_num)
            · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
              · refine .split 2 15 ?_ ?_ (by norm_num)
                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 3 5 ?_ ?_ (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
      · refine .split 1090051 18798825508633 ?_ ?_ (by norm_num)
        · refine .split 53 20567 ?_ ?_ (by norm_num)
          · refine .prime 53 1 53 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
            · refine .split 4 13 ?_ ?_ (by norm_num)
              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 4 3 ?_ ?_ (by norm_num)
                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .split 131 157 ?_ ?_ (by norm_num)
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
        · refine .split 840373 22369621 ?_ ?_ (by norm_num)
          · refine .split 521 1613 ?_ ?_ (by norm_num)
            · refine .prime 521 1 521 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
              · refine .split 8 65 ?_ ?_ (by norm_num)
                · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 5 13 ?_ ?_ (by norm_num)
                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 4 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 1613 1 1613 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
              · refine .split 4 403 ?_ ?_ (by norm_num)
                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
          · refine .split 2731 8191 ?_ ?_ (by norm_num)
            · refine .prime 2731 1 2731 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
              · refine .split 6 455 ?_ ?_ (by norm_num)
                · refine .split 2 3 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 5 91 ?_ ?_ (by norm_num)
                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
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
            · refine .prime 8191 1 8191 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
              · refine .split 18 455 ?_ ?_ (by norm_num)
                · refine .split 2 9 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 5 91 ?_ ?_ (by norm_num)
                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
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
    · refine .split 2086037134289774838605564065794627898841 4504532816246230414453140845667210177683778092500920668087091443069104092325599005523087851 ?_ ?_ (by norm_num)
      · refine .split 135402212680601 15406226331105150567474241 ?_ ?_ (by norm_num)
        · refine .split 61681 2195201321 ?_ ?_ (by norm_num)
          · refine .prime 61681 1 61681 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨29, (by reduce_mod_char), ?_⟩
            · refine .split 48 1285 ?_ ?_ (by norm_num)
              · refine .split 16 3 ?_ ?_ (by norm_num)
                · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 5 257 ?_ ?_ (by norm_num)
                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 257 1 257 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · exact .prime 2 8 256 (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .split 51481 42641 ?_ ?_ (by norm_num)
            · refine .prime 51481 1 51481 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
              · refine .split 72 715 ?_ ?_ (by norm_num)
                · refine .split 8 9 ?_ ?_ (by norm_num)
                  · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 5 143 ?_ ?_ (by norm_num)
                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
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
            · refine .prime 42641 1 42641 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
              · refine .split 80 533 ?_ ?_ (by norm_num)
                · refine .split 16 5 ?_ ?_ (by norm_num)
                  · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 13 41 ?_ ?_ (by norm_num)
                  · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 4 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                    · refine .split 8 5 ?_ ?_ (by norm_num)
                      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .split 351686887891 43806655469851 ?_ ?_ (by norm_num)
          · refine .split 409891 858001 ?_ ?_ (by norm_num)
            · refine .prime 409891 1 409891 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨14, (by reduce_mod_char), ?_⟩
              · refine .split 6 68315 ?_ ?_ (by norm_num)
                · refine .split 2 3 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 5 13663 ?_ ?_ (by norm_num)
                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 13 1051 ?_ ?_ (by norm_num)
                    · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 4 3 ?_ ?_ (by norm_num)
                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 1051 1 1051 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                      · refine .split 6 175 ?_ ?_ (by norm_num)
                        · refine .split 2 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 25 7 ?_ ?_ (by norm_num)
                          · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 2 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 858001 1 858001 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
              · refine .split 48 17875 ?_ ?_ (by norm_num)
                · refine .split 16 3 ?_ ?_ (by norm_num)
                  · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 125 143 ?_ ?_ (by norm_num)
                  · refine .prime 5 3 125 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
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
          · refine .split 7623851 5746001 ?_ ?_ (by norm_num)
            · refine .prime 7623851 1 7623851 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
              · refine .split 50 152477 ?_ ?_ (by norm_num)
                · refine .split 2 25 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 13 11729 ?_ ?_ (by norm_num)
                  · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 4 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 37 317 ?_ ?_ (by norm_num)
                    · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 4 9 ?_ ?_ (by norm_num)
                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 317 1 317 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 4 79 ?_ ?_ (by norm_num)
                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
            · refine .prime 5746001 1 5746001 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨15, (by reduce_mod_char), ?_⟩
              · refine .split 2000 2873 ?_ ?_ (by norm_num)
                · refine .split 16 125 ?_ ?_ (by norm_num)
                  · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 5 3 125 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 169 17 ?_ ?_ (by norm_num)
                  · refine .prime 13 2 169 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 4 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 25283008956825317767980301 178164427499053730383693562610948998883413194321161742765203342551 ?_ ?_ (by norm_num)
        · refine .split 34110701 741204613673149601 ?_ ?_ (by norm_num)
          · refine .prime 34110701 1 34110701 ?_ (by reduce_mod_char; decide) (by norm_num)
            refine check_prime_cert ⟨15, (by reduce_mod_char), ?_⟩
            · refine .split 100 341107 ?_ ?_ (by norm_num)
              · refine .split 4 25 ?_ ?_ (by norm_num)
                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 13 26239 ?_ ?_ (by norm_num)
                · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 4 3 ?_ ?_ (by norm_num)
                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 19 1381 ?_ ?_ (by norm_num)
                  · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 2 9 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 1381 1 1381 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 12 115 ?_ ?_ (by norm_num)
                      · refine .split 4 3 ?_ ?_ (by norm_num)
                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 5 23 ?_ ?_ (by norm_num)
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
          · refine .split 308761441 2400573761 ?_ ?_ (by norm_num)
            · refine .prime 308761441 1 308761441 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
              · refine .split 96 3216265 ?_ ?_ (by norm_num)
                · refine .split 32 3 ?_ ?_ (by norm_num)
                  · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 5 643253 ?_ ?_ (by norm_num)
                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 13 49481 ?_ ?_ (by norm_num)
                    · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 4 3 ?_ ?_ (by norm_num)
                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 49481 1 49481 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · refine .split 8 6185 ?_ ?_ (by norm_num)
                        · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 5 1237 ?_ ?_ (by norm_num)
                          · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 1237 1 1237 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 4 309 ?_ ?_ (by norm_num)
                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
            · refine .prime 2400573761 1 2400573761 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
              · refine .split 320 7501793 ?_ ?_ (by norm_num)
                · refine .split 64 5 ?_ ?_ (by norm_num)
                  · exact .prime 2 6 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 13 577061 ?_ ?_ (by norm_num)
                  · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 4 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 347 1663 ?_ ?_ (by norm_num)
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
                    · refine .prime 1663 1 1663 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · refine .split 2 831 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 3 277 ?_ ?_ (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 277 1 277 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                            · refine .split 4 69 ?_ ?_ (by norm_num)
                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
        · refine .split 7075390692731838839848201 25180860709511389126787968488405699824351 ?_ ?_ (by norm_num)
          · refine .split 65427463921 108140989558681 ?_ ?_ (by norm_num)
            · refine .prime 65427463921 1 65427463921 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
              · refine .split 240 272614433 ?_ ?_ (by norm_num)
                · refine .split 16 15 ?_ ?_ (by norm_num)
                  · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 3 5 ?_ ?_ (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 7 38944919 ?_ ?_ (by norm_num)
                  · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                    · refine .split 2 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 13 2995763 ?_ ?_ (by norm_num)
                    · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 4 3 ?_ ?_ (by norm_num)
                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 2995763 1 2995763 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 686 4367 ?_ ?_ (by norm_num)
                        · refine .split 2 343 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 7 3 343 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 2 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 11 397 ?_ ?_ (by norm_num)
                          · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 2 5 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 397 1 397 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                            · refine .split 4 99 ?_ ?_ (by norm_num)
                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 9 11 ?_ ?_ (by norm_num)
                                · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · refine .split 2 5 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 108140989558681 1 108140989558681 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
              · refine .split 360 300391637663 ?_ ?_ (by norm_num)
                · refine .split 8 45 ?_ ?_ (by norm_num)
                  · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 9 5 ?_ ?_ (by norm_num)
                    · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 8879 33831697 ?_ ?_ (by norm_num)
                  · refine .split 13 683 ?_ ?_ (by norm_num)
                    · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 4 3 ?_ ?_ (by norm_num)
                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 683 1 683 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                      · refine .split 2 341 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 11 31 ?_ ?_ (by norm_num)
                          · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 2 5 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                  · refine .split 1433 23609 ?_ ?_ (by norm_num)
                    · refine .prime 1433 1 1433 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · refine .split 8 179 ?_ ?_ (by norm_num)
                        · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                    · refine .prime 23609 1 23609 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                      · refine .split 8 2951 ?_ ?_ (by norm_num)
                        · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 13 227 ?_ ?_ (by norm_num)
                          · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 4 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 227 1 227 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 2 113 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 113 1 113 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 16 7 ?_ ?_ (by norm_num)
                                  · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 3 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
          · refine .split 145295143558111 173308343918874810521923841 ?_ ?_ (by norm_num)
            · refine .prime 145295143558111 1 145295143558111 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
              · refine .split 90 1614390483979 ?_ ?_ (by norm_num)
                · refine .split 2 45 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 9 5 ?_ ?_ (by norm_num)
                    · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 49 32946744571 ?_ ?_ (by norm_num)
                  · refine .prime 7 2 49 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                    · refine .split 2 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 13 2534364967 ?_ ?_ (by norm_num)
                    · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · refine .split 4 3 ?_ ?_ (by norm_num)
                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 2534364967 1 2534364967 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · refine .split 6 422394161 ?_ ?_ (by norm_num)
                        · refine .split 2 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 49 8620289 ?_ ?_ (by norm_num)
                          · refine .prime 7 2 49 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 2 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 8620289 1 8620289 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 256 33673 ?_ ?_ (by norm_num)
                              · exact .prime 2 8 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 151 223 ?_ ?_ (by norm_num)
                                · refine .prime 151 1 151 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                  · refine .split 2 75 ?_ ?_ (by norm_num)
                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 3 25 ?_ ?_ (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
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
            · refine .prime 173308343918874810521923841 1 173308343918874810521923841 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
              · refine .split 1280 135397143686620945720253 ?_ ?_ (by norm_num)
                · refine .split 256 5 ?_ ?_ (by norm_num)
                  · exact .prime 2 8 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .split 13 10415164898970841978481 ?_ ?_ (by norm_num)
                  · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · refine .split 4 3 ?_ ?_ (by norm_num)
                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 28793 361725589517273017 ?_ ?_ (by norm_num)
                    · refine .prime 28793 1 28793 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                      · refine .split 8 3599 ?_ ?_ (by norm_num)
                        · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 59 61 ?_ ?_ (by norm_num)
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
                          · refine .prime 61 1 61 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 4 15 ?_ ?_ (by norm_num)
                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 3 5 ?_ ?_ (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 361725589517273017 1 361725589517273017 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
                      · refine .split 24 15071899563219709 ?_ ?_ (by norm_num)
                        · refine .split 8 3 ?_ ?_ (by norm_num)
                          · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .split 7 2153128509031387 ?_ ?_ (by norm_num)
                          · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 2 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 3191 674750394557 ?_ ?_ (by norm_num)
                            · refine .prime 3191 1 3191 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
                              · refine .split 10 319 ?_ ?_ (by norm_num)
                                · refine .split 2 5 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 11 29 ?_ ?_ (by norm_num)
                                  · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 5 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 29 1 29 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 4 7 ?_ ?_ (by norm_num)
                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 3 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 674750394557 1 674750394557 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 4 168687598639 ?_ ?_ (by norm_num)
                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 7 24098228377 ?_ ?_ (by norm_num)
                                  · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 2 3 ?_ ?_ (by norm_num)
                                      · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 24098228377 1 24098228377 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                    · refine .split 24 1004092849 ?_ ?_ (by norm_num)
                                      · refine .split 8 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .split 109 9211861 ?_ ?_ (by norm_num)
                                        · refine .prime 109 1 109 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                          · refine .split 4 27 ?_ ?_ (by norm_num)
                                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .prime 9211861 1 9211861 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                          · refine .split 108 85295 ?_ ?_ (by norm_num)
                                            · refine .split 4 27 ?_ ?_ (by norm_num)
                                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .split 5 17059 ?_ ?_ (by norm_num)
                                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .split 7 2437 ?_ ?_ (by norm_num)
                                                · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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

instance : Fact (Nat.Prime p521) := ⟨prime_p521⟩

theorem prime_order_p521 : Nat.Prime order_p521 := by
  unfold order_p521
  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
  · refine .split 616 11144152045666574212632955842664599378684148214518352937328674446729777895126063951696522315476001944047019474628836560249780468526688929123981832618030853 ?_ ?_ (by norm_num)
    · refine .split 8 77 ?_ ?_ (by norm_num)
      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
    · refine .split 1870749309029 5957052605541718624294970140523539941935087763382536356821169828042397512981165785810838702647083335990826795427725898030721345295869362317857 ?_ ?_ (by norm_num)
      · refine .split 1283 1458105463 ?_ ?_ (by norm_num)
        · refine .prime 1283 1 1283 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
          · refine .split 2 641 ?_ ?_ (by norm_num)
            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .prime 641 1 641 ?_ (by reduce_mod_char; decide) (by norm_num)
              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
              · refine .split 128 5 ?_ ?_ (by norm_num)
                · exact .prime 2 7 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 1458105463 1 1458105463 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
          · refine .split 486 3000217 ?_ ?_ (by norm_num)
            · refine .split 2 243 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · exact .prime 3 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 11 272747 ?_ ?_ (by norm_num)
              · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                · refine .split 2 5 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 311 877 ?_ ?_ (by norm_num)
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
                · refine .prime 877 1 877 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                  · refine .split 4 219 ?_ ?_ (by norm_num)
                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 3 73 ?_ ?_ (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 73 1 73 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                        · refine .split 8 9 ?_ ?_ (by norm_num)
                          · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
      · refine .split 1647781915921980690468599 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 ?_ ?_ (by norm_num)
        · refine .prime 1647781915921980690468599 1 1647781915921980690468599 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨13, (by reduce_mod_char), ?_⟩
          · refine .split 34 48464173997705314425547 ?_ ?_ (by norm_num)
            · refine .split 2 17 ?_ ?_ (by norm_num)
              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
            · refine .split 547 88599952463812275001 ?_ ?_ (by norm_num)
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
              · refine .prime 88599952463812275001 1 88599952463812275001 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
                · refine .split 75000 1181332699517497 ?_ ?_ (by norm_num)
                  · refine .split 8 9375 ?_ ?_ (by norm_num)
                    · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 3 3125 ?_ ?_ (by norm_num)
                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 5 5 3125 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 5339 221264787323 ?_ ?_ (by norm_num)
                    · refine .split 19 281 ?_ ?_ (by norm_num)
                      · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 2 9 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 281 1 281 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                        · refine .split 8 35 ?_ ?_ (by norm_num)
                          · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 5 7 ?_ ?_ (by norm_num)
                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                              · refine .split 2 3 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 1187 186406729 ?_ ?_ (by norm_num)
                      · refine .prime 1187 1 1187 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 2 593 ?_ ?_ (by norm_num)
                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 593 1 593 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                            · refine .split 16 37 ?_ ?_ (by norm_num)
                              · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 37 1 37 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 4 9 ?_ ?_ (by norm_num)
                                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .prime 186406729 1 186406729 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                        · refine .split 24 7766947 ?_ ?_ (by norm_num)
                          · refine .split 8 3 ?_ ?_ (by norm_num)
                            · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .split 61 127327 ?_ ?_ (by norm_num)
                            · refine .prime 61 1 61 ?_ (by reduce_mod_char; decide) (by norm_num)
                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                              · refine .split 4 15 ?_ ?_ (by norm_num)
                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .split 3 5 ?_ ?_ (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 157 811 ?_ ?_ (by norm_num)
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
                              · refine .prime 811 1 811 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                · refine .split 2 405 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .split 81 5 ?_ ?_ (by norm_num)
                                    · exact .prime 3 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 1 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 ?_ (by reduce_mod_char; decide) (by norm_num)
          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
          · refine .split 198 18258559570110757627358295753049735318435685369562082745966523799751913771826571938161281997105535648578332120606929 ?_ ?_ (by norm_num)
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
            · refine .split 31 588985792584217987979299863001604365110828560308454282127952380637158508768599094779396193455017278986397810342159 ?_ ?_ (by norm_num)
              · refine .prime 31 1 31 ?_ (by reduce_mod_char; decide) (by norm_num)
                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                · refine .split 2 15 ?_ ?_ (by norm_num)
                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                  · refine .split 3 5 ?_ ?_ (by norm_num)
                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
              · refine .split 161969 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 ?_ ?_ (by norm_num)
                · refine .prime 161969 1 161969 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                  · refine .split 16 10123 ?_ ?_ (by norm_num)
                    · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                    · refine .split 53 191 ?_ ?_ (by norm_num)
                      · refine .prime 53 1 53 ?_ (by reduce_mod_char; decide) (by norm_num)
                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                        · refine .split 4 13 ?_ ?_ (by norm_num)
                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 4 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                · refine .prime 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 1 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 ?_ (by reduce_mod_char; decide) (by norm_num)
                  refine check_prime_cert ⟨19, (by reduce_mod_char), ?_⟩
                  · refine .split 49970 72771875633232428263989351757564595016025669128851596423338432874956099216716787387646757859433510928183 ?_ ?_ (by norm_num)
                    · refine .split 10 4997 ?_ ?_ (by norm_num)
                      · refine .split 2 5 ?_ ?_ (by norm_num)
                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 19 263 ?_ ?_ (by norm_num)
                        · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                          · refine .split 2 9 ?_ ?_ (by norm_num)
                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                    · refine .split 85009849 856040523413145084682944816871332109012752970880486994199206645749436623710704243077137542726767 ?_ ?_ (by norm_num)
                      · refine .split 5449 15601 ?_ ?_ (by norm_num)
                        · refine .prime 5449 1 5449 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                          · refine .split 8 681 ?_ ?_ (by norm_num)
                            · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 3 227 ?_ ?_ (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 227 1 227 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 2 113 ?_ ?_ (by norm_num)
                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 113 1 113 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 16 7 ?_ ?_ (by norm_num)
                                      · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 3 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                        · refine .prime 15601 1 15601 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨23, (by reduce_mod_char), ?_⟩
                          · refine .split 48 325 ?_ ?_ (by norm_num)
                            · refine .split 16 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 25 13 ?_ ?_ (by norm_num)
                              · refine .prime 5 2 25 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · refine .split 4 3 ?_ ?_ (by norm_num)
                                  · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                      · refine .split 370471 2310681601024493373794291096661633728450413044153218454883666051457297936169644163988915577 ?_ ?_ (by norm_num)
                        · refine .prime 370471 1 370471 ?_ (by reduce_mod_char; decide) (by norm_num)
                          refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                          · refine .split 6 61745 ?_ ?_ (by norm_num)
                            · refine .split 2 3 ?_ ?_ (by norm_num)
                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                            · refine .split 5 12349 ?_ ?_ (by norm_num)
                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 53 233 ?_ ?_ (by norm_num)
                                · refine .prime 53 1 53 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                  · refine .split 4 13 ?_ ?_ (by norm_num)
                                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                      · refine .split 4 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                        · refine .split 144471089338257942164514676806340723 15994076126984618329123851002118749004583184815459808099 ?_ ?_ (by norm_num)
                          · refine .prime 144471089338257942164514676806340723 1 144471089338257942164514676806340723 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨11, (by reduce_mod_char), ?_⟩
                            · refine .split 198 729651966354838091739973115183539 ?_ ?_ (by norm_num)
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
                              · refine .split 1576249 462903999529793891536155211 ?_ ?_ (by norm_num)
                                · refine .split 109 14461 ?_ ?_ (by norm_num)
                                  · refine .prime 109 1 109 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                    · refine .split 4 27 ?_ ?_ (by norm_num)
                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · exact .prime 3 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                  · refine .prime 14461 1 14461 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 12 1205 ?_ ?_ (by norm_num)
                                      · refine .split 4 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                · refine .split 133279 3473195323567808068309 ?_ ?_ (by norm_num)
                                  · refine .prime 133279 1 133279 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                    · refine .split 6 22213 ?_ ?_ (by norm_num)
                                      · refine .split 2 3 ?_ ?_ (by norm_num)
                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .split 97 229 ?_ ?_ (by norm_num)
                                        · refine .prime 97 1 97 ?_ (by reduce_mod_char; decide) (by norm_num)
                                          refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                          · refine .split 32 3 ?_ ?_ (by norm_num)
                                            · exact .prime 2 5 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                  · refine .prime 3473195323567808068309 1 3473195323567808068309 ?_ (by reduce_mod_char; decide) (by norm_num)
                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                    · refine .split 8892 390597764683739099 ?_ ?_ (by norm_num)
                                      · refine .split 36 247 ?_ ?_ (by norm_num)
                                        · refine .split 4 9 ?_ ?_ (by norm_num)
                                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                        · refine .split 13 19 ?_ ?_ (by norm_num)
                                          · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · refine .split 4 3 ?_ ?_ (by norm_num)
                                              · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · refine .split 2 9 ?_ ?_ (by norm_num)
                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .split 544393 717492261443 ?_ ?_ (by norm_num)
                                        · refine .split 59 9227 ?_ ?_ (by norm_num)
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
                                          · refine .prime 9227 1 9227 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · refine .split 2 4613 ?_ ?_ (by norm_num)
                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .split 7 659 ?_ ?_ (by norm_num)
                                                · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                        · refine .split 65677 10924559 ?_ ?_ (by norm_num)
                                          · refine .prime 65677 1 65677 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                            · refine .split 12 5473 ?_ ?_ (by norm_num)
                                              · refine .split 4 3 ?_ ?_ (by norm_num)
                                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .split 13 421 ?_ ?_ (by norm_num)
                                                · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                  · refine .split 4 3 ?_ ?_ (by norm_num)
                                                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                          · refine .prime 10924559 1 10924559 ?_ (by reduce_mod_char; decide) (by norm_num)
                                            refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                            · refine .split 2 5462279 ?_ ?_ (by norm_num)
                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .split 59 92581 ?_ ?_ (by norm_num)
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
                                                · refine .prime 92581 1 92581 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                  refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                                  · refine .split 12 7715 ?_ ?_ (by norm_num)
                                                    · refine .split 4 3 ?_ ?_ (by norm_num)
                                                      · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · refine .split 5 1543 ?_ ?_ (by norm_num)
                                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · refine .prime 1543 1 1543 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                        · refine .split 2 771 ?_ ?_ (by norm_num)
                                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                          · refine .split 3 257 ?_ ?_ (by norm_num)
                                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                            · refine .prime 257 1 257 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                              · exact .prime 2 8 256 (by decide) (by reduce_mod_char; decide) (by norm_num)
                          · refine .prime 15994076126984618329123851002118749004583184815459808099 1 15994076126984618329123851002118749004583184815459808099 ?_ (by reduce_mod_char; decide) (by norm_num)
                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                            · refine .split 21154642 756055154560621651225478124475883307530478880969 ?_ ?_ (by norm_num)
                              · refine .split 2 10577321 ?_ ?_ (by norm_num)
                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 10577321 1 10577321 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨17, (by reduce_mod_char), ?_⟩
                                  · refine .split 40 264433 ?_ ?_ (by norm_num)
                                    · refine .split 8 5 ?_ ?_ (by norm_num)
                                      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 13 20341 ?_ ?_ (by norm_num)
                                      · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 4 3 ?_ ?_ (by norm_num)
                                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 20341 1 20341 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 36 565 ?_ ?_ (by norm_num)
                                          · refine .split 4 9 ?_ ?_ (by norm_num)
                                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 5 113 ?_ ?_ (by norm_num)
                                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 113 1 113 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                              · refine .split 16 7 ?_ ?_ (by norm_num)
                                                · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                              · refine .split 101785224689 7427946019382605513260578233234962521 ?_ ?_ (by norm_num)
                                · refine .prime 101785224689 1 101785224689 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                  · refine .split 112 908796649 ?_ ?_ (by norm_num)
                                    · refine .split 16 7 ?_ ?_ (by norm_num)
                                      · exact .prime 2 4 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 3 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 131 6937379 ?_ ?_ (by norm_num)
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
                                      · refine .prime 6937379 1 6937379 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 2 3468689 ?_ ?_ (by norm_num)
                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 7 495527 ?_ ?_ (by norm_num)
                                            · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                              · refine .split 2 3 ?_ ?_ (by norm_num)
                                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .prime 495527 1 495527 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                              · refine .split 2 247763 ?_ ?_ (by norm_num)
                                                · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .split 41 6043 ?_ ?_ (by norm_num)
                                                  · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                    refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                                    · refine .split 8 5 ?_ ?_ (by norm_num)
                                                      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .prime 6043 1 6043 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                    refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                    · refine .split 6 1007 ?_ ?_ (by norm_num)
                                                      · refine .split 2 3 ?_ ?_ (by norm_num)
                                                        · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · refine .split 19 53 ?_ ?_ (by norm_num)
                                                        · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                          · refine .split 2 9 ?_ ?_ (by norm_num)
                                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                            · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · refine .prime 53 1 53 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                          refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                          · refine .split 4 13 ?_ ?_ (by norm_num)
                                                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                            · refine .prime 13 1 13 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                              · refine .split 4 3 ?_ ?_ (by norm_num)
                                                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                · refine .prime 7427946019382605513260578233234962521 1 7427946019382605513260578233234962521 ?_ (by reduce_mod_char; decide) (by norm_num)
                                  refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                  · refine .split 40 185698650484565137831514455830874063 ?_ ?_ (by norm_num)
                                    · refine .split 8 5 ?_ ?_ (by norm_num)
                                      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                    · refine .split 43800962361397 4239602065187190872179 ?_ ?_ (by norm_num)
                                      · refine .prime 43800962361397 1 43800962361397 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                        · refine .split 12 3650080196783 ?_ ?_ (by norm_num)
                                          · refine .split 4 3 ?_ ?_ (by norm_num)
                                            · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 41 89026346263 ?_ ?_ (by norm_num)
                                            · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                              · refine .split 8 5 ?_ ?_ (by norm_num)
                                                · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                  refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                  · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .split 10861 8196883 ?_ ?_ (by norm_num)
                                              · refine .prime 10861 1 10861 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                · refine .split 12 905 ?_ ?_ (by norm_num)
                                                  · refine .split 4 3 ?_ ?_ (by norm_num)
                                                    · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .split 5 181 ?_ ?_ (by norm_num)
                                                    · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                      · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · refine .prime 181 1 181 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                      refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                      · refine .split 4 45 ?_ ?_ (by norm_num)
                                                        · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · refine .split 9 5 ?_ ?_ (by norm_num)
                                                          · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                          · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                            · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .prime 8196883 1 8196883 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                · refine .split 6 1366147 ?_ ?_ (by norm_num)
                                                  · refine .split 2 3 ?_ ?_ (by norm_num)
                                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .split 79 17293 ?_ ?_ (by norm_num)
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
                                                    · refine .prime 17293 1 17293 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                      refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                                      · refine .split 12 1441 ?_ ?_ (by norm_num)
                                                        · refine .split 4 3 ?_ ?_ (by norm_num)
                                                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                        · refine .split 11 131 ?_ ?_ (by norm_num)
                                                          · refine .prime 11 1 11 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                            refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                            · refine .split 2 5 ?_ ?_ (by norm_num)
                                                              · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                              · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                      · refine .prime 4239602065187190872179 1 4239602065187190872179 ?_ (by reduce_mod_char; decide) (by norm_num)
                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                        · refine .split 6 706600344197865145363 ?_ ?_ (by norm_num)
                                          · refine .split 2 3 ?_ ?_ (by norm_num)
                                            · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                          · refine .split 61 11583612199965002383 ?_ ?_ (by norm_num)
                                            · refine .prime 61 1 61 ?_ (by reduce_mod_char; decide) (by norm_num)
                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                              · refine .split 4 15 ?_ ?_ (by norm_num)
                                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                · refine .split 3 5 ?_ ?_ (by norm_num)
                                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                    refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                    · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                            · refine .split 193 60018716061994831 ?_ ?_ (by norm_num)
                                              · refine .prime 193 1 193 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                · refine .split 64 3 ?_ ?_ (by norm_num)
                                                  · exact .prime 2 6 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                              · refine .prime 60018716061994831 1 60018716061994831 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                                · refine .split 30 2000623868733161 ?_ ?_ (by norm_num)
                                                  · refine .split 2 15 ?_ ?_ (by norm_num)
                                                    · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · refine .split 3 5 ?_ ?_ (by norm_num)
                                                      · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                  · refine .split 133 15042284727317 ?_ ?_ (by norm_num)
                                                    · refine .split 7 19 ?_ ?_ (by norm_num)
                                                      · refine .prime 7 1 7 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                        · refine .split 2 3 ?_ ?_ (by norm_num)
                                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                          · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                      · refine .prime 19 1 19 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                        · refine .split 2 9 ?_ ?_ (by norm_num)
                                                          · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                          · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                    · refine .split 777241 19353437 ?_ ?_ (by norm_num)
                                                      · refine .prime 777241 1 777241 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨7, (by reduce_mod_char), ?_⟩
                                                        · refine .split 72 10795 ?_ ?_ (by norm_num)
                                                          · refine .split 8 9 ?_ ?_ (by norm_num)
                                                            · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                            · exact .prime 3 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                          · refine .split 5 2159 ?_ ?_ (by norm_num)
                                                            · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                              refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                              · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                            · refine .split 17 127 ?_ ?_ (by norm_num)
                                                              · refine .prime 17 1 17 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                                · exact .prime 2 4 16 (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                                      · refine .prime 19353437 1 19353437 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                        · refine .split 4 4838359 ?_ ?_ (by norm_num)
                                                          · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                          · refine .split 277 17467 ?_ ?_ (by norm_num)
                                                            · refine .prime 277 1 277 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                              refine check_prime_cert ⟨5, (by reduce_mod_char), ?_⟩
                                                              · refine .split 4 69 ?_ ?_ (by norm_num)
                                                                · exact .prime 2 2 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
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
                                                            · refine .prime 17467 1 17467 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                              refine check_prime_cert ⟨3, (by reduce_mod_char), ?_⟩
                                                              · refine .split 6 2911 ?_ ?_ (by norm_num)
                                                                · refine .split 2 3 ?_ ?_ (by norm_num)
                                                                  · exact .prime 2 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                  · exact .prime 3 1 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                · refine .split 41 71 ?_ ?_ (by norm_num)
                                                                  · refine .prime 41 1 41 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                    refine check_prime_cert ⟨6, (by reduce_mod_char), ?_⟩
                                                                    · refine .split 8 5 ?_ ?_ (by norm_num)
                                                                      · exact .prime 2 3 _ (by decide) (by reduce_mod_char; decide) (by norm_num)
                                                                      · refine .prime 5 1 5 ?_ (by reduce_mod_char; decide) (by norm_num)
                                                                        refine check_prime_cert ⟨2, (by reduce_mod_char), ?_⟩
                                                                        · exact .prime 2 2 4 (by decide) (by reduce_mod_char; decide) (by norm_num)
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

instance : Fact (Nat.Prime order_p521) := ⟨prime_order_p521⟩

end FIPS
