import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1

/-!
# An exponent sieve and an empty branch of Erdős 1052

For a unitary perfect number whose only repeated odd prime is 3, write its
dyadic exponent as a = 4t with t odd. Every prime from 3 through 79 is
forbidden as a divisor of t. The exceptional value t = 1 contradicts
the unitary abundance identity. In particular a is at least 332. This
result holds for every multiplicity of 3.

For the specified branch with exponent 7 at 3, the ten forced simple primes
saturate the ternary valuation of the balance. The two abundance estimates
at every remaining search state rule out dyadic exponents at least 64.
The branch is therefore empty.

The exact search and its soundness proof are adapted from the neighboring
proof of @PastaPastaPasta, following @aroth01 and the balance and path
estimates of @adammcarter. The initial state, proper-divisor certificates,
search frontier and the exponent sieve are specific to this proof.
-/

namespace OMA.Erdos1052SaturatedSeven

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow)

theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

theorem seventeen_dvd_two_pow_add_one {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

private def factorHint0 (v : ℕ) : ℕ :=
  (if Nat.blt v 12031 then (if Nat.blt v 8083 then (if Nat.blt v 7519 then 59 else 73) else (if Nat.blt v 8137 then 59 else (if Nat.blt v 10921 then 79 else 67))) else (if Nat.blt v 19519 then (if Nat.blt v 15871 then 53 else (if Nat.blt v 16459 then 59 else 109)) else (if Nat.blt v 20191 then 131 else (if Nat.blt v 20221 then 61 else 73))))

private def factorHint1 (v : ℕ) : ℕ :=
  (if Nat.blt v 62431 then (if Nat.blt v 46561 then (if Nat.blt v 32761 then 79 else (if Nat.blt v 32863 then 181 else 59)) else (if Nat.blt v 54007 then 101 else (if Nat.blt v 60079 then 53 else 73))) else (if Nat.blt v 65623 then (if Nat.blt v 64681 then 149 else (if Nat.blt v 65077 then 71 else 59)) else (if Nat.blt v 75763 then 137 else (if Nat.blt v 78103 then 239 else 83))))

private def factorHint2 (v : ℕ) : ℕ :=
  (if Nat.blt v 105631 then (if Nat.blt v 104641 then (if Nat.blt v 88063 then 107 else (if Nat.blt v 96127 then 83 else 97)) else (if Nat.blt v 104647 then 269 else (if Nat.blt v 105463 then 227 else 263))) else (if Nat.blt v 141727 then (if Nat.blt v 118627 then 73 else (if Nat.blt v 129343 then 313 else 211)) else (if Nat.blt v 163831 then 239 else (if Nat.blt v 167527 then 173 else 233))))

private def factorHint3 (v : ℕ) : ℕ :=
  (if Nat.blt v 260311 then (if Nat.blt v 204661 then (if Nat.blt v 186463 then 97 else (if Nat.blt v 202903 then 199 else 331)) else (if Nat.blt v 206257 then 103 else (if Nat.blt v 220159 then 239 else 137))) else (if Nat.blt v 311671 then (if Nat.blt v 286207 then 163 else (if Nat.blt v 308257 then 503 else 281)) else (if Nat.blt v 320503 then 227 else (if Nat.blt v 353113 then 79 else 271))))

private def factorHint4 (v : ℕ) : ℕ :=
  (if Nat.blt v 474511 then (if Nat.blt v 439741 then (if Nat.blt v 418567 then 401 else 89) else (if Nat.blt v 440233 then 53 else (if Nat.blt v 470563 then 193 else 569))) else (if Nat.blt v 525823 then (if Nat.blt v 474631 then 83 else (if Nat.blt v 516601 then 521 else 359)) else (if Nat.blt v 566221 then 191 else (if Nat.blt v 616831 then 137 else 109))))

private def factorHint5 (v : ℕ) : ℕ :=
  (if Nat.blt v 733573 then (if Nat.blt v 655327 then (if Nat.blt v 654463 then 137 else (if Nat.blt v 655279 then 193 else 241)) else (if Nat.blt v 705457 then 67 else (if Nat.blt v 706567 then 197 else 73))) else (if Nat.blt v 845311 then (if Nat.blt v 825031 then 53 else (if Nat.blt v 845023 then 263 else 83)) else (if Nat.blt v 880471 then 887 else (if Nat.blt v 998911 then 71 else 967))))

private def factorHint6 (v : ℕ) : ℕ :=
  (if Nat.blt v 1135543 then (if Nat.blt v 1041247 then (if Nat.blt v 1015543 then 97 else (if Nat.blt v 1015621 then 211 else 683)) else (if Nat.blt v 1053277 then 67 else (if Nat.blt v 1133617 then 877 else 53))) else (if Nat.blt v 1294207 then (if Nat.blt v 1249663 then 101 else (if Nat.blt v 1292287 then 149 else 653)) else (if Nat.blt v 1340137 then 53 else (if Nat.blt v 1364647 then 571 else 103))))

private def factorHint7 (v : ℕ) : ℕ :=
  (if Nat.blt v 1544581 then (if Nat.blt v 1491901 then (if Nat.blt v 1413151 then 683 else (if Nat.blt v 1480123 then 223 else 97)) else (if Nat.blt v 1539907 then 73 else (if Nat.blt v 1540093 then 167 else 271))) else (if Nat.blt v 1703623 then (if Nat.blt v 1620727 then 61 else (if Nat.blt v 1690111 then 277 else 701)) else (if Nat.blt v 1721977 then 509 else (if Nat.blt v 1739263 then 197 else 1069))))

private def factorHint8 (v : ℕ) : ℕ :=
  (if Nat.blt v 2177863 then (if Nat.blt v 2031607 then (if Nat.blt v 2031583 then 97 else 1051) else (if Nat.blt v 2080513 then 587 else (if Nat.blt v 2096767 then 71 else 233))) else (if Nat.blt v 2289631 then (if Nat.blt v 2269741 then 101 else (if Nat.blt v 2289241 then 569 else 337)) else (if Nat.blt v 2483101 then 839 else (if Nat.blt v 2493181 then 769 else 1447))))

private def factorHint9 (v : ℕ) : ℕ :=
  (if Nat.blt v 3246247 then (if Nat.blt v 2983423 then (if Nat.blt v 2588197 then 317 else (if Nat.blt v 2825887 then 313 else 1129)) else (if Nat.blt v 2983807 then 53 else (if Nat.blt v 2983933 then 59 else 83))) else (if Nat.blt v 3802111 then (if Nat.blt v 3381247 then 127 else (if Nat.blt v 3517951 then 1069 else 139)) else (if Nat.blt v 4030471 then 113 else (if Nat.blt v 4063231 then 857 else 1567))))

private def factorHint10 (v : ℕ) : ℕ :=
  (if Nat.blt v 5005183 then (if Nat.blt v 4575223 then (if Nat.blt v 4164991 then 113 else (if Nat.blt v 4355641 then 181 else 137)) else (if Nat.blt v 4934497 then 89 else (if Nat.blt v 4980061 then 719 else 919))) else (if Nat.blt v 5368807 then (if Nat.blt v 5108743 then 313 else (if Nat.blt v 5109001 then 673 else 1879)) else (if Nat.blt v 5458591 then 71 else (if Nat.blt v 5593927 then 709 else 433))))

private def factorHint11 (v : ℕ) : ℕ :=
  (if Nat.blt v 6725713 then (if Nat.blt v 6482911 then (if Nat.blt v 5967607 then 2099 else (if Nat.blt v 6159631 then 463 else 1607)) else (if Nat.blt v 6492901 then 73 else (if Nat.blt v 6600151 then 61 else 89))) else (if Nat.blt v 6887911 then (if Nat.blt v 6760063 then 877 else (if Nat.blt v 6814903 then 191 else 953)) else (if Nat.blt v 7473187 then 107 else (if Nat.blt v 7529023 then 619 else 1193))))

private def factorHint12 (v : ℕ) : ℕ :=
  (if Nat.blt v 9078967 then (if Nat.blt v 8387551 then (if Nat.blt v 8059927 then 59 else 151) else (if Nat.blt v 8412343 then 137 else (if Nat.blt v 9069901 then 353 else 89))) else (if Nat.blt v 9932407 then (if Nat.blt v 9156991 then 463 else (if Nat.blt v 9929407 then 647 else 131)) else (if Nat.blt v 10256383 then 109 else (if Nat.blt v 10287103 then 59 else 83))))

private def factorHint13 (v : ℕ) : ℕ :=
  (if Nat.blt v 12984997 then (if Nat.blt v 11187871 then (if Nat.blt v 10721791 then 127 else (if Nat.blt v 10917097 then 419 else 2087)) else (if Nat.blt v 11303161 then 101 else (if Nat.blt v 12965023 then 59 else 1223))) else (if Nat.blt v 13497943 then (if Nat.blt v 13200511 then 137 else (if Nat.blt v 13451587 then 181 else 59)) else (if Nat.blt v 13631461 then 101 else (if Nat.blt v 13775737 then 557 else 2099))))

private def factorHint14 (v : ℕ) : ℕ :=
  (if Nat.blt v 16775167 then (if Nat.blt v 16646143 then (if Nat.blt v 15208447 then 233 else (if Nat.blt v 16035871 then 937 else 101)) else (if Nat.blt v 16659967 then 113 else (if Nat.blt v 16775071 then 53 else 1447))) else (if Nat.blt v 19858807 then (if Nat.blt v 16777087 then 1531 else (if Nat.blt v 17421793 then 71 else 101)) else (if Nat.blt v 19920247 then 199 else (if Nat.blt v 19991263 then 89 else 2617))))

private def factorHint15 (v : ℕ) : ℕ :=
  (if Nat.blt v 21442207 then (if Nat.blt v 20503423 then (if Nat.blt v 20352511 then 151 else (if Nat.blt v 20436007 then 283 else 59)) else (if Nat.blt v 20503543 then 79 else (if Nat.blt v 20510263 then 2357 else 239))) else (if Nat.blt v 25930111 then (if Nat.blt v 22610047 then 911 else (if Nat.blt v 24608767 then 1423 else 89)) else (if Nat.blt v 26400607 then 73 else (if Nat.blt v 26685283 then 1123 else 751))))

private def factorHint16 (v : ℕ) : ℕ :=
  (if Nat.blt v 27262897 then (if Nat.blt v 27000703 then (if Nat.blt v 26968063 then 229 else 643) else (if Nat.blt v 27259543 then 157 else (if Nat.blt v 27259621 then 53 else 4007))) else (if Nat.blt v 28141951 then (if Nat.blt v 27552991 then 59 else (if Nat.blt v 27828223 then 397 else 3049)) else (if Nat.blt v 30414847 then 331 else (if Nat.blt v 30416863 then 1483 else 1277))))

private def factorHint17 (v : ℕ) : ℕ :=
  (if Nat.blt v 33318037 then (if Nat.blt v 33112063 then (if Nat.blt v 31913983 then 577 else (if Nat.blt v 33062023 then 139 else 877)) else (if Nat.blt v 33208507 then 3299 else (if Nat.blt v 33288223 then 1289 else 887))) else (if Nat.blt v 34844791 then (if Nat.blt v 33550207 then 709 else (if Nat.blt v 33646573 then 761 else 53)) else (if Nat.blt v 34845133 then 1699 else (if Nat.blt v 36231751 then 263 else 5927))))

private def factorHint18 (v : ℕ) : ℕ :=
  (if Nat.blt v 39890911 then (if Nat.blt v 36627967 then (if Nat.blt v 36336031 then 199 else (if Nat.blt v 36627901 then 103 else 3259)) else (if Nat.blt v 36634111 then 59 else (if Nat.blt v 38776477 then 439 else 4919))) else (if Nat.blt v 45088423 then (if Nat.blt v 42950461 then 313 else (if Nat.blt v 43660801 then 1109 else 887)) else (if Nat.blt v 46873663 then 1213 else (if Nat.blt v 47742223 then 277 else 107))))

private def factorHint19 (v : ℕ) : ℕ :=
  (if Nat.blt v 51939991 then (if Nat.blt v 49283071 then (if Nat.blt v 48938653 then 269 else (if Nat.blt v 49276867 then 61 else 607)) else (if Nat.blt v 51860191 then 3659 else (if Nat.blt v 51939967 then 103 else 191))) else (if Nat.blt v 53726521 then (if Nat.blt v 52802047 then 139 else (if Nat.blt v 53338981 then 97 else 691)) else (if Nat.blt v 53797327 then 59 else (if Nat.blt v 53805727 then 127 else 601))))

private def factorHint20 (v : ℕ) : ℕ :=
  (if Nat.blt v 61427581 then (if Nat.blt v 56273677 then (if Nat.blt v 55102951 then 211 else 1213) else (if Nat.blt v 60742783 then 71 else (if Nat.blt v 60752863 then 197 else 73))) else (if Nat.blt v 64987063 then (if Nat.blt v 64138453 then 1063 else (if Nat.blt v 64487551 then 1283 else 167)) else (if Nat.blt v 66576193 then 53 else (if Nat.blt v 66636127 then 61 else 71))))

private def factorHint21 (v : ℕ) : ℕ :=
  (if Nat.blt v 72672031 then (if Nat.blt v 67096573 then (if Nat.blt v 66636517 then 6571 else (if Nat.blt v 66639871 then 73 else 8059)) else (if Nat.blt v 72559231 then 397 else (if Nat.blt v 72631807 then 71 else 167))) else (if Nat.blt v 79459327 then (if Nat.blt v 78855967 then 179 else (if Nat.blt v 79435231 then 137 else 6067)) else (if Nat.blt v 79786183 then 2411 else (if Nat.blt v 80070301 then 241 else 2999))))

private def factorHint22 (v : ℕ) : ℕ :=
  (if Nat.blt v 89456701 then (if Nat.blt v 82829311 then (if Nat.blt v 81745063 then 61 else (if Nat.blt v 82826917 then 61 else 4813)) else (if Nat.blt v 87325087 then 463 else (if Nat.blt v 87326461 then 1801 else 673))) else (if Nat.blt v 90177277 then (if Nat.blt v 89456767 then 7951 else (if Nat.blt v 90166441 then 1033 else 2137)) else (if Nat.blt v 90440191 then 113 else (if Nat.blt v 93622663 then 373 else 79))))

private def factorHint23 (v : ℕ) : ℕ :=
  (if Nat.blt v 106033957 then (if Nat.blt v 98565391 then (if Nat.blt v 98548063 then 2731 else (if Nat.blt v 98553547 then 127 else 167)) else (if Nat.blt v 103879807 then 487 else (if Nat.blt v 104779063 then 1373 else 3989))) else (if Nat.blt v 107611423 then (if Nat.blt v 107517763 then 5897 else (if Nat.blt v 107594467 then 1439 else 2243)) else (if Nat.blt v 108167167 then 239 else (if Nat.blt v 110205817 then 709 else 251))))

private def factorHint24 (v : ℕ) : ℕ :=
  (if Nat.blt v 129972223 then (if Nat.blt v 127663153 then (if Nat.blt v 119571007 then 127 else 73) else (if Nat.blt v 128286943 then 349 else (if Nat.blt v 128287231 then 1787 else 79))) else (if Nat.blt v 133168897 then (if Nat.blt v 129989623 then 373 else (if Nat.blt v 132424003 then 2239 else 10271)) else (if Nat.blt v 133272151 then 109 else (if Nat.blt v 134193151 then 1021 else 1381))))

private def factorHint25 (v : ℕ) : ℕ :=
  (if Nat.blt v 145367143 then (if Nat.blt v 145092097 then (if Nat.blt v 134610943 then 229 else (if Nat.blt v 134809357 then 337 else 127)) else (if Nat.blt v 145341367 then 6229 else (if Nat.blt v 145366993 then 59 else 89))) else (if Nat.blt v 159563773 then (if Nat.blt v 155106001 then 7057 else (if Nat.blt v 159351757 then 83 else 487)) else (if Nat.blt v 162755071 then 8233 else (if Nat.blt v 165675007 then 3539 else 173))))

private def factorHint26 (v : ℕ) : ℕ :=
  (if Nat.blt v 180332023 then (if Nat.blt v 178913311 then (if Nat.blt v 171506497 then 61 else (if Nat.blt v 171537577 then 211 else 11779)) else (if Nat.blt v 178913341 then 59 else (if Nat.blt v 178913407 then 617 else 89))) else (if Nat.blt v 190896703 then (if Nat.blt v 180880927 then 53 else (if Nat.blt v 187214161 then 4463 else 12437)) else (if Nat.blt v 190899523 then 647 else (if Nat.blt v 190904173 then 409 else 967))))

private def factorHint27 (v : ℕ) : ℕ :=
  (if Nat.blt v 207759967 then (if Nat.blt v 197706493 then (if Nat.blt v 195744847 then 12107 else (if Nat.blt v 197131723 then 53 else 83)) else (if Nat.blt v 205443871 then 5657 else (if Nat.blt v 207440767 then 6043 else 113))) else (if Nat.blt v 215188747 then (if Nat.blt v 211208191 then 79 else (if Nat.blt v 211755391 then 83 else 1931)) else (if Nat.blt v 215222911 then 1093 else (if Nat.blt v 215744383 then 9001 else 101))))

private def factorHint28 (v : ℕ) : ℕ :=
  (if Nat.blt v 220413097 then (if Nat.blt v 218076973 then (if Nat.blt v 218063863 then 73 else (if Nat.blt v 218076871 then 2503 else 1307)) else (if Nat.blt v 218077183 then 3229 else (if Nat.blt v 220373137 then 14639 else 71))) else (if Nat.blt v 241025023 then (if Nat.blt v 221132551 then 5281 else (if Nat.blt v 222585343 then 109 else 5437)) else (if Nat.blt v 245710327 then 293 else (if Nat.blt v 256521487 then 1697 else 4211))))

private def factorHint29 (v : ℕ) : ℕ :=
  (if Nat.blt v 264896167 then (if Nat.blt v 262914991 then (if Nat.blt v 257913631 then 53 else (if Nat.blt v 259948543 then 167 else 67)) else (if Nat.blt v 264381877 then 2791 else (if Nat.blt v 264848383 then 157 else 113))) else (if Nat.blt v 266559487 then (if Nat.blt v 266337541 then 193 else (if Nat.blt v 266544511 then 131 else 191)) else (if Nat.blt v 278757991 then 661 else (if Nat.blt v 290526721 then 149 else 107))))

private def factorHint30 (v : ℕ) : ℕ :=
  (if Nat.blt v 319860733 then (if Nat.blt v 317740831 then (if Nat.blt v 290733733 then 61 else (if Nat.blt v 290734183 then 13229 else 509)) else (if Nat.blt v 319127551 then 16747 else (if Nat.blt v 319860223 then 3691 else 421))) else (if Nat.blt v 325491601 then (if Nat.blt v 320300863 then 151 else (if Nat.blt v 323747653 then 1601 else 107)) else (if Nat.blt v 325493821 then 89 else (if Nat.blt v 325493887 then 281 else 353))))

private def factorHint31 (v : ℕ) : ℕ :=
  (if Nat.blt v 349347133 then (if Nat.blt v 335044663 then (if Nat.blt v 328056823 then 5639 else (if Nat.blt v 331307671 then 307 else 97)) else (if Nat.blt v 349242391 then 9497 else (if Nat.blt v 349305343 then 67 else 131))) else (if Nat.blt v 374989123 then (if Nat.blt v 349349887 then 167 else (if Nat.blt v 360710143 then 191 else 139)) else (if Nat.blt v 381799423 then 4373 else (if Nat.blt v 381844543 then 109 else 251))))

private def factorHint32 (v : ℕ) : ℕ :=
  (if Nat.blt v 394216447 then (if Nat.blt v 391489507 then (if Nat.blt v 391184383 then 61 else 8819) else (if Nat.blt v 391489591 then 103 else (if Nat.blt v 394216441 then 571 else 1543))) else (if Nat.blt v 414900223 then (if Nat.blt v 394264063 then 311 else (if Nat.blt v 394827463 then 367 else 431)) else (if Nat.blt v 415519231 then 61 else (if Nat.blt v 422415967 then 1069 else 83))))

private def factorHint33 (v : ℕ) : ℕ :=
  (if Nat.blt v 436153951 then (if Nat.blt v 432668671 then (if Nat.blt v 431980543 then 4651 else (if Nat.blt v 432599473 then 71 else 20231)) else (if Nat.blt v 432746911 then 191 else (if Nat.blt v 436127743 then 79 else 409))) else (if Nat.blt v 481833343 then (if Nat.blt v 440826367 then 277 else (if Nat.blt v 481830463 then 18367 else 1471)) else (if Nat.blt v 486669823 then 83 else (if Nat.blt v 512906551 then 199 else 83))))

private def factorHint34 (v : ℕ) : ℕ :=
  (if Nat.blt v 536803327 then (if Nat.blt v 519833623 then (if Nat.blt v 513042631 then 6827 else (if Nat.blt v 515834881 then 8623 else 421)) else (if Nat.blt v 525558133 then 269 else (if Nat.blt v 528927463 then 1399 else 1231))) else (if Nat.blt v 581365471 then (if Nat.blt v 536870911 then 5197 else (if Nat.blt v 581053951 then 233 else 7523)) else (if Nat.blt v 581468263 then 3947 else (if Nat.blt v 585522463 then 223 else 14447))))

private def factorHint35 (v : ℕ) : ℕ :=
  (if Nat.blt v 635674111 then (if Nat.blt v 620414287 then (if Nat.blt v 586047487 then 653 else (if Nat.blt v 609381151 then 3361 else 73)) else (if Nat.blt v 620423647 then 7523 else (if Nat.blt v 633522247 then 10223 else 853))) else (if Nat.blt v 650987521 then (if Nat.blt v 637407031 then 1033 else (if Nat.blt v 647495311 then 59 else 113)) else (if Nat.blt v 656392063 then 101 else (if Nat.blt v 656406697 then 7583 else 5279))))

private def factorHint36 (v : ℕ) : ℕ :=
  (if Nat.blt v 721332223 then (if Nat.blt v 686194687 then (if Nat.blt v 671055871 then 73 else 181) else (if Nat.blt v 715653247 then 7127 else (if Nat.blt v 716023807 then 10333 else 179))) else (if Nat.blt v 723521401 then (if Nat.blt v 721414783 then 113 else (if Nat.blt v 721418911 then 167 else 487)) else (if Nat.blt v 757633231 then 179 else (if Nat.blt v 757887223 then 18713 else 173))))

private def factorHint37 (v : ℕ) : ℕ :=
  (if Nat.blt v 788384767 then (if Nat.blt v 782979391 then (if Nat.blt v 763714981 then 239 else (if Nat.blt v 763875583 then 17341 else 2389)) else (if Nat.blt v 787349503 then 2351 else (if Nat.blt v 787480423 then 53 else 103))) else (if Nat.blt v 789656173 then (if Nat.blt v 788432143 then 2521 else (if Nat.blt v 788529151 then 103 else 1171)) else (if Nat.blt v 821775391 then 179 else (if Nat.blt v 829763071 then 1129 else 53))))

private def factorHint38 (v : ℕ) : ℕ :=
  (if Nat.blt v 844832767 then (if Nat.blt v 838232257 then (if Nat.blt v 831039871 then 25307 else (if Nat.blt v 837931057 then 109 else 22349)) else (if Nat.blt v 844831831 then 151 else (if Nat.blt v 844831927 then 193 else 16301))) else (if Nat.blt v 863855623 then (if Nat.blt v 860754991 then 89 else (if Nat.blt v 860756683 then 8147 else 103)) else (if Nat.blt v 865178893 then 181 else (if Nat.blt v 872303743 then 1019 else 271))))

private def factorHint39 (v : ℕ) : ℕ :=
  (if Nat.blt v 956186047 then (if Nat.blt v 881652703 then (if Nat.blt v 872412733 then 229 else (if Nat.blt v 872415223 then 157 else 547)) else (if Nat.blt v 900378847 then 61 else (if Nat.blt v 956138041 then 197 else 727))) else (if Nat.blt v 1026215263 then (if Nat.blt v 1025814841 then 73 else (if Nat.blt v 1026207211 then 53 else 541)) else (if Nat.blt v 1031654527 then 113 else (if Nat.blt v 1031669767 then 1993 else 24337))))

private def factorHint40 (v : ℕ) : ℕ :=
  (if Nat.blt v 1062663127 then (if Nat.blt v 1057494721 then (if Nat.blt v 1051115707 then 79 else 577) else (if Nat.blt v 1057808671 then 293 else (if Nat.blt v 1058000893 then 2531 else 53))) else (if Nat.blt v 1066184191 then (if Nat.blt v 1062672067 then 61 else (if Nat.blt v 1066042717 then 1181 else 157)) else (if Nat.blt v 1066237951 then 11657 else (if Nat.blt v 1073545183 then 131 else 1483))))

private def factorHint41 (v : ℕ) : ℕ :=
  (if Nat.blt v 1172093311 then (if Nat.blt v 1162937221 then (if Nat.blt v 1115044351 then 8941 else (if Nat.blt v 1162541767 then 67 else 307)) else (if Nat.blt v 1162937473 then 151 else (if Nat.blt v 1172092927 then 6143 else 14173))) else (if Nat.blt v 1172307967 then (if Nat.blt v 1172094463 then 2731 else (if Nat.blt v 1172307943 then 397 else 61)) else (if Nat.blt v 1240847191 then 829 else (if Nat.blt v 1240848031 then 71 else 53))))

private def factorHint42 (v : ℕ) : ℕ :=
  (if Nat.blt v 1294992031 then (if Nat.blt v 1279442917 then (if Nat.blt v 1270803103 then 2111 else (if Nat.blt v 1270963711 then 7207 else 5861)) else (if Nat.blt v 1281196123 then 7699 else (if Nat.blt v 1281358207 then 10459 else 401))) else (if Nat.blt v 1302040447 then (if Nat.blt v 1294992121 then 14533 else (if Nat.blt v 1301975263 then 59 else 53)) else (if Nat.blt v 1307838463 then 227 else (if Nat.blt v 1307904511 then 7351 else 557))))

private def factorHint43 (v : ℕ) : ℕ :=
  (if Nat.blt v 1397223391 then (if Nat.blt v 1325396263 then (if Nat.blt v 1325389633 then 12227 else (if Nat.blt v 1325389951 then 107 else 20549)) else (if Nat.blt v 1396947553 then 71 else (if Nat.blt v 1397221303 then 53 else 59))) else (if Nat.blt v 1447067647 then (if Nat.blt v 1432011871 then 269 else (if Nat.blt v 1446802681 then 577 else 13441)) else (if Nat.blt v 1497809407 then 12979 else (if Nat.blt v 1504317193 then 7727 else 557))))

private def factorHint44 (v : ℕ) : ℕ :=
  (if Nat.blt v 1576856767 then (if Nat.blt v 1574506783 then (if Nat.blt v 1527196543 then 67 else (if Nat.blt v 1553331763 then 257 else 59)) else (if Nat.blt v 1574672767 then 4603 else (if Nat.blt v 1574960887 then 997 else 7607))) else (if Nat.blt v 1579312381 then (if Nat.blt v 1576865767 then 103 else (if Nat.blt v 1579312351 then 71 else 2267)) else (if Nat.blt v 1581638143 then 389 else (if Nat.blt v 1643445511 then 3617 else 139))))

private def factorHint45 (v : ℕ) : ℕ :=
  (if Nat.blt v 1730357791 then (if Nat.blt v 1721511487 then (if Nat.blt v 1662079717 then 71 else (if Nat.blt v 1689665023 then 89 else 127)) else (if Nat.blt v 1721513743 then 25951 else (if Nat.blt v 1727605783 then 233 else 457))) else (if Nat.blt v 1731185767 then (if Nat.blt v 1730456821 then 11351 else (if Nat.blt v 1731185713 then 349 else 13729)) else (if Nat.blt v 1731195673 then 863 else (if Nat.blt v 1744830463 then 7529 else 229))))

private def factorHint46 (v : ℕ) : ℕ :=
  (if Nat.blt v 1927430143 then (if Nat.blt v 1800757687 then (if Nat.blt v 1763293087 then 311 else (if Nat.blt v 1763393503 then 163 else 1621)) else (if Nat.blt v 1912276213 then 1091 else (if Nat.blt v 1912276591 then 643 else 83))) else (if Nat.blt v 2052430591 then (if Nat.blt v 1946550271 then 10259 else (if Nat.blt v 2045640703 then 71 else 89)) else (if Nat.blt v 2052595711 then 229 else (if Nat.blt v 2079469663 then 733 else 6131))))

private def factorHint47 (v : ℕ) : ℕ :=
  (if Nat.blt v 2119169341 then (if Nat.blt v 2115617311 then (if Nat.blt v 2079588673 then 281 else (if Nat.blt v 2079834103 then 25463 else 4021)) else (if Nat.blt v 2115710017 then 61 else (if Nat.blt v 2118905323 then 73 else 1973))) else (if Nat.blt v 2147090431 then (if Nat.blt v 2130702367 then 61 else (if Nat.blt v 2132354431 then 61 else 71)) else (if Nat.blt v 2147213311 then 7247 else (if Nat.blt v 2230063903 then 71 else 79))))

private def factorHint48 (v : ℕ) : ℕ :=
  (if Nat.blt v 2481696127 then (if Nat.blt v 2344189951 then (if Nat.blt v 2344185847 then 149 else 167) else (if Nat.blt v 2344583167 then 199 else (if Nat.blt v 2481694591 then 11071 else 3187))) else (if Nat.blt v 2542695193 then (if Nat.blt v 2481696253 then 1373 else (if Nat.blt v 2541928447 then 353 else 59)) else (if Nat.blt v 2542696447 then 53 else (if Nat.blt v 2558417341 then 89 else 5879))))

private def factorHint49 (v : ℕ) : ℕ :=
  (if Nat.blt v 2615808991 then (if Nat.blt v 2603934847 then (if Nat.blt v 2589984223 then 9887 else (if Nat.blt v 2589984247 then 1607 else 491)) else (if Nat.blt v 2603950087 then 83 else (if Nat.blt v 2611939711 then 36451 else 49307))) else (if Nat.blt v 2744276167 then (if Nat.blt v 2615841961 then 97 else (if Nat.blt v 2650800127 then 3229 else 67)) else (if Nat.blt v 2794797727 then 71 else (if Nat.blt v 2794799101 then 59 else 641))))

private def factorHint50 (v : ℕ) : ℕ :=
  (if Nat.blt v 2995426591 then (if Nat.blt v 2862616573 then (if Nat.blt v 2862613471 then 239 else (if Nat.blt v 2862614527 then 1123 else 61)) else (if Nat.blt v 2885152681 then 11393 else (if Nat.blt v 2885675647 then 2927 else 179))) else (if Nat.blt v 3054466783 then (if Nat.blt v 3002173567 then 83 else (if Nat.blt v 3054393343 then 1609 else 257)) else (if Nat.blt v 3054778723 then 4457 else (if Nat.blt v 3055419391 then 617 else 14897))))

private def factorHint51 (v : ℕ) : ℕ :=
  (if Nat.blt v 3351914623 then (if Nat.blt v 3158624767 then (if Nat.blt v 3148821343 then 2063 else (if Nat.blt v 3154091791 then 103 else 941)) else (if Nat.blt v 3287101693 then 59 else (if Nat.blt v 3319052287 then 61 else 131))) else (if Nat.blt v 3438497407 then (if Nat.blt v 3388086271 then 2053 else (if Nat.blt v 3415713943 then 479 else 35797)) else (if Nat.blt v 3443019967 then 3593 else (if Nat.blt v 3443022787 then 659 else 5081))))

private def factorHint52 (v : ℕ) : ℕ :=
  (if Nat.blt v 3461971231 then (if Nat.blt v 3460907041 then (if Nat.blt v 3443566591 then 83 else 293) else (if Nat.blt v 3461218303 then 61 else (if Nat.blt v 3461955481 then 59 else 83))) else (if Nat.blt v 3489021847 then (if Nat.blt v 3461971993 then 137 else (if Nat.blt v 3462371281 then 41023 else 59)) else (if Nat.blt v 3489234943 then 4261 else (if Nat.blt v 3489654061 then 89 else 59))))

private def factorHint53 (v : ℕ) : ℕ :=
  (if Nat.blt v 3854640703 then (if Nat.blt v 3606269983 then (if Nat.blt v 3562005877 then 67 else (if Nat.blt v 3601515391 then 109 else 55501)) else (if Nat.blt v 3824529307 then 197 else (if Nat.blt v 3824744191 then 443 else 15241))) else (if Nat.blt v 4093509631 then (if Nat.blt v 3888183841 then 8429 else (if Nat.blt v 4084504063 then 2267 else 61)) else (if Nat.blt v 4103259367 then 149 else (if Nat.blt v 4127719423 then 61 else 283))))

private def factorHint54 (v : ℕ) : ℕ :=
  (if Nat.blt v 4238336107 then (if Nat.blt v 4204468087 then (if Nat.blt v 4159698943 then 947 else (if Nat.blt v 4204465087 then 79 else 2347)) else (if Nat.blt v 4230110047 then 2239 else (if Nat.blt v 4231234687 then 787 else 73))) else (if Nat.blt v 4264737151 then (if Nat.blt v 4238344183 then 5431 else (if Nat.blt v 4261404481 then 1259 else 3931)) else (if Nat.blt v 4264951807 then 277 else (if Nat.blt v 4294436863 then 2909 else 21407))))

private def factorHint55 (v : ℕ) : ℕ :=
  (if Nat.blt v 4687807591 then (if Nat.blt v 4306761313 then (if Nat.blt v 4294959103 then 33601 else (if Nat.blt v 4294967293 then 59 else 9241)) else (if Nat.blt v 4466839303 then 223 else (if Nat.blt v 4643790847 then 83 else 269))) else (if Nat.blt v 4963388767 then (if Nat.blt v 4688371711 then 503 else (if Nat.blt v 4688373223 then 233 else 1229)) else (if Nat.blt v 4963392061 then 277 else (if Nat.blt v 4963392127 then 32381 else 97))))

private def factorHint56 (v : ℕ) : ℕ :=
  (if Nat.blt v 5117771773 then (if Nat.blt v 5083854847 then (if Nat.blt v 5083850293 then 2521 else 1283) else (if Nat.blt v 5083856863 then 79 else (if Nat.blt v 5084776027 then 127 else 1321))) else (if Nat.blt v 5179968127 then (if Nat.blt v 5124813823 then 701 else (if Nat.blt v 5125400383 then 5749 else 36467)) else (if Nat.blt v 5179968223 then 6269 else (if Nat.blt v 5207865631 then 27827 else 59))))

private def factorHint57 (v : ℕ) : ℕ :=
  (if Nat.blt v 5497648381 then (if Nat.blt v 5301559807 then (if Nat.blt v 5207902207 then 83 else (if Nat.blt v 5249171383 then 277 else 1613)) else (if Nat.blt v 5361358861 then 331 else (if Nat.blt v 5489515621 then 101 else 947))) else (if Nat.blt v 5588893663 then (if Nat.blt v 5587878271 then 103 else (if Nat.blt v 5588885503 then 461 else 719)) else (if Nat.blt v 5589553831 then 3727 else (if Nat.blt v 5771345791 then 137 else 677))))

private def factorHint58 (v : ℕ) : ℕ :=
  (if Nat.blt v 6298795903 then (if Nat.blt v 6061061791 then (if Nat.blt v 5788270591 then 149 else (if Nat.blt v 6000067921 then 14947 else 5651)) else (if Nat.blt v 6109557823 then 5281 else (if Nat.blt v 6263796031 then 30307 else 67))) else (if Nat.blt v 6307463101 then (if Nat.blt v 6299795041 then 607 else (if Nat.blt v 6307078111 then 2381 else 59)) else (if Nat.blt v 6308225023 then 239 else (if Nat.blt v 6574203133 then 577 else 127))))

private def factorHint59 (v : ℕ) : ℕ :=
  (if Nat.blt v 6886046977 then (if Nat.blt v 6831419953 then (if Nat.blt v 6758655391 then 2927 else (if Nat.blt v 6758655487 then 229 else 23053)) else (if Nat.blt v 6832255741 then 157 else (if Nat.blt v 6877005823 then 139 else 197))) else (if Nat.blt v 6924743071 then (if Nat.blt v 6911688703 then 941 else (if Nat.blt v 6923950591 then 25097 else 3691)) else (if Nat.blt v 6978043903 then 653 else (if Nat.blt v 6979268503 then 67 else 3313))))

private def factorHint60 (v : ℕ) : ℕ :=
  (if Nat.blt v 7204338937 then (if Nat.blt v 7053565951 then (if Nat.blt v 6979308541 then 1367 else (if Nat.blt v 7053565933 then 50647 else 5233)) else (if Nat.blt v 7124025343 then 33533 else (if Nat.blt v 7203020557 then 10711 else 25601))) else (if Nat.blt v 7649104081 then (if Nat.blt v 7204339711 then 61 else (if Nat.blt v 7466909551 then 1009 else 59)) else (if Nat.blt v 7709287423 then 149 else (if Nat.blt v 7786715263 then 71 else 1583))))

private def factorHint61 (v : ℕ) : ℕ :=
  (if Nat.blt v 8319378181 then (if Nat.blt v 8253366271 then (if Nat.blt v 8207196211 then 89 else (if Nat.blt v 8210382463 then 163 else 137)) else (if Nat.blt v 8317337983 then 269 else (if Nat.blt v 8318289943 then 61 else 181))) else (if Nat.blt v 8462469247 then (if Nat.blt v 8319401983 then 101 else (if Nat.blt v 8408930143 then 353 else 113)) else (if Nat.blt v 8476688383 then 97 else (if Nat.blt v 8521264897 then 12263 else 3079))))

private def factorHint62 (v : ℕ) : ℕ :=
  (if Nat.blt v 8933674423 then (if Nat.blt v 8588869633 then (if Nat.blt v 8521777213 then 191 else (if Nat.blt v 8529477631 then 821 else 157)) else (if Nat.blt v 8589868927 then 1447 else (if Nat.blt v 8613522943 then 761 else 6217))) else (if Nat.blt v 9301847977 then (if Nat.blt v 9080302183 then 5231 else (if Nat.blt v 9286447957 then 613 else 59)) else (if Nat.blt v 9303492223 then 257 else (if Nat.blt v 9303493783 then 44617 else 193))))

private def factorHint63 (v : ℕ) : ℕ :=
  (if Nat.blt v 9926775247 then (if Nat.blt v 9376742911 then (if Nat.blt v 9303497773 then 1489 else (if Nat.blt v 9376735231 then 281 else 61)) else (if Nat.blt v 9376753663 then 78191 else (if Nat.blt v 9750093853 then 71 else 193))) else (if Nat.blt v 10170777703 then (if Nat.blt v 10165853911 then 293 else (if Nat.blt v 10167706621 then 71 else 953)) else (if Nat.blt v 10170785791 then 69779 else (if Nat.blt v 10235543551 then 67 else 59))))

private def factorHint64 (v : ℕ) : ℕ :=
  (if Nat.blt v 10415802367 then (if Nat.blt v 10250865661 then (if Nat.blt v 10250849647 then 22091 else 17713) else (if Nat.blt v 10359932017 then 10193 else (if Nat.blt v 10415739391 then 67 else 131))) else (if Nat.blt v 10497818623 then (if Nat.blt v 10447758847 then 61609 else (if Nat.blt v 10463367847 then 3169 else 131)) else (if Nat.blt v 10603200511 then 467 else (if Nat.blt v 10720774783 then 53 else 49927))))

private def factorHint65 (v : ℕ) : ℕ :=
  (if Nat.blt v 11540611063 then (if Nat.blt v 11450454013 then (if Nat.blt v 10722737023 then 96757 else (if Nat.blt v 11450453983 then 1583 else 277)) else (if Nat.blt v 11538514303 then 139 else (if Nat.blt v 11540594437 then 66697 else 59393))) else (if Nat.blt v 11576379391 then (if Nat.blt v 11541299071 then 58099 else (if Nat.blt v 11542636543 then 5647 else 5527)) else (if Nat.blt v 12122122567 then 48497 else (if Nat.blt v 12122131711 then 227 else 43487))))

private def factorHint66 (v : ℕ) : ℕ :=
  (if Nat.blt v 12614914303 then (if Nat.blt v 12517876411 then (if Nat.blt v 12220169281 then 2003 else (if Nat.blt v 12515608003 then 1297 else 1447)) else (if Nat.blt v 12527663503 then 709 else (if Nat.blt v 12614878207 then 103 else 409))) else (if Nat.blt v 12616370167 then (if Nat.blt v 12614926327 then 53 else (if Nat.blt v 12616367167 then 167 else 311)) else (if Nat.blt v 13148407807 then 139 else (if Nat.blt v 13296637951 then 463 else 18587))))

private def factorHint67 (v : ℕ) : ℕ :=
  (if Nat.blt v 13662865063 then (if Nat.blt v 13517324287 then (if Nat.blt v 13411706983 then 4903 else (if Nat.blt v 13411720183 then 26951 else 1151)) else (if Nat.blt v 13572319447 then 433 else (if Nat.blt v 13662089257 then 53 else 53))) else (if Nat.blt v 13774266367 then (if Nat.blt v 13754011561 then 97 else (if Nat.blt v 13772115967 then 173 else 163)) else (if Nat.blt v 13821689983 then 937 else (if Nat.blt v 13842338143 then 29311 else 10177))))

private def factorHint68 (v : ℕ) : ℕ :=
  (if Nat.blt v 13956087391 then (if Nat.blt v 13845291871 then (if Nat.blt v 13844611063 then 503 else 251) else (if Nat.blt v 13847884927 then 81967 else (if Nat.blt v 13849552183 then 61 else 55793))) else (if Nat.blt v 13958536183 then (if Nat.blt v 13956926461 then 109 else (if Nat.blt v 13958533471 then 569 else 269)) else (if Nat.blt v 13958617087 then 167 else (if Nat.blt v 13958643583 then 4519 else 421))))

private def factorHint69 (v : ℕ) : ℕ :=
  (if Nat.blt v 15550152703 then (if Nat.blt v 14107148287 then (if Nat.blt v 14103880831 then 1471 else (if Nat.blt v 14106443431 then 73 else 61)) else (if Nat.blt v 14248009837 then 28927 else (if Nat.blt v 15298208671 then 5273 else 523))) else (if Nat.blt v 16413037471 then (if Nat.blt v 15573384703 then 1223 else (if Nat.blt v 16337965183 then 83 else 419)) else (if Nat.blt v 16417362847 then 521 else (if Nat.blt v 16419436801 then 101 else 59))))

private def factorHint70 (v : ℕ) : ℕ :=
  (if Nat.blt v 16817854147 then (if Nat.blt v 16633660543 then (if Nat.blt v 16506472447 then 97 else (if Nat.blt v 16506714253 then 317 else 61)) else (if Nat.blt v 16634612503 then 937 else (if Nat.blt v 16817851327 then 563 else 13049))) else (if Nat.blt v 16950267007 then (if Nat.blt v 16920440191 then 61 else (if Nat.blt v 16925673031 then 643 else 71)) else (if Nat.blt v 16951242403 then 8191 else (if Nat.blt v 16977607783 then 71 else 1973))))

private def factorHint71 (v : ℕ) : ℕ :=
  (if Nat.blt v 17176690693 then (if Nat.blt v 17045517343 then (if Nat.blt v 17043505663 then 193 else (if Nat.blt v 17043554431 then 251 else 331)) else (if Nat.blt v 17045521153 then 131 else (if Nat.blt v 17058848767 then 61 else 373))) else (if Nat.blt v 17179737823 then (if Nat.blt v 17177640967 then 263 else (if Nat.blt v 17177673727 then 67 else 73)) else (if Nat.blt v 17179738111 then 59 else (if Nat.blt v 17230151431 then 61 else 31643))))

private def factorHint72 (v : ℕ) : ℕ :=
  (if Nat.blt v 20277528703 then (if Nat.blt v 18756927103 then (if Nat.blt v 18160604383 then 73999 else 509) else (if Nat.blt v 19853568247 then 79 else (if Nat.blt v 19853570047 then 593 else 67))) else (if Nat.blt v 20331834751 then (if Nat.blt v 20331691957 then 2467 else (if Nat.blt v 20331697453 then 7349 else 151)) else (if Nat.blt v 20334272323 then 179 else (if Nat.blt v 20335403233 then 12157 else 13537))))

private def factorHint73 (v : ℕ) : ℕ :=
  (if Nat.blt v 20501757823 then (if Nat.blt v 20339104111 then (if Nat.blt v 20335427071 then 32467 else (if Nat.blt v 20339088481 then 127 else 127)) else (if Nat.blt v 20471086687 then 773 else (if Nat.blt v 20501718847 then 10499 else 113171))) else (if Nat.blt v 20831462527 then (if Nat.blt v 20501757943 then 977 else (if Nat.blt v 20719873021 then 521 else 73)) else (if Nat.blt v 20832648961 then 103 else (if Nat.blt v 20995489663 then 71 else 59))))

private def factorHint74 (v : ℕ) : ℕ :=
  (if Nat.blt v 22351513087 then (if Nat.blt v 21206234173 then (if Nat.blt v 20996685823 then 193 else (if Nat.blt v 21202517383 then 421 else 359)) else (if Nat.blt v 21206340223 then 193 else (if Nat.blt v 21952820737 then 239 else 14821))) else (if Nat.blt v 22900915711 then (if Nat.blt v 22355574271 then 311 else (if Nat.blt v 22900903933 then 76123 else 27793)) else (if Nat.blt v 23078305303 then 79 else (if Nat.blt v 23152758751 then 59 else 23819))))

private def factorHint75 (v : ℕ) : ℕ :=
  (if Nat.blt v 25228304383 then (if Nat.blt v 24443322367 then (if Nat.blt v 24430688923 then 1723 else (if Nat.blt v 24435144703 then 431 else 173)) else (if Nat.blt v 25035768061 then 6709 else (if Nat.blt v 25199378431 then 149 else 59))) else (if Nat.blt v 25229852287 then (if Nat.blt v 25228312573 then 3571 else (if Nat.blt v 25229756407 then 101 else 359)) else (if Nat.blt v 25232733583 then 35159 else (if Nat.blt v 25232883223 then 709 else 8089))))

private def factorHint76 (v : ℕ) : ℕ :=
  (if Nat.blt v 27034640383 then (if Nat.blt v 26823413713 then (if Nat.blt v 26817173881 then 57241 else 131) else (if Nat.blt v 26823413863 then 110863 else (if Nat.blt v 27034621951 then 83 else 73))) else (if Nat.blt v 27695775697 then (if Nat.blt v 27325711207 then 1499 else (if Nat.blt v 27329022967 then 89 else 2713)) else (if Nat.blt v 27699130783 then 173 else (if Nat.blt v 27699183361 then 257 else 1987))))

private def factorHint77 (v : ℕ) : ℕ :=
  (if Nat.blt v 28214081317 then (if Nat.blt v 27917072383 then (if Nat.blt v 27913846783 then 73 else (if Nat.blt v 27917066917 then 283 else 173)) else (if Nat.blt v 27917234167 then 647 else (if Nat.blt v 28209130381 then 33479 else 317))) else (if Nat.blt v 28496019847 then (if Nat.blt v 28214296063 then 71 else (if Nat.blt v 28490883583 then 479 else 3037)) else (if Nat.blt v 28812123133 then 877 else (if Nat.blt v 28817358847 then 113 else 35419))))

private def factorHint78 (v : ℕ) : ℕ :=
  (if Nat.blt v 33273380863 then (if Nat.blt v 32826019327 then (if Nat.blt v 30838882303 then 2593 else (if Nat.blt v 32676031537 then 143159 else 59)) else (if Nat.blt v 33013465087 then 62723 else (if Nat.blt v 33272889343 then 229 else 59))) else (if Nat.blt v 33277607863 then (if Nat.blt v 33277512727 then 69383 else (if Nat.blt v 33277589503 then 150889 else 68699)) else (if Nat.blt v 33635708671 then 26597 else (if Nat.blt v 33635719951 then 2309 else 73))))

private def factorHint79 (v : ℕ) : ℕ :=
  (if Nat.blt v 34355412991 then (if Nat.blt v 34091033671 then (if Nat.blt v 33900549127 then 10861 else (if Nat.blt v 33906656527 then 61 else 163771)) else (if Nat.blt v 34117670911 then 74887 else (if Nat.blt v 34355281951 then 739 else 53))) else (if Nat.blt v 37145791831 then (if Nat.blt v 34359670783 then 131 else (if Nat.blt v 35336345983 then 33773 else 67)) else (if Nat.blt v 37207391911 then 107 else (if Nat.blt v 37213950463 then 1493 else 523))))

private def factorHint80 (v : ℕ) : ℕ :=
  (if Nat.blt v 40665700351 then (if Nat.blt v 39707100427 then (if Nat.blt v 37506971647 then 5779 else 79) else (if Nat.blt v 39707128063 then 139 else (if Nat.blt v 40665655297 then 151 else 467))) else (if Nat.blt v 40670825983 then (if Nat.blt v 40668545023 then 83 else (if Nat.blt v 40670806471 then 2797 else 53)) else (if Nat.blt v 40670826487 then 2447 else (if Nat.blt v 40683110527 then 67 else 53))))

private def factorHint81 (v : ℕ) : ℕ :=
  (if Nat.blt v 42405036031 then (if Nat.blt v 41852943871 then (if Nat.blt v 41439747343 then 229 else (if Nat.blt v 41662924801 then 6653 else 809)) else (if Nat.blt v 41985988423 then 977 else (if Nat.blt v 41993291551 then 30763 else 229))) else (if Nat.blt v 42890952703 then (if Nat.blt v 42407382007 then 89 else (if Nat.blt v 42412680703 then 12163 else 24371)) else (if Nat.blt v 43981187071 then 797 else (if Nat.blt v 44353783783 then 653 else 317))))

private def factorHint82 (v : ℕ) : ℕ :=
  (if Nat.blt v 46305517567 then (if Nat.blt v 45473711137 then (if Nat.blt v 44716785577 then 2729 else (if Nat.blt v 44716785661 then 89 else 53)) else (if Nat.blt v 46162509823 then 197 else (if Nat.blt v 46170533791 then 857 else 53))) else (if Nat.blt v 48870278143 then (if Nat.blt v 48488526847 then 2267 else (if Nat.blt v 48870262807 then 1607 else 853)) else (if Nat.blt v 48870293503 then 102593 else (if Nat.blt v 48880677127 then 71 else 59))))

private def factorHint83 (v : ℕ) : ℕ :=
  (if Nat.blt v 50465468671 then (if Nat.blt v 50071536127 then (if Nat.blt v 50071457893 then 2521 else (if Nat.blt v 50071535743 then 77969 else 58153)) else (if Nat.blt v 50389527073 then 79 else (if Nat.blt v 50456625133 then 4271 else 57349))) else (if Nat.blt v 52593631231 then (if Nat.blt v 50465479951 then 1051 else (if Nat.blt v 50465865727 then 53 else 190759)) else (if Nat.blt v 52932356173 then 131 else (if Nat.blt v 53104836601 then 83 else 677))))

private def factorHint84 (v : ℕ) : ℕ :=
  (if Nat.blt v 54069297133 then (if Nat.blt v 53646827173 then (if Nat.blt v 53637368023 then 33191 else 1439) else (if Nat.blt v 53646880351 then 11299 else (if Nat.blt v 54069243391 then 22291 else 73))) else (if Nat.blt v 54648357031 then (if Nat.blt v 54069297151 then 1039 else (if Nat.blt v 54289277017 then 751 else 181)) else (if Nat.blt v 55088367427 then 223 else (if Nat.blt v 55381167487 then 53 else 97))))

private def factorHint85 (v : ℕ) : ℕ :=
  (if Nat.blt v 55834574821 then (if Nat.blt v 55397942911 then (if Nat.blt v 55391287717 then 73 else (if Nat.blt v 55397931367 then 61 else 31139)) else (if Nat.blt v 55398367231 then 619 else (if Nat.blt v 55827705343 then 1039 else 53))) else (if Nat.blt v 56428527487 then (if Nat.blt v 56415501313 then 67 else (if Nat.blt v 56425422847 then 53 else 151)) else (if Nat.blt v 56428592377 then 5309 else (if Nat.blt v 59724724537 then 8501 else 461))))

private def factorHint86 (v : ℕ) : ℕ :=
  (if Nat.blt v 66025889791 then (if Nat.blt v 65657525671 then (if Nat.blt v 61666451047 then 479 else (if Nat.blt v 62189221543 then 61 else 10729)) else (if Nat.blt v 65669451391 then 709 else (if Nat.blt v 65682866173 then 59 else 86293))) else (if Nat.blt v 66555183103 then (if Nat.blt v 66026865133 then 45853 else (if Nat.blt v 66546700333 then 67 else 283)) else (if Nat.blt v 66555215743 then 317 else (if Nat.blt v 67681760767 then 67 else 97))))

private def factorHint87 (v : ℕ) : ℕ :=
  (if Nat.blt v 68710301761 then (if Nat.blt v 67801186303 then (if Nat.blt v 67712055967 then 59 else (if Nat.blt v 67801068031 then 67 else 12101)) else (if Nat.blt v 67813474303 then 191 else (if Nat.blt v 68235341407 then 2017 else 7351))) else (if Nat.blt v 74427835903 then (if Nat.blt v 68719345663 then 151 else (if Nat.blt v 72642227143 then 20897 else 7243)) else (if Nat.blt v 74427982207 then 701 else (if Nat.blt v 75000146401 then 89 else 617))))

private def factorHint88 (v : ℕ) : ℕ :=
  (if Nat.blt v 78793792663 then (if Nat.blt v 75014078437 then (if Nat.blt v 75013947391 then 18713 else 15823) else (if Nat.blt v 75017073541 then 67 else (if Nat.blt v 77131333693 then 42967 else 59123))) else (if Nat.blt v 80802644983 then (if Nat.blt v 79414201927 then 163 else (if Nat.blt v 79414220287 then 101 else 15797)) else (if Nat.blt v 81341652991 then 1013 else (if Nat.blt v 81356353927 then 2381 else 59))))

private def factorHint89 (v : ℕ) : ℕ :=
  (if Nat.blt v 83982546943 then (if Nat.blt v 83326435327 then (if Nat.blt v 82879399423 then 283 else (if Nat.blt v 83326402813 then 83 else 89)) else (if Nat.blt v 83982024703 then 104369 else (if Nat.blt v 83982516223 then 967 else 887))) else (if Nat.blt v 87827283967 then (if Nat.blt v 83986082503 then 118691 else (if Nat.blt v 83986742143 then 23561 else 9871)) else (if Nat.blt v 88707504103 then 73 else (if Nat.blt v 89405953297 then 197 else 89))))

private def factorHint90 (v : ℕ) : ℕ :=
  (if Nat.blt v 97740652543 then (if Nat.blt v 91603730431 then (if Nat.blt v 89433521791 then 137 else (if Nat.blt v 89433571327 then 1051 else 587)) else (if Nat.blt v 92324843551 then 80527 else (if Nat.blt v 92595371173 then 349 else 569))) else (if Nat.blt v 100221335551 then (if Nat.blt v 100130882287 then 62459 else (if Nat.blt v 100143202303 then 191 else 231431)) else (if Nat.blt v 100221359731 then 101 else (if Nat.blt v 100780734463 then 183523 else 137))))

private def factorHint91 (v : ℕ) : ℕ :=
  (if Nat.blt v 100930961407 then (if Nat.blt v 100919409631 then (if Nat.blt v 100918833151 then 55373 else (if Nat.blt v 100919025631 then 2477 else 211)) else (if Nat.blt v 100919410687 then 1193 else (if Nat.blt v 100930961311 then 67 else 11927))) else (if Nat.blt v 108138486271 then (if Nat.blt v 100931538943 then 109 else (if Nat.blt v 107293760677 then 79 else 25169)) else (if Nat.blt v 109302719263 then 73 else (if Nat.blt v 109302844831 then 126433 else 53))))

private def factorHint92 (v : ℕ) : ℕ :=
  (if Nat.blt v 111655411711 then (if Nat.blt v 110783102791 then (if Nat.blt v 110594883583 then 114769 else (if Nat.blt v 110782575487 then 97 else 541)) else (if Nat.blt v 110796733447 then 167 else (if Nat.blt v 110796734437 then 3181 else 193373))) else (if Nat.blt v 112830342271 then (if Nat.blt v 111668271103 then 179897 else (if Nat.blt v 111668295847 then 461 else 15217)) else (if Nat.blt v 112836521527 then 73 else (if Nat.blt v 112857055231 then 103 else 83))))

private def factorHint93 (v : ℕ) : ℕ :=
  (if Nat.blt v 130727034631 then (if Nat.blt v 123349336063 then (if Nat.blt v 122384842351 then 431 else (if Nat.blt v 123348598783 then 61 else 97)) else (if Nat.blt v 123349365823 then 701 else (if Nat.blt v 130704126151 then 127 else 67))) else (if Nat.blt v 134542882303 then (if Nat.blt v 133069284223 then 2819 else (if Nat.blt v 133092639103 then 59 else 13477)) else (if Nat.blt v 134542979071 then 2861 else (if Nat.blt v 135399317791 then 25999 else 38839))))

private def factorHint94 (v : ℕ) : ℕ :=
  (if Nat.blt v 136340240383 then (if Nat.blt v 135602196511 then (if Nat.blt v 135585819583 then 71 else (if Nat.blt v 135601338043 then 53 else 3727)) else (if Nat.blt v 135609939043 then 35839 else (if Nat.blt v 135626626111 then 6473 else 2657))) else (if Nat.blt v 137421127807 then (if Nat.blt v 136364168977 then 34883 else (if Nat.blt v 136471638781 then 569 else 7687)) else (if Nat.blt v 137421651967 then 619 else (if Nat.blt v 137421914143 then 28627 else 7817))))

private def factorHint95 (v : ℕ) : ℕ :=
  (if Nat.blt v 158828546047 then (if Nat.blt v 148805335297 then (if Nat.blt v 137438953471 then 89 else (if Nat.blt v 145284834943 then 223 else 3637)) else (if Nat.blt v 148829567647 then 1009 else (if Nat.blt v 148836887623 then 2153 else 211))) else (if Nat.blt v 163994040703 then (if Nat.blt v 162674178943 then 577 else (if Nat.blt v 162732572671 then 53 else 338993)) else (if Nat.blt v 164013850591 then 3769 else (if Nat.blt v 164014062103 then 151 else 28729))))

private def factorHint96 (v : ℕ) : ℕ :=
  (if Nat.blt v 167942724721 then (if Nat.blt v 166652866591 then (if Nat.blt v 165758984191 then 9941 else 11383) else (if Nat.blt v 166661191441 then 89 else (if Nat.blt v 167164141567 then 66089 else 727))) else (if Nat.blt v 167972160001 then (if Nat.blt v 167943545983 then 2143 else (if Nat.blt v 167963729041 then 199 else 2473)) else (if Nat.blt v 167973156193 then 709 else (if Nat.blt v 167973484543 then 1439 else 22037))))

private def factorHint97 (v : ℕ) : ℕ :=
  (if Nat.blt v 184682184703 then (if Nat.blt v 183350330677 then (if Nat.blt v 183206063101 then 5689 else (if Nat.blt v 183207264223 then 124693 else 73)) else (if Nat.blt v 184649676097 then 1327 else (if Nat.blt v 184682135167 then 99089 else 1429))) else (if Nat.blt v 195546578431 then (if Nat.blt v 195445511203 then 89 else (if Nat.blt v 195481051231 then 11057 else 38189)) else (if Nat.blt v 200261953543 then 71 else (if Nat.blt v 200286144511 then 83 else 821))))

private def factorHint98 (v : ℕ) : ℕ :=
  (if Nat.blt v 218593428127 then (if Nat.blt v 212419346431 then (if Nat.blt v 201838819327 then 443059 else (if Nat.blt v 201838821241 then 1033 else 83)) else (if Nat.blt v 216277188541 then 4517 else (if Nat.blt v 216277188607 then 61 else 2543))) else (if Nat.blt v 221485469383 then (if Nat.blt v 220353277951 then 21613 else (if Nat.blt v 220353855487 then 398771 else 5407)) else (if Nat.blt v 221565150847 then 1361 else (if Nat.blt v 221565150943 then 2423 else 76289))))

private def factorHint99 (v : ℕ) : ℕ :=
  (if Nat.blt v 238898898151 then (if Nat.blt v 225714369511 then (if Nat.blt v 223337659903 then 503 else (if Nat.blt v 225660684511 then 67 else 199)) else (if Nat.blt v 227967010597 then 97 else (if Nat.blt v 227968158751 then 6301 else 283))) else (if Nat.blt v 262677805567 then (if Nat.blt v 246710738047 then 139 else (if Nat.blt v 261407442943 then 59 else 93997)) else (if Nat.blt v 264107427967 then 23567 else (if Nat.blt v 264107428063 then 1009 else 277))))

private def factorHint100 (v : ℕ) : ℕ :=
  (if Nat.blt v 270742421503 then (if Nat.blt v 266220101821 then (if Nat.blt v 266153800063 then 13249 else 59) else (if Nat.blt v 269085765631 then 229153 else (if Nat.blt v 270727043071 then 71 else 2473))) else (if Nat.blt v 274827567103 then (if Nat.blt v 270848228863 then 274529 else (if Nat.blt v 272941366783 then 179 else 10859)) else (if Nat.blt v 274841993473 then 677 else (if Nat.blt v 274842190087 then 4507 else 347))))

private def factorHint101 (v : ℕ) : ℕ :=
  (if Nat.blt v 300056313751 then (if Nat.blt v 290569670143 then (if Nat.blt v 274877120383 then 79 else (if Nat.blt v 275683210783 then 1511 else 173)) else (if Nat.blt v 300017968951 then 13781 else (if Nat.blt v 300055789567 then 32441 else 2131))) else (if Nat.blt v 315175186663 then (if Nat.blt v 300068294167 then 5209 else (if Nat.blt v 300110833663 then 107 else 9719)) else (if Nat.blt v 317656881151 then 1283 else (if Nat.blt v 325307004817 then 719 else 2687))))

private def factorHint102 (v : ℕ) : ℕ :=
  (if Nat.blt v 335868685303 then (if Nat.blt v 327986207743 then (if Nat.blt v 325464885247 then 1993 else (if Nat.blt v 326373308167 then 89 else 515377)) else (if Nat.blt v 328025600323 then 4289 else (if Nat.blt v 333303400447 then 7963 else 140443))) else (if Nat.blt v 335946973183 then (if Nat.blt v 335929555231 then 139 else (if Nat.blt v 335946312391 then 1439 else 541)) else (if Nat.blt v 339299736703 then 587 else (if Nat.blt v 339299746783 then 103 else 71))))

private def factorHint103 (v : ℕ) : ℕ :=
  (if Nat.blt v 366414921727 then (if Nat.blt v 357624209407 then (if Nat.blt v 339301443583 then 1109 else (if Nat.blt v 339301445473 then 7703 else 103)) else (if Nat.blt v 366369931231 then 131 else (if Nat.blt v 366414659581 then 83 else 59))) else (if Nat.blt v 369364269991 then (if Nat.blt v 369299374207 then 587 else (if Nat.blt v 369320689663 then 191 else 136739)) else (if Nat.blt v 369366130687 then 487 else (if Nat.blt v 400523529151 then 59 else 73))))

private def factorHint104 (v : ℕ) : ℕ :=
  (if Nat.blt v 403677638647 then (if Nat.blt v 403675578433 then (if Nat.blt v 403675332607 then 218599 else 773) else (if Nat.blt v 403676102527 then 163 else (if Nat.blt v 403677638527 then 457 else 67))) else (if Nat.blt v 403723845247 then (if Nat.blt v 403677642727 then 1229 else (if Nat.blt v 403723838863 then 367 else 103)) else (if Nat.blt v 403723845631 then 2221 else (if Nat.blt v 429175042711 then 494341 else 2833))))

private def factorHint105 (v : ℕ) : ℕ :=
  (if Nat.blt v 443132411167 then (if Nat.blt v 443027554303 then (if Nat.blt v 432553951231 then 269597 else (if Nat.blt v 432554246143 then 2677 else 13381)) else (if Nat.blt v 443035942903 then 839 else (if Nat.blt v 443052720127 then 227 else 4229))) else (if Nat.blt v 446673183421 then (if Nat.blt v 443186937343 then 158993 else (if Nat.blt v 446621646781 then 829 else 463)) else (if Nat.blt v 446675720191 then 572879 else (if Nat.blt v 446675746303 then 199 else 239))))

private def factorHint106 (v : ℕ) : ℕ :=
  (if Nat.blt v 522908138527 then (if Nat.blt v 493397344183 then (if Nat.blt v 451428739711 then 367 else (if Nat.blt v 493394010103 then 3907 else 134219)) else (if Nat.blt v 515246435377 then 317 else (if Nat.blt v 522816504607 then 1409 else 401))) else (if Nat.blt v 528211395577 then (if Nat.blt v 522910772221 then 89 else (if Nat.blt v 525260161351 then 79 else 103)) else (if Nat.blt v 532370413621 then 113 else (if Nat.blt v 542408455867 then 23609 else 4591))))

private def factorHint107 (v : ℕ) : ℕ :=
  (if Nat.blt v 630350225803 then (if Nat.blt v 549751611391 then (if Nat.blt v 549655150591 then 181 else (if Nat.blt v 549684510853 then 18719 else 1451)) else (if Nat.blt v 595424247391 then 18583 else (if Nat.blt v 600112627711 then 97 else 15383))) else (if Nat.blt v 650650484767 then (if Nat.blt v 635314049023 then 641491 else (if Nat.blt v 635314184191 then 971 else 853)) else (if Nat.blt v 656054964031 then 1009 else (if Nat.blt v 656056254463 then 71 else 1117))))

private def factorHint108 (v : ℕ) : ℕ :=
  (if Nat.blt v 678604832767 then (if Nat.blt v 671859070417 then (if Nat.blt v 671854916167 then 13327 else (if Nat.blt v 671855673343 then 1811 else 157)) else (if Nat.blt v 671892664831 then 6317 else (if Nat.blt v 678480576511 then 709879 else 587))) else (if Nat.blt v 732736193401 then (if Nat.blt v 715161108217 then 97 else (if Nat.blt v 715468570591 then 1663 else 71)) else (if Nat.blt v 732739846081 then 257 else (if Nat.blt v 732828925951 then 109 else 53))))

private def factorHint109 (v : ℕ) : ℕ :=
  (if Nat.blt v 807352205311 then (if Nat.blt v 775815662527 then (if Nat.blt v 738594324001 then 180239 else (if Nat.blt v 738732261031 then 167 else 1543)) else (if Nat.blt v 781924204927 then 24443 else (if Nat.blt v 801145618243 then 239 else 2311))) else (if Nat.blt v 807451262977 then (if Nat.blt v 807355277023 then 2029 else (if Nat.blt v 807447498751 then 89 else 53)) else (if Nat.blt v 865108754143 then 79 else (if Nat.blt v 865108754431 then 137 else 42221))))

private def factorHint110 (v : ℕ) : ℕ :=
  (if Nat.blt v 955595592607 then (if Nat.blt v 884534135041 then (if Nat.blt v 874528659583 then 61 else (if Nat.blt v 881415421951 then 61 else 127)) else (if Nat.blt v 884689167121 then 10331 else (if Nat.blt v 902648373247 then 491 else 181))) else (if Nat.blt v 986788790083 then (if Nat.blt v 955595979487 then 137 else (if Nat.blt v 986788020223 then 2087 else 53)) else (if Nat.blt v 995206925737 then 1063 else (if Nat.blt v 1045821544447 then 2857 else 193))))

private def factorHint111 (v : ℕ) : ℕ :=
  (if Nat.blt v 1064749236223 then (if Nat.blt v 1056430874623 then (if Nat.blt v 1056429711871 then 107 else (if Nat.blt v 1056429838327 then 124447 else 53)) else (if Nat.blt v 1064740064263 then 297601 else (if Nat.blt v 1064747141911 then 2927 else 1789))) else (if Nat.blt v 1082908172287 then (if Nat.blt v 1076342434813 then 2801 else (if Nat.blt v 1076343062527 then 71 else 307)) else (if Nat.blt v 1085015588863 then 4093 else (if Nat.blt v 1090787483647 then 569 else 61))))

private def factorHint112 (v : ℕ) : ℕ :=
  (if Nat.blt v 1200225255007 then (if Nat.blt v 1099369006081 then (if Nat.blt v 1091765469181 then 163 else 131) else (if Nat.blt v 1099371118591 then 1171 else (if Nat.blt v 1099375247623 then 1423 else 61))) else (if Nat.blt v 1301701662847 then (if Nat.blt v 1292842315873 then 1061 else (if Nat.blt v 1301228285311 then 698329 else 677)) else (if Nat.blt v 1301859540991 then 12983 else (if Nat.blt v 1312102146367 then 59 else 9697))))

private def factorHint113 (v : ℕ) : ℕ :=
  (if Nat.blt v 1465648460791 then (if Nat.blt v 1357209664903 then (if Nat.blt v 1343547319423 then 89 else (if Nat.blt v 1343720751103 then 1531 else 1531)) else (if Nat.blt v 1430937138493 then 46643 else (if Nat.blt v 1465479724927 then 30689 else 5743))) else (if Nat.blt v 1477188648007 then (if Nat.blt v 1465657851871 then 275897 else (if Nat.blt v 1465659686401 then 331 else 457)) else (if Nat.blt v 1477197408781 then 257 else (if Nat.blt v 1563658001083 then 149 else 122041))))

private def factorHint114 (v : ℕ) : ℕ :=
  (if Nat.blt v 1614907702543 then (if Nat.blt v 1614710554591 then (if Nat.blt v 1612479049351 then 1531 else (if Nat.blt v 1614710546431 then 151 else 847727)) else (if Nat.blt v 1614710571007 then 109 else (if Nat.blt v 1614904623103 then 83 else 373))) else (if Nat.blt v 1730217508351 then (if Nat.blt v 1699354771327 then 61 else (if Nat.blt v 1729996400287 then 1667 else 137)) else (if Nat.blt v 1748747423473 then 71 else (if Nat.blt v 2112859676671 then 15889 else 6911))))

private def factorHint115 (v : ℕ) : ℕ :=
  (if Nat.blt v 2183530938367 then (if Nat.blt v 2169373113343 then (if Nat.blt v 2152423345987 then 523 else (if Nat.blt v 2152687661023 then 947 else 1669)) else (if Nat.blt v 2169633823471 then 109 else (if Nat.blt v 2181826703647 then 179 else 180751))) else (if Nat.blt v 2198746431487 then (if Nat.blt v 2198729132161 then 277 else (if Nat.blt v 2198740140823 then 137 else 24169)) else (if Nat.blt v 2199006478303 then 61 else (if Nat.blt v 2199023255551 then 26627 else 13367))))

private def factorHint116 (v : ℕ) : ℕ :=
  (if Nat.blt v 2687417567521 then (if Nat.blt v 2541256950277 then (if Nat.blt v 2400450510847 then 640127 else 1303) else (if Nat.blt v 2624221609957 then 151 else (if Nat.blt v 2666445865471 then 439 else 353))) else (if Nat.blt v 2838640067863 then (if Nat.blt v 2687435393281 then 67 else (if Nat.blt v 2687575752703 then 467 else 3593)) else (if Nat.blt v 2838642140161 then 1613 else (if Nat.blt v 2861874276991 then 241711 else 115067))))

private def factorHint117 (v : ℕ) : ℕ :=
  (if Nat.blt v 3229805051911 then (if Nat.blt v 2954929044127 then (if Nat.blt v 2954377296007 then 33623 else (if Nat.blt v 2954914162687 then 20509 else 59)) else (if Nat.blt v 3127696819711 then 211969 else (if Nat.blt v 3229421141887 then 53419 else 1447))) else (if Nat.blt v 3572973174271 then (if Nat.blt v 3544220432383 then 50549 else (if Nat.blt v 3545488736287 then 79 else 97)) else (if Nat.blt v 3573385467391 then 241 else (if Nat.blt v 3573405973471 then 3469 else 2557))))

private def factorHint118 (v : ℕ) : ℕ :=
  (if Nat.blt v 4398012882943 then (if Nat.blt v 4367092441087 then (if Nat.blt v 4228991927263 then 5197 else (if Nat.blt v 4305370701823 then 587 else 42323)) else (if Nat.blt v 4397476024327 then 79 else (if Nat.blt v 4397509640191 then 151 else 503))) else (if Nat.blt v 4649114722303 then (if Nat.blt v 4398012891133 then 2297 else (if Nat.blt v 4410931372543 then 4421 else 449)) else (if Nat.blt v 4763357497573 then 206251 else (if Nat.blt v 5204913141247 then 137 else 4583))))

private def factorHint119 (v : ℕ) : ℕ :=
  (if Nat.blt v 5428823127583 then (if Nat.blt v 5248439712127 then (if Nat.blt v 5240598250567 then 97 else (if Nat.blt v 5247809300863 then 2134073 else 1879)) else (if Nat.blt v 5374839008977 then 1985779 else (if Nat.blt v 5428795787263 then 311677 else 97))) else (if Nat.blt v 6458842185727 then (if Nat.blt v 5908046157823 then 1193 else (if Nat.blt v 5908789987327 then 1657 else 113)) else (if Nat.blt v 6458842216447 then 59 else (if Nat.blt v 6797419085311 then 40771 else 137))))

private def factorHint120 (v : ℕ) : ℕ :=
  (if Nat.blt v 8458043050573 then (if Nat.blt v 7145953099783 then (if Nat.blt v 7145912270821 then 2308181 else 215447) else (if Nat.blt v 7221186809887 then 2152343 else (if Nat.blt v 7222859792383 then 173 else 131))) else (if Nat.blt v 8519067613183 then (if Nat.blt v 8516905355263 then 97 else (if Nat.blt v 8517985501183 then 847129 else 103)) else (if Nat.blt v 8796093022207 then 42293 else (if Nat.blt v 9601802043391 then 431 else 277))))

private def factorHint121 (v : ℕ) : ℕ :=
  (if Nat.blt v 13841740070911 then (if Nat.blt v 11725277487103 then (if Nat.blt v 10857677324287 then 5839 else (if Nat.blt v 11725269106687 then 1001401 else 53)) else (if Nat.blt v 12899832394783 then 61 else (if Nat.blt v 12919244849143 then 13697 else 173))) else (if Nat.blt v 17589832533073 then (if Nat.blt v 14293623898111 then 661 else (if Nat.blt v 17035955285983 then 7927 else 751)) else (if Nat.blt v 17590038560767 then 958289 else (if Nat.blt v 17592152489983 then 587 else 67))))

private def factorHint122 (v : ℕ) : ℕ :=
  (if Nat.blt v 23635159949311 then (if Nat.blt v 21715354638463 then (if Nat.blt v 21499398324223 then 16381 else (if Nat.blt v 21500605988863 then 2333 else 2029)) else (if Nat.blt v 22887949402111 then 446279 else (if Nat.blt v 23450537689087 then 137 else 59))) else (if Nat.blt v 28587083739007 then (if Nat.blt v 25799664789631 then 67 else (if Nat.blt v 25799868535057 then 103651 else 83)) else (if Nat.blt v 28884545081341 then 2003 else (if Nat.blt v 31846461224701 then 61 else 167))))

private def factorHint123 (v : ℕ) : ℕ :=
  (if Nat.blt v 41639337623551 then (if Nat.blt v 35179842253183 then (if Nat.blt v 34071715039447 then 71 else (if Nat.blt v 34071910572031 then 113 else 953)) else (if Nat.blt v 35180077105153 then 349 else (if Nat.blt v 38107151833087 then 13691 else 221581))) else (if Nat.blt v 51670737731551 then (if Nat.blt v 41644589809663 then 3967 else (if Nat.blt v 43001212043263 then 281 else 109)) else (if Nat.blt v 55359884809213 then 59 else (if Nat.blt v 55366960283647 then 61 else 137))))

private def factorHint124 (v : ℕ) : ℕ :=
  (if Nat.blt v 110719769618431 then (if Nat.blt v 63154793287681 then (if Nat.blt v 57174604120063 then 5387 else (if Nat.blt v 57769090162687 then 21841 else 20981)) else (if Nat.blt v 70368188432383 then 8117 else (if Nat.blt v 86861170041343 then 73523 else 1039))) else (if Nat.blt v 135328688809183 then (if Nat.blt v 114349209235453 then 3083 else (if Nat.blt v 114349209288703 then 8652781 else 3326593)) else (if Nat.blt v 136287902173207 then 491 else (if Nat.blt v 140719503179263 then 2083 else 3623821))))

private def factorHint125 (v : ℕ) : ℕ :=
  (if Nat.blt v 228698418470911 then (if Nat.blt v 206707917584383 then (if Nat.blt v 167950183037311 then 2351 else (if Nat.blt v 171974276334103 then 293 else 83)) else (if Nat.blt v 221467841134591 then 389927 else (if Nat.blt v 228696669913087 then 683 else 283))) else (if Nat.blt v 281439006359551 then (if Nat.blt v 254771689796983 then 479 else (if Nat.blt v 272575284575743 then 14207 else 2333)) else (if Nat.blt v 330967632863743 then 5779 else (if Nat.blt v 413415835172863 then 7603 else 7052429))))

private def factorHint126 (v : ℕ) : ℕ :=
  (if Nat.blt v 726692393009311 then (if Nat.blt v 562949953421311 then (if Nat.blt v 505238346301453 then 73 else (if Nat.blt v 562944575283217 then 1741 else 251677)) else (if Nat.blt v 666233544906751 then 127 else (if Nat.blt v 687983712337951 then 1401167 else 179))) else (if Nat.blt v 914791929479167 then (if Nat.blt v 885758156947423 then 101 else (if Nat.blt v 885871364538367 then 153059 else 72089)) else (if Nat.blt v 1117975664918527 then 479 else (if Nat.blt v 1125756025438207 then 18539 else 2617067))))

private def factorHint127 (v : ℕ) : ℕ :=
  (if Nat.blt v 3307326681350143 then (if Nat.blt v 2235947065098343 then (if Nat.blt v 1829573359296511 then 61 else (if Nat.blt v 1829587348619263 then 571 else 67)) else (if Nat.blt v 2251512049827973 then 739 else (if Nat.blt v 2251795517669377 then 67 else 269))) else (if Nat.blt v 5503880196521983 then (if Nat.blt v 4041906770411647 then 449117 else (if Nat.blt v 4361204553211903 then 1393097 else 8191)) else (if Nat.blt v 7318293437186047 then 12097 else (if Nat.blt v 9007130384269183 then 61 else 25793))))

private def factorHint (v : ℕ) : ℕ :=
  (if Nat.blt v 10249627543 then (if Nat.blt v 381880801 then (if Nat.blt v 26863303 then (if Nat.blt v 2014981 then (if Nat.blt v 353281 then (if Nat.blt v 79501 then (if Nat.blt v 26623 then factorHint0 v else factorHint1 v) else (if Nat.blt v 170623 then factorHint2 v else factorHint3 v)) else (if Nat.blt v 999391 then (if Nat.blt v 641023 then factorHint4 v else factorHint5 v) else (if Nat.blt v 1413127 then factorHint6 v else factorHint7 v))) else (if Nat.blt v 7990783 then (if Nat.blt v 4160773 then (if Nat.blt v 2498911 then factorHint8 v else factorHint9 v) else (if Nat.blt v 5652607 then factorHint10 v else factorHint11 v)) else (if Nat.blt v 14464873 then (if Nat.blt v 10485247 then factorHint12 v else factorHint13 v) else (if Nat.blt v 20344381 then factorHint14 v else factorHint15 v)))) else (if Nat.blt v 111292513 then (if Nat.blt v 54090061 then (if Nat.blt v 36336007 then (if Nat.blt v 30718903 then factorHint16 v else factorHint17 v) else (if Nat.blt v 48936211 then factorHint18 v else factorHint19 v)) else (if Nat.blt v 80084887 then (if Nat.blt v 66636511 then factorHint20 v else factorHint21 v) else (if Nat.blt v 98417047 then factorHint22 v else factorHint23 v))) else (if Nat.blt v 216360247 then (if Nat.blt v 167542783 then (if Nat.blt v 134216671 then factorHint24 v else factorHint25 v) else (if Nat.blt v 190963711 then factorHint26 v else factorHint27 v)) else (if Nat.blt v 290682751 then (if Nat.blt v 256574431 then factorHint28 v else factorHint29 v) else (if Nat.blt v 326492461 then factorHint30 v else factorHint31 v))))) else (if Nat.blt v 2325874951 then (if Nat.blt v 1039793023 then (if Nat.blt v 662699767 then (if Nat.blt v 513042223 then (if Nat.blt v 429812863 then factorHint32 v else factorHint33 v) else (if Nat.blt v 586045951 then factorHint34 v else factorHint35 v)) else (if Nat.blt v 829791223 then (if Nat.blt v 763695103 then factorHint36 v else factorHint37 v) else (if Nat.blt v 872307487 then factorHint38 v else factorHint39 v))) else (if Nat.blt v 1515242587 then (if Nat.blt v 1270739671 then (if Nat.blt v 1073733631 then factorHint40 v else factorHint41 v) else (if Nat.blt v 1312067143 then factorHint42 v else factorHint43 v)) else (if Nat.blt v 1762974097 then (if Nat.blt v 1662078973 then factorHint44 v else factorHint45 v) else (if Nat.blt v 2079586303 then factorHint46 v else factorHint47 v)))) else (if Nat.blt v 5082958687 then (if Nat.blt v 3443028991 then (if Nat.blt v 2842266631 then (if Nat.blt v 2562403903 then factorHint48 v else factorHint49 v) else (if Nat.blt v 3131916631 then factorHint50 v else factorHint51 v)) else (if Nat.blt v 4129903933 then (if Nat.blt v 3525970207 then factorHint52 v else factorHint53 v) else (if Nat.blt v 4294443007 then factorHint54 v else factorHint55 v))) else (if Nat.blt v 6979301887 then (if Nat.blt v 5771350951 then (if Nat.blt v 5207901151 then factorHint56 v else factorHint57 v) else (if Nat.blt v 6757837111 then factorHint58 v else factorHint59 v)) else (if Nat.blt v 8521265023 then (if Nat.blt v 8169979903 then factorHint60 v else factorHint61 v) else (if Nat.blt v 9303493861 then factorHint62 v else factorHint63 v)))))) else (if Nat.blt v 165720555751 then (if Nat.blt v 37506940927 then (if Nat.blt v 17667039253 then (if Nat.blt v 13842862303 then (if Nat.blt v 12220104703 then (if Nat.blt v 10722707497 then factorHint64 v else factorHint65 v) else (if Nat.blt v 13331654143 then factorHint66 v else factorHint67 v)) else (if Nat.blt v 16420765183 then (if Nat.blt v 14103781777 then factorHint68 v else factorHint69 v) else (if Nat.blt v 17043473143 then factorHint70 v else factorHint71 v))) else (if Nat.blt v 26815290583 then (if Nat.blt v 20996625751 then (if Nat.blt v 20335413247 then factorHint72 v else factorHint73 v) else (if Nat.blt v 24244245127 then factorHint74 v else factorHint75 v)) else (if Nat.blt v 30837125443 then (if Nat.blt v 27699183583 then factorHint76 v else factorHint77 v) else (if Nat.blt v 33856028671 then factorHint78 v else factorHint79 v)))) else (if Nat.blt v 75004492237 then (if Nat.blt v 53104836607 then (if Nat.blt v 44702982151 then (if Nat.blt v 40683175681 then factorHint80 v else factorHint81 v) else (if Nat.blt v 48886644607 then factorHint82 v else factorHint83 v)) else (if Nat.blt v 59724748717 then (if Nat.blt v 55381484383 then factorHint84 v else factorHint85 v) else (if Nat.blt v 67681802623 then factorHint86 v else factorHint87 v))) else (if Nat.blt v 110586702871 then (if Nat.blt v 89422312981 then (if Nat.blt v 82006384147 then factorHint88 v else factorHint89 v) else (if Nat.blt v 100913250271 then factorHint90 v else factorHint91 v)) else (if Nat.blt v 135424114687 then (if Nat.blt v 112857184927 then factorHint92 v else factorHint93 v) else (if Nat.blt v 137437642753 then factorHint94 v else factorHint95 v))))) else (if Nat.blt v 1090913337343 then (if Nat.blt v 403049120017 then (if Nat.blt v 264107460607 then (if Nat.blt v 201838628863 then (if Nat.blt v 169651208191 then factorHint96 v else factorHint97 v) else (if Nat.blt v 223336535551 then factorHint98 v else factorHint99 v)) else (if Nat.blt v 325366431751 then (if Nat.blt v 274875736063 then factorHint100 v else factorHint101 v) else (if Nat.blt v 339299822023 then factorHint102 v else factorHint103 v))) else (if Nat.blt v 666611222527 then (if Nat.blt v 446676598783 then (if Nat.blt v 432499100071 then factorHint104 v else factorHint105 v) else (if Nat.blt v 545391140863 then factorHint106 v else factorHint107 v)) else (if Nat.blt v 874373295511 then (if Nat.blt v 733401322711 then factorHint108 v else factorHint109 v) else (if Nat.blt v 1056295879021 then factorHint110 v else factorHint111 v)))) else (if Nat.blt v 6920856834943 then (if Nat.blt v 2400444883777 then (if Nat.blt v 1591002910663 then (if Nat.blt v 1326071298301 then factorHint112 v else factorHint113 v) else (if Nat.blt v 2129766907903 then factorHint114 v else factorHint115 v)) else (if Nat.blt v 4169252677021 then (if Nat.blt v 2933586609823 then factorHint116 v else factorHint117 v) else (if Nat.blt v 5204942539777 then factorHint118 v else factorHint119 v))) else (if Nat.blt v 57174495592447 then (if Nat.blt v 20819798278303 then (if Nat.blt v 10165027801111 then factorHint120 v else factorHint121 v) else (if Nat.blt v 34067816382463 then factorHint122 v else factorHint123 v)) else (if Nat.blt v 466794636316663 then (if Nat.blt v 140737488355327 then factorHint124 v else factorHint125 v) else (if Nat.blt v 1829353541337061 then factorHint126 v else factorHint127 v)))))))

/-- A hint only certifies compositeness when remaindering verifies a proper divisor. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (let q := factorHint v; Nat.blt 1 q && Nat.blt q v && v % q == 0)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 547 && c != 17 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 547 && y != 17 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 8).filter (fun j => (3 ^ j * S) % 3 ^ 8 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 2187 * Pi) (2188 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 8 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 8 == 0 then 1 else
  if (3 ^ 3 * S) % 3 ^ 8 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 8 == 0 then 3 else
  if (3 ^ 5 * S) % 3 ^ 8 == 0 then 4 else if (3 ^ 6 * S) % 3 ^ 8 == 0 then 5 else
  if (3 ^ 7 * S) % 3 ^ 8 == 0 then 6 else 7

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc17 : ∀ p ∈ P, ¬ 17 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := by
  have proper {q : ℕ} (lo : 1 < q) (hi : q < p) (h : p % q = 0) : False := by
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  constructor
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    exact proper (hsm q hq) hc.2 hc.1
  · by_contra h
    rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
    exact proper h.1.1 h.1.2 h.2

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h547 : c ≠ 547) (h17 : c ≠ 17)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h547, h17⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 547 && c != 17 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 547 && c != 17 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 8 ∣ 3 ^ a * s) : 3 ^ 8 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc547 p hp (e ▸ hcp)) (fun e => C.hc17 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 2188 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 2187 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 64 + 1) * 2188 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 64 * 2187 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc547 q hqP (e ▸ (hg q).1)) (fun e => C.hc17 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by omega : 8 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
def search (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
      | some (y, r) =>
        search holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y) &&
          search holes f X (y :: Y) N O S Pi r

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
          (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun _v hv _ => hv) (fun _v hv => hv) h

/-! The exponent sieve below applies for every exponent of the repeated prime 3.
A prime factor of the odd multiplier supplies a divisor of the binary source.
An ordinary prime can enter that source and the successors at most once in total.
A square or two successor paths ending at the same ordinary prime yields a contradiction.
The modular powering and Lucas certificate criterion are adapted from @Pixelstorm44 in reduction 55485. -/

private def residue (a M : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e%M
  | fuel+1, e =>
    if e=0 then 1%M else
      let v := residue a M fuel (e/2)
      (v*v*a^(e%2))%M

private theorem residue_spec (a M fuel e : ℕ) : residue a M fuel e = a^e%M := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [residue]
    split
    next he => simp [he]
    next he =>
      rw [ih]
      have eqn : a^e=(a^(e/2)*a^(e/2))*a^(e%2) := by
        rw [← pow_add,← pow_add]
        congr 1
        omega
      rw [eqn]
      exact ((Nat.mod_modEq _ M).mul (Nat.mod_modEq _ M)).mul_right _


private theorem primeCert (p g : ℕ) (L : List (ℕ × ℕ))
    (hp : ∀ a ∈ L, Nat.Prime a.1) (hl : p-1 = (L.map (fun a => a.1^a.2)).prod)
    (h1 : residue g p 256 (p-1)=1)
    (ht : L.all (fun a => decide (residue g p 256 ((p-1)/a.1) ≠ 1%p)) = true) :
    Nat.Prime p := by
  refine lucas_primality p (g : ZMod p) ?_ (fun q hq hd => ?_)
  · rw [residue_spec] at h1
    have H := congrArg (fun t : ℕ => (t : ZMod p)) h1
    simpa only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_one] using H
  · rw [hl] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have eqn : q = a.1 := (Nat.prime_dvd_prime_iff_eq hq (hp a ha)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    have ht' := List.all_eq_true.mp ht a ha
    simp only [decide_eq_true_eq,residue_spec] at ht'
    intro he
    apply ht'
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simpa using he

private structure PrattRow where
  p : ℕ
  a : ℕ
  factors : List (ℕ × ℕ)

private def prattOK (listed : List ℕ) (c : PrattRow) : Bool :=
  if c.p=2 then true else
    decide (c.p-1 = (c.factors.map (fun z => z.1^z.2)).prod ∧ residue c.a c.p 256 (c.p-1) = 1) &&
    c.factors.all (fun z => decide (z.1 < c.p ∧ z.1 ∈ listed ∧
      residue c.a c.p 256 ((c.p-1)/z.1) ≠ 1%c.p))

private theorem table_sound (listed : List ℕ) (table : List PrattRow)
    (keys : table.map PrattRow.p = listed) (ok : table.all (prattOK listed) = true) :
    ∀ n ∈ listed, Nat.Prime n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro mem
    rw [← keys] at mem
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    have hrow := List.all_eq_true.mp ok c hc
    by_cases two : c.p=2
    · rw [two]; exact Nat.prime_two
    rw [prattOK,if_neg two] at hrow
    obtain ⟨nums,ds⟩ := Bool.and_eq_true_iff.mp hrow
    obtain ⟨hprod,hpow⟩ := of_decide_eq_true nums
    have each (z : ℕ × ℕ) (hz : z ∈ c.factors) :=
      of_decide_eq_true (List.all_eq_true.mp ds z hz)
    apply primeCert c.p c.a c.factors (fun z hz => ih z.1 (each z hz).1 (each z hz).2.1) hprod hpow
    apply List.all_eq_true.mpr
    intro z hz
    exact decide_eq_true (each z hz).2.2


private theorem appendChecks {α : Type} {f : α → Bool} {xs ys : List α}
    (left : xs.all f = true) (right : ys.all f = true) : (xs ++ ys).all f = true := by
  simp [left, right]

private def listed : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 109, 151, 179, 193, 197, 239, 241, 257, 269, 277, 293, 313, 353, 359, 367, 379, 397, 431, 433, 457, 521, 577, 641, 673, 683, 967, 1091, 1217, 1283, 1451, 1459, 1721, 1889, 1913, 2113, 2203, 2273, 2347, 3511, 3719, 4057, 4993, 5801, 6679, 8707, 9391, 9973, 11329, 16453, 16943, 19973, 26717, 28751, 30841, 38737, 59393, 61681, 75041, 86201, 148961, 252169, 266837, 271919, 290657, 504337, 517207, 858001, 1016581, 1416167, 1438057, 2175353, 4350707, 15790321, 48795889, 97591777, 160214521, 423161329, 599053729, 846322657, 1198107457, 1692645313, 2931542417, 3855260977, 8562191377, 11855874553, 37831175201, 487824887233, 19602880710043505617, 291280009243618888211558641, 20988936657440586486151264256610222593863921]

private def primeRows0 : List PrattRow :=
  [⟨2, 0, []⟩,
   ⟨3, 2, [(2, 1)]⟩,
   ⟨5, 2, [(2, 2)]⟩,
   ⟨7, 3, [(2, 1), (3, 1)]⟩,
   ⟨11, 2, [(2, 1), (5, 1)]⟩,
   ⟨13, 2, [(2, 2), (3, 1)]⟩,
   ⟨17, 3, [(2, 4)]⟩,
   ⟨19, 2, [(2, 1), (3, 2)]⟩,
   ⟨23, 5, [(2, 1), (11, 1)]⟩,
   ⟨29, 2, [(2, 2), (7, 1)]⟩,
   ⟨31, 3, [(2, 1), (3, 1), (5, 1)]⟩,
   ⟨37, 2, [(2, 2), (3, 2)]⟩,
   ⟨41, 6, [(2, 3), (5, 1)]⟩,
   ⟨43, 3, [(2, 1), (3, 1), (7, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows0_ok : primeRows0.all (prattOK listed) = true := by decide +kernel

private def primeRows1 : List PrattRow :=
  [⟨47, 5, [(2, 1), (23, 1)]⟩,
   ⟨53, 2, [(2, 2), (13, 1)]⟩,
   ⟨59, 2, [(2, 1), (29, 1)]⟩,
   ⟨61, 2, [(2, 2), (3, 1), (5, 1)]⟩,
   ⟨67, 2, [(2, 1), (3, 1), (11, 1)]⟩,
   ⟨71, 7, [(2, 1), (5, 1), (7, 1)]⟩,
   ⟨73, 5, [(2, 3), (3, 2)]⟩,
   ⟨79, 3, [(2, 1), (3, 1), (13, 1)]⟩,
   ⟨83, 2, [(2, 1), (41, 1)]⟩,
   ⟨89, 3, [(2, 3), (11, 1)]⟩,
   ⟨97, 5, [(2, 5), (3, 1)]⟩,
   ⟨109, 6, [(2, 2), (3, 3)]⟩,
   ⟨151, 6, [(2, 1), (3, 1), (5, 2)]⟩,
   ⟨179, 2, [(2, 1), (89, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows1_ok : primeRows1.all (prattOK listed) = true := by decide +kernel

private def primeRows2 : List PrattRow :=
  [⟨193, 5, [(2, 6), (3, 1)]⟩,
   ⟨197, 2, [(2, 2), (7, 2)]⟩,
   ⟨239, 7, [(2, 1), (7, 1), (17, 1)]⟩,
   ⟨241, 7, [(2, 4), (3, 1), (5, 1)]⟩,
   ⟨257, 3, [(2, 8)]⟩,
   ⟨269, 2, [(2, 2), (67, 1)]⟩,
   ⟨277, 5, [(2, 2), (3, 1), (23, 1)]⟩,
   ⟨293, 2, [(2, 2), (73, 1)]⟩,
   ⟨313, 10, [(2, 3), (3, 1), (13, 1)]⟩,
   ⟨353, 3, [(2, 5), (11, 1)]⟩,
   ⟨359, 7, [(2, 1), (179, 1)]⟩,
   ⟨367, 6, [(2, 1), (3, 1), (61, 1)]⟩,
   ⟨379, 2, [(2, 1), (3, 3), (7, 1)]⟩,
   ⟨397, 5, [(2, 2), (3, 2), (11, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows2_ok : primeRows2.all (prattOK listed) = true := by decide +kernel

private def primeRows3 : List PrattRow :=
  [⟨431, 7, [(2, 1), (5, 1), (43, 1)]⟩,
   ⟨433, 5, [(2, 4), (3, 3)]⟩,
   ⟨457, 13, [(2, 3), (3, 1), (19, 1)]⟩,
   ⟨521, 3, [(2, 3), (5, 1), (13, 1)]⟩,
   ⟨577, 5, [(2, 6), (3, 2)]⟩,
   ⟨641, 3, [(2, 7), (5, 1)]⟩,
   ⟨673, 5, [(2, 5), (3, 1), (7, 1)]⟩,
   ⟨683, 5, [(2, 1), (11, 1), (31, 1)]⟩,
   ⟨967, 5, [(2, 1), (3, 1), (7, 1), (23, 1)]⟩,
   ⟨1091, 2, [(2, 1), (5, 1), (109, 1)]⟩,
   ⟨1217, 3, [(2, 6), (19, 1)]⟩,
   ⟨1283, 2, [(2, 1), (641, 1)]⟩,
   ⟨1451, 2, [(2, 1), (5, 2), (29, 1)]⟩,
   ⟨1459, 3, [(2, 1), (3, 6)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows3_ok : primeRows3.all (prattOK listed) = true := by decide +kernel

private def primeRows4 : List PrattRow :=
  [⟨1721, 3, [(2, 3), (5, 1), (43, 1)]⟩,
   ⟨1889, 3, [(2, 5), (59, 1)]⟩,
   ⟨1913, 3, [(2, 3), (239, 1)]⟩,
   ⟨2113, 5, [(2, 6), (3, 1), (11, 1)]⟩,
   ⟨2203, 5, [(2, 1), (3, 1), (367, 1)]⟩,
   ⟨2273, 3, [(2, 5), (71, 1)]⟩,
   ⟨2347, 3, [(2, 1), (3, 1), (17, 1), (23, 1)]⟩,
   ⟨3511, 7, [(2, 1), (3, 3), (5, 1), (13, 1)]⟩,
   ⟨3719, 7, [(2, 1), (11, 1), (13, 2)]⟩,
   ⟨4057, 5, [(2, 3), (3, 1), (13, 2)]⟩,
   ⟨4993, 5, [(2, 7), (3, 1), (13, 1)]⟩,
   ⟨5801, 3, [(2, 3), (5, 2), (29, 1)]⟩,
   ⟨6679, 7, [(2, 1), (3, 2), (7, 1), (53, 1)]⟩,
   ⟨8707, 5, [(2, 1), (3, 1), (1451, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows4_ok : primeRows4.all (prattOK listed) = true := by decide +kernel

private def primeRows5 : List PrattRow :=
  [⟨9391, 3, [(2, 1), (3, 1), (5, 1), (313, 1)]⟩,
   ⟨9973, 11, [(2, 2), (3, 2), (277, 1)]⟩,
   ⟨11329, 7, [(2, 6), (3, 1), (59, 1)]⟩,
   ⟨16453, 2, [(2, 2), (3, 2), (457, 1)]⟩,
   ⟨16943, 5, [(2, 1), (43, 1), (197, 1)]⟩,
   ⟨19973, 2, [(2, 2), (4993, 1)]⟩,
   ⟨26717, 2, [(2, 2), (6679, 1)]⟩,
   ⟨28751, 14, [(2, 1), (5, 4), (23, 1)]⟩,
   ⟨30841, 7, [(2, 3), (3, 1), (5, 1), (257, 1)]⟩,
   ⟨38737, 5, [(2, 4), (3, 2), (269, 1)]⟩,
   ⟨59393, 5, [(2, 11), (29, 1)]⟩,
   ⟨61681, 29, [(2, 4), (3, 1), (5, 1), (257, 1)]⟩,
   ⟨75041, 3, [(2, 5), (5, 1), (7, 1), (67, 1)]⟩,
   ⟨86201, 3, [(2, 3), (5, 2), (431, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows5_ok : primeRows5.all (prattOK listed) = true := by decide +kernel

private def primeRows6 : List PrattRow :=
  [⟨148961, 3, [(2, 5), (5, 1), (7, 2), (19, 1)]⟩,
   ⟨252169, 23, [(2, 3), (3, 1), (7, 1), (19, 1), (79, 1)]⟩,
   ⟨266837, 2, [(2, 2), (19, 1), (3511, 1)]⟩,
   ⟨271919, 7, [(2, 1), (79, 1), (1721, 1)]⟩,
   ⟨290657, 3, [(2, 5), (31, 1), (293, 1)]⟩,
   ⟨504337, 5, [(2, 4), (3, 1), (7, 1), (19, 1), (79, 1)]⟩,
   ⟨517207, 3, [(2, 1), (3, 1), (86201, 1)]⟩,
   ⟨858001, 17, [(2, 4), (3, 1), (5, 3), (11, 1), (13, 1)]⟩,
   ⟨1016581, 2, [(2, 2), (3, 1), (5, 1), (16943, 1)]⟩,
   ⟨1416167, 5, [(2, 1), (71, 1), (9973, 1)]⟩,
   ⟨1438057, 5, [(2, 3), (3, 2), (19973, 1)]⟩,
   ⟨2175353, 3, [(2, 3), (271919, 1)]⟩,
   ⟨4350707, 2, [(2, 1), (2175353, 1)]⟩,
   ⟨15790321, 19, [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (241, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows6_ok : primeRows6.all (prattOK listed) = true := by decide +kernel

private def primeRows7 : List PrattRow :=
  [⟨48795889, 17, [(2, 4), (3, 1), (1016581, 1)]⟩,
   ⟨97591777, 7, [(2, 5), (3, 1), (1016581, 1)]⟩,
   ⟨160214521, 7, [(2, 3), (3, 1), (5, 1), (359, 1), (3719, 1)]⟩,
   ⟨423161329, 11, [(2, 4), (3, 1), (41, 1), (53, 1), (4057, 1)]⟩,
   ⟨599053729, 11, [(2, 5), (3, 1), (7, 1), (13, 1), (47, 1), (1459, 1)]⟩,
   ⟨846322657, 5, [(2, 5), (3, 1), (41, 1), (53, 1), (4057, 1)]⟩,
   ⟨1198107457, 5, [(2, 6), (3, 1), (7, 1), (13, 1), (47, 1), (1459, 1)]⟩,
   ⟨1692645313, 11, [(2, 6), (3, 1), (41, 1), (53, 1), (4057, 1)]⟩,
   ⟨2931542417, 3, [(2, 4), (11, 1), (1913, 1), (8707, 1)]⟩,
   ⟨3855260977, 5, [(2, 4), (3, 1), (7, 1), (43, 1), (266837, 1)]⟩,
   ⟨8562191377, 5, [(2, 4), (3, 1), (41, 1), (4350707, 1)]⟩,
   ⟨11855874553, 5, [(2, 3), (3, 1), (41, 1), (1283, 1), (9391, 1)]⟩,
   ⟨37831175201, 3, [(2, 5), (5, 2), (7, 2), (13, 1), (61, 1), (1217, 1)]⟩,
   ⟨487824887233, 5, [(2, 6), (3, 5), (1091, 1), (28751, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows7_ok : primeRows7.all (prattOK listed) = true := by decide +kernel

private def primeRows8 : List PrattRow :=
  [⟨19602880710043505617, 11, [(2, 4), (3, 3), (7, 1), (73, 1), (2347, 1), (26717, 1), (1416167, 1)]⟩,
   ⟨291280009243618888211558641, 17, [(2, 4), (3, 1), (5, 1), (23, 1), (89, 1), (353, 1), (397, 1), (683, 1), (2113, 1), (2931542417, 1)]⟩,
   ⟨20988936657440586486151264256610222593863921, 17, [(2, 4), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (97, 1), (109, 1), (241, 1), (257, 1), (433, 1), (577, 1), (673, 1), (38737, 1), (487824887233, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows8_ok : primeRows8.all (prattOK listed) = true := by decide +kernel

private def table : List PrattRow := primeRows0 ++ primeRows1 ++ primeRows2 ++ primeRows3 ++ primeRows4 ++ primeRows5 ++ primeRows6 ++ primeRows7 ++ primeRows8

private theorem checkedPrime {p : ℕ} (h : p ∈ listed) : p.Prime := by
  apply table_sound listed table _ _ p h
  · decide +kernel
  · simp only [table, List.all_append, primeRows0_ok, primeRows1_ok, primeRows2_ok, primeRows3_ok, primeRows4_ok, primeRows5_ok, primeRows6_ok, primeRows7_ok, primeRows8_ok, Bool.and_self]

private theorem liftSource {m p : ℕ} (ha : m % 8 = 4) (hd : p ∣ m / 4) :
    16 ^ p + 1 ∣ 2 ^ m + 1 := by
  have decomp : m = 4 * (m / 4) := by omega
  have odd : Odd (m / 4) := Nat.odd_iff.mpr (by omega)
  obtain ⟨k, hk⟩ := hd
  rw [hk] at odd
  have ok : Odd k := (Nat.odd_mul.mp odd).2
  have dvd := Odd.nat_add_dvd_pow_add_pow (16 ^ p) 1 (n := k) ok
  rw [one_pow] at dvd
  have hm : m = 4 * (p * k) := decomp.trans (congrArg (4 * ·) hk)
  rw [hm, pow_mul, pow_mul]
  exact dvd

private structure SourceRules (P : Finset ℕ) (m : ℕ) : Prop where
  seed : ∀ q : ℕ, q.Prime → 3 < q → q ∣ 2 ^ m + 1 → q ∈ P
  next : ∀ q : ℕ, q.Prime → 3 < q → ∀ r ∈ P, q ∣ r + 1 → q ∈ P
  unique : ∀ q : ℕ, q.Prime → 3 < q → ∀ r ∈ P, ∀ s ∈ P, q ∣ r + 1 → q ∣ s + 1 → r = s
  separate : ∀ q : ℕ, q.Prime → 3 < q → q ∣ 2 ^ m + 1 → ∀ r ∈ P, ¬ q ∣ r + 1
  sourceSq : ∀ q : ℕ, q.Prime → 3 < q → ¬ q * q ∣ 2 ^ m + 1
  succSq : ∀ q : ℕ, q.Prime → 3 < q → ∀ r ∈ P, ¬ q * q ∣ r + 1

private theorem sourceRulesOfBalance {m K' e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    SourceRules P m := by
  obtain ⟨s1, s2, s3, s4, s5, s6, _, _⟩ := facts hP (prime_dvd_prime_pow (z := 3) (e := e) (by norm_num)) E
  have n2 {q : ℕ} (hq : 3 < q) : q ≠ 2 := by omega
  have n3 {q : ℕ} (hq : 3 < q) : q ∉ ({3} : Finset ℕ) := by simpa using (show q ≠ 3 by omega)
  exact ⟨fun q hq h => s2 q hq (n2 h) (n3 h), fun q hq h => s1 q hq (n2 h) (n3 h),
    fun q hq h => s3 q hq (n2 h) (n3 h), fun q hq h => s4 q hq (n2 h) (n3 h),
    fun q hq h => s5 q hq (n2 h) (n3 h), fun q hq h => s6 q hq (n2 h) (n3 h)⟩

private theorem rejectFactor3 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 3 + 1 ∣ 2 ^ m + 1) : False := by
  have h241 := S.seed 241 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 241 ∣ 16 ^ 3 + 1).trans D)
  exact S.succSq 11 (checkedPrime (by decide)) (by decide) 241 h241 (by decide +kernel)

private theorem rejectFactor5 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 5 + 1 ∣ 2 ^ m + 1) : False := by
  have h61681 := S.seed 61681 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 61681 ∣ 16 ^ 5 + 1).trans D)
  have h30841 := S.next 30841 (checkedPrime (by decide)) (by decide) 61681 h61681 (by decide +kernel)
  have h2203 := S.next 2203 (checkedPrime (by decide)) (by decide) 30841 h30841 (by decide +kernel)
  have h29 := S.next 29 (checkedPrime (by decide)) (by decide) 2203 h2203 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 2203 h2203 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 29 h29 19 h19 (by decide +kernel) (by decide +kernel)
  exact (by decide : (29 : ℕ) ≠ 19) eqn

private theorem rejectFactor7 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 7 + 1 ∣ 2 ^ m + 1) : False := by
  have h15790321 := S.seed 15790321 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 15790321 ∣ 16 ^ 7 + 1).trans D)
  have h5801 := S.next 5801 (checkedPrime (by decide)) (by decide) 15790321 h15790321 (by decide +kernel)
  have h967 := S.next 967 (checkedPrime (by decide)) (by decide) 5801 h5801 (by decide +kernel)
  exact S.succSq 11 (checkedPrime (by decide)) (by decide) 967 h967 (by decide +kernel)

private theorem rejectFactor11 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 11 + 1 ∣ 2 ^ m + 1) : False := by
  have h2931542417 := S.seed 2931542417 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 2931542417 ∣ 16 ^ 11 + 1).trans D)
  have h367 := S.next 367 (checkedPrime (by decide)) (by decide) 2931542417 h2931542417 (by decide +kernel)
  have eqn := S.unique 23 (checkedPrime (by decide)) (by decide) 367 h367 2931542417 h2931542417 (by decide +kernel) (by decide +kernel)
  exact (by decide : (367 : ℕ) ≠ 2931542417) eqn

private theorem rejectFactor13 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 13 + 1 ∣ 2 ^ m + 1) : False := by
  have h858001 := S.seed 858001 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 858001 ∣ 16 ^ 13 + 1).trans D)
  have h67 := S.next 67 (checkedPrime (by decide)) (by decide) 858001 h858001 (by decide +kernel)
  exact S.separate 17 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 17 ∣ 16 ^ 13 + 1).trans D) 67 h67 (by decide +kernel)

private theorem rejectFactor17 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 17 + 1 ∣ 2 ^ m + 1) : False := by
  exact S.sourceSq 17 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 17 * 17 ∣ 16 ^ 17 + 1).trans D)

private theorem rejectFactor19 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 19 + 1 ∣ 2 ^ m + 1) : False := by
  have h148961 := S.seed 148961 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 148961 ∣ 16 ^ 19 + 1).trans D)
  have h37 := S.next 37 (checkedPrime (by decide)) (by decide) 148961 h148961 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 37 h37 (by decide +kernel)
  have h1217 := S.seed 1217 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 1217 ∣ 16 ^ 19 + 1).trans D)
  have h29 := S.next 29 (checkedPrime (by decide)) (by decide) 1217 h1217 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 19 h19 29 h29 (by decide +kernel) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 29) eqn

private theorem rejectFactor23 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 23 + 1 ∣ 2 ^ m + 1) : False := by
  have h291280009243618888211558641 := S.seed 291280009243618888211558641 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 291280009243618888211558641 ∣ 16 ^ 23 + 1).trans D)
  have h97591777 := S.next 97591777 (checkedPrime (by decide)) (by decide) 291280009243618888211558641 h291280009243618888211558641 (by decide +kernel)
  have h48795889 := S.next 48795889 (checkedPrime (by decide)) (by decide) 97591777 h97591777 (by decide +kernel)
  have eqn := S.unique 11 (checkedPrime (by decide)) (by decide) 48795889 h48795889 291280009243618888211558641 h291280009243618888211558641 (by decide +kernel) (by decide +kernel)
  exact (by decide : (48795889 : ℕ) ≠ 291280009243618888211558641) eqn

private theorem rejectFactor29 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 29 + 1 ∣ 2 ^ m + 1) : False := by
  have h59393 := S.seed 59393 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 59393 ∣ 16 ^ 29 + 1).trans D)
  have h521 := S.next 521 (checkedPrime (by decide)) (by decide) 59393 h59393 (by decide +kernel)
  have h29 := S.next 29 (checkedPrime (by decide)) (by decide) 521 h521 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 59393 h59393 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 29 h29 19 h19 (by decide +kernel) (by decide +kernel)
  exact (by decide : (29 : ℕ) ≠ 19) eqn

private theorem rejectFactor31 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 31 + 1 ∣ 2 ^ m + 1) : False := by
  have h290657 := S.seed 290657 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 290657 ∣ 16 ^ 31 + 1).trans D)
  have h193 := S.next 193 (checkedPrime (by decide)) (by decide) 290657 h290657 (by decide +kernel)
  have h97 := S.next 97 (checkedPrime (by decide)) (by decide) 193 h193 (by decide +kernel)
  exact S.succSq 7 (checkedPrime (by decide)) (by decide) 97 h97 (by decide +kernel)

private theorem rejectFactor37 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 37 + 1 ∣ 2 ^ m + 1) : False := by
  have h20988936657440586486151264256610222593863921 := S.seed 20988936657440586486151264256610222593863921 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 20988936657440586486151264256610222593863921 ∣ 16 ^ 37 + 1).trans D)
  have h11855874553 := S.next 11855874553 (checkedPrime (by decide)) (by decide) 20988936657440586486151264256610222593863921 h20988936657440586486151264256610222593863921 (by decide +kernel)
  have h160214521 := S.next 160214521 (checkedPrime (by decide)) (by decide) 11855874553 h11855874553 (by decide +kernel)
  have h109 := S.next 109 (checkedPrime (by decide)) (by decide) 160214521 h160214521 (by decide +kernel)
  have h37 := S.next 37 (checkedPrime (by decide)) (by decide) 11855874553 h11855874553 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 37 h37 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 109 h109 19 h19 (by decide +kernel) (by decide +kernel)
  exact (by decide : (109 : ℕ) ≠ 19) eqn

private theorem rejectFactor41 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 41 + 1 ∣ 2 ^ m + 1) : False := by
  have h8562191377 := S.seed 8562191377 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 8562191377 ∣ 16 ^ 41 + 1).trans D)
  have h1438057 := S.next 1438057 (checkedPrime (by decide)) (by decide) 8562191377 h8562191377 (by decide +kernel)
  have h83 := S.next 83 (checkedPrime (by decide)) (by decide) 1438057 h1438057 (by decide +kernel)
  have h13 := S.next 13 (checkedPrime (by decide)) (by decide) 8562191377 h8562191377 (by decide +kernel)
  have eqn := S.unique 7 (checkedPrime (by decide)) (by decide) 83 h83 13 h13 (by decide +kernel) (by decide +kernel)
  exact (by decide : (83 : ℕ) ≠ 13) eqn

private theorem rejectFactor43 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 43 + 1 ∣ 2 ^ m + 1) : False := by
  have h3855260977 := S.seed 3855260977 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 3855260977 ∣ 16 ^ 43 + 1).trans D)
  have h517207 := S.next 517207 (checkedPrime (by decide)) (by decide) 3855260977 h3855260977 (by decide +kernel)
  exact S.separate 17 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 17 ∣ 16 ^ 43 + 1).trans D) 517207 h517207 (by decide +kernel)

private theorem rejectFactor47 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 47 + 1 ∣ 2 ^ m + 1) : False := by
  have h1198107457 := S.seed 1198107457 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 1198107457 ∣ 16 ^ 47 + 1).trans D)
  have h599053729 := S.next 599053729 (checkedPrime (by decide)) (by decide) 1198107457 h1198107457 (by decide +kernel)
  have h16453 := S.next 16453 (checkedPrime (by decide)) (by decide) 599053729 h599053729 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 16453 h16453 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 19 h19 599053729 h599053729 (by decide +kernel) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 599053729) eqn

private theorem rejectFactor53 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 53 + 1 ∣ 2 ^ m + 1) : False := by
  have h1692645313 := S.seed 1692645313 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 1692645313 ∣ 16 ^ 53 + 1).trans D)
  have h846322657 := S.next 846322657 (checkedPrime (by decide)) (by decide) 1692645313 h1692645313 (by decide +kernel)
  have h423161329 := S.next 423161329 (checkedPrime (by decide)) (by decide) 846322657 h846322657 (by decide +kernel)
  have h29 := S.next 29 (checkedPrime (by decide)) (by decide) 423161329 h423161329 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 29 h29 423161329 h423161329 (by decide +kernel) (by decide +kernel)
  exact (by decide : (29 : ℕ) ≠ 423161329) eqn

private theorem rejectFactor59 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 59 + 1 ∣ 2 ^ m + 1) : False := by
  have h11329 := S.seed 11329 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 11329 ∣ 16 ^ 59 + 1).trans D)
  have h1889 := S.seed 1889 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 1889 ∣ 16 ^ 59 + 1).trans D)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 11329 h11329 1889 h1889 (by decide +kernel) (by decide +kernel)
  exact (by decide : (11329 : ℕ) ≠ 1889) eqn

private theorem rejectFactor61 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 61 + 1 ∣ 2 ^ m + 1) : False := by
  have h37831175201 := S.seed 37831175201 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 37831175201 ∣ 16 ^ 61 + 1).trans D)
  have h67 := S.next 67 (checkedPrime (by decide)) (by decide) 37831175201 h37831175201 (by decide +kernel)
  exact S.separate 17 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 17 ∣ 16 ^ 61 + 1).trans D) 67 h67 (by decide +kernel)

private theorem rejectFactor67 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 67 + 1 ∣ 2 ^ m + 1) : False := by
  have h75041 := S.seed 75041 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 75041 ∣ 16 ^ 67 + 1).trans D)
  have h379 := S.next 379 (checkedPrime (by decide)) (by decide) 75041 h75041 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 379 h379 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 19 h19 379 h379 (by decide +kernel) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 379) eqn

private theorem rejectFactor71 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 71 + 1 ∣ 2 ^ m + 1) : False := by
  have h2273 := S.seed 2273 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 2273 ∣ 16 ^ 71 + 1).trans D)
  have h379 := S.next 379 (checkedPrime (by decide)) (by decide) 2273 h2273 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 379 h379 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 19 h19 379 h379 (by decide +kernel) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 379) eqn

private theorem rejectFactor73 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 73 + 1 ∣ 2 ^ m + 1) : False := by
  have h19602880710043505617 := S.seed 19602880710043505617 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 19602880710043505617 ∣ 16 ^ 73 + 1).trans D)
  exact S.separate 17 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 17 ∣ 16 ^ 73 + 1).trans D) 19602880710043505617 h19602880710043505617 (by decide +kernel)

private theorem rejectFactor79 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 79 + 1 ∣ 2 ^ m + 1) : False := by
  have h504337 := S.seed 504337 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 504337 ∣ 16 ^ 79 + 1).trans D)
  have h252169 := S.next 252169 (checkedPrime (by decide)) (by decide) 504337 h504337 (by decide +kernel)
  have h151 := S.next 151 (checkedPrime (by decide)) (by decide) 252169 h252169 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 151 h151 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 19 h19 252169 h252169 (by decide +kernel) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 252169) eqn

/-- Every listed odd prime is forbidden as a divisor of the odd part of the dyadic exponent. -/
def forbiddenMultipliers : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

theorem forbidden_of_balance {m K' e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (ha : m % 8 = 4) : ∀ q ∈ forbiddenMultipliers, ¬ q ∣ m / 4 := by
  have S := sourceRulesOfBalance hP E
  intro q hq hd
  have D := liftSource ha hd
  simp only [forbiddenMultipliers, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejectFactor3 S D
  · exact rejectFactor5 S D
  · exact rejectFactor7 S D
  · exact rejectFactor11 S D
  · exact rejectFactor13 S D
  · exact rejectFactor17 S D
  · exact rejectFactor19 S D
  · exact rejectFactor23 S D
  · exact rejectFactor29 S D
  · exact rejectFactor31 S D
  · exact rejectFactor37 S D
  · exact rejectFactor41 S D
  · exact rejectFactor43 S D
  · exact rejectFactor47 S D
  · exact rejectFactor53 S D
  · exact rejectFactor59 S D
  · exact rejectFactor61 S D
  · exact rejectFactor67 S D
  · exact rejectFactor71 S D
  · exact rejectFactor73 S D
  · exact rejectFactor79 S D

/-- This sieve does not depend on the multiplicity of 3 or on the other prime divisors. -/
theorem unitary_exponent_sieve {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % 8 = 4) :
    ∀ q ∈ forbiddenMultipliers, ¬ q ∣ padicValNat 2 n / 4 := by
  obtain ⟨d, sim⟩ := simple_of_unique_repeated h.2.ne' hs
  have pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, d, h.2.ne'⟩
  obtain ⟨hp, bal⟩ := kernel_balance_one h pf (by norm_num) sim
  rw [Nat.factorization_def n Nat.prime_two] at bal
  exact forbidden_of_balance hp bal ha

private theorem smallFactorTable : (List.range 83).all (fun t =>
    t ≤ 1 || t % 2 == 0 || forbiddenMultipliers.any (fun p => t % p == 0)) = true := by
  decide +kernel

theorem dyadic_gap {m : ℕ} (ha : m % 8 = 4) (hf : ∀ p ∈ forbiddenMultipliers, ¬ p ∣ m / 4) :
    m = 4 ∨ 332 ≤ m := by
  by_contra! bad
  have lt : m / 4 < 83 := by omega
  have ne : ¬ m / 4 ≤ 1 := by omega
  have odd : m / 4 % 2 ≠ 0 := by omega
  have small := List.all_eq_true.mp smallFactorTable (m / 4) (List.mem_range.mpr lt)
  simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at small
  rcases small with (h | h) | h
  · exact ne h
  · exact odd h
  · obtain ⟨q, hq, divis⟩ := List.any_eq_true.mp h
    exact hf q hq (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp divis))

private theorem boundSeven {T : Finset ℕ} {b : ℕ} (lo : ∀ p ∈ T, 7 ≤ p) (hc : T.card ≤ b) :
    ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ (8 / 7 : ℚ) ^ b := by
  calc
    _ ≤ ∏ _p ∈ T, (8 / 7 : ℚ) := by
      apply Finset.prod_le_prod (fun p _ => by positivity)
      intro p hp
      have hl : (7 : ℚ) ≤ p := by exact_mod_cast lo p hp
      have f := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1) (by norm_num : (0 : ℚ) < 7) hl
      linarith
    _ = (8 / 7 : ℚ) ^ T.card := by simp only [Finset.prod_const]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hc

private theorem sevenOfPrime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    7 ≤ p := by
  by_contra! lt
  interval_cases p <;> contradiction

private theorem fourImpossible {P : Finset ℕ} {e : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (he : 2 ≤ e)
    (E : (2 ^ 4 + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (4 + 1) * 3 ^ e * ∏ p ∈ P, p) : False := by
  have odd3 : Odd (3 ^ e) := (by decide : Odd (3 : ℕ)).pow
  obtain ⟨u, hu⟩ := odd3
  have dk : 2 ∣ 1 + 3 ^ e := ⟨u + 1, by omega⟩
  have dP : 2 ^ P.card ∣ ∏ p ∈ P, (p + 1) := by
    simpa using Finset.prod_dvd_prod_of_dvd (s := P) (fun _ => 2) (fun p => p + 1) (fun p hp => by
      obtain ⟨k, hk⟩ := (hP p hp).1.odd_of_ne_two (hP p hp).2
      exact ⟨k + 1, by omega⟩)
  have cap : P.card ≤ 4 := by
    by_contra! high
    have dv : 2 ^ 5 ∣ ∏ p ∈ P, (p + 1) := (pow_dvd_pow (2 : ℕ) high).trans dP
    have d6 : 2 * 2 ^ 5 ∣ (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := Nat.mul_dvd_mul dk dv
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.not_two_pow_dvd hP
      (fun hd => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)) E
    rw [Nat.mul_assoc]
    exact d6.mul_left _
  have S := sourceRulesOfBalance hP E
  have h17 : 17 ∈ P := S.seed 17 (by norm_num) (by decide) (by decide)
  let R := P.erase 17
  have cardR : R.card ≤ 3 := by
    have eqr : R.card = P.card - 1 := Finset.card_erase_of_mem h17
    omega
  have lo (p : ℕ) (hp : p ∈ R) (h5 : p ≠ 5) : 7 ≤ p :=
    sevenOfPrime (hP p (Finset.mem_of_mem_erase hp)).1 (hP p (Finset.mem_of_mem_erase hp)).2
      (fun e => h3 (e ▸ Finset.mem_of_mem_erase hp)) h5
  have wr : ∏ p ∈ R, (1 + 1 / (p : ℚ)) ≤ (6 / 5 : ℚ) * (8 / 7) ^ 2 := by
    by_cases h5 : 5 ∈ R
    · have cardSmall : (R.erase 5).card ≤ 2 := by
        rw [Finset.card_erase_of_mem h5]
        omega
      have sm := boundSeven (T := R.erase 5) (fun p hp => lo p (Finset.mem_of_mem_erase hp)
        (Finset.mem_erase.mp hp).1) cardSmall
      rw [← Finset.mul_prod_erase R (fun p => 1 + 1 / (p : ℚ)) h5]
      calc
        _ ≤ (1 + 1 / (5 : ℚ)) * (8 / 7) ^ 2 := mul_le_mul_of_nonneg_left sm (by norm_num)
        _ = _ := by norm_num
    · have sm := boundSeven (T := R) (fun p hp => lo p hp (fun e => h5 (e ▸ hp))) cardR
      linarith
  have total : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ (18 / 17 : ℚ) * (6 / 5) * (8 / 7) ^ 2 := by
    rw [← Finset.mul_prod_erase P (fun p => 1 + 1 / (p : ℚ)) h17]
    change (1 + 1 / (17 : ℚ)) * (∏ p ∈ R, (1 + 1 / (p : ℚ))) ≤ _
    linarith
  have pos : ∀ p ∈ P, (0 : ℚ) < p := fun p hp => by exact_mod_cast (hP p hp).1.pos
  have prodPos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos pos
  have w : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have positive := pos p hp
    field_simp
  have eqn : (17 : ℚ) * (1 + 3 ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) = 32 * 3 ^ e * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have ratio : (∏ p ∈ P, (1 + 1 / (p : ℚ))) = 32 * 3 ^ e / (17 * (1 + 3 ^ e)) := by
    rw [w]
    apply (div_eq_div_iff prodPos.ne' (by positivity)).mpr
    linarith only [eqn]
  have nine : (9 : ℚ) ≤ 3 ^ e :=
    (show (3 : ℚ) ^ 2 ≤ 3 ^ e from pow_le_pow_right₀ (by norm_num) he)
  have lower : (32 * 9 / (17 * 10) : ℚ) ≤ 32 * 3 ^ e / (17 * (1 + 3 ^ e)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [nine]
  rw [ratio] at total
  linarith only [lower, total]

/-- The exponent is at least 332 for every unitary perfect number in this residue class
whose only repeated odd prime is 3, with no restriction on its multiplicity. -/
theorem unitary_exponent_lower {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % 8 = 4) : 332 ≤ padicValNat 2 n := by
  have gap := dyadic_gap ha (unitary_exponent_sieve h hs ha)
  rcases gap with four | high
  · exfalso
    obtain ⟨d, sim⟩ := simple_of_unique_repeated h.2.ne' hs
    have pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, d, h.2.ne'⟩
    have hmult : 2 ≤ n.factorization 3 :=
      ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization h.2.ne').mp ((hs 3).mpr rfl).2.2
    obtain ⟨hp, bal⟩ := kernel_balance_one h pf (by norm_num) sim
    rw [Nat.factorization_def n Nat.prime_two, four] at bal
    exact fourImpossible hp (fun hq => (Finset.mem_filter.mp hq).2 (Finset.mem_singleton_self 3)) hmult bal
  · exact high


def xs0 : List ℕ := [131071, 59407, 15583, 8191, 487, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys0 : List ℕ := [71551, 39103, 16381, 14851, 10111, 6793, 5503, 2053, 1117, 751, 631, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation0 : search []
    160 xs0 ys0 131071 (opens xs0) (succProd xs0) xs0.prod (cands xs0 131071) = true := by
  decide +kernel

theorem closed0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs0 ys0 131071 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation0

def xs1 : List ℕ := [262111, 131071, 71551, 15583, 8191, 487, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys1 : List ℕ := [237631, 59407, 39103, 16381, 14851, 10111, 6793, 5503, 2053, 1117, 751, 631, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation1 : search []
    160 xs1 ys1 524221 (opens xs1) (succProd xs1) xs1.prod (cands xs1 524221) = true := by
  decide +kernel

theorem closed1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs1 ys1 524221 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation1

def xs2 : List ℕ := [71551, 15583, 8191, 487, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys2 : List ℕ := [59407, 39103, 16381, 14851, 10111, 6793, 5503, 2053, 1117, 751, 631, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation2 : search [(xs1, ys1, 524221)]
    160 xs2 ys2 71551 (opens xs2) (succProd xs2) xs2.prod (cands xs2 71551) = true := by
  decide +kernel

theorem closed2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs2 ys2 71551 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed1 C
    ) _ _ _ _ (by decide) evaluation2

def xs3 : List ℕ := [176641, 131071, 88321, 15583, 8191, 487, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys3 : List ℕ := [71551, 59407, 39103, 16381, 14851, 10111, 6793, 5503, 2053, 1117, 751, 631, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation3 : search []
    160 xs3 ys3 176641 (opens xs3) (succProd xs3) xs3.prod (cands xs3 176641) = true := by
  decide +kernel

theorem closed3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs3 ys3 176641 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation3

def xs4 : List ℕ := [15583, 8191, 487, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys4 : List ℕ := [71551, 59407, 39103, 16381, 14851, 10111, 6793, 5503, 2053, 1117, 751, 631, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation4 : search [(xs3, ys3, 176641)]
    160 xs4 ys4 62329 (opens xs4) (succProd xs4) xs4.prod (cands xs4 62329) = true := by
  decide +kernel

theorem closed4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs4 ys4 62329 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed3 C
    ) _ _ _ _ (by decide) evaluation4

def xs5 : List ℕ := [15583, 8191, 487, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys5 : List ℕ := [16381, 14851, 10111, 6793, 5503, 2053, 1117, 751, 631, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation5 : search [(xs0, ys0, 131071), (xs2, ys2, 71551), (xs4, ys4, 62329)]
    160 xs5 ys5 31165 (opens xs5) (succProd xs5) xs5.prod (cands xs5 31165) = true := by
  decide +kernel

theorem closed5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs5 ys5 31165 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed0 C
    · exact closed2 C
    · exact closed4 C
    ) _ _ _ _ (by decide) evaluation5

def xs6 : List ℕ := [50647, 16381, 8191, 487, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys6 : List ℕ := [59407, 39103, 15583, 14851, 10111, 6793, 5503, 2053, 1117, 751, 631, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation6 : search []
    160 xs6 ys6 101293 (opens xs6) (succProd xs6) xs6.prod (cands xs6 101293) = true := by
  decide +kernel

theorem closed6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs6 ys6 101293 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation6

def xs7 : List ℕ := [8191, 487, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys7 : List ℕ := [15583, 14851, 10111, 6793, 5503, 2053, 1117, 751, 631, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation7 : search [(xs6, ys6, 101293)]
    160 xs7 ys7 16381 (opens xs7) (succProd xs7) xs7.prod (cands xs7 16381) = true := by
  decide +kernel

theorem closed7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs7 ys7 16381 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed6 C
    ) _ _ _ _ (by decide) evaluation7

def xs8 : List ℕ := [487, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys8 : List ℕ := [5503, 2053, 1117, 751, 631, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation8 : search [(xs5, ys5, 31165), (xs7, ys7, 16381)]
    160 xs8 ys8 3889 (opens xs8) (succProd xs8) xs8.prod (cands xs8 3889) = true := by
  decide +kernel

theorem closed8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs8 ys8 3889 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed5 C
    · exact closed7 C
    ) _ _ _ _ (by decide) evaluation8

def xs9 : List ℕ := [31231, 1117, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys9 : List ℕ := [10111, 8191, 6007, 1951, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation9 : search []
    160 xs9 ys9 124921 (opens xs9) (succProd xs9) xs9.prod (cands xs9 124921) = true := by
  decide +kernel

theorem closed9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs9 ys9 124921 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation9

def xs10 : List ℕ := [499423, 131071, 15607, 6007, 5503, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys10 : List ℕ := [405781, 10111, 8191, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation10 : search []
    160 xs10 ys10 499423 (opens xs10) (succProd xs10) xs10.prod (cands xs10 499423) = true := by
  decide +kernel

theorem closed10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs10 ys10 499423 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation10

def xs11 : List ℕ := [15607, 6007, 5503, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys11 : List ℕ := [10111, 8191, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation11 : search [(xs10, ys10, 499423)]
    160 xs11 ys11 15607 (opens xs11) (succProd xs11) xs11.prod (cands xs11 15607) = true := by
  decide +kernel

theorem closed11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs11 ys11 15607 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed10 C
    ) _ _ _ _ (by decide) evaluation11

def xs12 : List ℕ := [131071, 10111, 8191, 5503, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys12 : List ℕ := [16381, 15607, 6007, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation12 : search []
    160 xs12 ys12 131071 (opens xs12) (succProd xs12) xs12.prod (cands xs12 131071) = true := by
  decide +kernel

theorem closed12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs12 ys12 131071 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation12

def xs13 : List ℕ := [63926143, 33548287, 4194271, 1048573, 524287, 499423, 131071, 16381, 15607, 8191, 6007, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys13 : List ℕ := [73269247, 49353511, 49209343, 33554167, 27257983, 9995647, 4579327, 2588671, 624727, 405781, 88321, 71551, 10111, 6793, 5503, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation13 : search []
    160 xs13 ys13 63926143 (opens xs13) (succProd xs13) xs13.prod (cands xs13 63926143) = true := by
  decide +kernel

theorem closed13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs13 ys13 63926143 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation13

def xs14 : List ℕ := [33548287, 4194271, 1048573, 524287, 499423, 131071, 16381, 15607, 8191, 6007, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys14 : List ℕ := [33554167, 27257983, 9995647, 4579327, 2588671, 624727, 405781, 88321, 71551, 10111, 6793, 5503, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation14 : search [(xs13, ys13, 63926143)]
    160 xs14 ys14 33548287 (opens xs14) (succProd xs14) xs14.prod (cands xs14 33548287) = true := by
  decide +kernel

theorem closed14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs14 ys14 33548287 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed13 C
    ) _ _ _ _ (by decide) evaluation14

def xs15 : List ℕ := [63926143, 33554167, 4194271, 1048573, 524287, 499423, 131071, 16381, 15607, 8191, 6007, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys15 : List ℕ := [73269247, 49353511, 49209343, 33548287, 27257983, 9995647, 4579327, 2588671, 624727, 405781, 88321, 71551, 10111, 6793, 5503, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation15 : search []
    160 xs15 ys15 63926143 (opens xs15) (succProd xs15) xs15.prod (cands xs15 63926143) = true := by
  decide +kernel

theorem closed15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs15 ys15 63926143 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation15

def xs16 : List ℕ := [78908833, 33554167, 4194271, 1048573, 524287, 499423, 131071, 16381, 15607, 8191, 6007, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys16 : List ℕ := [73269247, 63926143, 49353511, 49209343, 33548287, 27257983, 9995647, 4579327, 2588671, 624727, 405781, 88321, 71551, 10111, 6793, 5503, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation16 : search []
    160 xs16 ys16 78908833 (opens xs16) (succProd xs16) xs16.prod (cands xs16 78908833) = true := by
  decide +kernel

theorem closed16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs16 ys16 78908833 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation16

def xs17 : List ℕ := [33554167, 4194271, 1048573, 524287, 499423, 131071, 16381, 15607, 8191, 6007, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys17 : List ℕ := [33548287, 27257983, 9995647, 4579327, 2588671, 624727, 405781, 88321, 71551, 10111, 6793, 5503, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation17 : search [(xs15, ys15, 63926143), (xs16, ys16, 78908833)]
    160 xs17 ys17 33554167 (opens xs17) (succProd xs17) xs17.prod (cands xs17 33554167) = true := by
  decide +kernel

theorem closed17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs17 ys17 33554167 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed15 C
    · exact closed16 C
    ) _ _ _ _ (by decide) evaluation17

def xs18 : List ℕ := [4194271, 1048573, 524287, 499423, 131071, 16381, 15607, 8191, 6007, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys18 : List ℕ := [9995647, 4579327, 2588671, 624727, 405781, 88321, 71551, 10111, 6793, 5503, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation18 : search [(xs14, ys14, 33548287), (xs17, ys17, 33554167)]
    160 xs18 ys18 16777081 (opens xs18) (succProd xs18) xs18.prod (cands xs18 16777081) = true := by
  decide +kernel

theorem closed18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs18 ys18 16777081 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed14 C
    · exact closed17 C
    ) _ _ _ _ (by decide) evaluation18

def xs19 : List ℕ := [1048573, 524287, 499423, 131071, 16381, 15607, 8191, 6007, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys19 : List ℕ := [4194271, 2588671, 624727, 405781, 88321, 71551, 10111, 6793, 5503, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation19 : search []
    160 xs19 ys19 4194289 (opens xs19) (succProd xs19) xs19.prod (cands xs19 4194289) = true := by
  decide +kernel

theorem closed19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs19 ys19 4194289 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation19

def xs20 : List ℕ := [131071, 16381, 15607, 8191, 6007, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys20 : List ℕ := [405781, 88321, 71551, 10111, 6793, 5503, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation20 : search [(xs18, ys18, 16777081), (xs19, ys19, 4194289)]
    160 xs20 ys20 262141 (opens xs20) (succProd xs20) xs20.prod (cands xs20 262141) = true := by
  decide +kernel

theorem closed20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs20 ys20 262141 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed18 C
    · exact closed19 C
    ) _ _ _ _ (by decide) evaluation20

def xs21 : List ℕ := [15607, 8191, 6007, 1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys21 : List ℕ := [10111, 6793, 5503, 2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation21 : search [(xs20, ys20, 262141)]
    160 xs21 ys21 15607 (opens xs21) (succProd xs21) xs21.prod (cands xs21 15607) = true := by
  decide +kernel

theorem closed21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs21 ys21 15607 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed20 C
    ) _ _ _ _ (by decide) evaluation21

def xs22 : List ℕ := [1951, 751, 79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys22 : List ℕ := [2053, 1117, 631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation22 : search [(xs11, ys11, 15607), (xs12, ys12, 131071), (xs21, ys21, 15607)]
    160 xs22 ys22 3901 (opens xs22) (succProd xs22) xs22.prod (cands xs22 3901) = true := by
  decide +kernel

theorem closed22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs22 ys22 3901 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed11 C
    · exact closed12 C
    · exact closed21 C
    ) _ _ _ _ (by decide) evaluation22

def xs23 : List ℕ := [79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys23 : List ℕ := [631, 487, 157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation23 : search [(xs9, ys9, 124921), (xs22, ys22, 3901)]
    160 xs23 ys23 625 (opens xs23) (succProd xs23) xs23.prod (cands xs23 625) = true := by
  decide +kernel

theorem closed23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs23 ys23 625 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed9 C
    · exact closed22 C
    ) _ _ _ _ (by decide) evaluation23

def xs24 : List ℕ := [79, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys24 : List ℕ := [157, 127, 103, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation24 : search [(xs8, ys8, 3889), (xs23, ys23, 625)]
    160 xs24 ys24 313 (opens xs24) (succProd xs24) xs24.prod (cands xs24 313) = true := by
  decide +kernel

theorem closed24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs24 ys24 313 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed8 C
    · exact closed23 C
    ) _ _ _ _ (by decide) evaluation24

def xs25 : List ℕ := [9739, 8191, 6007, 5503, 823, 751, 487, 103, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys25 : List ℕ := [19477, 16381, 5119, 1279, 859, 127, 79, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation25 : search []
    160 xs25 ys25 77905 (opens xs25) (succProd xs25) xs25.prod (cands xs25 77905) = true := by
  decide +kernel

theorem closed25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs25 ys25 77905 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation25

def xs26 : List ℕ := [8191, 6007, 5503, 823, 751, 487, 103, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys26 : List ℕ := [9739, 5119, 1279, 859, 127, 79, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation26 : search []
    160 xs26 ys26 8191 (opens xs26) (succProd xs26) xs26.prod (cands xs26 8191) = true := by
  decide +kernel

theorem closed26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs26 ys26 8191 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation26

def xs27 : List ℕ := [823, 751, 487, 103, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys27 : List ℕ := [1279, 859, 127, 79, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation27 : search [(xs25, ys25, 77905), (xs26, ys26, 8191)]
    160 xs27 ys27 3289 (opens xs27) (succProd xs27) xs27.prod (cands xs27 3289) = true := by
  decide +kernel

theorem closed27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs27 ys27 3289 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed25 C
    · exact closed26 C
    ) _ _ _ _ (by decide) evaluation27

def xs28 : List ℕ := [8191, 5503, 5113, 2557, 1279, 751, 487, 103, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys28 : List ℕ := [6007, 859, 823, 127, 79, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation28 : search []
    160 xs28 ys28 8191 (opens xs28) (succProd xs28) xs28.prod (cands xs28 8191) = true := by
  decide +kernel

theorem closed28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs28 ys28 8191 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation28

def xs29 : List ℕ := [4194271, 1048573, 524287, 131071, 16381, 13183, 8191, 6007, 5113, 2557, 1279, 751, 487, 103, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys29 : List ℕ := [4534951, 40903, 15583, 5503, 859, 823, 127, 79, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation29 : search []
    160 xs29 ys29 8388541 (opens xs29) (succProd xs29) xs29.prod (cands xs29 8388541) = true := by
  decide +kernel

theorem closed29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs29 ys29 8388541 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation29

def xs30 : List ℕ := [13183, 8191, 6007, 5113, 2557, 1279, 751, 487, 103, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys30 : List ℕ := [5503, 859, 823, 127, 79, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation30 : search [(xs29, ys29, 8388541)]
    160 xs30 ys30 13183 (opens xs30) (succProd xs30) xs30.prod (cands xs30 13183) = true := by
  decide +kernel

theorem closed30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs30 ys30 13183 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed29 C
    ) _ _ _ _ (by decide) evaluation30

def xs31 : List ℕ := [2557, 1279, 751, 487, 103, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys31 : List ℕ := [859, 823, 127, 79, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation31 : search [(xs28, ys28, 8191), (xs30, ys30, 13183)]
    160 xs31 ys31 5113 (opens xs31) (succProd xs31) xs31.prod (cands xs31 5113) = true := by
  decide +kernel

theorem closed31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs31 ys31 5113 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed28 C
    · exact closed30 C
    ) _ _ _ _ (by decide) evaluation31

def xs32 : List ℕ := [751, 487, 103, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys32 : List ℕ := [127, 79, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation32 : search [(xs27, ys27, 3289), (xs31, ys31, 5113)]
    160 xs32 ys32 751 (opens xs32) (succProd xs32) xs32.prod (cands xs32 751) = true := by
  decide +kernel

theorem closed32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs32 ys32 751 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed27 C
    · exact closed31 C
    ) _ _ _ _ (by decide) evaluation32

def xs33 : List ℕ := [751, 103, 61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys33 : List ℕ := [487, 127, 79, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation33 : search []
    160 xs33 ys33 751 (opens xs33) (succProd xs33) xs33.prod (cands xs33 751) = true := by
  decide +kernel

theorem closed33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs33 ys33 751 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation33

def xs34 : List ℕ := [61, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys34 : List ℕ := [79, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation34 : search [(xs32, ys32, 751), (xs33, ys33, 751)]
    160 xs34 ys34 61 (opens xs34) (succProd xs34) xs34.prod (cands xs34 61) = true := by
  decide +kernel

theorem closed34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs34 ys34 61 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed32 C
    · exact closed33 C
    ) _ _ _ _ (by decide) evaluation34

def xs35 : List ℕ := [3967, 127, 103, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys35 : List ℕ := [823, 751, 631, 157, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation35 : search []
    160 xs35 ys35 3967 (opens xs35) (succProd xs35) xs35.prod (cands xs35 3967) = true := by
  decide +kernel

theorem closed35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs35 ys35 3967 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation35

def xs36 : List ℕ := [751, 157, 103, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys36 : List ℕ := [823, 313, 127, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation36 : search []
    160 xs36 ys36 3001 (opens xs36) (succProd xs36) xs36.prod (cands xs36 3001) = true := by
  decide +kernel

theorem closed36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs36 ys36 3001 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation36

def xs37 : List ℕ := [103, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys37 : List ℕ := [61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation37 : search [(xs35, ys35, 3967), (xs36, ys36, 3001)]
    160 xs37 ys37 103 (opens xs37) (succProd xs37) xs37.prod (cands xs37 103) = true := by
  decide +kernel

theorem closed37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs37 ys37 103 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed35 C
    · exact closed36 C
    ) _ _ _ _ (by decide) evaluation37

def xs38 : List ℕ := [8191, 7873, 1117, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys38 : List ℕ := [62983, 40063, 16381, 5827, 3967, 2503, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation38 : search []
    160 xs38 ys38 65521 (opens xs38) (succProd xs38) xs38.prod (cands xs38 65521) = true := by
  decide +kernel

theorem closed38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs38 ys38 65521 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation38

def xs39 : List ℕ := [1117, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys39 : List ℕ := [5827, 3967, 2503, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation39 : search [(xs38, ys38, 65521)]
    160 xs39 ys39 4465 (opens xs39) (succProd xs39) xs39.prod (cands xs39 4465) = true := by
  decide +kernel

theorem closed39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs39 ys39 4465 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed38 C
    ) _ _ _ _ (by decide) evaluation39

def xs40 : List ℕ := [524287, 160183, 131071, 20023, 7933, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys40 : List ℕ := [770047, 682237, 63463, 26407, 8191, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation40 : search []
    160 xs40 ys40 524287 (opens xs40) (succProd xs40) xs40.prod (cands xs40 524287) = true := by
  decide +kernel

theorem closed40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs40 ys40 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation40

def xs41 : List ℕ := [131071, 20023, 7933, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys41 : List ℕ := [63463, 26407, 8191, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation41 : search [(xs40, ys40, 524287)]
    160 xs41 ys41 131071 (opens xs41) (succProd xs41) xs41.prod (cands xs41 131071) = true := by
  decide +kernel

theorem closed41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs41 ys41 131071 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed40 C
    ) _ _ _ _ (by decide) evaluation41

def xs42 : List ℕ := [524287, 131071, 52813, 26407, 7933, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys42 : List ℕ := [1015423, 861031, 770047, 682237, 63463, 20023, 8191, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation42 : search []
    160 xs42 ys42 1048573 (opens xs42) (succProd xs42) xs42.prod (cands xs42 1048573) = true := by
  decide +kernel

theorem closed42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs42 ys42 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation42

def xs43 : List ℕ := [131071, 52813, 26407, 7933, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys43 : List ℕ := [63463, 20023, 8191, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation43 : search [(xs42, ys42, 1048573)]
    160 xs43 ys43 524281 (opens xs43) (succProd xs43) xs43.prod (cands xs43 524281) = true := by
  decide +kernel

theorem closed43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs43 ys43 524281 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed42 C
    ) _ _ _ _ (by decide) evaluation43

def xs44 : List ℕ := [7933, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys44 : List ℕ := [8191, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation44 : search [(xs41, ys41, 131071), (xs43, ys43, 524281)]
    160 xs44 ys44 15865 (opens xs44) (succProd xs44) xs44.prod (cands xs44 15865) = true := by
  decide +kernel

theorem closed44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs44 ys44 15865 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed41 C
    · exact closed43 C
    ) _ _ _ _ (by decide) evaluation44

def xs45 : List ℕ := [4194271, 2031103, 524287, 131071, 16381, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys45 : List ℕ := [16248823, 3079627, 2482351, 2069503, 1048573, 861031, 770047, 126943, 26407, 20023, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation45 : search []
    160 xs45 ys45 16777081 (opens xs45) (succProd xs45) xs45.prod (cands xs45 16777081) = true := by
  decide +kernel

theorem closed45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs45 ys45 16777081 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation45

def xs46 : List ℕ := [2031103, 524287, 131071, 16381, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys46 : List ℕ := [3079627, 2482351, 2069503, 1048573, 861031, 770047, 126943, 26407, 20023, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation46 : search [(xs45, ys45, 16777081)]
    160 xs46 ys46 4062205 (opens xs46) (succProd xs46) xs46.prod (cands xs46 4062205) = true := by
  decide +kernel

theorem closed46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs46 ys46 4062205 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed45 C
    ) _ _ _ _ (by decide) evaluation46

def xs47 : List ℕ := [524287, 131071, 16381, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys47 : List ℕ := [1048573, 861031, 770047, 126943, 26407, 20023, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation47 : search [(xs46, ys46, 4062205)]
    160 xs47 ys47 1048573 (opens xs47) (succProd xs47) xs47.prod (cands xs47 1048573) = true := by
  decide +kernel

theorem closed47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs47 ys47 1048573 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed46 C
    ) _ _ _ _ (by decide) evaluation47

def xs48 : List ℕ := [16381, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys48 : List ℕ := [26407, 20023, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation48 : search [(xs47, ys47, 1048573)]
    160 xs48 ys48 65521 (opens xs48) (succProd xs48) xs48.prod (cands xs48 65521) = true := by
  decide +kernel

theorem closed48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs48 ys48 65521 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed47 C
    ) _ _ _ _ (by decide) evaluation48

def xs49 : List ℕ := [262111, 131071, 126943, 20023, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys49 : List ℕ := [160183, 26407, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation49 : search []
    160 xs49 ys49 524221 (opens xs49) (succProd xs49) xs49.prod (cands xs49 524221) = true := by
  decide +kernel

theorem closed49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs49 ys49 524221 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation49

def xs50 : List ℕ := [524287, 131071, 126943, 20023, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys50 : List ℕ := [262111, 160183, 26407, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation50 : search []
    160 xs50 ys50 524287 (opens xs50) (succProd xs50) xs50.prod (cands xs50 524287) = true := by
  decide +kernel

theorem closed50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs50 ys50 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation50

def xs51 : List ℕ := [126943, 20023, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys51 : List ℕ := [131071, 26407, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation51 : search []
    160 xs51 ys51 126943 (opens xs51) (succProd xs51) xs51.prod (cands xs51 126943) = true := by
  decide +kernel

theorem closed51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs51 ys51 126943 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation51

def xs52 : List ℕ := [524287, 262111, 160183, 131071, 20023, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys52 : List ℕ := [770047, 524221, 126943, 26407, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation52 : search []
    160 xs52 ys52 1048573 (opens xs52) (succProd xs52) xs52.prod (cands xs52 1048573) = true := by
  decide +kernel

theorem closed52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs52 ys52 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation52

def xs53 : List ℕ := [524287, 160183, 131071, 20023, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys53 : List ℕ := [262111, 126943, 26407, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation53 : search []
    160 xs53 ys53 524287 (opens xs53) (succProd xs53) xs53.prod (cands xs53 524287) = true := by
  decide +kernel

theorem closed53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs53 ys53 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation53

def xs54 : List ℕ := [160183, 131071, 20023, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys54 : List ℕ := [126943, 26407, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation54 : search [(xs52, ys52, 1048573), (xs53, ys53, 524287)]
    160 xs54 ys54 160183 (opens xs54) (succProd xs54) xs54.prod (cands xs54 160183) = true := by
  decide +kernel

theorem closed54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs54 ys54 160183 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed52 C
    · exact closed53 C
    ) _ _ _ _ (by decide) evaluation54

def xs55 : List ℕ := [20023, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys55 : List ℕ := [126943, 26407, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation55 : search [(xs54, ys54, 160183)]
    160 xs55 ys55 80089 (opens xs55) (succProd xs55) xs55.prod (cands xs55 80089) = true := by
  decide +kernel

theorem closed55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs55 ys55 80089 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed54 C
    ) _ _ _ _ (by decide) evaluation55

def xs56 : List ℕ := [126943, 52813, 26407, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys56 : List ℕ := [131071, 20023, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation56 : search []
    160 xs56 ys56 253885 (opens xs56) (succProd xs56) xs56.prod (cands xs56 253885) = true := by
  decide +kernel

theorem closed56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs56 ys56 253885 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation56

def xs57 : List ℕ := [67108351, 16777183, 861031, 524287, 262111, 131071, 52813, 26407, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys57 : List ℕ := [158861503, 108161023, 9928843, 4194271, 2031103, 1048573, 770047, 524221, 126943, 20023, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation57 : search []
    160 xs57 ys57 134216701 (opens xs57) (succProd xs57) xs57.prod (cands xs57 134216701) = true := by
  decide +kernel

theorem closed57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs57 ys57 134216701 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation57

def xs58 : List ℕ := [158861503, 82018303, 33554167, 4194271, 1048573, 524287, 262111, 131071, 52813, 26407, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys58 : List ℕ := [108161023, 90166183, 80937007, 79435207, 55106047, 32069227, 20234251, 18167671, 9928843, 4541917, 2069503, 2031103, 861031, 770047, 524221, 126943, 20023, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation58 : search []
    160 xs58 ys58 317723005 (opens xs58) (succProd xs58) xs58.prod (cands xs58 317723005) = true := by
  decide +kernel

theorem closed58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs58 ys58 317723005 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation58

def xs59 : List ℕ := [82018303, 33554167, 4194271, 1048573, 524287, 262111, 131071, 52813, 26407, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys59 : List ℕ := [158861503, 108161023, 90166183, 80937007, 79435207, 55106047, 32069227, 20234251, 18167671, 9928843, 4541917, 2069503, 2031103, 861031, 770047, 524221, 126943, 20023, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation59 : search []
    160 xs59 ys59 328073209 (opens xs59) (succProd xs59) xs59.prod (cands xs59 328073209) = true := by
  decide +kernel

theorem closed59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs59 ys59 328073209 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation59

def xs60 : List ℕ := [90166183, 33554167, 4194271, 1048573, 524287, 262111, 131071, 52813, 26407, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys60 : List ℕ := [108161023, 82018303, 80937007, 79435207, 55106047, 32069227, 20234251, 18167671, 9928843, 4541917, 2069503, 2031103, 861031, 770047, 524221, 126943, 20023, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation60 : search []
    160 xs60 ys60 90166183 (opens xs60) (succProd xs60) xs60.prod (cands xs60 90166183) = true := by
  decide +kernel

theorem closed60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs60 ys60 90166183 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation60

def xs61 : List ℕ := [33554167, 4194271, 1048573, 524287, 262111, 131071, 52813, 26407, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys61 : List ℕ := [79435207, 55106047, 32069227, 20234251, 18167671, 9928843, 4541917, 2069503, 2031103, 861031, 770047, 524221, 126943, 20023, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation61 : search [(xs58, ys58, 317723005), (xs59, ys59, 328073209), (xs60, ys60, 90166183)]
    160 xs61 ys61 67108333 (opens xs61) (succProd xs61) xs61.prod (cands xs61 67108333) = true := by
  decide +kernel

theorem closed61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs61 ys61 67108333 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed58 C
    · exact closed59 C
    · exact closed60 C
    ) _ _ _ _ (by decide) evaluation61

def xs62 : List ℕ := [4194271, 1048573, 524287, 262111, 131071, 52813, 26407, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys62 : List ℕ := [32069227, 20234251, 18167671, 9928843, 4541917, 2069503, 2031103, 861031, 770047, 524221, 126943, 20023, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation62 : search [(xs61, ys61, 67108333)]
    160 xs62 ys62 33554161 (opens xs62) (succProd xs62) xs62.prod (cands xs62 33554161) = true := by
  decide +kernel

theorem closed62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs62 ys62 33554161 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed61 C
    ) _ _ _ _ (by decide) evaluation62

def xs63 : List ℕ := [524287, 262111, 131071, 52813, 26407, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys63 : List ℕ := [861031, 770047, 524221, 126943, 20023, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation63 : search [(xs62, ys62, 33554161)]
    160 xs63 ys63 1048573 (opens xs63) (succProd xs63) xs63.prod (cands xs63 1048573) = true := by
  decide +kernel

theorem closed63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs63 ys63 1048573 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed62 C
    ) _ _ _ _ (by decide) evaluation63

def xs64 : List ℕ := [262111, 131071, 52813, 26407, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys64 : List ℕ := [126943, 20023, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation64 : search [(xs57, ys57, 134216701), (xs63, ys63, 1048573)]
    160 xs64 ys64 524221 (opens xs64) (succProd xs64) xs64.prod (cands xs64 524221) = true := by
  decide +kernel

theorem closed64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs64 ys64 524221 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed57 C
    · exact closed63 C
    ) _ _ _ _ (by decide) evaluation64

def xs65 : List ℕ := [524287, 131071, 52813, 26407, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys65 : List ℕ := [262111, 126943, 20023, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation65 : search []
    160 xs65 ys65 524287 (opens xs65) (succProd xs65) xs65.prod (cands xs65 524287) = true := by
  decide +kernel

theorem closed65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs65 ys65 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation65

def xs66 : List ℕ := [26407, 8191, 3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys66 : List ℕ := [20023, 16381, 7933, 5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation66 : search [(xs56, ys56, 253885), (xs64, ys64, 524221), (xs65, ys65, 524287)]
    160 xs66 ys66 52813 (opens xs66) (succProd xs66) xs66.prod (cands xs66 52813) = true := by
  decide +kernel

theorem closed66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs66 ys66 52813 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed56 C
    · exact closed64 C
    · exact closed65 C
    ) _ _ _ _ (by decide) evaluation66

def xs67 : List ℕ := [3967, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys67 : List ℕ := [5503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation67 : search [(xs44, ys44, 15865), (xs48, ys48, 65521), (xs49, ys49, 524221), (xs50, ys50, 524287), (xs51, ys51, 126943), (xs55, ys55, 80089), (xs66, ys66, 52813)]
    160 xs67 ys67 7933 (opens xs67) (succProd xs67) xs67.prod (cands xs67 7933) = true := by
  decide +kernel

theorem closed67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs67 ys67 7933 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed44 C
    · exact closed48 C
    · exact closed49 C
    · exact closed50 C
    · exact closed51 C
    · exact closed55 C
    · exact closed66 C
    ) _ _ _ _ (by decide) evaluation67

def xs68 : List ℕ := [20023, 16381, 8191, 5503, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys68 : List ℕ := [26407, 23311, 5827, 3967, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation68 : search []
    160 xs68 ys68 40045 (opens xs68) (succProd xs68) xs68.prod (cands xs68 40045) = true := by
  decide +kernel

theorem closed68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs68 ys68 40045 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation68

def xs69 : List ℕ := [524287, 131071, 26407, 23311, 20023, 8191, 5503, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys69 : List ℕ := [262111, 160183, 52813, 16381, 5827, 3967, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation69 : search []
    160 xs69 ys69 524287 (opens xs69) (succProd xs69) xs69.prod (cands xs69 524287) = true := by
  decide +kernel

theorem closed69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs69 ys69 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation69

def xs70 : List ℕ := [26407, 23311, 20023, 8191, 5503, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys70 : List ℕ := [52813, 16381, 5827, 3967, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation70 : search [(xs69, ys69, 524287)]
    160 xs70 ys70 105625 (opens xs70) (succProd xs70) xs70.prod (cands xs70 105625) = true := by
  decide +kernel

theorem closed70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs70 ys70 105625 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed69 C
    ) _ _ _ _ (by decide) evaluation70

def xs71 : List ℕ := [131071, 63487, 52813, 26407, 20023, 8191, 5503, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys71 : List ℕ := [23311, 16381, 5827, 3967, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation71 : search []
    160 xs71 ys71 131071 (opens xs71) (succProd xs71) xs71.prod (cands xs71 131071) = true := by
  decide +kernel

theorem closed71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs71 ys71 131071 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation71

def xs72 : List ℕ := [131071, 52813, 26407, 20023, 8191, 5503, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys72 : List ℕ := [63487, 23311, 16381, 5827, 3967, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation72 : search []
    160 xs72 ys72 131071 (opens xs72) (succProd xs72) xs72.prod (cands xs72 131071) = true := by
  decide +kernel

theorem closed72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs72 ys72 131071 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation72

def xs73 : List ℕ := [26407, 20023, 8191, 5503, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys73 : List ℕ := [23311, 16381, 5827, 3967, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation73 : search [(xs71, ys71, 131071), (xs72, ys72, 131071)]
    160 xs73 ys73 52813 (opens xs73) (succProd xs73) xs73.prod (cands xs73 52813) = true := by
  decide +kernel

theorem closed73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs73 ys73 52813 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed71 C
    · exact closed72 C
    ) _ _ _ _ (by decide) evaluation73

def xs74 : List ℕ := [5503, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys74 : List ℕ := [5827, 3967, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation74 : search [(xs68, ys68, 40045), (xs70, ys70, 105625), (xs73, ys73, 52813)]
    160 xs74 ys74 5503 (opens xs74) (succProd xs74) xs74.prod (cands xs74 5503) = true := by
  decide +kernel

theorem closed74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs74 ys74 5503 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed68 C
    · exact closed70 C
    · exact closed73 C
    ) _ _ _ _ (by decide) evaluation74

def xs75 : List ℕ := [8191, 5827, 3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys75 : List ℕ := [5503, 3967, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation75 : search []
    160 xs75 ys75 16381 (opens xs75) (succProd xs75) xs75.prod (cands xs75 16381) = true := by
  decide +kernel

theorem closed75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs75 ys75 16381 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation75

def xs76 : List ℕ := [3301, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys76 : List ℕ := [1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation76 : search [(xs67, ys67, 7933), (xs74, ys74, 5503), (xs75, ys75, 16381)]
    160 xs76 ys76 3301 (opens xs76) (succProd xs76) xs76.prod (cands xs76 3301) = true := by
  decide +kernel

theorem closed76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs76 ys76 3301 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed67 C
    · exact closed74 C
    · exact closed75 C
    ) _ _ _ _ (by decide) evaluation76

def xs77 : List ℕ := [1048573, 572311, 524287, 16381, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys77 : List ℕ := [1015423, 770047, 131071, 63463, 39103, 20023, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation77 : search []
    160 xs77 ys77 1048573 (opens xs77) (succProd xs77) xs77.prod (cands xs77 1048573) = true := by
  decide +kernel

theorem closed77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs77 ys77 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation77

def xs78 : List ℕ := [2795521, 1397761, 1015423, 770047, 524287, 16381, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys78 : List ℕ := [1048573, 625663, 572311, 131071, 63463, 39103, 20023, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation78 : search []
    160 xs78 ys78 5591041 (opens xs78) (succProd xs78) xs78.prod (cands xs78 5591041) = true := by
  decide +kernel

theorem closed78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs78 ys78 5591041 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation78

def xs79 : List ℕ := [524287, 16381, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys79 : List ℕ := [625663, 572311, 131071, 63463, 39103, 20023, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation79 : search [(xs78, ys78, 5591041)]
    160 xs79 ys79 524287 (opens xs79) (succProd xs79) xs79.prod (cands xs79 524287) = true := by
  decide +kernel

theorem closed79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs79 ys79 524287 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed78 C
    ) _ _ _ _ (by decide) evaluation79

def xs80 : List ℕ := [524287, 16381, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys80 : List ℕ := [131071, 63463, 39103, 20023, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation80 : search [(xs77, ys77, 1048573), (xs79, ys79, 524287)]
    160 xs80 ys80 524287 (opens xs80) (succProd xs80) xs80.prod (cands xs80 524287) = true := by
  decide +kernel

theorem closed80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs80 ys80 524287 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed77 C
    · exact closed79 C
    ) _ _ _ _ (by decide) evaluation80

def xs81 : List ℕ := [33292033, 1281463, 524287, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys81 : List ℕ := [27046681, 19388251, 16777183, 13631383, 4194271, 3300127, 2289247, 1491403, 1397761, 1241551, 1048573, 1048447, 1015423, 851863, 770047, 625663, 572311, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation81 : search []
    160 xs81 ys81 66584065 (opens xs81) (succProd xs81) xs81.prod (cands xs81 66584065) = true := by
  decide +kernel

theorem closed81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs81 ys81 66584065 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation81

def xs82 : List ℕ := [128958847, 98554111, 67108351, 1281463, 524287, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys82 : List ℕ := [109051903, 33292033, 27046681, 19388251, 16777183, 13631383, 4194271, 3300127, 2289247, 1491403, 1397761, 1241551, 1048573, 1048447, 1015423, 851863, 770047, 625663, 572311, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation82 : search []
    160 xs82 ys82 128958847 (opens xs82) (succProd xs82) xs82.prod (cands xs82 128958847) = true := by
  decide +kernel

theorem closed82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs82 ys82 128958847 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation82

def xs83 : List ℕ := [164027263, 98554111, 67108351, 1281463, 524287, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys83 : List ℕ := [128958847, 109051903, 33292033, 27046681, 19388251, 16777183, 13631383, 4194271, 3300127, 2289247, 1491403, 1397761, 1241551, 1048573, 1048447, 1015423, 851863, 770047, 625663, 572311, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation83 : search []
    160 xs83 ys83 164027263 (opens xs83) (succProd xs83) xs83.prod (cands xs83 164027263) = true := by
  decide +kernel

theorem closed83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs83 ys83 164027263 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation83

def xs84 : List ℕ := [67108351, 1281463, 524287, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys84 : List ℕ := [98554111, 33292033, 27046681, 19388251, 16777183, 13631383, 4194271, 3300127, 2289247, 1491403, 1397761, 1241551, 1048573, 1048447, 1015423, 851863, 770047, 625663, 572311, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation84 : search []
    160 xs84 ys84 67108351 (opens xs84) (succProd xs84) xs84.prod (cands xs84 67108351) = true := by
  decide +kernel

theorem closed84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs84 ys84 67108351 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation84

def xs85 : List ℕ := [1281463, 524287, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys85 : List ℕ := [33292033, 27046681, 19388251, 16777183, 13631383, 4194271, 3300127, 2289247, 1491403, 1397761, 1241551, 1048573, 1048447, 1015423, 851863, 770047, 625663, 572311, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation85 : search [(xs82, ys82, 128958847), (xs83, ys83, 164027263), (xs84, ys84, 67108351)]
    160 xs85 ys85 41006785 (opens xs85) (succProd xs85) xs85.prod (cands xs85 41006785) = true := by
  decide +kernel

theorem closed85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs85 ys85 41006785 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed82 C
    · exact closed83 C
    · exact closed84 C
    ) _ _ _ _ (by decide) evaluation85

def xs86 : List ℕ := [524287, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys86 : List ℕ := [1397761, 1281463, 1241551, 1048573, 1048447, 1015423, 851863, 770047, 625663, 572311, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation86 : search []
    160 xs86 ys86 1048573 (opens xs86) (succProd xs86) xs86.prod (cands xs86 1048573) = true := by
  decide +kernel

theorem closed86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs86 ys86 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation86

def xs87 : List ℕ := [524287, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys87 : List ℕ := [1241551, 1048573, 1048447, 1015423, 851863, 770047, 625663, 572311, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation87 : search [(xs81, ys81, 66584065), (xs85, ys85, 41006785), (xs86, ys86, 1048573)]
    160 xs87 ys87 1048573 (opens xs87) (succProd xs87) xs87.prod (cands xs87 1048573) = true := by
  decide +kernel

theorem closed87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs87 ys87 1048573 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed81 C
    · exact closed85 C
    · exact closed86 C
    ) _ _ _ _ (by decide) evaluation87

def xs88 : List ℕ := [770047, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys88 : List ℕ := [851863, 625663, 572311, 524287, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation88 : search []
    160 xs88 ys88 770047 (opens xs88) (succProd xs88) xs88.prod (cands xs88 770047) = true := by
  decide +kernel

theorem closed88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs88 ys88 770047 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation88

def xs89 : List ℕ := [164027263, 1281463, 1048447, 1015423, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys89 : List ℕ := [1431308287, 865599487, 525558511, 257917441, 160169983, 109051903, 109038487, 105603991, 67108351, 33292033, 13631383, 8123383, 4194271, 2289247, 2096893, 1397761, 1241551, 851863, 770047, 625663, 572311, 524287, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation89 : search []
    160 xs89 ys89 1312218097 (opens xs89) (succProd xs89) xs89.prod (cands xs89 1312218097) = true := by
  decide +kernel

theorem closed89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs89 ys89 1312218097 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation89

def xs90 : List ℕ := [1281463, 1048447, 1015423, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys90 : List ℕ := [109051903, 109038487, 105603991, 67108351, 33292033, 13631383, 8123383, 4194271, 2289247, 2096893, 1397761, 1241551, 851863, 770047, 625663, 572311, 524287, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation90 : search [(xs89, ys89, 1312218097)]
    160 xs90 ys90 82013569 (opens xs90) (succProd xs90) xs90.prod (cands xs90 82013569) = true := by
  decide +kernel

theorem closed90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs90 ys90 82013569 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed89 C
    ) _ _ _ _ (by decide) evaluation90

def xs91 : List ℕ := [1048447, 1015423, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys91 : List ℕ := [1241551, 851863, 770047, 625663, 572311, 524287, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation91 : search [(xs90, ys90, 82013569)]
    160 xs91 ys91 1048447 (opens xs91) (succProd xs91) xs91.prod (cands xs91 1048447) = true := by
  decide +kernel

theorem closed91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs91 ys91 1048447 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed90 C
    ) _ _ _ _ (by decide) evaluation91

def xs92 : List ℕ := [1281463, 1015423, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys92 : List ℕ := [1241551, 1048447, 851863, 770047, 625663, 572311, 524287, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation92 : search []
    160 xs92 ys92 1281463 (opens xs92) (succProd xs92) xs92.prod (cands xs92 1281463) = true := by
  decide +kernel

theorem closed92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs92 ys92 1281463 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation92

def xs93 : List ℕ := [4194271, 1397761, 1281463, 1048447, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys93 : List ℕ := [19388251, 3300127, 2795521, 2096893, 1491403, 1241551, 1015423, 851863, 770047, 625663, 572311, 524287, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation93 : search []
    160 xs93 ys93 33554161 (opens xs93) (succProd xs93) xs93.prod (cands xs93 33554161) = true := by
  decide +kernel

theorem closed93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs93 ys93 33554161 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation93

def xs94 : List ℕ := [1281463, 1048447, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys94 : List ℕ := [1397761, 1241551, 1015423, 851863, 770047, 625663, 572311, 524287, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation94 : search []
    160 xs94 ys94 1281463 (opens xs94) (succProd xs94) xs94.prod (cands xs94 1281463) = true := by
  decide +kernel

theorem closed94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs94 ys94 1281463 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation94

def xs95 : List ℕ := [1397761, 1048447, 160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys95 : List ℕ := [1281463, 1241551, 1015423, 851863, 770047, 625663, 572311, 524287, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation95 : search []
    160 xs95 ys95 1397761 (opens xs95) (succProd xs95) xs95.prod (cands xs95 1397761) = true := by
  decide +kernel

theorem closed95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs95 ys95 1397761 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation95

def xs96 : List ℕ := [160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys96 : List ℕ := [1048447, 1015423, 851863, 770047, 625663, 572311, 524287, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation96 : search []
    160 xs96 ys96 640729 (opens xs96) (succProd xs96) xs96.prod (cands xs96 640729) = true := by
  decide +kernel

theorem closed96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs96 ys96 640729 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation96

def xs97 : List ℕ := [160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys97 : List ℕ := [770047, 625663, 572311, 524287, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation97 : search [(xs91, ys91, 1048447), (xs92, ys92, 1281463), (xs93, ys93, 33554161), (xs94, ys94, 1281463), (xs95, ys95, 1397761), (xs96, ys96, 640729)]
    160 xs97 ys97 640729 (opens xs97) (succProd xs97) xs97.prod (cands xs97 640729) = true := by
  decide +kernel

theorem closed97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs97 ys97 640729 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed91 C
    · exact closed92 C
    · exact closed93 C
    · exact closed94 C
    · exact closed95 C
    · exact closed96 C
    ) _ _ _ _ (by decide) evaluation97

def xs98 : List ℕ := [160183, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys98 : List ℕ := [572311, 524287, 262111, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation98 : search [(xs88, ys88, 770047), (xs97, ys97, 640729)]
    160 xs98 ys98 320365 (opens xs98) (succProd xs98) xs98.prod (cands xs98 320365) = true := by
  decide +kernel

theorem closed98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs98 ys98 320365 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed88 C
    · exact closed97 C
    ) _ _ _ _ (by decide) evaluation98

def xs99 : List ℕ := [536866807, 67108351, 41007103, 770047, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys99 : List ℕ := [2130434143, 1730977741, 1676465023, 1431308287, 1135037773, 872413567, 865599487, 195591937, 128958847, 109051903, 33292033, 16777183, 13631383, 8329567, 5085841, 4194271, 3300127, 2562943, 2289247, 2082391, 1397761, 1048573, 1015423, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation99 : search []
    160 xs99 ys99 2147467225 (opens xs99) (succProd xs99) xs99.prod (cands xs99 2147467225) = true := by
  decide +kernel

theorem closed99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs99 ys99 2147467225 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation99

def xs100 : List ℕ := [536866807, 67108351, 41007103, 770047, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys100 : List ℕ := [1135037773, 872413567, 865599487, 195591937, 128958847, 109051903, 33292033, 16777183, 13631383, 8329567, 5085841, 4194271, 3300127, 2562943, 2289247, 2082391, 1397761, 1048573, 1015423, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation100 : search [(xs99, ys99, 2147467225)]
    160 xs100 ys100 1073733613 (opens xs100) (succProd xs100) xs100.prod (cands xs100 1073733613) = true := by
  decide +kernel

theorem closed100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs100 ys100 1073733613 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed99 C
    ) _ _ _ _ (by decide) evaluation100

def xs101 : List ℕ := [41007103, 770047, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys101 : List ℕ := [33292033, 16777183, 13631383, 8329567, 5085841, 4194271, 3300127, 2562943, 2289247, 2082391, 1397761, 1048573, 1015423, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation101 : search [(xs100, ys100, 1073733613)]
    160 xs101 ys101 41007103 (opens xs101) (succProd xs101) xs101.prod (cands xs101 41007103) = true := by
  decide +kernel

theorem closed101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs101 ys101 41007103 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed100 C
    ) _ _ _ _ (by decide) evaluation101

def xs102 : List ℕ := [16777183, 3764323, 1015423, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys102 : List ℕ := [30114583, 13631383, 8123383, 4194271, 2562943, 2289247, 2082391, 1397761, 1241551, 1048573, 770047, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation102 : search []
    160 xs102 ys102 16777183 (opens xs102) (succProd xs102) xs102.prod (cands xs102 16777183) = true := by
  decide +kernel

theorem closed102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs102 ys102 16777183 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation102

def xs103 : List ℕ := [41007103, 33554167, 16777183, 4194271, 1015423, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys103 : List ℕ := [865599487, 525558511, 257917441, 160169983, 109051903, 105603991, 8329567, 8123383, 5085841, 3764323, 2562943, 2289247, 2082391, 1397761, 1241551, 1048573, 770047, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation103 : search []
    160 xs103 ys103 656113633 (opens xs103) (succProd xs103) xs103.prod (cands xs103 656113633) = true := by
  decide +kernel

theorem closed103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs103 ys103 656113633 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation103

def xs104 : List ℕ := [4194271, 1015423, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys104 : List ℕ := [5085841, 3764323, 2562943, 2289247, 2082391, 1397761, 1241551, 1048573, 770047, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation104 : search [(xs103, ys103, 656113633)]
    160 xs104 ys104 4194271 (opens xs104) (succProd xs104) xs104.prod (cands xs104 4194271) = true := by
  decide +kernel

theorem closed104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs104 ys104 4194271 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed103 C
    ) _ _ _ _ (by decide) evaluation104

def xs105 : List ℕ := [1015423, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys105 : List ℕ := [4194271, 3764323, 2562943, 2289247, 2082391, 1397761, 1241551, 1048573, 770047, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation105 : search []
    160 xs105 ys105 4061689 (opens xs105) (succProd xs105) xs105.prod (cands xs105 4061689) = true := by
  decide +kernel

theorem closed105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs105 ys105 4061689 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation105

def xs106 : List ℕ := [1048573, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys106 : List ℕ := [3764323, 3300127, 2562943, 2289247, 2082391, 1491403, 1397761, 1241551, 1015423, 770047, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation106 : search []
    160 xs106 ys106 2097145 (opens xs106) (succProd xs106) xs106.prod (cands xs106 2097145) = true := by
  decide +kernel

theorem closed106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs106 ys106 2097145 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation106

def xs107 : List ℕ := [2795521, 1397761, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys107 : List ℕ := [4194271, 3764323, 3300127, 2562943, 2082391, 1491403, 1241551, 1048573, 1015423, 770047, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation107 : search []
    160 xs107 ys107 5591041 (opens xs107) (succProd xs107) xs107.prod (cands xs107 5591041) = true := by
  decide +kernel

theorem closed107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs107 ys107 5591041 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation107

def xs108 : List ℕ := [2795521, 1397761, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys108 : List ℕ := [3300127, 2562943, 2082391, 1491403, 1241551, 1048573, 1015423, 770047, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation108 : search [(xs107, ys107, 5591041)]
    160 xs108 ys108 2795521 (opens xs108) (succProd xs108) xs108.prod (cands xs108 2795521) = true := by
  decide +kernel

theorem closed108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs108 ys108 2795521 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed107 C
    ) _ _ _ _ (by decide) evaluation108

def xs109 : List ℕ := [1397761, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys109 : List ℕ := [2795521, 2562943, 2082391, 1491403, 1241551, 1048573, 1015423, 770047, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation109 : search []
    160 xs109 ys109 2795521 (opens xs109) (succProd xs109) xs109.prod (cands xs109 2795521) = true := by
  decide +kernel

theorem closed109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs109 ys109 2795521 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation109

def xs110 : List ℕ := [1491403, 524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys110 : List ℕ := [2289247, 2082391, 1397761, 1241551, 1048573, 1015423, 770047, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation110 : search []
    160 xs110 ys110 1491403 (opens xs110) (succProd xs110) xs110.prod (cands xs110 1491403) = true := by
  decide +kernel

theorem closed110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs110 ys110 1491403 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation110

def xs111 : List ℕ := [524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys111 : List ℕ := [1491403, 1397761, 1241551, 1048573, 1015423, 770047, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation111 : search []
    160 xs111 ys111 1048573 (opens xs111) (succProd xs111) xs111.prod (cands xs111 1048573) = true := by
  decide +kernel

theorem closed111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs111 ys111 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation111

def xs112 : List ℕ := [524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys112 : List ℕ := [1241551, 1048573, 1015423, 770047, 625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation112 : search [(xs108, ys108, 2795521), (xs109, ys109, 2795521), (xs110, ys110, 1491403), (xs111, ys111, 1048573)]
    160 xs112 ys112 1048573 (opens xs112) (succProd xs112) xs112.prod (cands xs112 1048573) = true := by
  decide +kernel

theorem closed112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs112 ys112 1048573 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed108 C
    · exact closed109 C
    · exact closed110 C
    · exact closed111 C
    ) _ _ _ _ (by decide) evaluation112

def xs113 : List ℕ := [524287, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys113 : List ℕ := [625663, 572311, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation113 : search [(xs101, ys101, 41007103), (xs102, ys102, 16777183), (xs104, ys104, 4194271), (xs105, ys105, 4061689), (xs106, ys106, 2097145), (xs112, ys112, 1048573)]
    160 xs113 ys113 524287 (opens xs113) (succProd xs113) xs113.prod (cands xs113 524287) = true := by
  decide +kernel

theorem closed113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs113 ys113 524287 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed101 C
    · exact closed102 C
    · exact closed104 C
    · exact closed105 C
    · exact closed106 C
    · exact closed112 C
    ) _ _ _ _ (by decide) evaluation113

def xs114 : List ℕ := [1015423, 572311, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys114 : List ℕ := [1144621, 770047, 524287, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation114 : search []
    160 xs114 ys114 2030845 (opens xs114) (succProd xs114) xs114.prod (cands xs114 2030845) = true := by
  decide +kernel

theorem closed114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs114 ys114 2030845 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation114

def xs115 : List ℕ := [625663, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys115 : List ℕ := [572311, 524287, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation115 : search []
    160 xs115 ys115 625663 (opens xs115) (succProd xs115) xs115.prod (cands xs115 625663) = true := by
  decide +kernel

theorem closed115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs115 ys115 625663 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation115

def xs116 : List ℕ := [1015423, 770047, 524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys116 : List ℕ := [625663, 572311, 524287, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation116 : search []
    160 xs116 ys116 1015423 (opens xs116) (succProd xs116) xs116.prod (cands xs116 1015423) = true := by
  decide +kernel

theorem closed116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs116 ys116 1015423 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation116

def xs117 : List ℕ := [524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys117 : List ℕ := [770047, 625663, 572311, 524287, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation117 : search []
    160 xs117 ys117 524221 (opens xs117) (succProd xs117) xs117.prod (cands xs117 524221) = true := by
  decide +kernel

theorem closed117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs117 ys117 524221 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation117

def xs118 : List ℕ := [524221, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys118 : List ℕ := [524287, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation118 : search [(xs114, ys114, 2030845), (xs115, ys115, 625663), (xs116, ys116, 1015423), (xs117, ys117, 524221)]
    160 xs118 ys118 524221 (opens xs118) (succProd xs118) xs118.prod (cands xs118 524221) = true := by
  decide +kernel

theorem closed118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs118 ys118 524221 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed114 C
    · exact closed115 C
    · exact closed116 C
    · exact closed117 C
    ) _ _ _ _ (by decide) evaluation118

def xs119 : List ℕ := [1015423, 572311, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys119 : List ℕ := [2562943, 1144621, 1048573, 770047, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation119 : search []
    160 xs119 ys119 2030845 (opens xs119) (succProd xs119) xs119.prod (cands xs119 2030845) = true := by
  decide +kernel

theorem closed119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs119 ys119 2030845 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation119

def xs120 : List ℕ := [572311, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys120 : List ℕ := [1048573, 1015423, 770047, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation120 : search []
    160 xs120 ys120 1144621 (opens xs120) (succProd xs120) xs120.prod (cands xs120 1144621) = true := by
  decide +kernel

theorem closed120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs120 ys120 1144621 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation120

def xs121 : List ℕ := [572311, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys121 : List ℕ := [770047, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation121 : search [(xs119, ys119, 2030845), (xs120, ys120, 1144621)]
    160 xs121 ys121 572311 (opens xs121) (succProd xs121) xs121.prod (cands xs121 572311) = true := by
  decide +kernel

theorem closed121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs121 ys121 572311 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed119 C
    · exact closed120 C
    ) _ _ _ _ (by decide) evaluation121

def xs122 : List ℕ := [1015423, 625663, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys122 : List ℕ := [1397761, 1048573, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation122 : search []
    160 xs122 ys122 2030845 (opens xs122) (succProd xs122) xs122.prod (cands xs122 2030845) = true := by
  decide +kernel

theorem closed122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs122 ys122 2030845 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation122

def xs123 : List ℕ := [1048573, 1015423, 770047, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys123 : List ℕ := [67108351, 41007103, 33292033, 13631383, 8329567, 8123383, 5085841, 4194271, 2562943, 2289247, 2082391, 1397761, 625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation123 : search []
    160 xs123 ys123 67108609 (opens xs123) (succProd xs123) xs123.prod (cands xs123 67108609) = true := by
  decide +kernel

theorem closed123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs123 ys123 67108609 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation123

def xs124 : List ℕ := [2289247, 1015423, 770047, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys124 : List ℕ := [2082391, 1397761, 1048573, 625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation124 : search []
    160 xs124 ys124 2289247 (opens xs124) (succProd xs124) xs124.prod (cands xs124 2289247) = true := by
  decide +kernel

theorem closed124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs124 ys124 2289247 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation124

def xs125 : List ℕ := [1015423, 770047, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys125 : List ℕ := [1048573, 625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation125 : search [(xs124, ys124, 2289247)]
    160 xs125 ys125 1015423 (opens xs125) (succProd xs125) xs125.prod (cands xs125 1015423) = true := by
  decide +kernel

theorem closed125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs125 ys125 1015423 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed124 C
    ) _ _ _ _ (by decide) evaluation125

def xs126 : List ℕ := [1397761, 770047, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys126 : List ℕ := [1048573, 1015423, 625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation126 : search []
    160 xs126 ys126 1397761 (opens xs126) (succProd xs126) xs126.prod (cands xs126 1397761) = true := by
  decide +kernel

theorem closed126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs126 ys126 1397761 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation126

def xs127 : List ℕ := [770047, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys127 : List ℕ := [1015423, 625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation127 : search [(xs126, ys126, 1397761)]
    160 xs127 ys127 770047 (opens xs127) (succProd xs127) xs127.prod (cands xs127 770047) = true := by
  decide +kernel

theorem closed127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs127 ys127 770047 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed126 C
    ) _ _ _ _ (by decide) evaluation127

def xs128 : List ℕ := [1397761, 1048573, 1015423, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys128 : List ℕ := [2562943, 2082391, 1241551, 770047, 625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation128 : search []
    160 xs128 ys128 2795521 (opens xs128) (succProd xs128) xs128.prod (cands xs128 2795521) = true := by
  decide +kernel

theorem closed128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs128 ys128 2795521 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation128

def xs129 : List ℕ := [1048573, 1015423, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys129 : List ℕ := [1241551, 770047, 625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation129 : search [(xs128, ys128, 2795521)]
    160 xs129 ys129 1048573 (opens xs129) (succProd xs129) xs129.prod (cands xs129 1048573) = true := by
  decide +kernel

theorem closed129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs129 ys129 1048573 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed128 C
    ) _ _ _ _ (by decide) evaluation129

def xs130 : List ℕ := [1397761, 1015423, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys130 : List ℕ := [1241551, 1048573, 770047, 625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation130 : search []
    160 xs130 ys130 1397761 (opens xs130) (succProd xs130) xs130.prod (cands xs130 1397761) = true := by
  decide +kernel

theorem closed130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs130 ys130 1397761 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation130

def xs131 : List ℕ := [1491403, 1397761, 1048573, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys131 : List ℕ := [1241551, 1015423, 770047, 625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation131 : search []
    160 xs131 ys131 1491403 (opens xs131) (succProd xs131) xs131.prod (cands xs131 1491403) = true := by
  decide +kernel

theorem closed131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs131 ys131 1491403 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation131

def xs132 : List ℕ := [1048573, 524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys132 : List ℕ := [1241551, 1015423, 770047, 625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation132 : search [(xs131, ys131, 1491403)]
    160 xs132 ys132 1048573 (opens xs132) (succProd xs132) xs132.prod (cands xs132 1048573) = true := by
  decide +kernel

theorem closed132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs132 ys132 1048573 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed131 C
    ) _ _ _ _ (by decide) evaluation132

def xs133 : List ℕ := [524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys133 : List ℕ := [1241551, 1048573, 1015423, 770047, 625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation133 : search []
    160 xs133 ys133 1048573 (opens xs133) (succProd xs133) xs133.prod (cands xs133 1048573) = true := by
  decide +kernel

theorem closed133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs133 ys133 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation133

def xs134 : List ℕ := [524287, 262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys134 : List ℕ := [625663, 572311, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation134 : search [(xs123, ys123, 67108609), (xs125, ys125, 1015423), (xs127, ys127, 770047), (xs129, ys129, 1048573), (xs130, ys130, 1397761), (xs132, ys132, 1048573), (xs133, ys133, 1048573)]
    160 xs134 ys134 524287 (opens xs134) (succProd xs134) xs134.prod (cands xs134 524287) = true := by
  decide +kernel

theorem closed134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs134 ys134 524287 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed123 C
    · exact closed125 C
    · exact closed127 C
    · exact closed129 C
    · exact closed130 C
    · exact closed132 C
    · exact closed133 C
    ) _ _ _ _ (by decide) evaluation134

def xs135 : List ℕ := [262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys135 : List ℕ := [625663, 572311, 524287, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation135 : search []
    160 xs135 ys135 524221 (opens xs135) (succProd xs135) xs135.prod (cands xs135 524221) = true := by
  decide +kernel

theorem closed135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs135 ys135 524221 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation135

def xs136 : List ℕ := [262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys136 : List ℕ := [524287, 524221, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation136 : search [(xs135, ys135, 524221)]
    160 xs136 ys136 524221 (opens xs136) (succProd xs136) xs136.prod (cands xs136 524221) = true := by
  decide +kernel

theorem closed136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs136 ys136 524221 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed135 C
    ) _ _ _ _ (by decide) evaluation136

def xs137 : List ℕ := [1048573, 1048447, 1015423, 770047, 572311, 524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys137 : List ℕ := [262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation137 : search []
    160 xs137 ys137 1048573 (opens xs137) (succProd xs137) xs137.prod (cands xs137 1048573) = true := by
  decide +kernel

theorem closed137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs137 ys137 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation137

def xs138 : List ℕ := [1015423, 770047, 572311, 524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys138 : List ℕ := [262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation138 : search [(xs137, ys137, 1048573)]
    160 xs138 ys138 1015423 (opens xs138) (succProd xs138) xs138.prod (cands xs138 1015423) = true := by
  decide +kernel

theorem closed138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs138 ys138 1015423 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed137 C
    ) _ _ _ _ (by decide) evaluation138

def xs139 : List ℕ := [572311, 524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys139 : List ℕ := [770047, 262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation139 : search []
    160 xs139 ys139 572311 (opens xs139) (succProd xs139) xs139.prod (cands xs139 572311) = true := by
  decide +kernel

theorem closed139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs139 ys139 572311 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation139

def xs140 : List ℕ := [1015423, 625663, 524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys140 : List ℕ := [572311, 262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation140 : search []
    160 xs140 ys140 1015423 (opens xs140) (succProd xs140) xs140.prod (cands xs140 1015423) = true := by
  decide +kernel

theorem closed140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs140 ys140 1015423 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation140

def xs141 : List ℕ := [1048573, 1048447, 1015423, 770047, 524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys141 : List ℕ := [851863, 625663, 572311, 262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation141 : search []
    160 xs141 ys141 1048573 (opens xs141) (succProd xs141) xs141.prod (cands xs141 1048573) = true := by
  decide +kernel

theorem closed141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs141 ys141 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation141

def xs142 : List ℕ := [1015423, 770047, 524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys142 : List ℕ := [851863, 625663, 572311, 262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation142 : search [(xs141, ys141, 1048573)]
    160 xs142 ys142 1015423 (opens xs142) (succProd xs142) xs142.prod (cands xs142 1015423) = true := by
  decide +kernel

theorem closed142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs142 ys142 1015423 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed141 C
    ) _ _ _ _ (by decide) evaluation142

def xs143 : List ℕ := [1048447, 770047, 524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys143 : List ℕ := [1015423, 851863, 625663, 572311, 262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation143 : search []
    160 xs143 ys143 1048447 (opens xs143) (succProd xs143) xs143.prod (cands xs143 1048447) = true := by
  decide +kernel

theorem closed143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs143 ys143 1048447 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation143

def xs144 : List ℕ := [1048447, 1015423, 524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys144 : List ℕ := [851863, 770047, 625663, 572311, 262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation144 : search []
    160 xs144 ys144 1048447 (opens xs144) (succProd xs144) xs144.prod (cands xs144 1048447) = true := by
  decide +kernel

theorem closed144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs144 ys144 1048447 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation144

def xs145 : List ℕ := [1048573, 1048447, 524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys145 : List ℕ := [1015423, 851863, 770047, 625663, 572311, 262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation145 : search []
    160 xs145 ys145 1048573 (opens xs145) (succProd xs145) xs145.prod (cands xs145 1048573) = true := by
  decide +kernel

theorem closed145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs145 ys145 1048573 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation145

def xs146 : List ℕ := [524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys146 : List ℕ := [1015423, 851863, 770047, 625663, 572311, 262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation146 : search [(xs145, ys145, 1048573)]
    160 xs146 ys146 524287 (opens xs146) (succProd xs146) xs146.prod (cands xs146 524287) = true := by
  decide +kernel

theorem closed146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs146 ys146 524287 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed145 C
    ) _ _ _ _ (by decide) evaluation146

def xs147 : List ℕ := [524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys147 : List ℕ := [770047, 625663, 572311, 262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation147 : search [(xs144, ys144, 1048447), (xs146, ys146, 524287)]
    160 xs147 ys147 524287 (opens xs147) (succProd xs147) xs147.prod (cands xs147 524287) = true := by
  decide +kernel

theorem closed147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs147 ys147 524287 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed144 C
    · exact closed146 C
    ) _ _ _ _ (by decide) evaluation147

def xs148 : List ℕ := [524287, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys148 : List ℕ := [572311, 262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation148 : search [(xs140, ys140, 1015423), (xs142, ys142, 1015423), (xs143, ys143, 1048447), (xs147, ys147, 524287)]
    160 xs148 ys148 524287 (opens xs148) (succProd xs148) xs148.prod (cands xs148 524287) = true := by
  decide +kernel

theorem closed148 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs148 ys148 524287 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed140 C
    · exact closed142 C
    · exact closed143 C
    · exact closed147 C
    ) _ _ _ _ (by decide) evaluation148

def xs149 : List ℕ := [131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys149 : List ℕ := [625663, 572311, 524287, 262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation149 : search []
    160 xs149 ys149 524281 (opens xs149) (succProd xs149) xs149.prod (cands xs149 524281) = true := by
  decide +kernel

theorem closed149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs149 ys149 524281 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation149

def xs150 : List ℕ := [131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys150 : List ℕ := [262111, 160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation150 : search [(xs138, ys138, 1015423), (xs139, ys139, 572311), (xs148, ys148, 524287), (xs149, ys149, 524281)]
    160 xs150 ys150 524281 (opens xs150) (succProd xs150) xs150.prod (cands xs150 524281) = true := by
  decide +kernel

theorem closed150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs150 ys150 524281 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed138 C
    · exact closed139 C
    · exact closed148 C
    · exact closed149 C
    ) _ _ _ _ (by decide) evaluation150

def xs151 : List ℕ := [131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys151 : List ℕ := [160183, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation151 : search [(xs113, ys113, 524287), (xs118, ys118, 524221), (xs121, ys121, 572311), (xs122, ys122, 2030845), (xs134, ys134, 524287), (xs136, ys136, 524221), (xs150, ys150, 524281)]
    160 xs151 ys151 131071 (opens xs151) (succProd xs151) xs151.prod (cands xs151 131071) = true := by
  decide +kernel

theorem closed151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs151 ys151 131071 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed113 C
    · exact closed118 C
    · exact closed121 C
    · exact closed122 C
    · exact closed134 C
    · exact closed136 C
    · exact closed150 C
    ) _ _ _ _ (by decide) evaluation151

def xs152 : List ℕ := [164027263, 1281463, 1048573, 1015423, 524287, 524221, 262111, 160183, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys152 : List ℕ := [865599487, 525558511, 436206367, 257917441, 160169983, 109051903, 105603991, 8123383, 2289247, 1397761, 1241551, 770047, 625663, 572311, 131071, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation152 : search []
    160 xs152 ys152 1312218097 (opens xs152) (succProd xs152) xs152.prod (cands xs152 1312218097) = true := by
  decide +kernel

theorem closed152 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs152 ys152 1312218097 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation152

def xs153 : List ℕ := [1281463, 1048573, 1015423, 524287, 524221, 262111, 160183, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys153 : List ℕ := [109051903, 105603991, 8123383, 2289247, 1397761, 1241551, 770047, 625663, 572311, 131071, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation153 : search [(xs152, ys152, 1312218097)]
    160 xs153 ys153 82013569 (opens xs153) (succProd xs153) xs153.prod (cands xs153 82013569) = true := by
  decide +kernel

theorem closed153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs153 ys153 82013569 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed152 C
    ) _ _ _ _ (by decide) evaluation153

def xs154 : List ℕ := [524287, 524221, 262111, 160183, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys154 : List ℕ := [770047, 625663, 572311, 131071, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation154 : search [(xs153, ys153, 82013569)]
    160 xs154 ys154 524287 (opens xs154) (succProd xs154) xs154.prod (cands xs154 524287) = true := by
  decide +kernel

theorem closed154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs154 ys154 524287 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed153 C
    ) _ _ _ _ (by decide) evaluation154

def xs155 : List ℕ := [524221, 262111, 160183, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys155 : List ℕ := [131071, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation155 : search [(xs154, ys154, 524287)]
    160 xs155 ys155 524221 (opens xs155) (succProd xs155) xs155.prod (cands xs155 524221) = true := by
  decide +kernel

theorem closed155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs155 ys155 524221 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed154 C
    ) _ _ _ _ (by decide) evaluation155

def xs156 : List ℕ := [524287, 262111, 160183, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys156 : List ℕ := [625663, 572311, 524221, 131071, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation156 : search []
    160 xs156 ys156 524287 (opens xs156) (succProd xs156) xs156.prod (cands xs156 524287) = true := by
  decide +kernel

theorem closed156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs156 ys156 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation156

def xs157 : List ℕ := [524287, 262111, 160183, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys157 : List ℕ := [524221, 131071, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation157 : search [(xs156, ys156, 524287)]
    160 xs157 ys157 524287 (opens xs157) (succProd xs157) xs157.prod (cands xs157 524287) = true := by
  decide +kernel

theorem closed157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs157 ys157 524287 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed156 C
    ) _ _ _ _ (by decide) evaluation157

def xs158 : List ℕ := [524287, 160183, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys158 : List ℕ := [770047, 625663, 572311, 262111, 131071, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation158 : search []
    160 xs158 ys158 524287 (opens xs158) (succProd xs158) xs158.prod (cands xs158 524287) = true := by
  decide +kernel

theorem closed158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs158 ys158 524287 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation158

def xs159 : List ℕ := [524287, 160183, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys159 : List ℕ := [572311, 262111, 131071, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation159 : search [(xs158, ys158, 524287)]
    160 xs159 ys159 524287 (opens xs159) (succProd xs159) xs159.prod (cands xs159 524287) = true := by
  decide +kernel

theorem closed159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs159 ys159 524287 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed158 C
    ) _ _ _ _ (by decide) evaluation159

def xs160 : List ℕ := [160183, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys160 : List ℕ := [262111, 131071, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation160 : search [(xs159, ys159, 524287)]
    160 xs160 ys160 320365 (opens xs160) (succProd xs160) xs160.prod (cands xs160 320365) = true := by
  decide +kernel

theorem closed160 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs160 ys160 320365 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed159 C
    ) _ _ _ _ (by decide) evaluation160

def xs161 : List ℕ := [524221, 262111, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys161 : List ℕ := [160183, 131071, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation161 : search []
    160 xs161 ys161 524221 (opens xs161) (succProd xs161) xs161.prod (cands xs161 524221) = true := by
  decide +kernel

theorem closed161 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs161 ys161 524221 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation161

def xs162 : List ℕ := [20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys162 : List ℕ := [160183, 131071, 63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation162 : search [(xs161, ys161, 524221)]
    160 xs162 ys162 160177 (opens xs162) (succProd xs162) xs162.prod (cands xs162 160177) = true := by
  decide +kernel

theorem closed162 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs162 ys162 160177 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed161 C
    ) _ _ _ _ (by decide) evaluation162

def xs163 : List ℕ := [20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys163 : List ℕ := [63463, 39103, 16381, 3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation163 : search [(xs87, ys87, 1048573), (xs98, ys98, 320365), (xs151, ys151, 131071), (xs155, ys155, 524221), (xs157, ys157, 524287), (xs160, ys160, 320365), (xs162, ys162, 160177)]
    160 xs163 ys163 80089 (opens xs163) (succProd xs163) xs163.prod (cands xs163 80089) = true := by
  decide +kernel

theorem closed163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs163 ys163 80089 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed87 C
    · exact closed98 C
    · exact closed151 C
    · exact closed155 C
    · exact closed157 C
    · exact closed160 C
    · exact closed162 C
    ) _ _ _ _ (by decide) evaluation163

def xs164 : List ℕ := [8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys164 : List ℕ := [3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation164 : search [(xs80, ys80, 524287), (xs163, ys163, 80089)]
    160 xs164 ys164 16381 (opens xs164) (succProd xs164) xs164.prod (cands xs164 16381) = true := by
  decide +kernel

theorem closed164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs164 ys164 16381 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed80 C
    · exact closed163 C
    ) _ _ _ _ (by decide) evaluation164

def xs165 : List ℕ := [2503, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys165 : List ℕ := [3301, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation165 : search [(xs164, ys164, 16381)]
    160 xs165 ys165 2503 (opens xs165) (succProd xs165) xs165.prod (cands xs165 2503) = true := by
  decide +kernel

theorem closed165 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs165 ys165 2503 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    · exact closed164 C
    ) _ _ _ _ (by decide) evaluation165

def xs166 : List ℕ := [3301, 313, 157, 127, 79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys166 : List ℕ := [2503, 1117, 751, 103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation166 : search []
    160 xs166 ys166 3301 (opens xs166) (succProd xs166) xs166.prod (cands xs166 3301) = true := by
  decide +kernel

theorem closed166 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs166 ys166 3301 → False :=
  chunk_sound C _ (fun _ _ _ h => absurd h List.not_mem_nil) _ _ _ _ (by decide) evaluation166

def xs167 : List ℕ := [79, 31, 5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys167 : List ℕ := [103, 61, 3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation167 : search [(xs39, ys39, 4465), (xs76, ys76, 3301), (xs165, ys165, 2503), (xs166, ys166, 3301)]
    160 xs167 ys167 79 (opens xs167) (succProd xs167) xs167.prod (cands xs167 79) = true := by
  decide +kernel

theorem closed167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs167 ys167 79 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed39 C
    · exact closed76 C
    · exact closed165 C
    · exact closed166 C
    ) _ _ _ _ (by decide) evaluation167

def xs168 : List ℕ := [5, 7, 11, 13, 17, 23, 43, 47, 137, 547]
def ys168 : List ℕ := [3, 19, 991, 1663]

set_option maxHeartbeats 0 in
theorem evaluation168 : search [(xs24, ys24, 313), (xs34, ys34, 61), (xs37, ys37, 103), (xs167, ys167, 79)]
    160 xs168 ys168 19 (opens xs168) (succProd xs168) xs168.prod (cands xs168 19) = true := by
  decide +kernel

theorem closed168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P xs168 ys168 19 → False :=
  chunk_sound C _ (fun X Y N h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact closed24 C
    · exact closed34 C
    · exact closed37 C
    · exact closed167 C
    ) _ _ _ _ (by decide) evaluation168

set_option maxHeartbeats 1000000 in
theorem branch_empty : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → ¬ 19 ∣ n → 47 ∣ n → ¬ 991 ∣ n → ¬ 1663 ∣ n → 43 ∣ n →
    False := by
  intro n h hS he ha h5 h7 h13 h19 h47 h991 h1663 h43
  have lower := unitary_exponent_lower h hS ha
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have hq3 : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have hq5 : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h5, h.2.ne'⟩⟩, by decide⟩
  have hq7 : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h7, h.2.ne'⟩⟩, by decide⟩
  have hq13 : 13 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h13, h.2.ne'⟩⟩, by decide⟩
  have hq47 : 47 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h47, h.2.ne'⟩⟩, by decide⟩
  have hq43 : 43 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h43, h.2.ne'⟩⟩, by decide⟩
  have hq19 : 19 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => h19 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have hq991 : 991 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => h991 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have hq1663 : 1663 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => h1663 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E hq3 hq5 hq7 hq13 hq47 hq43 hq19 hq991 hq1663
  generalize padicValNat 2 n = m at E ha lower
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h17m : 17 ∣ 2 ^ m + 1 := seventeen_dvd_two_pow_add_one ha
  have h547d : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have hq17 := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) h17m
  have hq547 := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  have hq137 := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 hq547 (by norm_num)
  have hq23 := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 hq137 (by norm_num)
  have hq11 := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 hq43 (by norm_num)
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 8 ∣ 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := E ▸ (hd.mul_left _)
    have h2 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)) (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact hq3 (h5 ▸ hp)
  have inside : ∀ x ∈ xs168, x ∈ P := by
    intro x hx
    simp only [xs168, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hm : 64 ≤ m := (by decide : 64 ≤ 332).trans lower
  have e1 : (1 + 3 ^ 7 : ℕ) = 2188 := by norm_num
  have e2 : (3 ^ 7 : ℕ) = 2187 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hc3 p hp hd => S1 c hc hc2 (hn3 hc3) p hp hd
      s3 := fun c hc hc2 hc3 p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hc3) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc3 p hp => S6 c hc hc2 (hn3 hc3) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
      hc17 := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) h17m
      led := hled
      hm := hm }
  refine closed168 C ⟨inside, by decide, fun y hy => ?_, fun p hp hpN => ?_⟩
  · simp only [ys168, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | decide | exact (hq3 hp).elim | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

/-- In particular, zero is a valid exponent bound for this empty branch. -/
theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.H3 :=
  ⟨0, fun n h hs he ha h5 h7 h13 h19 h47 h991 h1663 h43 =>
    (branch_empty n h hs he ha h5 h7 h13 h19 h47 h991 h1663 h43).elim⟩

end OMA.Erdos1052SaturatedSeven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.H3 :=
  OMA.Erdos1052SaturatedSeven.step_proof
