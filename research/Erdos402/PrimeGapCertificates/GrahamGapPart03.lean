import GrahamGapCore

namespace GrahamPrimeGaps.Part03

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num

private theorem prime_509 : Nat.Prime 509 := by
  refine primeOfLucasCertificate 509 2 [(2, 2), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_521 : Nat.Prime 521 := by
  refine primeOfLucasCertificate 521 3 [(2, 3), (5, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_523 : Nat.Prime 523 := by
  refine primeOfLucasCertificate 523 2 [(2, 1), (3, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_541 : Nat.Prime 541 := by
  refine primeOfLucasCertificate 541 2 [(2, 2), (3, 3), (5, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_547 : Nat.Prime 547 := by
  refine primeOfLucasCertificate 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_571 : Nat.Prime 571 := by
  refine primeOfLucasCertificate 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_577 : Nat.Prime 577 := by
  refine primeOfLucasCertificate 577 5 [(2, 6), (3, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_601 : Nat.Prime 601 := by
  refine primeOfLucasCertificate 601 7 [(2, 3), (3, 1), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_613 : Nat.Prime 613 := by
  refine primeOfLucasCertificate 613 2 [(2, 2), (3, 2), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_631 : Nat.Prime 631 := by
  refine primeOfLucasCertificate 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_647 : Nat.Prime 647 := by
  refine primeOfLucasCertificate 647 5 [(2, 1), (17, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_653 : Nat.Prime 653 := by
  refine primeOfLucasCertificate 653 2 [(2, 2), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_659 : Nat.Prime 659 := by
  refine primeOfLucasCertificate 659 2 [(2, 1), (7, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_661 : Nat.Prime 661 := by
  refine primeOfLucasCertificate 661 2 [(2, 2), (3, 1), (5, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_673 : Nat.Prime 673 := by
  refine primeOfLucasCertificate 673 5 [(2, 5), (3, 1), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_677 : Nat.Prime 677 := by
  refine primeOfLucasCertificate 677 2 [(2, 2), (13, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_683 : Nat.Prime 683 := by
  refine primeOfLucasCertificate 683 5 [(2, 1), (11, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_701 : Nat.Prime 701 := by
  refine primeOfLucasCertificate 701 2 [(2, 2), (5, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_719 : Nat.Prime 719 := by
  refine primeOfLucasCertificate 719 11 [(2, 1), (359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩

private theorem prime_733 : Nat.Prime 733 := by
  refine primeOfLucasCertificate 733 6 [(2, 2), (3, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_751 : Nat.Prime 751 := by
  refine primeOfLucasCertificate 751 3 [(2, 1), (3, 1), (5, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_761 : Nat.Prime 761 := by
  refine primeOfLucasCertificate 761 6 [(2, 3), (5, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_797 : Nat.Prime 797 := by
  refine primeOfLucasCertificate 797 2 [(2, 2), (199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩

private theorem prime_809 : Nat.Prime 809 := by
  refine primeOfLucasCertificate 809 3 [(2, 3), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_829 : Nat.Prime 829 := by
  refine primeOfLucasCertificate 829 2 [(2, 2), (3, 2), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_877 : Nat.Prime 877 := by
  refine primeOfLucasCertificate 877 2 [(2, 2), (3, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_881 : Nat.Prime 881 := by
  refine primeOfLucasCertificate 881 3 [(2, 4), (5, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_883 : Nat.Prime 883 := by
  refine primeOfLucasCertificate 883 2 [(2, 1), (3, 2), (7, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_911 : Nat.Prime 911 := by
  refine primeOfLucasCertificate 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_941 : Nat.Prime 941 := by
  refine primeOfLucasCertificate 941 2 [(2, 2), (5, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_953 : Nat.Prime 953 := by
  refine primeOfLucasCertificate 953 3 [(2, 3), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_967 : Nat.Prime 967 := by
  refine primeOfLucasCertificate 967 5 [(2, 1), (3, 1), (7, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_971 : Nat.Prime 971 := by
  refine primeOfLucasCertificate 971 6 [(2, 1), (5, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_983 : Nat.Prime 983 := by
  refine primeOfLucasCertificate 983 5 [(2, 1), (491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩

private theorem prime_991 : Nat.Prime 991 := by
  refine primeOfLucasCertificate 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_997 : Nat.Prime 997 := by
  refine primeOfLucasCertificate 997 7 [(2, 2), (3, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_1013 : Nat.Prime 1013 := by
  refine primeOfLucasCertificate 1013 3 [(2, 2), (11, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_1019 : Nat.Prime 1019 := by
  refine primeOfLucasCertificate 1019 2 [(2, 1), (509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩

private theorem prime_1031 : Nat.Prime 1031 := by
  refine primeOfLucasCertificate 1031 14 [(2, 1), (5, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_1039 : Nat.Prime 1039 := by
  refine primeOfLucasCertificate 1039 3 [(2, 1), (3, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_1049 : Nat.Prime 1049 := by
  refine primeOfLucasCertificate 1049 3 [(2, 3), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_1051 : Nat.Prime 1051 := by
  refine primeOfLucasCertificate 1051 7 [(2, 1), (3, 1), (5, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_1061 : Nat.Prime 1061 := by
  refine primeOfLucasCertificate 1061 2 [(2, 2), (5, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_1069 : Nat.Prime 1069 := by
  refine primeOfLucasCertificate 1069 6 [(2, 2), (3, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_1097 : Nat.Prime 1097 := by
  refine primeOfLucasCertificate 1097 3 [(2, 3), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_1103 : Nat.Prime 1103 := by
  refine primeOfLucasCertificate 1103 5 [(2, 1), (19, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_1123 : Nat.Prime 1123 := by
  refine primeOfLucasCertificate 1123 2 [(2, 1), (3, 1), (11, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1129 : Nat.Prime 1129 := by
  refine primeOfLucasCertificate 1129 11 [(2, 3), (3, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_1151 : Nat.Prime 1151 := by
  refine primeOfLucasCertificate 1151 17 [(2, 1), (5, 2), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_1153 : Nat.Prime 1153 := by
  refine primeOfLucasCertificate 1153 5 [(2, 7), (3, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_1181 : Nat.Prime 1181 := by
  refine primeOfLucasCertificate 1181 7 [(2, 2), (5, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1193 : Nat.Prime 1193 := by
  refine primeOfLucasCertificate 1193 3 [(2, 3), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_1201 : Nat.Prime 1201 := by
  refine primeOfLucasCertificate 1201 11 [(2, 4), (3, 1), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_1249 : Nat.Prime 1249 := by
  refine primeOfLucasCertificate 1249 7 [(2, 5), (3, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_1279 : Nat.Prime 1279 := by
  refine primeOfLucasCertificate 1279 3 [(2, 1), (3, 2), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_1291 : Nat.Prime 1291 := by
  refine primeOfLucasCertificate 1291 2 [(2, 1), (3, 1), (5, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1361 : Nat.Prime 1361 := by
  refine primeOfLucasCertificate 1361 3 [(2, 4), (5, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1381 : Nat.Prime 1381 := by
  refine primeOfLucasCertificate 1381 2 [(2, 2), (3, 1), (5, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_1399 : Nat.Prime 1399 := by
  refine primeOfLucasCertificate 1399 13 [(2, 1), (3, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_1423 : Nat.Prime 1423 := by
  refine primeOfLucasCertificate 1423 3 [(2, 1), (3, 2), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_1429 : Nat.Prime 1429 := by
  refine primeOfLucasCertificate 1429 6 [(2, 2), (3, 1), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1451 : Nat.Prime 1451 := by
  refine primeOfLucasCertificate 1451 2 [(2, 1), (5, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_1483 : Nat.Prime 1483 := by
  refine primeOfLucasCertificate 1483 2 [(2, 1), (3, 1), (13, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_1523 : Nat.Prime 1523 := by
  refine primeOfLucasCertificate 1523 2 [(2, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_1543 : Nat.Prime 1543 := by
  refine primeOfLucasCertificate 1543 5 [(2, 1), (3, 1), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_1559 : Nat.Prime 1559 := by
  refine primeOfLucasCertificate 1559 19 [(2, 1), (19, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_1601 : Nat.Prime 1601 := by
  refine primeOfLucasCertificate 1601 3 [(2, 6), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_1663 : Nat.Prime 1663 := by
  refine primeOfLucasCertificate 1663 3 [(2, 1), (3, 1), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_1693 : Nat.Prime 1693 := by
  refine primeOfLucasCertificate 1693 2 [(2, 2), (3, 2), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_1697 : Nat.Prime 1697 := by
  refine primeOfLucasCertificate 1697 3 [(2, 5), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_1709 : Nat.Prime 1709 := by
  refine primeOfLucasCertificate 1709 3 [(2, 2), (7, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_1783 : Nat.Prime 1783 := by
  refine primeOfLucasCertificate 1783 10 [(2, 1), (3, 4), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_1831 : Nat.Prime 1831 := by
  refine primeOfLucasCertificate 1831 3 [(2, 1), (3, 1), (5, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_1873 : Nat.Prime 1873 := by
  refine primeOfLucasCertificate 1873 10 [(2, 4), (3, 2), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_1889 : Nat.Prime 1889 := by
  refine primeOfLucasCertificate 1889 3 [(2, 5), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1907 : Nat.Prime 1907 := by
  refine primeOfLucasCertificate 1907 2 [(2, 1), (953, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_953, by reduce_mod_char; decide⟩

private theorem prime_2011 : Nat.Prime 2011 := by
  refine primeOfLucasCertificate 2011 3 [(2, 1), (3, 1), (5, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_2039 : Nat.Prime 2039 := by
  refine primeOfLucasCertificate 2039 7 [(2, 1), (1019, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1019, by reduce_mod_char; decide⟩

private theorem prime_2083 : Nat.Prime 2083 := by
  refine primeOfLucasCertificate 2083 2 [(2, 1), (3, 1), (347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_347, by reduce_mod_char; decide⟩

private theorem prime_2111 : Nat.Prime 2111 := by
  refine primeOfLucasCertificate 2111 7 [(2, 1), (5, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_2129 : Nat.Prime 2129 := by
  refine primeOfLucasCertificate 2129 3 [(2, 4), (7, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_2141 : Nat.Prime 2141 := by
  refine primeOfLucasCertificate 2141 2 [(2, 2), (5, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_2161 : Nat.Prime 2161 := by
  refine primeOfLucasCertificate 2161 23 [(2, 4), (3, 3), (5, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_2207 : Nat.Prime 2207 := by
  refine primeOfLucasCertificate 2207 5 [(2, 1), (1103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1103, by reduce_mod_char; decide⟩

private theorem prime_2213 : Nat.Prime 2213 := by
  refine primeOfLucasCertificate 2213 2 [(2, 2), (7, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_2333 : Nat.Prime 2333 := by
  refine primeOfLucasCertificate 2333 2 [(2, 2), (11, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_2399 : Nat.Prime 2399 := by
  refine primeOfLucasCertificate 2399 11 [(2, 1), (11, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_2473 : Nat.Prime 2473 := by
  refine primeOfLucasCertificate 2473 5 [(2, 3), (3, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_2543 : Nat.Prime 2543 := by
  refine primeOfLucasCertificate 2543 5 [(2, 1), (31, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_2711 : Nat.Prime 2711 := by
  refine primeOfLucasCertificate 2711 7 [(2, 1), (5, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_2731 : Nat.Prime 2731 := by
  refine primeOfLucasCertificate 2731 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_2753 : Nat.Prime 2753 := by
  refine primeOfLucasCertificate 2753 3 [(2, 6), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_2797 : Nat.Prime 2797 := by
  refine primeOfLucasCertificate 2797 2 [(2, 2), (3, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_2833 : Nat.Prime 2833 := by
  refine primeOfLucasCertificate 2833 5 [(2, 4), (3, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_2843 : Nat.Prime 2843 := by
  refine primeOfLucasCertificate 2843 2 [(2, 1), (7, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_3067 : Nat.Prime 3067 := by
  refine primeOfLucasCertificate 3067 2 [(2, 1), (3, 1), (7, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_3137 : Nat.Prime 3137 := by
  refine primeOfLucasCertificate 3137 3 [(2, 6), (7, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_3163 : Nat.Prime 3163 := by
  refine primeOfLucasCertificate 3163 3 [(2, 1), (3, 1), (17, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_3203 : Nat.Prime 3203 := by
  refine primeOfLucasCertificate 3203 2 [(2, 1), (1601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1601, by reduce_mod_char; decide⟩

private theorem prime_3319 : Nat.Prime 3319 := by
  refine primeOfLucasCertificate 3319 6 [(2, 1), (3, 1), (7, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_3389 : Nat.Prime 3389 := by
  refine primeOfLucasCertificate 3389 3 [(2, 2), (7, 1), (11, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_3457 : Nat.Prime 3457 := by
  refine primeOfLucasCertificate 3457 7 [(2, 7), (3, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_3461 : Nat.Prime 3461 := by
  refine primeOfLucasCertificate 3461 2 [(2, 2), (5, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_3557 : Nat.Prime 3557 := by
  refine primeOfLucasCertificate 3557 2 [(2, 2), (7, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_3989 : Nat.Prime 3989 := by
  refine primeOfLucasCertificate 3989 2 [(2, 2), (997, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_997, by reduce_mod_char; decide⟩

private theorem prime_4057 : Nat.Prime 4057 := by
  refine primeOfLucasCertificate 4057 5 [(2, 3), (3, 1), (13, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_4259 : Nat.Prime 4259 := by
  refine primeOfLucasCertificate 4259 2 [(2, 1), (2129, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2129, by reduce_mod_char; decide⟩

private theorem prime_4273 : Nat.Prime 4273 := by
  refine primeOfLucasCertificate 4273 5 [(2, 4), (3, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_4337 : Nat.Prime 4337 := by
  refine primeOfLucasCertificate 4337 3 [(2, 4), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_4357 : Nat.Prime 4357 := by
  refine primeOfLucasCertificate 4357 2 [(2, 2), (3, 2), (11, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_4483 : Nat.Prime 4483 := by
  refine primeOfLucasCertificate 4483 2 [(2, 1), (3, 3), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_4567 : Nat.Prime 4567 := by
  refine primeOfLucasCertificate 4567 3 [(2, 1), (3, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_5081 : Nat.Prime 5081 := by
  refine primeOfLucasCertificate 5081 3 [(2, 3), (5, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_5087 : Nat.Prime 5087 := by
  refine primeOfLucasCertificate 5087 5 [(2, 1), (2543, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2543, by reduce_mod_char; decide⟩

private theorem prime_5171 : Nat.Prime 5171 := by
  refine primeOfLucasCertificate 5171 2 [(2, 1), (5, 1), (11, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_5261 : Nat.Prime 5261 := by
  refine primeOfLucasCertificate 5261 2 [(2, 2), (5, 1), (263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩

private theorem prime_5297 : Nat.Prime 5297 := by
  refine primeOfLucasCertificate 5297 3 [(2, 4), (331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩

private theorem prime_5501 : Nat.Prime 5501 := by
  refine primeOfLucasCertificate 5501 2 [(2, 2), (5, 3), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_5507 : Nat.Prime 5507 := by
  refine primeOfLucasCertificate 5507 2 [(2, 1), (2753, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2753, by reduce_mod_char; decide⟩

private theorem prime_5569 : Nat.Prime 5569 := by
  refine primeOfLucasCertificate 5569 13 [(2, 6), (3, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_5591 : Nat.Prime 5591 := by
  refine primeOfLucasCertificate 5591 11 [(2, 1), (5, 1), (13, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_5647 : Nat.Prime 5647 := by
  refine primeOfLucasCertificate 5647 3 [(2, 1), (3, 1), (941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_941, by reduce_mod_char; decide⟩

private theorem prime_5783 : Nat.Prime 5783 := by
  refine primeOfLucasCertificate 5783 7 [(2, 1), (7, 2), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_5987 : Nat.Prime 5987 := by
  refine primeOfLucasCertificate 5987 2 [(2, 1), (41, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_6067 : Nat.Prime 6067 := by
  refine primeOfLucasCertificate 6067 2 [(2, 1), (3, 2), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_6133 : Nat.Prime 6133 := by
  refine primeOfLucasCertificate 6133 5 [(2, 2), (3, 1), (7, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_6173 : Nat.Prime 6173 := by
  refine primeOfLucasCertificate 6173 2 [(2, 2), (1543, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1543, by reduce_mod_char; decide⟩

private theorem prime_6323 : Nat.Prime 6323 := by
  refine primeOfLucasCertificate 6323 2 [(2, 1), (29, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_6491 : Nat.Prime 6491 := by
  refine primeOfLucasCertificate 6491 2 [(2, 1), (5, 1), (11, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_6653 : Nat.Prime 6653 := by
  refine primeOfLucasCertificate 6653 2 [(2, 2), (1663, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1663, by reduce_mod_char; decide⟩

private theorem prime_6779 : Nat.Prime 6779 := by
  refine primeOfLucasCertificate 6779 2 [(2, 1), (3389, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3389, by reduce_mod_char; decide⟩

private theorem prime_6791 : Nat.Prime 6791 := by
  refine primeOfLucasCertificate 6791 7 [(2, 1), (5, 1), (7, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_6971 : Nat.Prime 6971 := by
  refine primeOfLucasCertificate 6971 2 [(2, 1), (5, 1), (17, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_7103 : Nat.Prime 7103 := by
  refine primeOfLucasCertificate 7103 5 [(2, 1), (53, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_7207 : Nat.Prime 7207 := by
  refine primeOfLucasCertificate 7207 3 [(2, 1), (3, 1), (1201, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1201, by reduce_mod_char; decide⟩

private theorem prime_7417 : Nat.Prime 7417 := by
  refine primeOfLucasCertificate 7417 5 [(2, 3), (3, 2), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_7541 : Nat.Prime 7541 := by
  refine primeOfLucasCertificate 7541 2 [(2, 2), (5, 1), (13, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_7549 : Nat.Prime 7549 := by
  refine primeOfLucasCertificate 7549 2 [(2, 2), (3, 1), (17, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_7591 : Nat.Prime 7591 := by
  refine primeOfLucasCertificate 7591 6 [(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_7937 : Nat.Prime 7937 := by
  refine primeOfLucasCertificate 7937 3 [(2, 8), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_7993 : Nat.Prime 7993 := by
  refine primeOfLucasCertificate 7993 5 [(2, 3), (3, 3), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_8291 : Nat.Prime 8291 := by
  refine primeOfLucasCertificate 8291 2 [(2, 1), (5, 1), (829, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_829, by reduce_mod_char; decide⟩

private theorem prime_8539 : Nat.Prime 8539 := by
  refine primeOfLucasCertificate 8539 2 [(2, 1), (3, 1), (1423, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1423, by reduce_mod_char; decide⟩

private theorem prime_8707 : Nat.Prime 8707 := by
  refine primeOfLucasCertificate 8707 5 [(2, 1), (3, 1), (1451, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1451, by reduce_mod_char; decide⟩

private theorem prime_8741 : Nat.Prime 8741 := by
  refine primeOfLucasCertificate 8741 2 [(2, 2), (5, 1), (19, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_8933 : Nat.Prime 8933 := by
  refine primeOfLucasCertificate 8933 2 [(2, 2), (7, 1), (11, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_9157 : Nat.Prime 9157 := by
  refine primeOfLucasCertificate 9157 6 [(2, 2), (3, 1), (7, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_9221 : Nat.Prime 9221 := by
  refine primeOfLucasCertificate 9221 2 [(2, 2), (5, 1), (461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_461, by reduce_mod_char; decide⟩

private theorem prime_9419 : Nat.Prime 9419 := by
  refine primeOfLucasCertificate 9419 2 [(2, 1), (17, 1), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_9851 : Nat.Prime 9851 := by
  refine primeOfLucasCertificate 9851 2 [(2, 1), (5, 2), (197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩

private theorem prime_10099 : Nat.Prime 10099 := by
  refine primeOfLucasCertificate 10099 2 [(2, 1), (3, 3), (11, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_10253 : Nat.Prime 10253 := by
  refine primeOfLucasCertificate 10253 2 [(2, 2), (11, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_10273 : Nat.Prime 10273 := by
  refine primeOfLucasCertificate 10273 10 [(2, 5), (3, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_11003 : Nat.Prime 11003 := by
  refine primeOfLucasCertificate 11003 2 [(2, 1), (5501, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5501, by reduce_mod_char; decide⟩

private theorem prime_11719 : Nat.Prime 11719 := by
  refine primeOfLucasCertificate 11719 6 [(2, 1), (3, 3), (7, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_11927 : Nat.Prime 11927 := by
  refine primeOfLucasCertificate 11927 5 [(2, 1), (67, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_12041 : Nat.Prime 12041 := by
  refine primeOfLucasCertificate 12041 3 [(2, 3), (5, 1), (7, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_12269 : Nat.Prime 12269 := by
  refine primeOfLucasCertificate 12269 2 [(2, 2), (3067, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3067, by reduce_mod_char; decide⟩

private theorem prime_12289 : Nat.Prime 12289 := by
  refine primeOfLucasCertificate 12289 11 [(2, 12), (3, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_12421 : Nat.Prime 12421 := by
  refine primeOfLucasCertificate 12421 7 [(2, 2), (3, 3), (5, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_12433 : Nat.Prime 12433 := by
  refine primeOfLucasCertificate 12433 13 [(2, 4), (3, 1), (7, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_12647 : Nat.Prime 12647 := by
  refine primeOfLucasCertificate 12647 5 [(2, 1), (6323, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_6323, by reduce_mod_char; decide⟩

private theorem prime_13763 : Nat.Prime 13763 := by
  refine primeOfLucasCertificate 13763 2 [(2, 1), (7, 1), (983, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_983, by reduce_mod_char; decide⟩

private theorem prime_13879 : Nat.Prime 13879 := by
  refine primeOfLucasCertificate 13879 6 [(2, 1), (3, 3), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_14561 : Nat.Prime 14561 := by
  refine primeOfLucasCertificate 14561 6 [(2, 5), (5, 1), (7, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_14821 : Nat.Prime 14821 := by
  refine primeOfLucasCertificate 14821 2 [(2, 2), (3, 1), (5, 1), (13, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_16231 : Nat.Prime 16231 := by
  refine primeOfLucasCertificate 16231 3 [(2, 1), (3, 1), (5, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_17341 : Nat.Prime 17341 := by
  refine primeOfLucasCertificate 17341 6 [(2, 2), (3, 1), (5, 1), (17, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_18253 : Nat.Prime 18253 := by
  refine primeOfLucasCertificate 18253 5 [(2, 2), (3, 3), (13, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_18443 : Nat.Prime 18443 := by
  refine primeOfLucasCertificate 18443 2 [(2, 1), (9221, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_9221, by reduce_mod_char; decide⟩

private theorem prime_18787 : Nat.Prime 18787 := by
  refine primeOfLucasCertificate 18787 2 [(2, 1), (3, 1), (31, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_18839 : Nat.Prime 18839 := by
  refine primeOfLucasCertificate 18839 7 [(2, 1), (9419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_9419, by reduce_mod_char; decide⟩

private theorem prime_19051 : Nat.Prime 19051 := by
  refine primeOfLucasCertificate 19051 2 [(2, 1), (3, 1), (5, 2), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_19219 : Nat.Prime 19219 := by
  refine primeOfLucasCertificate 19219 2 [(2, 1), (3, 1), (3203, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_3203, by reduce_mod_char; decide⟩

private theorem prime_19447 : Nat.Prime 19447 := by
  refine primeOfLucasCertificate 19447 3 [(2, 1), (3, 1), (7, 1), (463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_463, by reduce_mod_char; decide⟩

private theorem prime_20983 : Nat.Prime 20983 := by
  refine primeOfLucasCertificate 20983 3 [(2, 1), (3, 1), (13, 1), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_21089 : Nat.Prime 21089 := by
  refine primeOfLucasCertificate 21089 3 [(2, 5), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

private theorem prime_21191 : Nat.Prime 21191 := by
  refine primeOfLucasCertificate 21191 7 [(2, 1), (5, 1), (13, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_21221 : Nat.Prime 21221 := by
  refine primeOfLucasCertificate 21221 2 [(2, 2), (5, 1), (1061, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1061, by reduce_mod_char; decide⟩

private theorem prime_22669 : Nat.Prime 22669 := by
  refine primeOfLucasCertificate 22669 2 [(2, 2), (3, 1), (1889, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1889, by reduce_mod_char; decide⟩

private theorem prime_22859 : Nat.Prime 22859 := by
  refine primeOfLucasCertificate 22859 2 [(2, 1), (11, 1), (1039, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1039, by reduce_mod_char; decide⟩

private theorem prime_24749 : Nat.Prime 24749 := by
  refine primeOfLucasCertificate 24749 2 [(2, 2), (23, 1), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_25639 : Nat.Prime 25639 := by
  refine primeOfLucasCertificate 25639 3 [(2, 1), (3, 1), (4273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_4273, by reduce_mod_char; decide⟩

private theorem prime_27527 : Nat.Prime 27527 := by
  refine primeOfLucasCertificate 27527 5 [(2, 1), (13763, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13763, by reduce_mod_char; decide⟩

private theorem prime_27689 : Nat.Prime 27689 := by
  refine primeOfLucasCertificate 27689 3 [(2, 3), (3461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3461, by reduce_mod_char; decide⟩

private theorem prime_27697 : Nat.Prime 27697 := by
  refine primeOfLucasCertificate 27697 5 [(2, 4), (3, 1), (577, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_577, by reduce_mod_char; decide⟩

private theorem prime_27743 : Nat.Prime 27743 := by
  refine primeOfLucasCertificate 27743 5 [(2, 1), (11, 1), (13, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_28001 : Nat.Prime 28001 := by
  refine primeOfLucasCertificate 28001 3 [(2, 5), (5, 3), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_28087 : Nat.Prime 28087 := by
  refine primeOfLucasCertificate 28087 3 [(2, 1), (3, 1), (31, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_28513 : Nat.Prime 28513 := by
  refine primeOfLucasCertificate 28513 5 [(2, 5), (3, 4), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_29123 : Nat.Prime 29123 := by
  refine primeOfLucasCertificate 29123 2 [(2, 1), (14561, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_14561, by reduce_mod_char; decide⟩

private theorem prime_29131 : Nat.Prime 29131 := by
  refine primeOfLucasCertificate 29131 2 [(2, 1), (3, 1), (5, 1), (971, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_971, by reduce_mod_char; decide⟩

private theorem prime_33329 : Nat.Prime 33329 := by
  refine primeOfLucasCertificate 33329 3 [(2, 4), (2083, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2083, by reduce_mod_char; decide⟩

private theorem prime_34061 : Nat.Prime 34061 := by
  refine primeOfLucasCertificate 34061 2 [(2, 2), (5, 1), (13, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_35081 : Nat.Prime 35081 := by
  refine primeOfLucasCertificate 35081 3 [(2, 3), (5, 1), (877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_877, by reduce_mod_char; decide⟩

private theorem prime_35099 : Nat.Prime 35099 := by
  refine primeOfLucasCertificate 35099 2 [(2, 1), (7, 1), (23, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_36629 : Nat.Prime 36629 := by
  refine primeOfLucasCertificate 36629 2 [(2, 2), (9157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_9157, by reduce_mod_char; decide⟩

private theorem prime_36887 : Nat.Prime 36887 := by
  refine primeOfLucasCertificate 36887 5 [(2, 1), (18443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_18443, by reduce_mod_char; decide⟩

private theorem prime_37657 : Nat.Prime 37657 := by
  refine primeOfLucasCertificate 37657 5 [(2, 3), (3, 2), (523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_523, by reduce_mod_char; decide⟩

private theorem prime_38183 : Nat.Prime 38183 := by
  refine primeOfLucasCertificate 38183 5 [(2, 1), (17, 1), (1123, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1123, by reduce_mod_char; decide⟩

private theorem prime_38669 : Nat.Prime 38669 := by
  refine primeOfLucasCertificate 38669 2 [(2, 2), (7, 1), (1381, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1381, by reduce_mod_char; decide⟩

private theorem prime_38723 : Nat.Prime 38723 := by
  refine primeOfLucasCertificate 38723 2 [(2, 1), (19, 1), (1019, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_1019, by reduce_mod_char; decide⟩

private theorem prime_38767 : Nat.Prime 38767 := by
  refine primeOfLucasCertificate 38767 5 [(2, 1), (3, 1), (7, 1), (13, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_41651 : Nat.Prime 41651 := by
  refine primeOfLucasCertificate 41651 2 [(2, 1), (5, 2), (7, 2), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_42967 : Nat.Prime 42967 := by
  refine primeOfLucasCertificate 42967 3 [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_42979 : Nat.Prime 42979 := by
  refine primeOfLucasCertificate 42979 3 [(2, 1), (3, 1), (13, 1), (19, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_44753 : Nat.Prime 44753 := by
  refine primeOfLucasCertificate 44753 3 [(2, 4), (2797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2797, by reduce_mod_char; decide⟩

private theorem prime_46877 : Nat.Prime 46877 := by
  refine primeOfLucasCertificate 46877 2 [(2, 2), (11719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11719, by reduce_mod_char; decide⟩

private theorem prime_47269 : Nat.Prime 47269 := by
  refine primeOfLucasCertificate 47269 6 [(2, 2), (3, 2), (13, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_47869 : Nat.Prime 47869 := by
  refine primeOfLucasCertificate 47869 2 [(2, 2), (3, 1), (3989, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_3989, by reduce_mod_char; decide⟩

private theorem prime_49433 : Nat.Prime 49433 := by
  refine primeOfLucasCertificate 49433 3 [(2, 3), (37, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_49499 : Nat.Prime 49499 := by
  refine primeOfLucasCertificate 49499 2 [(2, 1), (24749, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_24749, by reduce_mod_char; decide⟩

private theorem prime_53411 : Nat.Prime 53411 := by
  refine primeOfLucasCertificate 53411 2 [(2, 1), (5, 1), (7, 2), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_54449 : Nat.Prime 54449 := by
  refine primeOfLucasCertificate 54449 3 [(2, 4), (41, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_56003 : Nat.Prime 56003 := by
  refine primeOfLucasCertificate 56003 2 [(2, 1), (28001, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_28001, by reduce_mod_char; decide⟩

private theorem prime_56081 : Nat.Prime 56081 := by
  refine primeOfLucasCertificate 56081 3 [(2, 4), (5, 1), (701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_701, by reduce_mod_char; decide⟩

private theorem prime_56269 : Nat.Prime 56269 := by
  refine primeOfLucasCertificate 56269 2 [(2, 2), (3, 3), (521, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_521, by reduce_mod_char; decide⟩

private theorem prime_57163 : Nat.Prime 57163 := by
  refine primeOfLucasCertificate 57163 2 [(2, 1), (3, 1), (7, 1), (1361, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1361, by reduce_mod_char; decide⟩

private theorem prime_62533 : Nat.Prime 62533 := by
  refine primeOfLucasCertificate 62533 2 [(2, 2), (3, 4), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_63331 : Nat.Prime 63331 := by
  refine primeOfLucasCertificate 63331 2 [(2, 1), (3, 1), (5, 1), (2111, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2111, by reduce_mod_char; decide⟩

private theorem prime_68219 : Nat.Prime 68219 := by
  refine primeOfLucasCertificate 68219 2 [(2, 1), (23, 1), (1483, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_1483, by reduce_mod_char; decide⟩

private theorem prime_70163 : Nat.Prime 70163 := by
  refine primeOfLucasCertificate 70163 2 [(2, 1), (35081, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_35081, by reduce_mod_char; decide⟩

private theorem prime_70199 : Nat.Prime 70199 := by
  refine primeOfLucasCertificate 70199 17 [(2, 1), (35099, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_35099, by reduce_mod_char; decide⟩

private theorem prime_73259 : Nat.Prime 73259 := by
  refine primeOfLucasCertificate 73259 2 [(2, 1), (36629, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_36629, by reduce_mod_char; decide⟩

private theorem prime_74941 : Nat.Prime 74941 := by
  refine primeOfLucasCertificate 74941 6 [(2, 2), (3, 1), (5, 1), (1249, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1249, by reduce_mod_char; decide⟩

private theorem prime_75169 : Nat.Prime 75169 := by
  refine primeOfLucasCertificate 75169 7 [(2, 5), (3, 4), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_77167 : Nat.Prime 77167 := by
  refine primeOfLucasCertificate 77167 21 [(2, 1), (3, 3), (1429, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1429, by reduce_mod_char; decide⟩

private theorem prime_77339 : Nat.Prime 77339 := by
  refine primeOfLucasCertificate 77339 2 [(2, 1), (38669, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_38669, by reduce_mod_char; decide⟩

private theorem prime_77447 : Nat.Prime 77447 := by
  refine primeOfLucasCertificate 77447 5 [(2, 1), (38723, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_38723, by reduce_mod_char; decide⟩

private theorem prime_81331 : Nat.Prime 81331 := by
  refine primeOfLucasCertificate 81331 12 [(2, 1), (3, 1), (5, 1), (2711, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2711, by reduce_mod_char; decide⟩

private theorem prime_86413 : Nat.Prime 86413 := by
  refine primeOfLucasCertificate 86413 2 [(2, 2), (3, 1), (19, 1), (379, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_379, by reduce_mod_char; decide⟩

private theorem prime_94907 : Nat.Prime 94907 := by
  refine primeOfLucasCertificate 94907 2 [(2, 1), (7, 1), (6779, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_6779, by reduce_mod_char; decide⟩

private theorem prime_95873 : Nat.Prime 95873 := by
  refine primeOfLucasCertificate 95873 3 [(2, 7), (7, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_97073 : Nat.Prime 97073 := by
  refine primeOfLucasCertificate 97073 3 [(2, 4), (6067, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_6067, by reduce_mod_char; decide⟩

private theorem prime_97373 : Nat.Prime 97373 := by
  refine primeOfLucasCertificate 97373 2 [(2, 2), (11, 1), (2213, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_2213, by reduce_mod_char; decide⟩

private theorem prime_97859 : Nat.Prime 97859 := by
  refine primeOfLucasCertificate 97859 2 [(2, 1), (113, 1), (433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_433, by reduce_mod_char; decide⟩

private theorem prime_98867 : Nat.Prime 98867 := by
  refine primeOfLucasCertificate 98867 2 [(2, 1), (49433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_49433, by reduce_mod_char; decide⟩

private theorem prime_98999 : Nat.Prime 98999 := by
  refine primeOfLucasCertificate 98999 19 [(2, 1), (49499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_49499, by reduce_mod_char; decide⟩

private theorem prime_108533 : Nat.Prime 108533 := by
  refine primeOfLucasCertificate 108533 2 [(2, 2), (43, 1), (631, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_631, by reduce_mod_char; decide⟩

private theorem prime_108869 : Nat.Prime 108869 := by
  refine primeOfLucasCertificate 108869 2 [(2, 2), (17, 1), (1601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1601, by reduce_mod_char; decide⟩

private theorem prime_108991 : Nat.Prime 108991 := by
  refine primeOfLucasCertificate 108991 6 [(2, 1), (3, 2), (5, 1), (7, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_109609 : Nat.Prime 109609 := by
  refine primeOfLucasCertificate 109609 14 [(2, 3), (3, 1), (4567, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_4567, by reduce_mod_char; decide⟩

private theorem prime_112069 : Nat.Prime 112069 := by
  refine primeOfLucasCertificate 112069 6 [(2, 2), (3, 2), (11, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_112163 : Nat.Prime 112163 := by
  refine primeOfLucasCertificate 112163 2 [(2, 1), (56081, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_56081, by reduce_mod_char; decide⟩

private theorem prime_112691 : Nat.Prime 112691 := by
  refine primeOfLucasCertificate 112691 2 [(2, 1), (5, 1), (59, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_115153 : Nat.Prime 115153 := by
  refine primeOfLucasCertificate 115153 5 [(2, 4), (3, 1), (2399, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2399, by reduce_mod_char; decide⟩

private theorem prime_131941 : Nat.Prime 131941 := by
  refine primeOfLucasCertificate 131941 2 [(2, 2), (3, 2), (5, 1), (733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_733, by reduce_mod_char; decide⟩

private theorem prime_133543 : Nat.Prime 133543 := by
  refine primeOfLucasCertificate 133543 3 [(2, 1), (3, 3), (2473, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2473, by reduce_mod_char; decide⟩

private theorem prime_139483 : Nat.Prime 139483 := by
  refine primeOfLucasCertificate 139483 5 [(2, 1), (3, 5), (7, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_165947 : Nat.Prime 165947 := by
  refine primeOfLucasCertificate 165947 2 [(2, 1), (11, 1), (19, 1), (397, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_397, by reduce_mod_char; decide⟩

private theorem prime_171869 : Nat.Prime 171869 := by
  refine primeOfLucasCertificate 171869 2 [(2, 2), (42967, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_42967, by reduce_mod_char; decide⟩

private theorem prime_171917 : Nat.Prime 171917 := by
  refine primeOfLucasCertificate 171917 2 [(2, 2), (42979, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_42979, by reduce_mod_char; decide⟩

private theorem prime_173867 : Nat.Prime 173867 := by
  refine primeOfLucasCertificate 173867 2 [(2, 1), (7, 1), (11, 1), (1129, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1129, by reduce_mod_char; decide⟩

private theorem prime_217313 : Nat.Prime 217313 := by
  refine primeOfLucasCertificate 217313 3 [(2, 5), (6791, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_6791, by reduce_mod_char; decide⟩

private theorem prime_218287 : Nat.Prime 218287 := by
  refine primeOfLucasCertificate 218287 5 [(2, 1), (3, 2), (67, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_219463 : Nat.Prime 219463 := by
  refine primeOfLucasCertificate 219463 3 [(2, 1), (3, 1), (79, 1), (463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_463, by reduce_mod_char; decide⟩

private theorem prime_220217 : Nat.Prime 220217 := by
  refine primeOfLucasCertificate 220217 3 [(2, 3), (27527, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_27527, by reduce_mod_char; decide⟩

private theorem prime_220771 : Nat.Prime 220771 := by
  refine primeOfLucasCertificate 220771 11 [(2, 1), (3, 2), (5, 1), (11, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_222511 : Nat.Prime 222511 := by
  refine primeOfLucasCertificate 222511 7 [(2, 1), (3, 1), (5, 1), (7417, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7417, by reduce_mod_char; decide⟩

private theorem prime_224201 : Nat.Prime 224201 := by
  refine primeOfLucasCertificate 224201 3 [(2, 3), (5, 2), (19, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_225943 : Nat.Prime 225943 := by
  refine primeOfLucasCertificate 225943 3 [(2, 1), (3, 1), (37657, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37657, by reduce_mod_char; decide⟩

private theorem prime_226817 : Nat.Prime 226817 := by
  refine primeOfLucasCertificate 226817 3 [(2, 9), (443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_443, by reduce_mod_char; decide⟩

private theorem prime_227267 : Nat.Prime 227267 := by
  refine primeOfLucasCertificate 227267 2 [(2, 1), (13, 1), (8741, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_8741, by reduce_mod_char; decide⟩

private theorem prime_233173 : Nat.Prime 233173 := by
  refine primeOfLucasCertificate 233173 2 [(2, 2), (3, 3), (17, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_330787 : Nat.Prime 330787 := by
  refine primeOfLucasCertificate 330787 3 [(2, 1), (3, 2), (17, 1), (23, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_333019 : Nat.Prime 333019 := by
  refine primeOfLucasCertificate 333019 11 [(2, 1), (3, 3), (7, 1), (881, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_881, by reduce_mod_char; decide⟩

private theorem prime_335743 : Nat.Prime 335743 := by
  refine primeOfLucasCertificate 335743 3 [(2, 1), (3, 1), (11, 1), (5087, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_5087, by reduce_mod_char; decide⟩

private theorem prime_338167 : Nat.Prime 338167 := by
  refine primeOfLucasCertificate 338167 3 [(2, 1), (3, 2), (18787, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_18787, by reduce_mod_char; decide⟩

private theorem prime_341287 : Nat.Prime 341287 := by
  refine primeOfLucasCertificate 341287 3 [(2, 1), (3, 1), (11, 1), (5171, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_5171, by reduce_mod_char; decide⟩

private theorem prime_345749 : Nat.Prime 345749 := by
  refine primeOfLucasCertificate 345749 2 [(2, 2), (13, 1), (61, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_346303 : Nat.Prime 346303 := by
  refine primeOfLucasCertificate 346303 3 [(2, 1), (3, 3), (11, 2), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_349477 : Nat.Prime 349477 := by
  refine primeOfLucasCertificate 349477 2 [(2, 2), (3, 1), (29123, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29123, by reduce_mod_char; decide⟩

private theorem prime_650099 : Nat.Prime 650099 := by
  refine primeOfLucasCertificate 650099 2 [(2, 1), (53, 1), (6133, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_6133, by reduce_mod_char; decide⟩

private theorem prime_652493 : Nat.Prime 652493 := by
  refine primeOfLucasCertificate 652493 2 [(2, 2), (157, 1), (1039, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩
  · exact ⟨prime_1039, by reduce_mod_char; decide⟩

private theorem prime_661949 : Nat.Prime 661949 := by
  refine primeOfLucasCertificate 661949 2 [(2, 2), (7, 1), (47, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_665279 : Nat.Prime 665279 := by
  refine primeOfLucasCertificate 665279 23 [(2, 1), (17, 2), (1151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1151, by reduce_mod_char; decide⟩

private theorem prime_668471 : Nat.Prime 668471 := by
  refine primeOfLucasCertificate 668471 11 [(2, 1), (5, 1), (11, 1), (59, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_676883 : Nat.Prime 676883 := by
  refine primeOfLucasCertificate 676883 2 [(2, 1), (107, 1), (3163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_3163, by reduce_mod_char; decide⟩

private theorem prime_681221 : Nat.Prime 681221 := by
  refine primeOfLucasCertificate 681221 2 [(2, 2), (5, 1), (34061, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_34061, by reduce_mod_char; decide⟩

private theorem prime_682751 : Nat.Prime 682751 := by
  refine primeOfLucasCertificate 682751 11 [(2, 1), (5, 3), (2731, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2731, by reduce_mod_char; decide⟩

private theorem prime_691499 : Nat.Prime 691499 := by
  refine primeOfLucasCertificate 691499 2 [(2, 1), (345749, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_345749, by reduce_mod_char; decide⟩

private theorem prime_1298387 : Nat.Prime 1298387 := by
  refine primeOfLucasCertificate 1298387 2 [(2, 1), (149, 1), (4357, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩
  · exact ⟨prime_4357, by reduce_mod_char; decide⟩

private theorem prime_1298747 : Nat.Prime 1298747 := by
  refine primeOfLucasCertificate 1298747 2 [(2, 1), (503, 1), (1291, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩
  · exact ⟨prime_1291, by reduce_mod_char; decide⟩

private theorem prime_1299101 : Nat.Prime 1299101 := by
  refine primeOfLucasCertificate 1299101 2 [(2, 2), (5, 2), (11, 1), (1181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1181, by reduce_mod_char; decide⟩

private theorem prime_1299457 : Nat.Prime 1299457 := by
  refine primeOfLucasCertificate 1299457 7 [(2, 10), (3, 3), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_1299833 : Nat.Prime 1299833 := by
  refine primeOfLucasCertificate 1299833 3 [(2, 3), (47, 1), (3457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_3457, by reduce_mod_char; decide⟩

private theorem prime_1300199 : Nat.Prime 1300199 := by
  refine primeOfLucasCertificate 1300199 17 [(2, 1), (650099, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_650099, by reduce_mod_char; decide⟩

private theorem prime_1300573 : Nat.Prime 1300573 := by
  refine primeOfLucasCertificate 1300573 2 [(2, 2), (3, 2), (7, 1), (13, 1), (397, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_397, by reduce_mod_char; decide⟩

private theorem prime_1300931 : Nat.Prime 1300931 := by
  refine primeOfLucasCertificate 1300931 2 [(2, 1), (5, 1), (19, 1), (41, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_1301297 : Nat.Prime 1301297 := by
  refine primeOfLucasCertificate 1301297 3 [(2, 4), (81331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_81331, by reduce_mod_char; decide⟩

private theorem prime_1301669 : Nat.Prime 1301669 := by
  refine primeOfLucasCertificate 1301669 3 [(2, 2), (41, 1), (7937, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_7937, by reduce_mod_char; decide⟩

private theorem prime_1302043 : Nat.Prime 1302043 := by
  refine primeOfLucasCertificate 1302043 5 [(2, 1), (3, 1), (7, 1), (29, 1), (1069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1069, by reduce_mod_char; decide⟩

private theorem prime_1302397 : Nat.Prime 1302397 := by
  refine primeOfLucasCertificate 1302397 6 [(2, 2), (3, 1), (108533, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_108533, by reduce_mod_char; decide⟩

private theorem prime_1302757 : Nat.Prime 1302757 := by
  refine primeOfLucasCertificate 1302757 14 [(2, 2), (3, 1), (7, 1), (13, 1), (1193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1193, by reduce_mod_char; decide⟩

private theorem prime_1303129 : Nat.Prime 1303129 := by
  refine primeOfLucasCertificate 1303129 34 [(2, 3), (3, 4), (2011, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2011, by reduce_mod_char; decide⟩

private theorem prime_1303507 : Nat.Prime 1303507 := by
  refine primeOfLucasCertificate 1303507 3 [(2, 1), (3, 3), (101, 1), (239, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_239, by reduce_mod_char; decide⟩

private theorem prime_1303879 : Nat.Prime 1303879 := by
  refine primeOfLucasCertificate 1303879 3 [(2, 1), (3, 1), (217313, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_217313, by reduce_mod_char; decide⟩

private theorem prime_1304249 : Nat.Prime 1304249 := by
  refine primeOfLucasCertificate 1304249 3 [(2, 3), (11, 1), (14821, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_14821, by reduce_mod_char; decide⟩

private theorem prime_1304627 : Nat.Prime 1304627 := by
  refine primeOfLucasCertificate 1304627 2 [(2, 1), (47, 1), (13879, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_13879, by reduce_mod_char; decide⟩

private theorem prime_1304987 : Nat.Prime 1304987 := by
  refine primeOfLucasCertificate 1304987 2 [(2, 1), (652493, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_652493, by reduce_mod_char; decide⟩

private theorem prime_1305307 : Nat.Prime 1305307 := by
  refine primeOfLucasCertificate 1305307 2 [(2, 1), (3, 2), (127, 1), (571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_571, by reduce_mod_char; decide⟩

private theorem prime_1305679 : Nat.Prime 1305679 := by
  refine primeOfLucasCertificate 1305679 7 [(2, 1), (3, 1), (11, 1), (73, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_1306051 : Nat.Prime 1306051 := by
  refine primeOfLucasCertificate 1306051 2 [(2, 1), (3, 1), (5, 2), (8707, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_8707, by reduce_mod_char; decide⟩

private theorem prime_1306429 : Nat.Prime 1306429 := by
  refine primeOfLucasCertificate 1306429 2 [(2, 2), (3, 1), (108869, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_108869, by reduce_mod_char; decide⟩

private theorem prime_1306777 : Nat.Prime 1306777 := by
  refine primeOfLucasCertificate 1306777 5 [(2, 3), (3, 1), (54449, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_54449, by reduce_mod_char; decide⟩

private theorem prime_1307153 : Nat.Prime 1307153 := by
  refine primeOfLucasCertificate 1307153 3 [(2, 4), (7, 1), (11, 1), (1061, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1061, by reduce_mod_char; decide⟩

private theorem prime_1307519 : Nat.Prime 1307519 := by
  refine primeOfLucasCertificate 1307519 11 [(2, 1), (31, 1), (21089, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_21089, by reduce_mod_char; decide⟩

private theorem prime_1307893 : Nat.Prime 1307893 := by
  refine primeOfLucasCertificate 1307893 5 [(2, 2), (3, 1), (108991, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_108991, by reduce_mod_char; decide⟩

private theorem prime_1308247 : Nat.Prime 1308247 := by
  refine primeOfLucasCertificate 1308247 3 [(2, 1), (3, 1), (37, 1), (71, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_1308613 : Nat.Prime 1308613 := by
  refine primeOfLucasCertificate 1308613 5 [(2, 2), (3, 1), (167, 1), (653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩
  · exact ⟨prime_653, by reduce_mod_char; decide⟩

private theorem prime_1308977 : Nat.Prime 1308977 := by
  refine primeOfLucasCertificate 1308977 3 [(2, 4), (23, 1), (3557, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_3557, by reduce_mod_char; decide⟩

private theorem prime_1309351 : Nat.Prime 1309351 := by
  refine primeOfLucasCertificate 1309351 3 [(2, 1), (3, 1), (5, 2), (7, 1), (29, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1309723 : Nat.Prime 1309723 := by
  refine primeOfLucasCertificate 1309723 2 [(2, 1), (3, 1), (218287, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_218287, by reduce_mod_char; decide⟩

private theorem prime_1310093 : Nat.Prime 1310093 := by
  refine primeOfLucasCertificate 1310093 2 [(2, 2), (7, 1), (71, 1), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

private theorem prime_1310473 : Nat.Prime 1310473 := by
  refine primeOfLucasCertificate 1310473 5 [(2, 3), (3, 3), (6067, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_6067, by reduce_mod_char; decide⟩

private theorem prime_1310851 : Nat.Prime 1310851 := by
  refine primeOfLucasCertificate 1310851 2 [(2, 1), (3, 3), (5, 2), (971, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_971, by reduce_mod_char; decide⟩

private theorem prime_1311229 : Nat.Prime 1311229 := by
  refine primeOfLucasCertificate 1311229 2 [(2, 2), (3, 5), (19, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_1311599 : Nat.Prime 1311599 := by
  refine primeOfLucasCertificate 1311599 7 [(2, 1), (23, 1), (28513, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_28513, by reduce_mod_char; decide⟩

private theorem prime_1311971 : Nat.Prime 1311971 := by
  refine primeOfLucasCertificate 1311971 2 [(2, 1), (5, 1), (11, 1), (11927, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_11927, by reduce_mod_char; decide⟩

private theorem prime_1312351 : Nat.Prime 1312351 := by
  refine primeOfLucasCertificate 1312351 6 [(2, 1), (3, 1), (5, 2), (13, 1), (673, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_673, by reduce_mod_char; decide⟩

private theorem prime_1312733 : Nat.Prime 1312733 := by
  refine primeOfLucasCertificate 1312733 2 [(2, 2), (307, 1), (1069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩
  · exact ⟨prime_1069, by reduce_mod_char; decide⟩

private theorem prime_1313087 : Nat.Prime 1313087 := by
  refine primeOfLucasCertificate 1313087 5 [(2, 1), (47, 1), (61, 1), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_1313467 : Nat.Prime 1313467 := by
  refine primeOfLucasCertificate 1313467 2 [(2, 1), (3, 1), (7, 1), (11, 1), (2843, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_2843, by reduce_mod_char; decide⟩

private theorem prime_1313843 : Nat.Prime 1313843 := by
  refine primeOfLucasCertificate 1313843 2 [(2, 1), (31, 1), (21191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_21191, by reduce_mod_char; decide⟩

private theorem prime_1314217 : Nat.Prime 1314217 := by
  refine primeOfLucasCertificate 1314217 5 [(2, 3), (3, 2), (18253, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_18253, by reduce_mod_char; decide⟩

private theorem prime_1314587 : Nat.Prime 1314587 := by
  refine primeOfLucasCertificate 1314587 6 [(2, 1), (7, 1), (13, 1), (31, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_1314953 : Nat.Prime 1314953 := by
  refine primeOfLucasCertificate 1314953 3 [(2, 3), (19, 1), (41, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_1315309 : Nat.Prime 1315309 := by
  refine primeOfLucasCertificate 1315309 11 [(2, 2), (3, 1), (109609, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_109609, by reduce_mod_char; decide⟩

private theorem prime_1315673 : Nat.Prime 1315673 := by
  refine primeOfLucasCertificate 1315673 3 [(2, 3), (29, 1), (53, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_1316041 : Nat.Prime 1316041 := by
  refine primeOfLucasCertificate 1316041 7 [(2, 3), (3, 1), (5, 1), (11, 1), (997, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_997, by reduce_mod_char; decide⟩

private theorem prime_1316417 : Nat.Prime 1316417 := by
  refine primeOfLucasCertificate 1316417 3 [(2, 6), (67, 1), (307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩

private theorem prime_1316779 : Nat.Prime 1316779 := by
  refine primeOfLucasCertificate 1316779 2 [(2, 1), (3, 1), (219463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_219463, by reduce_mod_char; decide⟩

private theorem prime_1317161 : Nat.Prime 1317161 := by
  refine primeOfLucasCertificate 1317161 6 [(2, 3), (5, 1), (13, 1), (17, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_1317541 : Nat.Prime 1317541 := by
  refine primeOfLucasCertificate 1317541 2 [(2, 2), (3, 1), (5, 1), (7, 1), (3137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3137, by reduce_mod_char; decide⟩

private theorem prime_1317917 : Nat.Prime 1317917 := by
  refine primeOfLucasCertificate 1317917 2 [(2, 2), (19, 1), (17341, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_17341, by reduce_mod_char; decide⟩

private theorem prime_1318283 : Nat.Prime 1318283 := by
  refine primeOfLucasCertificate 1318283 2 [(2, 1), (7, 1), (17, 1), (29, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_1318663 : Nat.Prime 1318663 := by
  refine primeOfLucasCertificate 1318663 5 [(2, 1), (3, 2), (73259, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_73259, by reduce_mod_char; decide⟩

private theorem prime_1319033 : Nat.Prime 1319033 := by
  refine primeOfLucasCertificate 1319033 3 [(2, 3), (11, 1), (13, 1), (1153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1153, by reduce_mod_char; decide⟩

private theorem prime_1319411 : Nat.Prime 1319411 := by
  refine primeOfLucasCertificate 1319411 2 [(2, 1), (5, 1), (131941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_131941, by reduce_mod_char; decide⟩

private theorem prime_1319779 : Nat.Prime 1319779 := by
  refine primeOfLucasCertificate 1319779 2 [(2, 1), (3, 2), (17, 1), (19, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_1320161 : Nat.Prime 1320161 := by
  refine primeOfLucasCertificate 1320161 3 [(2, 5), (5, 1), (37, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_1320541 : Nat.Prime 1320541 := by
  refine primeOfLucasCertificate 1320541 10 [(2, 2), (3, 1), (5, 1), (13, 1), (1693, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1693, by reduce_mod_char; decide⟩

private theorem prime_1320923 : Nat.Prime 1320923 := by
  refine primeOfLucasCertificate 1320923 2 [(2, 1), (683, 1), (967, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_683, by reduce_mod_char; decide⟩
  · exact ⟨prime_967, by reduce_mod_char; decide⟩

private theorem prime_1321303 : Nat.Prime 1321303 := by
  refine primeOfLucasCertificate 1321303 6 [(2, 1), (3, 1), (220217, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_220217, by reduce_mod_char; decide⟩

private theorem prime_1321681 : Nat.Prime 1321681 := by
  refine primeOfLucasCertificate 1321681 31 [(2, 4), (3, 1), (5, 1), (5507, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5507, by reduce_mod_char; decide⟩

private theorem prime_1322033 : Nat.Prime 1322033 := by
  refine primeOfLucasCertificate 1322033 3 [(2, 4), (53, 1), (1559, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_1559, by reduce_mod_char; decide⟩

private theorem prime_1322389 : Nat.Prime 1322389 := by
  refine primeOfLucasCertificate 1322389 7 [(2, 2), (3, 2), (109, 1), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_1322767 : Nat.Prime 1322767 := by
  refine primeOfLucasCertificate 1322767 3 [(2, 1), (3, 2), (43, 1), (1709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_1709, by reduce_mod_char; decide⟩

private theorem prime_1323149 : Nat.Prime 1323149 := by
  refine primeOfLucasCertificate 1323149 2 [(2, 2), (330787, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_330787, by reduce_mod_char; decide⟩

private theorem prime_1323533 : Nat.Prime 1323533 := by
  refine primeOfLucasCertificate 1323533 2 [(2, 2), (7, 1), (47269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47269, by reduce_mod_char; decide⟩

private theorem prime_1323899 : Nat.Prime 1323899 := by
  refine primeOfLucasCertificate 1323899 2 [(2, 1), (661949, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_661949, by reduce_mod_char; decide⟩

private theorem prime_1324261 : Nat.Prime 1324261 := by
  refine primeOfLucasCertificate 1324261 6 [(2, 2), (3, 2), (5, 1), (7, 1), (1051, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1051, by reduce_mod_char; decide⟩

private theorem prime_1324627 : Nat.Prime 1324627 := by
  refine primeOfLucasCertificate 1324627 13 [(2, 1), (3, 1), (220771, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_220771, by reduce_mod_char; decide⟩

private theorem prime_1325011 : Nat.Prime 1325011 := by
  refine primeOfLucasCertificate 1325011 2 [(2, 1), (3, 1), (5, 1), (29, 1), (1523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1523, by reduce_mod_char; decide⟩

private theorem prime_1325351 : Nat.Prime 1325351 := by
  refine primeOfLucasCertificate 1325351 11 [(2, 1), (5, 2), (13, 1), (2039, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_2039, by reduce_mod_char; decide⟩

private theorem prime_1325707 : Nat.Prime 1325707 := by
  refine primeOfLucasCertificate 1325707 3 [(2, 1), (3, 1), (19, 1), (29, 1), (401, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_401, by reduce_mod_char; decide⟩

private theorem prime_1326089 : Nat.Prime 1326089 := by
  refine primeOfLucasCertificate 1326089 3 [(2, 3), (23, 1), (7207, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_7207, by reduce_mod_char; decide⟩

private theorem prime_1326467 : Nat.Prime 1326467 := by
  refine primeOfLucasCertificate 1326467 5 [(2, 1), (19, 1), (67, 1), (521, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_521, by reduce_mod_char; decide⟩

private theorem prime_1326839 : Nat.Prime 1326839 := by
  refine primeOfLucasCertificate 1326839 13 [(2, 1), (83, 1), (7993, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_7993, by reduce_mod_char; decide⟩

private theorem prime_1327217 : Nat.Prime 1327217 := by
  refine primeOfLucasCertificate 1327217 3 [(2, 4), (11, 1), (7541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_7541, by reduce_mod_char; decide⟩

private theorem prime_1327577 : Nat.Prime 1327577 := by
  refine primeOfLucasCertificate 1327577 3 [(2, 3), (165947, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_165947, by reduce_mod_char; decide⟩

private theorem prime_1327933 : Nat.Prime 1327933 := by
  refine primeOfLucasCertificate 1327933 2 [(2, 2), (3, 2), (36887, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_36887, by reduce_mod_char; decide⟩

private theorem prime_1328317 : Nat.Prime 1328317 := by
  refine primeOfLucasCertificate 1328317 2 [(2, 2), (3, 1), (11, 1), (29, 1), (347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_347, by reduce_mod_char; decide⟩

private theorem prime_1328699 : Nat.Prime 1328699 := by
  refine primeOfLucasCertificate 1328699 2 [(2, 1), (7, 1), (94907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_94907, by reduce_mod_char; decide⟩

private theorem prime_1329073 : Nat.Prime 1329073 := by
  refine primeOfLucasCertificate 1329073 10 [(2, 4), (3, 1), (27689, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_27689, by reduce_mod_char; decide⟩

private theorem prime_1329457 : Nat.Prime 1329457 := by
  refine primeOfLucasCertificate 1329457 7 [(2, 4), (3, 1), (27697, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_27697, by reduce_mod_char; decide⟩

private theorem prime_1329799 : Nat.Prime 1329799 := by
  refine primeOfLucasCertificate 1329799 3 [(2, 1), (3, 1), (251, 1), (883, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩
  · exact ⟨prime_883, by reduce_mod_char; decide⟩

private theorem prime_1330177 : Nat.Prime 1330177 := by
  refine primeOfLucasCertificate 1330177 5 [(2, 10), (3, 1), (433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_433, by reduce_mod_char; decide⟩

private theorem prime_1330559 : Nat.Prime 1330559 := by
  refine primeOfLucasCertificate 1330559 17 [(2, 1), (665279, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_665279, by reduce_mod_char; decide⟩

private theorem prime_1330943 : Nat.Prime 1330943 := by
  refine primeOfLucasCertificate 1330943 5 [(2, 1), (41, 1), (16231, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_16231, by reduce_mod_char; decide⟩

private theorem prime_1331327 : Nat.Prime 1331327 := by
  refine primeOfLucasCertificate 1331327 5 [(2, 1), (31, 1), (109, 1), (197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩

private theorem prime_1331711 : Nat.Prime 1331711 := by
  refine primeOfLucasCertificate 1331711 19 [(2, 1), (5, 1), (19, 1), (43, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_1332077 : Nat.Prime 1332077 := by
  refine primeOfLucasCertificate 1332077 2 [(2, 2), (333019, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_333019, by reduce_mod_char; decide⟩

private theorem prime_1332449 : Nat.Prime 1332449 := by
  refine primeOfLucasCertificate 1332449 3 [(2, 5), (13, 1), (3203, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_3203, by reduce_mod_char; decide⟩

private theorem prime_1332833 : Nat.Prime 1332833 := by
  refine primeOfLucasCertificate 1332833 3 [(2, 5), (41651, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41651, by reduce_mod_char; decide⟩

private theorem prime_1333193 : Nat.Prime 1333193 := by
  refine primeOfLucasCertificate 1333193 3 [(2, 3), (7, 2), (19, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_1333571 : Nat.Prime 1333571 := by
  refine primeOfLucasCertificate 1333571 13 [(2, 1), (5, 1), (7, 1), (19051, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19051, by reduce_mod_char; decide⟩

private theorem prime_1333949 : Nat.Prime 1333949 := by
  refine primeOfLucasCertificate 1333949 2 [(2, 2), (7, 1), (11, 1), (61, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_1334329 : Nat.Prime 1334329 := by
  refine primeOfLucasCertificate 1334329 7 [(2, 3), (3, 1), (53, 1), (1049, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_1049, by reduce_mod_char; decide⟩

private theorem prime_1334681 : Nat.Prime 1334681 := by
  refine primeOfLucasCertificate 1334681 3 [(2, 3), (5, 1), (61, 1), (547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_547, by reduce_mod_char; decide⟩

private theorem prime_1335067 : Nat.Prime 1335067 := by
  refine primeOfLucasCertificate 1335067 2 [(2, 1), (3, 1), (222511, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_222511, by reduce_mod_char; decide⟩

private theorem prime_1335431 : Nat.Prime 1335431 := by
  refine primeOfLucasCertificate 1335431 11 [(2, 1), (5, 1), (133543, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_133543, by reduce_mod_char; decide⟩

private theorem prime_1335797 : Nat.Prime 1335797 := by
  refine primeOfLucasCertificate 1335797 2 [(2, 2), (7, 1), (11, 1), (4337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_4337, by reduce_mod_char; decide⟩

private theorem prime_1336177 : Nat.Prime 1336177 := by
  refine primeOfLucasCertificate 1336177 5 [(2, 4), (3, 4), (1031, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1031, by reduce_mod_char; decide⟩

private theorem prime_1336561 : Nat.Prime 1336561 := by
  refine primeOfLucasCertificate 1336561 11 [(2, 4), (3, 1), (5, 1), (5569, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5569, by reduce_mod_char; decide⟩

private theorem prime_1336943 : Nat.Prime 1336943 := by
  refine primeOfLucasCertificate 1336943 5 [(2, 1), (668471, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_668471, by reduce_mod_char; decide⟩

private theorem prime_1337327 : Nat.Prime 1337327 := by
  refine primeOfLucasCertificate 1337327 5 [(2, 1), (157, 1), (4259, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩
  · exact ⟨prime_4259, by reduce_mod_char; decide⟩

private theorem prime_1337701 : Nat.Prime 1337701 := by
  refine primeOfLucasCertificate 1337701 2 [(2, 2), (3, 1), (5, 2), (7, 3), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_1338049 : Nat.Prime 1338049 := by
  refine primeOfLucasCertificate 1338049 7 [(2, 6), (3, 2), (23, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_1338433 : Nat.Prime 1338433 := by
  refine primeOfLucasCertificate 1338433 5 [(2, 6), (3, 1), (6971, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_6971, by reduce_mod_char; decide⟩

private theorem prime_1338811 : Nat.Prime 1338811 := by
  refine primeOfLucasCertificate 1338811 3 [(2, 1), (3, 1), (5, 1), (11, 1), (4057, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_4057, by reduce_mod_char; decide⟩

private theorem prime_1339187 : Nat.Prime 1339187 := by
  refine primeOfLucasCertificate 1339187 2 [(2, 1), (661, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_661, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_1339571 : Nat.Prime 1339571 := by
  refine primeOfLucasCertificate 1339571 2 [(2, 1), (5, 1), (97, 1), (1381, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_1381, by reduce_mod_char; decide⟩

private theorem prime_1339951 : Nat.Prime 1339951 := by
  refine primeOfLucasCertificate 1339951 3 [(2, 1), (3, 1), (5, 2), (8933, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_8933, by reduce_mod_char; decide⟩

private theorem prime_1340333 : Nat.Prime 1340333 := by
  refine primeOfLucasCertificate 1340333 2 [(2, 2), (7, 1), (47869, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47869, by reduce_mod_char; decide⟩

private theorem prime_1340707 : Nat.Prime 1340707 := by
  refine primeOfLucasCertificate 1340707 2 [(2, 1), (3, 1), (439, 1), (509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩

private theorem prime_1341089 : Nat.Prime 1341089 := by
  refine primeOfLucasCertificate 1341089 3 [(2, 5), (7, 1), (5987, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_5987, by reduce_mod_char; decide⟩

private theorem prime_1341469 : Nat.Prime 1341469 := by
  refine primeOfLucasCertificate 1341469 2 [(2, 2), (3, 3), (12421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_12421, by reduce_mod_char; decide⟩

private theorem prime_1341841 : Nat.Prime 1341841 := by
  refine primeOfLucasCertificate 1341841 17 [(2, 4), (3, 1), (5, 1), (5591, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5591, by reduce_mod_char; decide⟩

private theorem prime_1342223 : Nat.Prime 1342223 := by
  refine primeOfLucasCertificate 1342223 10 [(2, 1), (7, 1), (95873, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_95873, by reduce_mod_char; decide⟩

private theorem prime_1342591 : Nat.Prime 1342591 := by
  refine primeOfLucasCertificate 1342591 3 [(2, 1), (3, 1), (5, 1), (44753, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_44753, by reduce_mod_char; decide⟩

private theorem prime_1342973 : Nat.Prime 1342973 := by
  refine primeOfLucasCertificate 1342973 2 [(2, 2), (335743, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_335743, by reduce_mod_char; decide⟩

private theorem prime_1343351 : Nat.Prime 1343351 := by
  refine primeOfLucasCertificate 1343351 7 [(2, 1), (5, 2), (67, 1), (401, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_401, by reduce_mod_char; decide⟩

private theorem prime_1343723 : Nat.Prime 1343723 := by
  refine primeOfLucasCertificate 1343723 2 [(2, 1), (89, 1), (7549, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_7549, by reduce_mod_char; decide⟩

private theorem prime_1344073 : Nat.Prime 1344073 := by
  refine primeOfLucasCertificate 1344073 5 [(2, 3), (3, 1), (56003, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_56003, by reduce_mod_char; decide⟩

private theorem prime_1344457 : Nat.Prime 1344457 := by
  refine primeOfLucasCertificate 1344457 5 [(2, 3), (3, 2), (71, 1), (263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩

private theorem prime_1344829 : Nat.Prime 1344829 := by
  refine primeOfLucasCertificate 1344829 10 [(2, 2), (3, 1), (112069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_112069, by reduce_mod_char; decide⟩

private theorem prime_1345207 : Nat.Prime 1345207 := by
  refine primeOfLucasCertificate 1345207 3 [(2, 1), (3, 1), (224201, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_224201, by reduce_mod_char; decide⟩

private theorem prime_1345583 : Nat.Prime 1345583 := by
  refine primeOfLucasCertificate 1345583 5 [(2, 1), (7, 1), (223, 1), (431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩

private theorem prime_1345957 : Nat.Prime 1345957 := by
  refine primeOfLucasCertificate 1345957 2 [(2, 2), (3, 1), (112163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_112163, by reduce_mod_char; decide⟩

private theorem prime_1346341 : Nat.Prime 1346341 := by
  refine primeOfLucasCertificate 1346341 2 [(2, 2), (3, 1), (5, 1), (19, 1), (1181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_1181, by reduce_mod_char; decide⟩

private theorem prime_1346711 : Nat.Prime 1346711 := by
  refine primeOfLucasCertificate 1346711 7 [(2, 1), (5, 1), (137, 1), (983, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_983, by reduce_mod_char; decide⟩

private theorem prime_1347091 : Nat.Prime 1347091 := by
  refine primeOfLucasCertificate 1347091 2 [(2, 1), (3, 1), (5, 1), (83, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_1347473 : Nat.Prime 1347473 := by
  refine primeOfLucasCertificate 1347473 3 [(2, 4), (7, 1), (53, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_1347817 : Nat.Prime 1347817 := by
  refine primeOfLucasCertificate 1347817 5 [(2, 3), (3, 1), (89, 1), (631, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_631, by reduce_mod_char; decide⟩

private theorem prime_1348177 : Nat.Prime 1348177 := by
  refine primeOfLucasCertificate 1348177 5 [(2, 4), (3, 1), (28087, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_28087, by reduce_mod_char; decide⟩

private theorem prime_1348561 : Nat.Prime 1348561 := by
  refine primeOfLucasCertificate 1348561 26 [(2, 4), (3, 2), (5, 1), (1873, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1873, by reduce_mod_char; decide⟩

private theorem prime_1348939 : Nat.Prime 1348939 := by
  refine primeOfLucasCertificate 1348939 2 [(2, 1), (3, 2), (74941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_74941, by reduce_mod_char; decide⟩

private theorem prime_1349317 : Nat.Prime 1349317 := by
  refine primeOfLucasCertificate 1349317 15 [(2, 2), (3, 2), (37, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_1349701 : Nat.Prime 1349701 := by
  refine primeOfLucasCertificate 1349701 2 [(2, 2), (3, 1), (5, 2), (11, 1), (409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_409, by reduce_mod_char; decide⟩

private theorem prime_1350073 : Nat.Prime 1350073 := by
  refine primeOfLucasCertificate 1350073 10 [(2, 3), (3, 2), (17, 1), (1103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1103, by reduce_mod_char; decide⟩

private theorem prime_1350457 : Nat.Prime 1350457 := by
  refine primeOfLucasCertificate 1350457 5 [(2, 3), (3, 1), (56269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_56269, by reduce_mod_char; decide⟩

private theorem prime_1350823 : Nat.Prime 1350823 := by
  refine primeOfLucasCertificate 1350823 3 [(2, 1), (3, 1), (11, 1), (97, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_1351199 : Nat.Prime 1351199 := by
  refine primeOfLucasCertificate 1351199 11 [(2, 1), (89, 1), (7591, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_7591, by reduce_mod_char; decide⟩

private theorem prime_1351547 : Nat.Prime 1351547 := by
  refine primeOfLucasCertificate 1351547 2 [(2, 1), (7, 1), (19, 1), (5081, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_5081, by reduce_mod_char; decide⟩

private theorem prime_1351921 : Nat.Prime 1351921 := by
  refine primeOfLucasCertificate 1351921 22 [(2, 4), (3, 1), (5, 1), (43, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_1352293 : Nat.Prime 1352293 := by
  refine primeOfLucasCertificate 1352293 2 [(2, 2), (3, 1), (112691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_112691, by reduce_mod_char; decide⟩

private theorem prime_1352669 : Nat.Prime 1352669 := by
  refine primeOfLucasCertificate 1352669 2 [(2, 2), (338167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_338167, by reduce_mod_char; decide⟩

private theorem prime_1353043 : Nat.Prime 1353043 := by
  refine primeOfLucasCertificate 1353043 3 [(2, 1), (3, 2), (75169, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_75169, by reduce_mod_char; decide⟩

private theorem prime_1353397 : Nat.Prime 1353397 := by
  refine primeOfLucasCertificate 1353397 5 [(2, 2), (3, 1), (11, 1), (10253, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_10253, by reduce_mod_char; decide⟩

private theorem prime_1353767 : Nat.Prime 1353767 := by
  refine primeOfLucasCertificate 1353767 5 [(2, 1), (676883, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_676883, by reduce_mod_char; decide⟩

private theorem prime_1354153 : Nat.Prime 1354153 := by
  refine primeOfLucasCertificate 1354153 5 [(2, 3), (3, 1), (17, 1), (3319, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3319, by reduce_mod_char; decide⟩

private theorem prime_1354523 : Nat.Prime 1354523 := by
  refine primeOfLucasCertificate 1354523 2 [(2, 1), (13, 1), (59, 1), (883, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_883, by reduce_mod_char; decide⟩

private theorem prime_1354901 : Nat.Prime 1354901 := by
  refine primeOfLucasCertificate 1354901 3 [(2, 2), (5, 2), (17, 1), (797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_797, by reduce_mod_char; decide⟩

private theorem prime_1355281 : Nat.Prime 1355281 := by
  refine primeOfLucasCertificate 1355281 17 [(2, 4), (3, 1), (5, 1), (5647, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5647, by reduce_mod_char; decide⟩

private theorem prime_1355659 : Nat.Prime 1355659 := by
  refine primeOfLucasCertificate 1355659 3 [(2, 1), (3, 1), (225943, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_225943, by reduce_mod_char; decide⟩

private theorem prime_1356037 : Nat.Prime 1356037 := by
  refine primeOfLucasCertificate 1356037 2 [(2, 2), (3, 1), (11, 1), (10273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_10273, by reduce_mod_char; decide⟩

private theorem prime_1356409 : Nat.Prime 1356409 := by
  refine primeOfLucasCertificate 1356409 7 [(2, 3), (3, 2), (18839, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_18839, by reduce_mod_char; decide⟩

private theorem prime_1356763 : Nat.Prime 1356763 := by
  refine primeOfLucasCertificate 1356763 2 [(2, 1), (3, 1), (11, 1), (61, 1), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_1357129 : Nat.Prime 1357129 := by
  refine primeOfLucasCertificate 1357129 13 [(2, 3), (3, 3), (61, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_1357513 : Nat.Prime 1357513 := by
  refine primeOfLucasCertificate 1357513 7 [(2, 3), (3, 1), (13, 1), (19, 1), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_1357901 : Nat.Prime 1357901 := by
  refine primeOfLucasCertificate 1357901 2 [(2, 2), (5, 2), (37, 1), (367, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_367, by reduce_mod_char; decide⟩

private theorem prime_1358281 : Nat.Prime 1358281 := by
  refine primeOfLucasCertificate 1358281 29 [(2, 3), (3, 2), (5, 1), (7, 3), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_1358647 : Nat.Prime 1358647 := by
  refine primeOfLucasCertificate 1358647 3 [(2, 1), (3, 1), (127, 1), (1783, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_1783, by reduce_mod_char; decide⟩

private theorem prime_1359023 : Nat.Prime 1359023 := by
  refine primeOfLucasCertificate 1359023 5 [(2, 1), (7, 1), (97073, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_97073, by reduce_mod_char; decide⟩

private theorem prime_1359401 : Nat.Prime 1359401 := by
  refine primeOfLucasCertificate 1359401 3 [(2, 3), (5, 2), (7, 1), (971, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_971, by reduce_mod_char; decide⟩

private theorem prime_1359769 : Nat.Prime 1359769 := by
  refine primeOfLucasCertificate 1359769 13 [(2, 3), (3, 1), (53, 1), (1069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_1069, by reduce_mod_char; decide⟩

private theorem prime_1360141 : Nat.Prime 1360141 := by
  refine primeOfLucasCertificate 1360141 6 [(2, 2), (3, 1), (5, 1), (22669, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_22669, by reduce_mod_char; decide⟩

private theorem prime_1360529 : Nat.Prime 1360529 := by
  refine primeOfLucasCertificate 1360529 3 [(2, 4), (13, 1), (31, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_1360903 : Nat.Prime 1360903 := by
  refine primeOfLucasCertificate 1360903 3 [(2, 1), (3, 1), (226817, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_226817, by reduce_mod_char; decide⟩

private theorem prime_1361291 : Nat.Prime 1361291 := by
  refine primeOfLucasCertificate 1361291 6 [(2, 1), (5, 1), (7, 1), (19447, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19447, by reduce_mod_char; decide⟩

private theorem prime_1361677 : Nat.Prime 1361677 := by
  refine primeOfLucasCertificate 1361677 2 [(2, 2), (3, 1), (53, 1), (2141, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_2141, by reduce_mod_char; decide⟩

private theorem prime_1362059 : Nat.Prime 1362059 := by
  refine primeOfLucasCertificate 1362059 2 [(2, 1), (197, 1), (3457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩
  · exact ⟨prime_3457, by reduce_mod_char; decide⟩

private theorem prime_1362443 : Nat.Prime 1362443 := by
  refine primeOfLucasCertificate 1362443 2 [(2, 1), (681221, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_681221, by reduce_mod_char; decide⟩

private theorem prime_1362833 : Nat.Prime 1362833 := by
  refine primeOfLucasCertificate 1362833 3 [(2, 4), (19, 1), (4483, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_4483, by reduce_mod_char; decide⟩

private theorem prime_1363223 : Nat.Prime 1363223 := by
  refine primeOfLucasCertificate 1363223 5 [(2, 1), (7, 1), (97373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_97373, by reduce_mod_char; decide⟩

private theorem prime_1363603 : Nat.Prime 1363603 := by
  refine primeOfLucasCertificate 1363603 2 [(2, 1), (3, 1), (227267, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_227267, by reduce_mod_char; decide⟩

private theorem prime_1363993 : Nat.Prime 1363993 := by
  refine primeOfLucasCertificate 1363993 13 [(2, 3), (3, 1), (7, 1), (23, 1), (353, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩

private theorem prime_1364381 : Nat.Prime 1364381 := by
  refine primeOfLucasCertificate 1364381 2 [(2, 2), (5, 1), (68219, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_68219, by reduce_mod_char; decide⟩

private theorem prime_1364771 : Nat.Prime 1364771 := by
  refine primeOfLucasCertificate 1364771 2 [(2, 1), (5, 1), (11, 1), (19, 1), (653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_653, by reduce_mod_char; decide⟩

private theorem prime_1365149 : Nat.Prime 1365149 := by
  refine primeOfLucasCertificate 1365149 2 [(2, 2), (341287, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_341287, by reduce_mod_char; decide⟩

private theorem prime_1365503 : Nat.Prime 1365503 := by
  refine primeOfLucasCertificate 1365503 5 [(2, 1), (682751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_682751, by reduce_mod_char; decide⟩

private theorem prime_1365877 : Nat.Prime 1365877 := by
  refine primeOfLucasCertificate 1365877 2 [(2, 2), (3, 3), (12647, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_12647, by reduce_mod_char; decide⟩

private theorem prime_1366241 : Nat.Prime 1366241 := by
  refine primeOfLucasCertificate 1366241 3 [(2, 5), (5, 1), (8539, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_8539, by reduce_mod_char; decide⟩

private theorem prime_1366627 : Nat.Prime 1366627 := by
  refine primeOfLucasCertificate 1366627 2 [(2, 1), (3, 1), (43, 1), (5297, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_5297, by reduce_mod_char; decide⟩

private theorem prime_1367017 : Nat.Prime 1367017 := by
  refine primeOfLucasCertificate 1367017 5 [(2, 3), (3, 1), (7, 1), (79, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_1367393 : Nat.Prime 1367393 := by
  refine primeOfLucasCertificate 1367393 3 [(2, 5), (13, 1), (19, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_1367783 : Nat.Prime 1367783 := by
  refine primeOfLucasCertificate 1367783 7 [(2, 1), (13, 1), (31, 1), (1697, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_1697, by reduce_mod_char; decide⟩

private theorem prime_1368173 : Nat.Prime 1368173 := by
  refine primeOfLucasCertificate 1368173 2 [(2, 2), (13, 1), (83, 1), (317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩

private theorem prime_1368547 : Nat.Prime 1368547 := by
  refine primeOfLucasCertificate 1368547 2 [(2, 1), (3, 1), (23, 1), (47, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_1368911 : Nat.Prime 1368911 := by
  refine primeOfLucasCertificate 1368911 11 [(2, 1), (5, 1), (367, 1), (373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_367, by reduce_mod_char; decide⟩
  · exact ⟨prime_373, by reduce_mod_char; decide⟩

private theorem prime_1369297 : Nat.Prime 1369297 := by
  refine primeOfLucasCertificate 1369297 5 [(2, 4), (3, 2), (37, 1), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_1369657 : Nat.Prime 1369657 := by
  refine primeOfLucasCertificate 1369657 10 [(2, 3), (3, 3), (17, 1), (373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_373, by reduce_mod_char; decide⟩

private theorem prime_1370027 : Nat.Prime 1370027 := by
  refine primeOfLucasCertificate 1370027 2 [(2, 1), (7, 1), (97859, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_97859, by reduce_mod_char; decide⟩

private theorem prime_1370407 : Nat.Prime 1370407 := by
  refine primeOfLucasCertificate 1370407 6 [(2, 1), (3, 1), (37, 1), (6173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_6173, by reduce_mod_char; decide⟩

private theorem prime_1370779 : Nat.Prime 1370779 := by
  refine primeOfLucasCertificate 1370779 2 [(2, 1), (3, 1), (17, 1), (89, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_1371157 : Nat.Prime 1371157 := by
  refine primeOfLucasCertificate 1371157 2 [(2, 2), (3, 1), (163, 1), (701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩
  · exact ⟨prime_701, by reduce_mod_char; decide⟩

private theorem prime_1371541 : Nat.Prime 1371541 := by
  refine primeOfLucasCertificate 1371541 2 [(2, 2), (3, 1), (5, 1), (22859, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_22859, by reduce_mod_char; decide⟩

private theorem prime_1371913 : Nat.Prime 1371913 := by
  refine primeOfLucasCertificate 1371913 5 [(2, 3), (3, 1), (57163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_57163, by reduce_mod_char; decide⟩

private theorem prime_1372303 : Nat.Prime 1372303 := by
  refine primeOfLucasCertificate 1372303 3 [(2, 1), (3, 4), (43, 1), (197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩

private theorem prime_1372673 : Nat.Prime 1372673 := by
  refine primeOfLucasCertificate 1372673 3 [(2, 9), (7, 1), (383, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_383, by reduce_mod_char; decide⟩

private theorem prime_1373059 : Nat.Prime 1373059 := by
  refine primeOfLucasCertificate 1373059 2 [(2, 1), (3, 3), (47, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_1373441 : Nat.Prime 1373441 := by
  refine primeOfLucasCertificate 1373441 3 [(2, 8), (5, 1), (29, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_1373819 : Nat.Prime 1373819 := by
  refine primeOfLucasCertificate 1373819 2 [(2, 1), (491, 1), (1399, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩
  · exact ⟨prime_1399, by reduce_mod_char; decide⟩

private theorem prime_1374209 : Nat.Prime 1374209 := by
  refine primeOfLucasCertificate 1374209 3 [(2, 11), (11, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_1374589 : Nat.Prime 1374589 := by
  refine primeOfLucasCertificate 1374589 2 [(2, 2), (3, 2), (38183, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_38183, by reduce_mod_char; decide⟩

private theorem prime_1374953 : Nat.Prime 1374953 := by
  refine primeOfLucasCertificate 1374953 3 [(2, 3), (171869, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_171869, by reduce_mod_char; decide⟩

private theorem prime_1375337 : Nat.Prime 1375337 := by
  refine primeOfLucasCertificate 1375337 3 [(2, 3), (171917, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_171917, by reduce_mod_char; decide⟩

private theorem prime_1375727 : Nat.Prime 1375727 := by
  refine primeOfLucasCertificate 1375727 5 [(2, 1), (11, 1), (62533, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_62533, by reduce_mod_char; decide⟩

private theorem prime_1376093 : Nat.Prime 1376093 := by
  refine primeOfLucasCertificate 1376093 2 [(2, 2), (53, 1), (6491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_6491, by reduce_mod_char; decide⟩

private theorem prime_1376471 : Nat.Prime 1376471 := by
  refine primeOfLucasCertificate 1376471 13 [(2, 1), (5, 1), (59, 1), (2333, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_2333, by reduce_mod_char; decide⟩

private theorem prime_1376839 : Nat.Prime 1376839 := by
  refine primeOfLucasCertificate 1376839 3 [(2, 1), (3, 5), (2833, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2833, by reduce_mod_char; decide⟩

private theorem prime_1377223 : Nat.Prime 1377223 := by
  refine primeOfLucasCertificate 1377223 5 [(2, 1), (3, 1), (7, 1), (11, 2), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_1377601 : Nat.Prime 1377601 := by
  refine primeOfLucasCertificate 1377601 29 [(2, 6), (3, 1), (5, 2), (7, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_1377983 : Nat.Prime 1377983 := by
  refine primeOfLucasCertificate 1377983 5 [(2, 1), (97, 1), (7103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_7103, by reduce_mod_char; decide⟩

private theorem prime_1378373 : Nat.Prime 1378373 := by
  refine primeOfLucasCertificate 1378373 2 [(2, 2), (509, 1), (677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩
  · exact ⟨prime_677, by reduce_mod_char; decide⟩

private theorem prime_1378763 : Nat.Prime 1378763 := by
  refine primeOfLucasCertificate 1378763 2 [(2, 1), (7, 2), (11, 1), (1279, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1279, by reduce_mod_char; decide⟩

private theorem prime_1379141 : Nat.Prime 1379141 := by
  refine primeOfLucasCertificate 1379141 2 [(2, 2), (5, 1), (7, 1), (9851, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_9851, by reduce_mod_char; decide⟩

private theorem prime_1379519 : Nat.Prime 1379519 := by
  refine primeOfLucasCertificate 1379519 13 [(2, 1), (7, 1), (211, 1), (467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩
  · exact ⟨prime_467, by reduce_mod_char; decide⟩

private theorem prime_1379897 : Nat.Prime 1379897 := by
  refine primeOfLucasCertificate 1379897 3 [(2, 3), (7, 1), (41, 1), (601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩

private theorem prime_1380289 : Nat.Prime 1380289 := by
  refine primeOfLucasCertificate 1380289 57 [(2, 6), (3, 1), (7, 1), (13, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_1380679 : Nat.Prime 1380679 := by
  refine primeOfLucasCertificate 1380679 15 [(2, 1), (3, 1), (13, 1), (31, 1), (571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_571, by reduce_mod_char; decide⟩

private theorem prime_1381069 : Nat.Prime 1381069 := by
  refine primeOfLucasCertificate 1381069 2 [(2, 2), (3, 2), (13, 2), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_1381459 : Nat.Prime 1381459 := by
  refine primeOfLucasCertificate 1381459 3 [(2, 1), (3, 1), (13, 1), (89, 1), (199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩

private theorem prime_1381837 : Nat.Prime 1381837 := by
  refine primeOfLucasCertificate 1381837 2 [(2, 2), (3, 1), (115153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_115153, by reduce_mod_char; decide⟩

private theorem prime_1382221 : Nat.Prime 1382221 := by
  refine primeOfLucasCertificate 1382221 2 [(2, 2), (3, 2), (5, 1), (7, 1), (1097, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1097, by reduce_mod_char; decide⟩

private theorem prime_1382609 : Nat.Prime 1382609 := by
  refine primeOfLucasCertificate 1382609 3 [(2, 4), (86413, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_86413, by reduce_mod_char; decide⟩

private theorem prime_1382999 : Nat.Prime 1382999 := by
  refine primeOfLucasCertificate 1382999 7 [(2, 1), (691499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_691499, by reduce_mod_char; decide⟩

private theorem prime_1383391 : Nat.Prime 1383391 := by
  refine primeOfLucasCertificate 1383391 3 [(2, 1), (3, 2), (5, 1), (19, 1), (809, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_809, by reduce_mod_char; decide⟩

private theorem prime_1383769 : Nat.Prime 1383769 := by
  refine primeOfLucasCertificate 1383769 11 [(2, 3), (3, 2), (19219, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19219, by reduce_mod_char; decide⟩

private theorem prime_1384139 : Nat.Prime 1384139 := by
  refine primeOfLucasCertificate 1384139 2 [(2, 1), (7, 1), (98867, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_98867, by reduce_mod_char; decide⟩

private theorem prime_1384507 : Nat.Prime 1384507 := by
  refine primeOfLucasCertificate 1384507 2 [(2, 1), (3, 3), (25639, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_25639, by reduce_mod_char; decide⟩

private theorem prime_1384879 : Nat.Prime 1384879 := by
  refine primeOfLucasCertificate 1384879 6 [(2, 1), (3, 1), (11, 1), (20983, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_20983, by reduce_mod_char; decide⟩

private theorem prime_1385213 : Nat.Prime 1385213 := by
  refine primeOfLucasCertificate 1385213 2 [(2, 2), (346303, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_346303, by reduce_mod_char; decide⟩

private theorem prime_1385603 : Nat.Prime 1385603 := by
  refine primeOfLucasCertificate 1385603 2 [(2, 1), (17, 1), (83, 1), (491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩

private theorem prime_1385987 : Nat.Prime 1385987 := by
  refine primeOfLucasCertificate 1385987 2 [(2, 1), (7, 1), (98999, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_98999, by reduce_mod_char; decide⟩

private theorem prime_1386379 : Nat.Prime 1386379 := by
  refine primeOfLucasCertificate 1386379 3 [(2, 1), (3, 2), (7, 1), (11003, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11003, by reduce_mod_char; decide⟩

private theorem prime_1386767 : Nat.Prime 1386767 := by
  refine primeOfLucasCertificate 1386767 5 [(2, 1), (67, 1), (79, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_1387151 : Nat.Prime 1387151 := by
  refine primeOfLucasCertificate 1387151 31 [(2, 1), (5, 2), (27743, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_27743, by reduce_mod_char; decide⟩

private theorem prime_1387531 : Nat.Prime 1387531 := by
  refine primeOfLucasCertificate 1387531 2 [(2, 1), (3, 5), (5, 1), (571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_571, by reduce_mod_char; decide⟩

private theorem prime_1387921 : Nat.Prime 1387921 := by
  refine primeOfLucasCertificate 1387921 11 [(2, 4), (3, 1), (5, 1), (5783, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5783, by reduce_mod_char; decide⟩

private theorem prime_1388297 : Nat.Prime 1388297 := by
  refine primeOfLucasCertificate 1388297 10 [(2, 3), (7, 1), (13, 1), (1907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1907, by reduce_mod_char; decide⟩

private theorem prime_1388687 : Nat.Prime 1388687 := by
  refine primeOfLucasCertificate 1388687 5 [(2, 1), (13, 1), (53411, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_53411, by reduce_mod_char; decide⟩

private theorem prime_1389007 : Nat.Prime 1389007 := by
  refine primeOfLucasCertificate 1389007 3 [(2, 1), (3, 2), (77167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_77167, by reduce_mod_char; decide⟩

private theorem prime_1389383 : Nat.Prime 1389383 := by
  refine primeOfLucasCertificate 1389383 5 [(2, 1), (701, 1), (991, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_701, by reduce_mod_char; decide⟩
  · exact ⟨prime_991, by reduce_mod_char; decide⟩

private theorem prime_1389769 : Nat.Prime 1389769 := by
  refine primeOfLucasCertificate 1389769 7 [(2, 3), (3, 1), (79, 1), (733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_733, by reduce_mod_char; decide⟩

private theorem prime_1390159 : Nat.Prime 1390159 := by
  refine primeOfLucasCertificate 1390159 11 [(2, 1), (3, 2), (7, 1), (11, 1), (17, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1390547 : Nat.Prime 1390547 := by
  refine primeOfLucasCertificate 1390547 2 [(2, 1), (719, 1), (967, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_719, by reduce_mod_char; decide⟩
  · exact ⟨prime_967, by reduce_mod_char; decide⟩

private theorem prime_1390937 : Nat.Prime 1390937 := by
  refine primeOfLucasCertificate 1390937 3 [(2, 3), (173867, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_173867, by reduce_mod_char; decide⟩

private theorem prime_1391323 : Nat.Prime 1391323 := by
  refine primeOfLucasCertificate 1391323 2 [(2, 1), (3, 1), (67, 1), (3461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_3461, by reduce_mod_char; decide⟩

private theorem prime_1391713 : Nat.Prime 1391713 := by
  refine primeOfLucasCertificate 1391713 5 [(2, 5), (3, 1), (7, 1), (19, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_1392103 : Nat.Prime 1392103 := by
  refine primeOfLucasCertificate 1392103 3 [(2, 1), (3, 2), (77339, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_77339, by reduce_mod_char; decide⟩

private theorem prime_1392497 : Nat.Prime 1392497 := by
  refine primeOfLucasCertificate 1392497 5 [(2, 4), (7, 1), (12433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_12433, by reduce_mod_char; decide⟩

private theorem prime_1392889 : Nat.Prime 1392889 := by
  refine primeOfLucasCertificate 1392889 29 [(2, 3), (3, 1), (7, 1), (8291, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_8291, by reduce_mod_char; decide⟩

private theorem prime_1393283 : Nat.Prime 1393283 := by
  refine primeOfLucasCertificate 1393283 2 [(2, 1), (11, 1), (63331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_63331, by reduce_mod_char; decide⟩

private theorem prime_1393663 : Nat.Prime 1393663 := by
  refine primeOfLucasCertificate 1393663 6 [(2, 1), (3, 1), (23, 1), (10099, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_10099, by reduce_mod_char; decide⟩

private theorem prime_1394047 : Nat.Prime 1394047 := by
  refine primeOfLucasCertificate 1394047 3 [(2, 1), (3, 2), (77447, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_77447, by reduce_mod_char; decide⟩

private theorem prime_1394441 : Nat.Prime 1394441 := by
  refine primeOfLucasCertificate 1394441 3 [(2, 3), (5, 1), (71, 1), (491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩

private theorem prime_1394831 : Nat.Prime 1394831 := by
  refine primeOfLucasCertificate 1394831 7 [(2, 1), (5, 1), (139483, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_139483, by reduce_mod_char; decide⟩

private theorem prime_1395223 : Nat.Prime 1395223 := by
  refine primeOfLucasCertificate 1395223 3 [(2, 1), (3, 1), (127, 1), (1831, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_1831, by reduce_mod_char; decide⟩

private theorem prime_1395613 : Nat.Prime 1395613 := by
  refine primeOfLucasCertificate 1395613 2 [(2, 2), (3, 2), (38767, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_38767, by reduce_mod_char; decide⟩

private theorem prime_1396007 : Nat.Prime 1396007 := by
  refine primeOfLucasCertificate 1396007 5 [(2, 1), (17, 1), (19, 1), (2161, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_2161, by reduce_mod_char; decide⟩

private theorem prime_1396393 : Nat.Prime 1396393 := by
  refine primeOfLucasCertificate 1396393 7 [(2, 3), (3, 1), (83, 1), (701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_701, by reduce_mod_char; decide⟩

private theorem prime_1396757 : Nat.Prime 1396757 := by
  refine primeOfLucasCertificate 1396757 2 [(2, 2), (29, 1), (12041, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_12041, by reduce_mod_char; decide⟩

private theorem prime_1397131 : Nat.Prime 1397131 := by
  refine primeOfLucasCertificate 1397131 2 [(2, 1), (3, 1), (5, 1), (7, 1), (6653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_6653, by reduce_mod_char; decide⟩

private theorem prime_1397521 : Nat.Prime 1397521 := by
  refine primeOfLucasCertificate 1397521 7 [(2, 4), (3, 3), (5, 1), (647, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_647, by reduce_mod_char; decide⟩

private theorem prime_1397909 : Nat.Prime 1397909 := by
  refine primeOfLucasCertificate 1397909 2 [(2, 2), (349477, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_349477, by reduce_mod_char; decide⟩

private theorem prime_1398289 : Nat.Prime 1398289 := by
  refine primeOfLucasCertificate 1398289 11 [(2, 4), (3, 1), (29131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29131, by reduce_mod_char; decide⟩

private theorem prime_1398667 : Nat.Prime 1398667 := by
  refine primeOfLucasCertificate 1398667 2 [(2, 1), (3, 1), (19, 1), (12269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_12269, by reduce_mod_char; decide⟩

private theorem prime_1399039 : Nat.Prime 1399039 := by
  refine primeOfLucasCertificate 1399039 3 [(2, 1), (3, 1), (233173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_233173, by reduce_mod_char; decide⟩

private theorem prime_1399427 : Nat.Prime 1399427 := by
  refine primeOfLucasCertificate 1399427 5 [(2, 1), (7, 1), (19, 1), (5261, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_5261, by reduce_mod_char; decide⟩

private theorem prime_1399819 : Nat.Prime 1399819 := by
  refine primeOfLucasCertificate 1399819 7 [(2, 1), (3, 1), (7, 1), (33329, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_33329, by reduce_mod_char; decide⟩

private theorem prime_1400197 : Nat.Prime 1400197 := by
  refine primeOfLucasCertificate 1400197 5 [(2, 2), (3, 1), (7, 1), (79, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_1400587 : Nat.Prime 1400587 := by
  refine primeOfLucasCertificate 1400587 2 [(2, 1), (3, 1), (11, 1), (21221, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_21221, by reduce_mod_char; decide⟩

private theorem prime_1400947 : Nat.Prime 1400947 := by
  refine primeOfLucasCertificate 1400947 2 [(2, 1), (3, 1), (19, 1), (12289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_12289, by reduce_mod_char; decide⟩

private theorem prime_1401319 : Nat.Prime 1401319 := by
  refine primeOfLucasCertificate 1401319 3 [(2, 1), (3, 2), (127, 1), (613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_613, by reduce_mod_char; decide⟩

private theorem prime_1401713 : Nat.Prime 1401713 := by
  refine primeOfLucasCertificate 1401713 3 [(2, 4), (13, 1), (23, 1), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

private theorem prime_1402087 : Nat.Prime 1402087 := by
  refine primeOfLucasCertificate 1402087 5 [(2, 1), (3, 1), (7, 2), (19, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_1402477 : Nat.Prime 1402477 := by
  refine primeOfLucasCertificate 1402477 5 [(2, 2), (3, 1), (73, 1), (1601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_1601, by reduce_mod_char; decide⟩

private theorem prime_1402871 : Nat.Prime 1402871 := by
  refine primeOfLucasCertificate 1402871 7 [(2, 1), (5, 1), (7, 3), (409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_409, by reduce_mod_char; decide⟩

private theorem prime_1403261 : Nat.Prime 1403261 := by
  refine primeOfLucasCertificate 1403261 2 [(2, 2), (5, 1), (70163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_70163, by reduce_mod_char; decide⟩

private theorem prime_1403653 : Nat.Prime 1403653 := by
  refine primeOfLucasCertificate 1403653 2 [(2, 2), (3, 1), (53, 1), (2207, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_2207, by reduce_mod_char; decide⟩

private theorem prime_1403981 : Nat.Prime 1403981 := by
  refine primeOfLucasCertificate 1403981 2 [(2, 2), (5, 1), (70199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_70199, by reduce_mod_char; decide⟩

private theorem prime_1404371 : Nat.Prime 1404371 := by
  refine primeOfLucasCertificate 1404371 2 [(2, 1), (5, 1), (11, 1), (17, 1), (751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_751, by reduce_mod_char; decide⟩

private theorem prime_1404763 : Nat.Prime 1404763 := by
  refine primeOfLucasCertificate 1404763 3 [(2, 1), (3, 1), (257, 1), (911, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩
  · exact ⟨prime_911, by reduce_mod_char; decide⟩

private theorem prime_1405153 : Nat.Prime 1405153 := by
  refine primeOfLucasCertificate 1405153 5 [(2, 5), (3, 2), (7, 1), (17, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_1405531 : Nat.Prime 1405531 := by
  refine primeOfLucasCertificate 1405531 2 [(2, 1), (3, 2), (5, 1), (7, 1), (23, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_1405927 : Nat.Prime 1405927 := by
  refine primeOfLucasCertificate 1405927 5 [(2, 1), (3, 2), (37, 1), (2111, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_2111, by reduce_mod_char; decide⟩

private theorem prime_1406311 : Nat.Prime 1406311 := by
  refine primeOfLucasCertificate 1406311 6 [(2, 1), (3, 1), (5, 1), (46877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_46877, by reduce_mod_char; decide⟩

theorem gapBatch018 : ∀ x : ℕ, 1298437 ≤ x → x ≤ 1316055 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1298437 1316055 [
    (⟨1298387, prime_1298387⟩, 1298766), (⟨1298747, prime_1298747⟩, 1299126), (⟨1299101, prime_1299101⟩, 1299480),
    (⟨1299457, prime_1299457⟩, 1299836), (⟨1299833, prime_1299833⟩, 1300213), (⟨1300199, prime_1300199⟩, 1300579),
    (⟨1300573, prime_1300573⟩, 1300953), (⟨1300931, prime_1300931⟩, 1301311), (⟨1301297, prime_1301297⟩, 1301677),
    (⟨1301669, prime_1301669⟩, 1302049), (⟨1302043, prime_1302043⟩, 1302423), (⟨1302397, prime_1302397⟩, 1302777),
    (⟨1302757, prime_1302757⟩, 1303137), (⟨1303129, prime_1303129⟩, 1303509), (⟨1303507, prime_1303507⟩, 1303887),
    (⟨1303879, prime_1303879⟩, 1304259), (⟨1304249, prime_1304249⟩, 1304629), (⟨1304627, prime_1304627⟩, 1305007),
    (⟨1304987, prime_1304987⟩, 1305367), (⟨1305307, prime_1305307⟩, 1305687), (⟨1305679, prime_1305679⟩, 1306059),
    (⟨1306051, prime_1306051⟩, 1306431), (⟨1306429, prime_1306429⟩, 1306809), (⟨1306777, prime_1306777⟩, 1307158),
    (⟨1307153, prime_1307153⟩, 1307534), (⟨1307519, prime_1307519⟩, 1307900), (⟨1307893, prime_1307893⟩, 1308274),
    (⟨1308247, prime_1308247⟩, 1308628), (⟨1308613, prime_1308613⟩, 1308994), (⟨1308977, prime_1308977⟩, 1309358),
    (⟨1309351, prime_1309351⟩, 1309732), (⟨1309723, prime_1309723⟩, 1310104), (⟨1310093, prime_1310093⟩, 1310474),
    (⟨1310473, prime_1310473⟩, 1310854), (⟨1310851, prime_1310851⟩, 1311232), (⟨1311229, prime_1311229⟩, 1311610),
    (⟨1311599, prime_1311599⟩, 1311980), (⟨1311971, prime_1311971⟩, 1312352), (⟨1312351, prime_1312351⟩, 1312732),
    (⟨1312733, prime_1312733⟩, 1313114), (⟨1313087, prime_1313087⟩, 1313468), (⟨1313467, prime_1313467⟩, 1313849),
    (⟨1313843, prime_1313843⟩, 1314225), (⟨1314217, prime_1314217⟩, 1314599), (⟨1314587, prime_1314587⟩, 1314969),
    (⟨1314953, prime_1314953⟩, 1315335), (⟨1315309, prime_1315309⟩, 1315691), (⟨1315673, prime_1315673⟩, 1316055)] (by decide +kernel)

theorem gapBatch019 : ∀ x : ℕ, 1316056 ≤ x → x ≤ 1333955 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1316056 1333955 [
    (⟨1316041, prime_1316041⟩, 1316423), (⟨1316417, prime_1316417⟩, 1316799), (⟨1316779, prime_1316779⟩, 1317161),
    (⟨1317161, prime_1317161⟩, 1317543), (⟨1317541, prime_1317541⟩, 1317923), (⟨1317917, prime_1317917⟩, 1318299),
    (⟨1318283, prime_1318283⟩, 1318665), (⟨1318663, prime_1318663⟩, 1319045), (⟨1319033, prime_1319033⟩, 1319415),
    (⟨1319411, prime_1319411⟩, 1319793), (⟨1319779, prime_1319779⟩, 1320161), (⟨1320161, prime_1320161⟩, 1320543),
    (⟨1320541, prime_1320541⟩, 1320924), (⟨1320923, prime_1320923⟩, 1321306), (⟨1321303, prime_1321303⟩, 1321686),
    (⟨1321681, prime_1321681⟩, 1322064), (⟨1322033, prime_1322033⟩, 1322416), (⟨1322389, prime_1322389⟩, 1322772),
    (⟨1322767, prime_1322767⟩, 1323150), (⟨1323149, prime_1323149⟩, 1323532), (⟨1323533, prime_1323533⟩, 1323916),
    (⟨1323899, prime_1323899⟩, 1324282), (⟨1324261, prime_1324261⟩, 1324644), (⟨1324627, prime_1324627⟩, 1325010),
    (⟨1325011, prime_1325011⟩, 1325394), (⟨1325351, prime_1325351⟩, 1325734), (⟨1325707, prime_1325707⟩, 1326090),
    (⟨1326089, prime_1326089⟩, 1326472), (⟨1326467, prime_1326467⟩, 1326850), (⟨1326839, prime_1326839⟩, 1327222),
    (⟨1327217, prime_1327217⟩, 1327601), (⟨1327577, prime_1327577⟩, 1327961), (⟨1327933, prime_1327933⟩, 1328317),
    (⟨1328317, prime_1328317⟩, 1328701), (⟨1328699, prime_1328699⟩, 1329083), (⟨1329073, prime_1329073⟩, 1329457),
    (⟨1329457, prime_1329457⟩, 1329841), (⟨1329799, prime_1329799⟩, 1330183), (⟨1330177, prime_1330177⟩, 1330561),
    (⟨1330559, prime_1330559⟩, 1330943), (⟨1330943, prime_1330943⟩, 1331327), (⟨1331327, prime_1331327⟩, 1331711),
    (⟨1331711, prime_1331711⟩, 1332095), (⟨1332077, prime_1332077⟩, 1332461), (⟨1332449, prime_1332449⟩, 1332833),
    (⟨1332833, prime_1332833⟩, 1333217), (⟨1333193, prime_1333193⟩, 1333577), (⟨1333571, prime_1333571⟩, 1333955)] (by decide +kernel)

theorem gapBatch020 : ∀ x : ℕ, 1333956 ≤ x → x ≤ 1351934 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1333956 1351934 [
    (⟨1333949, prime_1333949⟩, 1334333), (⟨1334329, prime_1334329⟩, 1334714), (⟨1334681, prime_1334681⟩, 1335066),
    (⟨1335067, prime_1335067⟩, 1335452), (⟨1335431, prime_1335431⟩, 1335816), (⟨1335797, prime_1335797⟩, 1336182),
    (⟨1336177, prime_1336177⟩, 1336562), (⟨1336561, prime_1336561⟩, 1336946), (⟨1336943, prime_1336943⟩, 1337328),
    (⟨1337327, prime_1337327⟩, 1337712), (⟨1337701, prime_1337701⟩, 1338086), (⟨1338049, prime_1338049⟩, 1338434),
    (⟨1338433, prime_1338433⟩, 1338818), (⟨1338811, prime_1338811⟩, 1339196), (⟨1339187, prime_1339187⟩, 1339572),
    (⟨1339571, prime_1339571⟩, 1339956), (⟨1339951, prime_1339951⟩, 1340336), (⟨1340333, prime_1340333⟩, 1340718),
    (⟨1340707, prime_1340707⟩, 1341092), (⟨1341089, prime_1341089⟩, 1341475), (⟨1341469, prime_1341469⟩, 1341855),
    (⟨1341841, prime_1341841⟩, 1342227), (⟨1342223, prime_1342223⟩, 1342609), (⟨1342591, prime_1342591⟩, 1342977),
    (⟨1342973, prime_1342973⟩, 1343359), (⟨1343351, prime_1343351⟩, 1343737), (⟨1343723, prime_1343723⟩, 1344109),
    (⟨1344073, prime_1344073⟩, 1344459), (⟨1344457, prime_1344457⟩, 1344843), (⟨1344829, prime_1344829⟩, 1345215),
    (⟨1345207, prime_1345207⟩, 1345593), (⟨1345583, prime_1345583⟩, 1345969), (⟨1345957, prime_1345957⟩, 1346343),
    (⟨1346341, prime_1346341⟩, 1346727), (⟨1346711, prime_1346711⟩, 1347097), (⟨1347091, prime_1347091⟩, 1347477),
    (⟨1347473, prime_1347473⟩, 1347859), (⟨1347817, prime_1347817⟩, 1348203), (⟨1348177, prime_1348177⟩, 1348564),
    (⟨1348561, prime_1348561⟩, 1348948), (⟨1348939, prime_1348939⟩, 1349326), (⟨1349317, prime_1349317⟩, 1349704),
    (⟨1349701, prime_1349701⟩, 1350088), (⟨1350073, prime_1350073⟩, 1350460), (⟨1350457, prime_1350457⟩, 1350844),
    (⟨1350823, prime_1350823⟩, 1351210), (⟨1351199, prime_1351199⟩, 1351586), (⟨1351547, prime_1351547⟩, 1351934)] (by decide +kernel)

theorem gapBatch021 : ∀ x : ℕ, 1351935 ≤ x → x ≤ 1370047 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1351935 1370047 [
    (⟨1351921, prime_1351921⟩, 1352308), (⟨1352293, prime_1352293⟩, 1352680), (⟨1352669, prime_1352669⟩, 1353056),
    (⟨1353043, prime_1353043⟩, 1353430), (⟨1353397, prime_1353397⟩, 1353784), (⟨1353767, prime_1353767⟩, 1354154),
    (⟨1354153, prime_1354153⟩, 1354540), (⟨1354523, prime_1354523⟩, 1354910), (⟨1354901, prime_1354901⟩, 1355289),
    (⟨1355281, prime_1355281⟩, 1355669), (⟨1355659, prime_1355659⟩, 1356047), (⟨1356037, prime_1356037⟩, 1356425),
    (⟨1356409, prime_1356409⟩, 1356797), (⟨1356763, prime_1356763⟩, 1357151), (⟨1357129, prime_1357129⟩, 1357517),
    (⟨1357513, prime_1357513⟩, 1357901), (⟨1357901, prime_1357901⟩, 1358289), (⟨1358281, prime_1358281⟩, 1358669),
    (⟨1358647, prime_1358647⟩, 1359035), (⟨1359023, prime_1359023⟩, 1359411), (⟨1359401, prime_1359401⟩, 1359789),
    (⟨1359769, prime_1359769⟩, 1360157), (⟨1360141, prime_1360141⟩, 1360529), (⟨1360529, prime_1360529⟩, 1360917),
    (⟨1360903, prime_1360903⟩, 1361291), (⟨1361291, prime_1361291⟩, 1361679), (⟨1361677, prime_1361677⟩, 1362065),
    (⟨1362059, prime_1362059⟩, 1362448), (⟨1362443, prime_1362443⟩, 1362832), (⟨1362833, prime_1362833⟩, 1363222),
    (⟨1363223, prime_1363223⟩, 1363612), (⟨1363603, prime_1363603⟩, 1363992), (⟨1363993, prime_1363993⟩, 1364382),
    (⟨1364381, prime_1364381⟩, 1364770), (⟨1364771, prime_1364771⟩, 1365160), (⟨1365149, prime_1365149⟩, 1365538),
    (⟨1365503, prime_1365503⟩, 1365892), (⟨1365877, prime_1365877⟩, 1366266), (⟨1366241, prime_1366241⟩, 1366630),
    (⟨1366627, prime_1366627⟩, 1367016), (⟨1367017, prime_1367017⟩, 1367406), (⟨1367393, prime_1367393⟩, 1367782),
    (⟨1367783, prime_1367783⟩, 1368172), (⟨1368173, prime_1368173⟩, 1368562), (⟨1368547, prime_1368547⟩, 1368936),
    (⟨1368911, prime_1368911⟩, 1369301), (⟨1369297, prime_1369297⟩, 1369687), (⟨1369657, prime_1369657⟩, 1370047)] (by decide +kernel)

theorem gapBatch022 : ∀ x : ℕ, 1370048 ≤ x → x ≤ 1388313 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1370048 1388313 [
    (⟨1370027, prime_1370027⟩, 1370417), (⟨1370407, prime_1370407⟩, 1370797), (⟨1370779, prime_1370779⟩, 1371169),
    (⟨1371157, prime_1371157⟩, 1371547), (⟨1371541, prime_1371541⟩, 1371931), (⟨1371913, prime_1371913⟩, 1372303),
    (⟨1372303, prime_1372303⟩, 1372693), (⟨1372673, prime_1372673⟩, 1373063), (⟨1373059, prime_1373059⟩, 1373449),
    (⟨1373441, prime_1373441⟩, 1373831), (⟨1373819, prime_1373819⟩, 1374209), (⟨1374209, prime_1374209⟩, 1374599),
    (⟨1374589, prime_1374589⟩, 1374979), (⟨1374953, prime_1374953⟩, 1375343), (⟨1375337, prime_1375337⟩, 1375727),
    (⟨1375727, prime_1375727⟩, 1376117), (⟨1376093, prime_1376093⟩, 1376484), (⟨1376471, prime_1376471⟩, 1376862),
    (⟨1376839, prime_1376839⟩, 1377230), (⟨1377223, prime_1377223⟩, 1377614), (⟨1377601, prime_1377601⟩, 1377992),
    (⟨1377983, prime_1377983⟩, 1378374), (⟨1378373, prime_1378373⟩, 1378764), (⟨1378763, prime_1378763⟩, 1379154),
    (⟨1379141, prime_1379141⟩, 1379532), (⟨1379519, prime_1379519⟩, 1379910), (⟨1379897, prime_1379897⟩, 1380288),
    (⟨1380289, prime_1380289⟩, 1380680), (⟨1380679, prime_1380679⟩, 1381070), (⟨1381069, prime_1381069⟩, 1381460),
    (⟨1381459, prime_1381459⟩, 1381850), (⟨1381837, prime_1381837⟩, 1382228), (⟨1382221, prime_1382221⟩, 1382612),
    (⟨1382609, prime_1382609⟩, 1383000), (⟨1382999, prime_1382999⟩, 1383391), (⟨1383391, prime_1383391⟩, 1383783),
    (⟨1383769, prime_1383769⟩, 1384161), (⟨1384139, prime_1384139⟩, 1384531), (⟨1384507, prime_1384507⟩, 1384899),
    (⟨1384879, prime_1384879⟩, 1385271), (⟨1385213, prime_1385213⟩, 1385605), (⟨1385603, prime_1385603⟩, 1385995),
    (⟨1385987, prime_1385987⟩, 1386379), (⟨1386379, prime_1386379⟩, 1386771), (⟨1386767, prime_1386767⟩, 1387159),
    (⟨1387151, prime_1387151⟩, 1387543), (⟨1387531, prime_1387531⟩, 1387923), (⟨1387921, prime_1387921⟩, 1388313)] (by decide +kernel)

theorem gapBatch023 : ∀ x : ℕ, 1388314 ≤ x → x ≤ 1406706 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1388314 1406706 [
    (⟨1388297, prime_1388297⟩, 1388689), (⟨1388687, prime_1388687⟩, 1389079), (⟨1389007, prime_1389007⟩, 1389399),
    (⟨1389383, prime_1389383⟩, 1389775), (⟨1389769, prime_1389769⟩, 1390161), (⟨1390159, prime_1390159⟩, 1390552),
    (⟨1390547, prime_1390547⟩, 1390940), (⟨1390937, prime_1390937⟩, 1391330), (⟨1391323, prime_1391323⟩, 1391716),
    (⟨1391713, prime_1391713⟩, 1392106), (⟨1392103, prime_1392103⟩, 1392496), (⟨1392497, prime_1392497⟩, 1392890),
    (⟨1392889, prime_1392889⟩, 1393282), (⟨1393283, prime_1393283⟩, 1393676), (⟨1393663, prime_1393663⟩, 1394056),
    (⟨1394047, prime_1394047⟩, 1394440), (⟨1394441, prime_1394441⟩, 1394834), (⟨1394831, prime_1394831⟩, 1395224),
    (⟨1395223, prime_1395223⟩, 1395616), (⟨1395613, prime_1395613⟩, 1396006), (⟨1396007, prime_1396007⟩, 1396400),
    (⟨1396393, prime_1396393⟩, 1396786), (⟨1396757, prime_1396757⟩, 1397150), (⟨1397131, prime_1397131⟩, 1397525),
    (⟨1397521, prime_1397521⟩, 1397915), (⟨1397909, prime_1397909⟩, 1398303), (⟨1398289, prime_1398289⟩, 1398683),
    (⟨1398667, prime_1398667⟩, 1399061), (⟨1399039, prime_1399039⟩, 1399433), (⟨1399427, prime_1399427⟩, 1399821),
    (⟨1399819, prime_1399819⟩, 1400213), (⟨1400197, prime_1400197⟩, 1400591), (⟨1400587, prime_1400587⟩, 1400981),
    (⟨1400947, prime_1400947⟩, 1401341), (⟨1401319, prime_1401319⟩, 1401713), (⟨1401713, prime_1401713⟩, 1402107),
    (⟨1402087, prime_1402087⟩, 1402481), (⟨1402477, prime_1402477⟩, 1402871), (⟨1402871, prime_1402871⟩, 1403265),
    (⟨1403261, prime_1403261⟩, 1403655), (⟨1403653, prime_1403653⟩, 1404047), (⟨1403981, prime_1403981⟩, 1404375),
    (⟨1404371, prime_1404371⟩, 1404766), (⟨1404763, prime_1404763⟩, 1405158), (⟨1405153, prime_1405153⟩, 1405548),
    (⟨1405531, prime_1405531⟩, 1405926), (⟨1405927, prime_1405927⟩, 1406322), (⟨1406311, prime_1406311⟩, 1406706)] (by decide +kernel)

end GrahamPrimeGaps.Part03
