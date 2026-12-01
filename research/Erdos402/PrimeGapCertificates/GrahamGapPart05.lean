import GrahamGapCore

namespace GrahamPrimeGaps.Part05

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
private theorem prime_139 : Nat.Prime 139 := by norm_num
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
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num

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

private theorem prime_563 : Nat.Prime 563 := by
  refine primeOfLucasCertificate 563 2 [(2, 1), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_569 : Nat.Prime 569 := by
  refine primeOfLucasCertificate 569 3 [(2, 3), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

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

private theorem prime_593 : Nat.Prime 593 := by
  refine primeOfLucasCertificate 593 3 [(2, 4), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_599 : Nat.Prime 599 := by
  refine primeOfLucasCertificate 599 7 [(2, 1), (13, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_601 : Nat.Prime 601 := by
  refine primeOfLucasCertificate 601 7 [(2, 3), (3, 1), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_607 : Nat.Prime 607 := by
  refine primeOfLucasCertificate 607 3 [(2, 1), (3, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_617 : Nat.Prime 617 := by
  refine primeOfLucasCertificate 617 3 [(2, 3), (7, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_641 : Nat.Prime 641 := by
  refine primeOfLucasCertificate 641 3 [(2, 7), (5, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_643 : Nat.Prime 643 := by
  refine primeOfLucasCertificate 643 11 [(2, 1), (3, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_647 : Nat.Prime 647 := by
  refine primeOfLucasCertificate 647 5 [(2, 1), (17, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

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

private theorem prime_719 : Nat.Prime 719 := by
  refine primeOfLucasCertificate 719 11 [(2, 1), (359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩

private theorem prime_739 : Nat.Prime 739 := by
  refine primeOfLucasCertificate 739 3 [(2, 1), (3, 2), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_757 : Nat.Prime 757 := by
  refine primeOfLucasCertificate 757 2 [(2, 2), (3, 3), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_761 : Nat.Prime 761 := by
  refine primeOfLucasCertificate 761 6 [(2, 3), (5, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_773 : Nat.Prime 773 := by
  refine primeOfLucasCertificate 773 2 [(2, 2), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_787 : Nat.Prime 787 := by
  refine primeOfLucasCertificate 787 2 [(2, 1), (3, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_811 : Nat.Prime 811 := by
  refine primeOfLucasCertificate 811 3 [(2, 1), (3, 4), (5, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_821 : Nat.Prime 821 := by
  refine primeOfLucasCertificate 821 2 [(2, 2), (5, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_829 : Nat.Prime 829 := by
  refine primeOfLucasCertificate 829 2 [(2, 2), (3, 2), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_857 : Nat.Prime 857 := by
  refine primeOfLucasCertificate 857 3 [(2, 3), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_877 : Nat.Prime 877 := by
  refine primeOfLucasCertificate 877 2 [(2, 2), (3, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_907 : Nat.Prime 907 := by
  refine primeOfLucasCertificate 907 2 [(2, 1), (3, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_919 : Nat.Prime 919 := by
  refine primeOfLucasCertificate 919 7 [(2, 1), (3, 3), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_929 : Nat.Prime 929 := by
  refine primeOfLucasCertificate 929 3 [(2, 5), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_937 : Nat.Prime 937 := by
  refine primeOfLucasCertificate 937 5 [(2, 3), (3, 2), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_941 : Nat.Prime 941 := by
  refine primeOfLucasCertificate 941 2 [(2, 2), (5, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_947 : Nat.Prime 947 := by
  refine primeOfLucasCertificate 947 2 [(2, 1), (11, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_977 : Nat.Prime 977 := by
  refine primeOfLucasCertificate 977 3 [(2, 4), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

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

private theorem prime_1049 : Nat.Prime 1049 := by
  refine primeOfLucasCertificate 1049 3 [(2, 3), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_1091 : Nat.Prime 1091 := by
  refine primeOfLucasCertificate 1091 2 [(2, 1), (5, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_1153 : Nat.Prime 1153 := by
  refine primeOfLucasCertificate 1153 5 [(2, 7), (3, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_1187 : Nat.Prime 1187 := by
  refine primeOfLucasCertificate 1187 2 [(2, 1), (593, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_593, by reduce_mod_char; decide⟩

private theorem prime_1213 : Nat.Prime 1213 := by
  refine primeOfLucasCertificate 1213 2 [(2, 2), (3, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_1229 : Nat.Prime 1229 := by
  refine primeOfLucasCertificate 1229 2 [(2, 2), (307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩

private theorem prime_1259 : Nat.Prime 1259 := by
  refine primeOfLucasCertificate 1259 2 [(2, 1), (17, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_1283 : Nat.Prime 1283 := by
  refine primeOfLucasCertificate 1283 2 [(2, 1), (641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_641, by reduce_mod_char; decide⟩

private theorem prime_1327 : Nat.Prime 1327 := by
  refine primeOfLucasCertificate 1327 3 [(2, 1), (3, 1), (13, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1399 : Nat.Prime 1399 := by
  refine primeOfLucasCertificate 1399 13 [(2, 1), (3, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_1409 : Nat.Prime 1409 := by
  refine primeOfLucasCertificate 1409 3 [(2, 7), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_1429 : Nat.Prime 1429 := by
  refine primeOfLucasCertificate 1429 6 [(2, 2), (3, 1), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1439 : Nat.Prime 1439 := by
  refine primeOfLucasCertificate 1439 7 [(2, 1), (719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_719, by reduce_mod_char; decide⟩

private theorem prime_1453 : Nat.Prime 1453 := by
  refine primeOfLucasCertificate 1453 2 [(2, 2), (3, 1), (11, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_1459 : Nat.Prime 1459 := by
  refine primeOfLucasCertificate 1459 3 [(2, 1), (3, 6)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_1493 : Nat.Prime 1493 := by
  refine primeOfLucasCertificate 1493 2 [(2, 2), (373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_373, by reduce_mod_char; decide⟩

private theorem prime_1499 : Nat.Prime 1499 := by
  refine primeOfLucasCertificate 1499 2 [(2, 1), (7, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_1579 : Nat.Prime 1579 := by
  refine primeOfLucasCertificate 1579 3 [(2, 1), (3, 1), (263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩

private theorem prime_1583 : Nat.Prime 1583 := by
  refine primeOfLucasCertificate 1583 5 [(2, 1), (7, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_1607 : Nat.Prime 1607 := by
  refine primeOfLucasCertificate 1607 5 [(2, 1), (11, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_1613 : Nat.Prime 1613 := by
  refine primeOfLucasCertificate 1613 3 [(2, 2), (13, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1637 : Nat.Prime 1637 := by
  refine primeOfLucasCertificate 1637 2 [(2, 2), (409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_409, by reduce_mod_char; decide⟩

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

private theorem prime_1721 : Nat.Prime 1721 := by
  refine primeOfLucasCertificate 1721 3 [(2, 3), (5, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1741 : Nat.Prime 1741 := by
  refine primeOfLucasCertificate 1741 2 [(2, 2), (3, 1), (5, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_1747 : Nat.Prime 1747 := by
  refine primeOfLucasCertificate 1747 2 [(2, 1), (3, 2), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_1759 : Nat.Prime 1759 := by
  refine primeOfLucasCertificate 1759 6 [(2, 1), (3, 1), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

private theorem prime_1789 : Nat.Prime 1789 := by
  refine primeOfLucasCertificate 1789 6 [(2, 2), (3, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_1861 : Nat.Prime 1861 := by
  refine primeOfLucasCertificate 1861 2 [(2, 2), (3, 1), (5, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1889 : Nat.Prime 1889 := by
  refine primeOfLucasCertificate 1889 3 [(2, 5), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1901 : Nat.Prime 1901 := by
  refine primeOfLucasCertificate 1901 2 [(2, 2), (5, 2), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_2017 : Nat.Prime 2017 := by
  refine primeOfLucasCertificate 2017 5 [(2, 5), (3, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_2027 : Nat.Prime 2027 := by
  refine primeOfLucasCertificate 2027 2 [(2, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_2039 : Nat.Prime 2039 := by
  refine primeOfLucasCertificate 2039 7 [(2, 1), (1019, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1019, by reduce_mod_char; decide⟩

private theorem prime_2063 : Nat.Prime 2063 := by
  refine primeOfLucasCertificate 2063 5 [(2, 1), (1031, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1031, by reduce_mod_char; decide⟩

private theorem prime_2099 : Nat.Prime 2099 := by
  refine primeOfLucasCertificate 2099 2 [(2, 1), (1049, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1049, by reduce_mod_char; decide⟩

private theorem prime_2137 : Nat.Prime 2137 := by
  refine primeOfLucasCertificate 2137 10 [(2, 3), (3, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_2251 : Nat.Prime 2251 := by
  refine primeOfLucasCertificate 2251 7 [(2, 1), (3, 2), (5, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_2267 : Nat.Prime 2267 := by
  refine primeOfLucasCertificate 2267 2 [(2, 1), (11, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_2351 : Nat.Prime 2351 := by
  refine primeOfLucasCertificate 2351 13 [(2, 1), (5, 2), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2381 : Nat.Prime 2381 := by
  refine primeOfLucasCertificate 2381 3 [(2, 2), (5, 1), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_2423 : Nat.Prime 2423 := by
  refine primeOfLucasCertificate 2423 5 [(2, 1), (7, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_2459 : Nat.Prime 2459 := by
  refine primeOfLucasCertificate 2459 2 [(2, 1), (1229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1229, by reduce_mod_char; decide⟩

private theorem prime_2539 : Nat.Prime 2539 := by
  refine primeOfLucasCertificate 2539 2 [(2, 1), (3, 3), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2551 : Nat.Prime 2551 := by
  refine primeOfLucasCertificate 2551 6 [(2, 1), (3, 1), (5, 2), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_2621 : Nat.Prime 2621 := by
  refine primeOfLucasCertificate 2621 2 [(2, 2), (5, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_2677 : Nat.Prime 2677 := by
  refine primeOfLucasCertificate 2677 2 [(2, 2), (3, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_2683 : Nat.Prime 2683 := by
  refine primeOfLucasCertificate 2683 2 [(2, 1), (3, 2), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_2687 : Nat.Prime 2687 := by
  refine primeOfLucasCertificate 2687 5 [(2, 1), (17, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_2699 : Nat.Prime 2699 := by
  refine primeOfLucasCertificate 2699 2 [(2, 1), (19, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_2719 : Nat.Prime 2719 := by
  refine primeOfLucasCertificate 2719 3 [(2, 1), (3, 2), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_2767 : Nat.Prime 2767 := by
  refine primeOfLucasCertificate 2767 3 [(2, 1), (3, 1), (461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_461, by reduce_mod_char; decide⟩

private theorem prime_2819 : Nat.Prime 2819 := by
  refine primeOfLucasCertificate 2819 2 [(2, 1), (1409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1409, by reduce_mod_char; decide⟩

private theorem prime_2851 : Nat.Prime 2851 := by
  refine primeOfLucasCertificate 2851 2 [(2, 1), (3, 1), (5, 2), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_2857 : Nat.Prime 2857 := by
  refine primeOfLucasCertificate 2857 11 [(2, 3), (3, 1), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_2927 : Nat.Prime 2927 := by
  refine primeOfLucasCertificate 2927 5 [(2, 1), (7, 1), (11, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_2999 : Nat.Prime 2999 := by
  refine primeOfLucasCertificate 2999 17 [(2, 1), (1499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1499, by reduce_mod_char; decide⟩

private theorem prime_3109 : Nat.Prime 3109 := by
  refine primeOfLucasCertificate 3109 6 [(2, 2), (3, 1), (7, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_3209 : Nat.Prime 3209 := by
  refine primeOfLucasCertificate 3209 3 [(2, 3), (401, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_401, by reduce_mod_char; decide⟩

private theorem prime_3299 : Nat.Prime 3299 := by
  refine primeOfLucasCertificate 3299 2 [(2, 1), (17, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_3323 : Nat.Prime 3323 := by
  refine primeOfLucasCertificate 3323 2 [(2, 1), (11, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_3359 : Nat.Prime 3359 := by
  refine primeOfLucasCertificate 3359 11 [(2, 1), (23, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_3461 : Nat.Prime 3461 := by
  refine primeOfLucasCertificate 3461 2 [(2, 2), (5, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_3499 : Nat.Prime 3499 := by
  refine primeOfLucasCertificate 3499 2 [(2, 1), (3, 1), (11, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_3511 : Nat.Prime 3511 := by
  refine primeOfLucasCertificate 3511 7 [(2, 1), (3, 3), (5, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_3581 : Nat.Prime 3581 := by
  refine primeOfLucasCertificate 3581 2 [(2, 2), (5, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_3613 : Nat.Prime 3613 := by
  refine primeOfLucasCertificate 3613 2 [(2, 2), (3, 1), (7, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_3659 : Nat.Prime 3659 := by
  refine primeOfLucasCertificate 3659 2 [(2, 1), (31, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_3677 : Nat.Prime 3677 := by
  refine primeOfLucasCertificate 3677 2 [(2, 2), (919, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_919, by reduce_mod_char; decide⟩

private theorem prime_3767 : Nat.Prime 3767 := by
  refine primeOfLucasCertificate 3767 5 [(2, 1), (7, 1), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_3779 : Nat.Prime 3779 := by
  refine primeOfLucasCertificate 3779 2 [(2, 1), (1889, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1889, by reduce_mod_char; decide⟩

private theorem prime_3797 : Nat.Prime 3797 := by
  refine primeOfLucasCertificate 3797 2 [(2, 2), (13, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_3907 : Nat.Prime 3907 := by
  refine primeOfLucasCertificate 3907 2 [(2, 1), (3, 2), (7, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_3917 : Nat.Prime 3917 := by
  refine primeOfLucasCertificate 3917 2 [(2, 2), (11, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_4001 : Nat.Prime 4001 := by
  refine primeOfLucasCertificate 4001 3 [(2, 5), (5, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_4027 : Nat.Prime 4027 := by
  refine primeOfLucasCertificate 4027 3 [(2, 1), (3, 1), (11, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_4051 : Nat.Prime 4051 := by
  refine primeOfLucasCertificate 4051 10 [(2, 1), (3, 4), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_4217 : Nat.Prime 4217 := by
  refine primeOfLucasCertificate 4217 3 [(2, 3), (17, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_4271 : Nat.Prime 4271 := by
  refine primeOfLucasCertificate 4271 7 [(2, 1), (5, 1), (7, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_4603 : Nat.Prime 4603 := by
  refine primeOfLucasCertificate 4603 2 [(2, 1), (3, 1), (13, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_4703 : Nat.Prime 4703 := by
  refine primeOfLucasCertificate 4703 5 [(2, 1), (2351, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2351, by reduce_mod_char; decide⟩

private theorem prime_4909 : Nat.Prime 4909 := by
  refine primeOfLucasCertificate 4909 6 [(2, 2), (3, 1), (409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_409, by reduce_mod_char; decide⟩

private theorem prime_4933 : Nat.Prime 4933 := by
  refine primeOfLucasCertificate 4933 2 [(2, 2), (3, 2), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_5347 : Nat.Prime 5347 := by
  refine primeOfLucasCertificate 5347 3 [(2, 1), (3, 5), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_5981 : Nat.Prime 5981 := by
  refine primeOfLucasCertificate 5981 3 [(2, 2), (5, 1), (13, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_6151 : Nat.Prime 6151 := by
  refine primeOfLucasCertificate 6151 3 [(2, 1), (3, 1), (5, 2), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_6203 : Nat.Prime 6203 := by
  refine primeOfLucasCertificate 6203 2 [(2, 1), (7, 1), (443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_443, by reduce_mod_char; decide⟩

private theorem prime_6317 : Nat.Prime 6317 := by
  refine primeOfLucasCertificate 6317 2 [(2, 2), (1579, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1579, by reduce_mod_char; decide⟩

private theorem prime_6337 : Nat.Prime 6337 := by
  refine primeOfLucasCertificate 6337 10 [(2, 6), (3, 2), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_6521 : Nat.Prime 6521 := by
  refine primeOfLucasCertificate 6521 6 [(2, 3), (5, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_6637 : Nat.Prime 6637 := by
  refine primeOfLucasCertificate 6637 2 [(2, 2), (3, 1), (7, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_6701 : Nat.Prime 6701 := by
  refine primeOfLucasCertificate 6701 2 [(2, 2), (5, 2), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_6991 : Nat.Prime 6991 := by
  refine primeOfLucasCertificate 6991 6 [(2, 1), (3, 1), (5, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_7237 : Nat.Prime 7237 := by
  refine primeOfLucasCertificate 7237 2 [(2, 2), (3, 3), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_7297 : Nat.Prime 7297 := by
  refine primeOfLucasCertificate 7297 5 [(2, 7), (3, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_7433 : Nat.Prime 7433 := by
  refine primeOfLucasCertificate 7433 3 [(2, 3), (929, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_929, by reduce_mod_char; decide⟩

private theorem prime_7559 : Nat.Prime 7559 := by
  refine primeOfLucasCertificate 7559 13 [(2, 1), (3779, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3779, by reduce_mod_char; decide⟩

private theorem prime_7699 : Nat.Prime 7699 := by
  refine primeOfLucasCertificate 7699 3 [(2, 1), (3, 1), (1283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1283, by reduce_mod_char; decide⟩

private theorem prime_7817 : Nat.Prime 7817 := by
  refine primeOfLucasCertificate 7817 3 [(2, 3), (977, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_977, by reduce_mod_char; decide⟩

private theorem prime_7877 : Nat.Prime 7877 := by
  refine primeOfLucasCertificate 7877 2 [(2, 2), (11, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_8123 : Nat.Prime 8123 := by
  refine primeOfLucasCertificate 8123 2 [(2, 1), (31, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_8237 : Nat.Prime 8237 := by
  refine primeOfLucasCertificate 8237 2 [(2, 2), (29, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_8363 : Nat.Prime 8363 := by
  refine primeOfLucasCertificate 8363 2 [(2, 1), (37, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_8669 : Nat.Prime 8669 := by
  refine primeOfLucasCertificate 8669 2 [(2, 2), (11, 1), (197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩

private theorem prime_9007 : Nat.Prime 9007 := by
  refine primeOfLucasCertificate 9007 3 [(2, 1), (3, 1), (19, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_9133 : Nat.Prime 9133 := by
  refine primeOfLucasCertificate 9133 6 [(2, 2), (3, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_9341 : Nat.Prime 9341 := by
  refine primeOfLucasCertificate 9341 2 [(2, 2), (5, 1), (467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_467, by reduce_mod_char; decide⟩

private theorem prime_9431 : Nat.Prime 9431 := by
  refine primeOfLucasCertificate 9431 7 [(2, 1), (5, 1), (23, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_9679 : Nat.Prime 9679 := by
  refine primeOfLucasCertificate 9679 3 [(2, 1), (3, 1), (1613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1613, by reduce_mod_char; decide⟩

private theorem prime_9721 : Nat.Prime 9721 := by
  refine primeOfLucasCertificate 9721 7 [(2, 3), (3, 5), (5, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_10453 : Nat.Prime 10453 := by
  refine primeOfLucasCertificate 10453 5 [(2, 2), (3, 1), (13, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_10733 : Nat.Prime 10733 := by
  refine primeOfLucasCertificate 10733 2 [(2, 2), (2683, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2683, by reduce_mod_char; decide⟩

private theorem prime_11551 : Nat.Prime 11551 := by
  refine primeOfLucasCertificate 11551 7 [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_11777 : Nat.Prime 11777 := by
  refine primeOfLucasCertificate 11777 3 [(2, 9), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_11941 : Nat.Prime 11941 := by
  refine primeOfLucasCertificate 11941 10 [(2, 2), (3, 1), (5, 1), (199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩

private theorem prime_12497 : Nat.Prime 12497 := by
  refine primeOfLucasCertificate 12497 3 [(2, 4), (11, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_12823 : Nat.Prime 12823 := by
  refine primeOfLucasCertificate 12823 3 [(2, 1), (3, 1), (2137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2137, by reduce_mod_char; decide⟩

private theorem prime_13043 : Nat.Prime 13043 := by
  refine primeOfLucasCertificate 13043 2 [(2, 1), (6521, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_6521, by reduce_mod_char; decide⟩

private theorem prime_13313 : Nat.Prime 13313 := by
  refine primeOfLucasCertificate 13313 3 [(2, 10), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_13627 : Nat.Prime 13627 := by
  refine primeOfLucasCertificate 13627 2 [(2, 1), (3, 2), (757, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_757, by reduce_mod_char; decide⟩

private theorem prime_14249 : Nat.Prime 14249 := by
  refine primeOfLucasCertificate 14249 3 [(2, 3), (13, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_14281 : Nat.Prime 14281 := by
  refine primeOfLucasCertificate 14281 19 [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_14519 : Nat.Prime 14519 := by
  refine primeOfLucasCertificate 14519 13 [(2, 1), (7, 1), (17, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_14557 : Nat.Prime 14557 := by
  refine primeOfLucasCertificate 14557 2 [(2, 2), (3, 1), (1213, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1213, by reduce_mod_char; decide⟩

private theorem prime_14771 : Nat.Prime 14771 := by
  refine primeOfLucasCertificate 14771 2 [(2, 1), (5, 1), (7, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_14813 : Nat.Prime 14813 := by
  refine primeOfLucasCertificate 14813 2 [(2, 2), (7, 1), (23, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_15031 : Nat.Prime 15031 := by
  refine primeOfLucasCertificate 15031 3 [(2, 1), (3, 2), (5, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_15889 : Nat.Prime 15889 := by
  refine primeOfLucasCertificate 15889 21 [(2, 4), (3, 1), (331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩

private theorem prime_15991 : Nat.Prime 15991 := by
  refine primeOfLucasCertificate 15991 12 [(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_16381 : Nat.Prime 16381 := by
  refine primeOfLucasCertificate 16381 2 [(2, 2), (3, 2), (5, 1), (7, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_16931 : Nat.Prime 16931 := by
  refine primeOfLucasCertificate 16931 2 [(2, 1), (5, 1), (1693, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1693, by reduce_mod_char; decide⟩

private theorem prime_16987 : Nat.Prime 16987 := by
  refine primeOfLucasCertificate 16987 3 [(2, 1), (3, 1), (19, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_18149 : Nat.Prime 18149 := by
  refine primeOfLucasCertificate 18149 2 [(2, 2), (13, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

private theorem prime_18797 : Nat.Prime 18797 := by
  refine primeOfLucasCertificate 18797 3 [(2, 2), (37, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_19403 : Nat.Prime 19403 := by
  refine primeOfLucasCertificate 19403 2 [(2, 1), (89, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_19861 : Nat.Prime 19861 := by
  refine primeOfLucasCertificate 19861 11 [(2, 2), (3, 1), (5, 1), (331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩

private theorem prime_21107 : Nat.Prime 21107 := by
  refine primeOfLucasCertificate 21107 2 [(2, 1), (61, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_22091 : Nat.Prime 22091 := by
  refine primeOfLucasCertificate 22091 2 [(2, 1), (5, 1), (47, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_22171 : Nat.Prime 22171 := by
  refine primeOfLucasCertificate 22171 2 [(2, 1), (3, 1), (5, 1), (739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_739, by reduce_mod_char; decide⟩

private theorem prime_24137 : Nat.Prime 24137 := by
  refine primeOfLucasCertificate 24137 3 [(2, 3), (7, 1), (431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩

private theorem prime_24631 : Nat.Prime 24631 := by
  refine primeOfLucasCertificate 24631 3 [(2, 1), (3, 1), (5, 1), (821, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_821, by reduce_mod_char; decide⟩

private theorem prime_25537 : Nat.Prime 25537 := by
  refine primeOfLucasCertificate 25537 10 [(2, 6), (3, 1), (7, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_26261 : Nat.Prime 26261 := by
  refine primeOfLucasCertificate 26261 2 [(2, 2), (5, 1), (13, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_26393 : Nat.Prime 26393 := by
  refine primeOfLucasCertificate 26393 3 [(2, 3), (3299, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3299, by reduce_mod_char; decide⟩

private theorem prime_26681 : Nat.Prime 26681 := by
  refine primeOfLucasCertificate 26681 6 [(2, 3), (5, 1), (23, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_27191 : Nat.Prime 27191 := by
  refine primeOfLucasCertificate 27191 26 [(2, 1), (5, 1), (2719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2719, by reduce_mod_char; decide⟩

private theorem prime_28219 : Nat.Prime 28219 := by
  refine primeOfLucasCertificate 28219 3 [(2, 1), (3, 1), (4703, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_4703, by reduce_mod_char; decide⟩

private theorem prime_28547 : Nat.Prime 28547 := by
  refine primeOfLucasCertificate 28547 2 [(2, 1), (7, 1), (2039, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2039, by reduce_mod_char; decide⟩

private theorem prime_29303 : Nat.Prime 29303 := by
  refine primeOfLucasCertificate 29303 7 [(2, 1), (7, 2), (13, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_29599 : Nat.Prime 29599 := by
  refine primeOfLucasCertificate 29599 13 [(2, 1), (3, 1), (4933, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_4933, by reduce_mod_char; decide⟩

private theorem prime_29761 : Nat.Prime 29761 := by
  refine primeOfLucasCertificate 29761 17 [(2, 6), (3, 1), (5, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_32009 : Nat.Prime 32009 := by
  refine primeOfLucasCertificate 32009 3 [(2, 3), (4001, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_4001, by reduce_mod_char; decide⟩

private theorem prime_32099 : Nat.Prime 32099 := by
  refine primeOfLucasCertificate 32099 2 [(2, 1), (11, 1), (1459, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1459, by reduce_mod_char; decide⟩

private theorem prime_32573 : Nat.Prime 32573 := by
  refine primeOfLucasCertificate 32573 2 [(2, 2), (17, 1), (479, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_479, by reduce_mod_char; decide⟩

private theorem prime_33377 : Nat.Prime 33377 := by
  refine primeOfLucasCertificate 33377 5 [(2, 5), (7, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_35491 : Nat.Prime 35491 := by
  refine primeOfLucasCertificate 35491 7 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_35521 : Nat.Prime 35521 := by
  refine primeOfLucasCertificate 35521 7 [(2, 6), (3, 1), (5, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_35897 : Nat.Prime 35897 := by
  refine primeOfLucasCertificate 35897 3 [(2, 3), (7, 1), (641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_641, by reduce_mod_char; decide⟩

private theorem prime_36299 : Nat.Prime 36299 := by
  refine primeOfLucasCertificate 36299 2 [(2, 1), (18149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_18149, by reduce_mod_char; decide⟩

private theorem prime_37783 : Nat.Prime 37783 := by
  refine primeOfLucasCertificate 37783 3 [(2, 1), (3, 2), (2099, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2099, by reduce_mod_char; decide⟩

private theorem prime_38459 : Nat.Prime 38459 := by
  refine primeOfLucasCertificate 38459 2 [(2, 1), (7, 1), (41, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_38609 : Nat.Prime 38609 := by
  refine primeOfLucasCertificate 38609 3 [(2, 4), (19, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_38971 : Nat.Prime 38971 := by
  refine primeOfLucasCertificate 38971 2 [(2, 1), (3, 2), (5, 1), (433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_433, by reduce_mod_char; decide⟩

private theorem prime_39703 : Nat.Prime 39703 := by
  refine primeOfLucasCertificate 39703 5 [(2, 1), (3, 1), (13, 1), (509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩

private theorem prime_39877 : Nat.Prime 39877 := by
  refine primeOfLucasCertificate 39877 2 [(2, 2), (3, 1), (3323, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_3323, by reduce_mod_char; decide⟩

private theorem prime_42677 : Nat.Prime 42677 := by
  refine primeOfLucasCertificate 42677 2 [(2, 2), (47, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_43397 : Nat.Prime 43397 := by
  refine primeOfLucasCertificate 43397 2 [(2, 2), (19, 1), (571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_571, by reduce_mod_char; decide⟩

private theorem prime_43943 : Nat.Prime 43943 := by
  refine primeOfLucasCertificate 43943 5 [(2, 1), (127, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_44273 : Nat.Prime 44273 := by
  refine primeOfLucasCertificate 44273 3 [(2, 4), (2767, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2767, by reduce_mod_char; decide⟩

private theorem prime_44927 : Nat.Prime 44927 := by
  refine primeOfLucasCertificate 44927 7 [(2, 1), (7, 1), (3209, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3209, by reduce_mod_char; decide⟩

private theorem prime_51199 : Nat.Prime 51199 := by
  refine primeOfLucasCertificate 51199 12 [(2, 1), (3, 1), (7, 1), (23, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_53527 : Nat.Prime 53527 := by
  refine primeOfLucasCertificate 53527 3 [(2, 1), (3, 1), (11, 1), (811, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_811, by reduce_mod_char; decide⟩

private theorem prime_55987 : Nat.Prime 55987 := by
  refine primeOfLucasCertificate 55987 2 [(2, 1), (3, 1), (7, 1), (31, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_64783 : Nat.Prime 64783 := by
  refine primeOfLucasCertificate 64783 5 [(2, 1), (3, 2), (59, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_64817 : Nat.Prime 64817 := by
  refine primeOfLucasCertificate 64817 3 [(2, 4), (4051, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_4051, by reduce_mod_char; decide⟩

private theorem prime_65147 : Nat.Prime 65147 := by
  refine primeOfLucasCertificate 65147 2 [(2, 1), (32573, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_32573, by reduce_mod_char; decide⟩

private theorem prime_67493 : Nat.Prime 67493 := by
  refine primeOfLucasCertificate 67493 2 [(2, 2), (47, 1), (359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩

private theorem prime_71443 : Nat.Prime 71443 := by
  refine primeOfLucasCertificate 71443 11 [(2, 1), (3, 6), (7, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_73951 : Nat.Prime 73951 := by
  refine primeOfLucasCertificate 73951 3 [(2, 1), (3, 1), (5, 2), (17, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_78341 : Nat.Prime 78341 := by
  refine primeOfLucasCertificate 78341 2 [(2, 2), (5, 1), (3917, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3917, by reduce_mod_char; decide⟩

private theorem prime_80681 : Nat.Prime 80681 := by
  refine primeOfLucasCertificate 80681 3 [(2, 3), (5, 1), (2017, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2017, by reduce_mod_char; decide⟩

private theorem prime_84449 : Nat.Prime 84449 := by
  refine primeOfLucasCertificate 84449 3 [(2, 5), (7, 1), (13, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_85619 : Nat.Prime 85619 := by
  refine primeOfLucasCertificate 85619 6 [(2, 1), (13, 1), (37, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_85931 : Nat.Prime 85931 := by
  refine primeOfLucasCertificate 85931 2 [(2, 1), (5, 1), (13, 1), (661, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_661, by reduce_mod_char; decide⟩

private theorem prime_86201 : Nat.Prime 86201 := by
  refine primeOfLucasCertificate 86201 3 [(2, 3), (5, 2), (431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩

private theorem prime_86491 : Nat.Prime 86491 := by
  refine primeOfLucasCertificate 86491 2 [(2, 1), (3, 2), (5, 1), (31, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_87931 : Nat.Prime 87931 := by
  refine primeOfLucasCertificate 87931 10 [(2, 1), (3, 2), (5, 1), (977, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_977, by reduce_mod_char; decide⟩

private theorem prime_88547 : Nat.Prime 88547 := by
  refine primeOfLucasCertificate 88547 2 [(2, 1), (44273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_44273, by reduce_mod_char; decide⟩

private theorem prime_95947 : Nat.Prime 95947 := by
  refine primeOfLucasCertificate 95947 2 [(2, 1), (3, 1), (15991, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_15991, by reduce_mod_char; decide⟩

private theorem prime_98411 : Nat.Prime 98411 := by
  refine primeOfLucasCertificate 98411 2 [(2, 1), (5, 1), (13, 1), (757, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_757, by reduce_mod_char; decide⟩

private theorem prime_98641 : Nat.Prime 98641 := by
  refine primeOfLucasCertificate 98641 17 [(2, 4), (3, 2), (5, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_100183 : Nat.Prime 100183 := by
  refine primeOfLucasCertificate 100183 3 [(2, 1), (3, 1), (59, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_102149 : Nat.Prime 102149 := by
  refine primeOfLucasCertificate 102149 2 [(2, 2), (25537, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_25537, by reduce_mod_char; decide⟩

private theorem prime_110597 : Nat.Prime 110597 := by
  refine primeOfLucasCertificate 110597 2 [(2, 2), (43, 1), (643, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_643, by reduce_mod_char; decide⟩

private theorem prime_111317 : Nat.Prime 111317 := by
  refine primeOfLucasCertificate 111317 2 [(2, 2), (17, 1), (1637, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1637, by reduce_mod_char; decide⟩

private theorem prime_111827 : Nat.Prime 111827 := by
  refine primeOfLucasCertificate 111827 2 [(2, 1), (11, 1), (13, 1), (17, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_112877 : Nat.Prime 112877 := by
  refine primeOfLucasCertificate 112877 2 [(2, 2), (28219, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_28219, by reduce_mod_char; decide⟩

private theorem prime_113963 : Nat.Prime 113963 := by
  refine primeOfLucasCertificate 113963 2 [(2, 1), (19, 1), (2999, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_2999, by reduce_mod_char; decide⟩

private theorem prime_127103 : Nat.Prime 127103 := by
  refine primeOfLucasCertificate 127103 5 [(2, 1), (103, 1), (617, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_617, by reduce_mod_char; decide⟩

private theorem prime_127301 : Nat.Prime 127301 := by
  refine primeOfLucasCertificate 127301 2 [(2, 2), (5, 2), (19, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_129401 : Nat.Prime 129401 := by
  refine primeOfLucasCertificate 129401 3 [(2, 3), (5, 2), (647, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_647, by reduce_mod_char; decide⟩

private theorem prime_130843 : Nat.Prime 130843 := by
  refine primeOfLucasCertificate 130843 2 [(2, 1), (3, 3), (2423, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2423, by reduce_mod_char; decide⟩

private theorem prime_134503 : Nat.Prime 134503 := by
  refine primeOfLucasCertificate 134503 6 [(2, 1), (3, 1), (29, 1), (773, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_773, by reduce_mod_char; decide⟩

private theorem prime_151969 : Nat.Prime 151969 := by
  refine primeOfLucasCertificate 151969 7 [(2, 5), (3, 1), (1583, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1583, by reduce_mod_char; decide⟩

private theorem prime_152641 : Nat.Prime 152641 := by
  refine primeOfLucasCertificate 152641 13 [(2, 6), (3, 2), (5, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_158359 : Nat.Prime 158359 := by
  refine primeOfLucasCertificate 158359 11 [(2, 1), (3, 1), (26393, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_26393, by reduce_mod_char; decide⟩

private theorem prime_163147 : Nat.Prime 163147 := by
  refine primeOfLucasCertificate 163147 2 [(2, 1), (3, 1), (27191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_27191, by reduce_mod_char; decide⟩

private theorem prime_200159 : Nat.Prime 200159 := by
  refine primeOfLucasCertificate 200159 7 [(2, 1), (7, 1), (17, 1), (29, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_202637 : Nat.Prime 202637 := by
  refine primeOfLucasCertificate 202637 2 [(2, 2), (7, 1), (7237, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_7237, by reduce_mod_char; decide⟩

private theorem prime_203417 : Nat.Prime 203417 := by
  refine primeOfLucasCertificate 203417 3 [(2, 3), (47, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_204299 : Nat.Prime 204299 := by
  refine primeOfLucasCertificate 204299 2 [(2, 1), (102149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_102149, by reduce_mod_char; decide⟩

private theorem prime_253481 : Nat.Prime 253481 := by
  refine primeOfLucasCertificate 253481 3 [(2, 3), (5, 1), (6337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_6337, by reduce_mod_char; decide⟩

private theorem prime_254207 : Nat.Prime 254207 := by
  refine primeOfLucasCertificate 254207 5 [(2, 1), (127103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_127103, by reduce_mod_char; decide⟩

private theorem prime_258197 : Nat.Prime 258197 := by
  refine primeOfLucasCertificate 258197 2 [(2, 2), (17, 1), (3797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3797, by reduce_mod_char; decide⟩

private theorem prime_258331 : Nat.Prime 258331 := by
  refine primeOfLucasCertificate 258331 2 [(2, 1), (3, 1), (5, 1), (79, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_258803 : Nat.Prime 258803 := by
  refine primeOfLucasCertificate 258803 2 [(2, 1), (129401, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_129401, by reduce_mod_char; decide⟩

private theorem prime_260861 : Nat.Prime 260861 := by
  refine primeOfLucasCertificate 260861 2 [(2, 2), (5, 1), (13043, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13043, by reduce_mod_char; decide⟩

private theorem prime_262027 : Nat.Prime 262027 := by
  refine primeOfLucasCertificate 262027 2 [(2, 1), (3, 2), (14557, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_14557, by reduce_mod_char; decide⟩

private theorem prime_265093 : Nat.Prime 265093 := by
  refine primeOfLucasCertificate 265093 2 [(2, 2), (3, 1), (22091, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_22091, by reduce_mod_char; decide⟩

private theorem prime_265711 : Nat.Prime 265711 := by
  refine primeOfLucasCertificate 265711 3 [(2, 1), (3, 1), (5, 1), (17, 1), (521, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_521, by reduce_mod_char; decide⟩

private theorem prime_266053 : Nat.Prime 266053 := by
  refine primeOfLucasCertificate 266053 2 [(2, 2), (3, 1), (22171, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_22171, by reduce_mod_char; decide⟩

private theorem prime_266261 : Nat.Prime 266261 := by
  refine primeOfLucasCertificate 266261 3 [(2, 2), (5, 1), (13313, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13313, by reduce_mod_char; decide⟩

private theorem prime_267017 : Nat.Prime 267017 := by
  refine primeOfLucasCertificate 267017 3 [(2, 3), (33377, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_33377, by reduce_mod_char; decide⟩

private theorem prime_267497 : Nat.Prime 267497 := by
  refine primeOfLucasCertificate 267497 3 [(2, 3), (29, 1), (1153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1153, by reduce_mod_char; decide⟩

private theorem prime_267901 : Nat.Prime 267901 := by
  refine primeOfLucasCertificate 267901 2 [(2, 2), (3, 1), (5, 2), (19, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_382999 : Nat.Prime 382999 := by
  refine primeOfLucasCertificate 382999 6 [(2, 1), (3, 1), (7, 1), (11, 1), (829, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_829, by reduce_mod_char; decide⟩

private theorem prime_383587 : Nat.Prime 383587 := by
  refine primeOfLucasCertificate 383587 3 [(2, 1), (3, 1), (7, 1), (9133, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_9133, by reduce_mod_char; decide⟩

private theorem prime_385783 : Nat.Prime 385783 := by
  refine primeOfLucasCertificate 385783 5 [(2, 1), (3, 1), (113, 1), (569, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_569, by reduce_mod_char; decide⟩

private theorem prime_388699 : Nat.Prime 388699 := by
  refine primeOfLucasCertificate 388699 2 [(2, 1), (3, 1), (64783, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_64783, by reduce_mod_char; decide⟩

private theorem prime_388903 : Nat.Prime 388903 := by
  refine primeOfLucasCertificate 388903 5 [(2, 1), (3, 1), (64817, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_64817, by reduce_mod_char; decide⟩

private theorem prime_390883 : Nat.Prime 390883 := by
  refine primeOfLucasCertificate 390883 2 [(2, 1), (3, 1), (65147, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_65147, by reduce_mod_char; decide⟩

private theorem prime_394153 : Nat.Prime 394153 := by
  refine primeOfLucasCertificate 394153 5 [(2, 3), (3, 1), (11, 1), (1493, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1493, by reduce_mod_char; decide⟩

private theorem prime_395383 : Nat.Prime 395383 := by
  refine primeOfLucasCertificate 395383 6 [(2, 1), (3, 1), (13, 1), (37, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_396103 : Nat.Prime 396103 := by
  refine primeOfLucasCertificate 396103 5 [(2, 1), (3, 1), (7, 1), (9431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_9431, by reduce_mod_char; decide⟩

private theorem prime_400009 : Nat.Prime 400009 := by
  refine primeOfLucasCertificate 400009 19 [(2, 3), (3, 1), (7, 1), (2381, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2381, by reduce_mod_char; decide⟩

private theorem prime_401347 : Nat.Prime 401347 := by
  refine primeOfLucasCertificate 401347 2 [(2, 1), (3, 2), (11, 1), (2027, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_2027, by reduce_mod_char; decide⟩

private theorem prime_402583 : Nat.Prime 402583 := by
  refine primeOfLucasCertificate 402583 3 [(2, 1), (3, 1), (229, 1), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

private theorem prime_404959 : Nat.Prime 404959 := by
  refine primeOfLucasCertificate 404959 3 [(2, 1), (3, 1), (67493, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67493, by reduce_mod_char; decide⟩

private theorem prime_760241 : Nat.Prime 760241 := by
  refine primeOfLucasCertificate 760241 3 [(2, 4), (5, 1), (13, 1), (17, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_763601 : Nat.Prime 763601 := by
  refine primeOfLucasCertificate 763601 3 [(2, 4), (5, 2), (23, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_769781 : Nat.Prime 769781 := by
  refine primeOfLucasCertificate 769781 10 [(2, 2), (5, 1), (11, 1), (3499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_3499, by reduce_mod_char; decide⟩

private theorem prime_770183 : Nat.Prime 770183 := by
  refine primeOfLucasCertificate 770183 5 [(2, 1), (7, 2), (29, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_772181 : Nat.Prime 772181 := by
  refine primeOfLucasCertificate 772181 2 [(2, 2), (5, 1), (38609, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_38609, by reduce_mod_char; decide⟩

private theorem prime_772571 : Nat.Prime 772571 := by
  refine primeOfLucasCertificate 772571 2 [(2, 1), (5, 1), (23, 1), (3359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_3359, by reduce_mod_char; decide⟩

private theorem prime_775601 : Nat.Prime 775601 := by
  refine primeOfLucasCertificate 775601 6 [(2, 4), (5, 2), (7, 1), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_776003 : Nat.Prime 776003 := by
  refine primeOfLucasCertificate 776003 2 [(2, 1), (103, 1), (3767, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_3767, by reduce_mod_char; decide⟩

private theorem prime_780803 : Nat.Prime 780803 := by
  refine primeOfLucasCertificate 780803 2 [(2, 1), (11, 1), (35491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_35491, by reduce_mod_char; decide⟩

private theorem prime_781559 : Nat.Prime 781559 := by
  refine primeOfLucasCertificate 781559 7 [(2, 1), (17, 1), (127, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_782993 : Nat.Prime 782993 := by
  refine primeOfLucasCertificate 782993 3 [(2, 4), (7, 1), (6991, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_6991, by reduce_mod_char; decide⟩

private theorem prime_784229 : Nat.Prime 784229 := by
  refine primeOfLucasCertificate 784229 2 [(2, 2), (59, 1), (3323, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_3323, by reduce_mod_char; decide⟩

private theorem prime_787289 : Nat.Prime 787289 := by
  refine primeOfLucasCertificate 787289 3 [(2, 3), (98411, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_98411, by reduce_mod_char; decide⟩

private theorem prime_789941 : Nat.Prime 789941 := by
  refine primeOfLucasCertificate 789941 2 [(2, 2), (5, 1), (127, 1), (311, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_311, by reduce_mod_char; decide⟩

private theorem prime_803501 : Nat.Prime 803501 := by
  refine primeOfLucasCertificate 803501 3 [(2, 2), (5, 3), (1607, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1607, by reduce_mod_char; decide⟩

private theorem prime_808481 : Nat.Prime 808481 := by
  refine primeOfLucasCertificate 808481 3 [(2, 5), (5, 1), (31, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_817409 : Nat.Prime 817409 := by
  refine primeOfLucasCertificate 817409 3 [(2, 8), (31, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_1519691 : Nat.Prime 1519691 := by
  refine primeOfLucasCertificate 1519691 2 [(2, 1), (5, 1), (151969, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_151969, by reduce_mod_char; decide⟩

private theorem prime_1520083 : Nat.Prime 1520083 := by
  refine primeOfLucasCertificate 1520083 2 [(2, 1), (3, 2), (84449, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_84449, by reduce_mod_char; decide⟩

private theorem prime_1520483 : Nat.Prime 1520483 := by
  refine primeOfLucasCertificate 1520483 2 [(2, 1), (760241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_760241, by reduce_mod_char; decide⟩

private theorem prime_1520887 : Nat.Prime 1520887 := by
  refine primeOfLucasCertificate 1520887 3 [(2, 1), (3, 1), (253481, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_253481, by reduce_mod_char; decide⟩

private theorem prime_1521293 : Nat.Prime 1521293 := by
  refine primeOfLucasCertificate 1521293 2 [(2, 2), (19, 1), (37, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_1521677 : Nat.Prime 1521677 := by
  refine primeOfLucasCertificate 1521677 2 [(2, 2), (13, 2), (2251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_2251, by reduce_mod_char; decide⟩

private theorem prime_1522067 : Nat.Prime 1522067 := by
  refine primeOfLucasCertificate 1522067 5 [(2, 1), (7, 1), (13, 1), (8363, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_8363, by reduce_mod_char; decide⟩

private theorem prime_1522463 : Nat.Prime 1522463 := by
  refine primeOfLucasCertificate 1522463 5 [(2, 1), (23, 2), (1439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_1439, by reduce_mod_char; decide⟩

private theorem prime_1522841 : Nat.Prime 1522841 := by
  refine primeOfLucasCertificate 1522841 3 [(2, 3), (5, 1), (11, 1), (3461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_3461, by reduce_mod_char; decide⟩

private theorem prime_1523233 : Nat.Prime 1523233 := by
  refine primeOfLucasCertificate 1523233 14 [(2, 5), (3, 3), (41, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1523633 : Nat.Prime 1523633 := by
  refine primeOfLucasCertificate 1523633 3 [(2, 4), (11, 2), (787, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_787, by reduce_mod_char; decide⟩

private theorem prime_1524023 : Nat.Prime 1524023 := by
  refine primeOfLucasCertificate 1524023 5 [(2, 1), (31, 1), (47, 1), (523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_523, by reduce_mod_char; decide⟩

private theorem prime_1524433 : Nat.Prime 1524433 := by
  refine primeOfLucasCertificate 1524433 10 [(2, 4), (3, 1), (7, 1), (13, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

private theorem prime_1524841 : Nat.Prime 1524841 := by
  refine primeOfLucasCertificate 1524841 11 [(2, 3), (3, 1), (5, 1), (97, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_1525243 : Nat.Prime 1525243 := by
  refine primeOfLucasCertificate 1525243 2 [(2, 1), (3, 1), (254207, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_254207, by reduce_mod_char; decide⟩

private theorem prime_1525639 : Nat.Prime 1525639 := by
  refine primeOfLucasCertificate 1525639 3 [(2, 1), (3, 1), (89, 1), (2857, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_2857, by reduce_mod_char; decide⟩

private theorem prime_1525999 : Nat.Prime 1525999 := by
  refine primeOfLucasCertificate 1525999 3 [(2, 1), (3, 1), (419, 1), (607, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩
  · exact ⟨prime_607, by reduce_mod_char; decide⟩

private theorem prime_1526411 : Nat.Prime 1526411 := by
  refine primeOfLucasCertificate 1526411 2 [(2, 1), (5, 1), (152641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_152641, by reduce_mod_char; decide⟩

private theorem prime_1526813 : Nat.Prime 1526813 := by
  refine primeOfLucasCertificate 1526813 2 [(2, 2), (7, 1), (31, 1), (1759, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_1759, by reduce_mod_char; decide⟩

private theorem prime_1527203 : Nat.Prime 1527203 := by
  refine primeOfLucasCertificate 1527203 2 [(2, 1), (763601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_763601, by reduce_mod_char; decide⟩

private theorem prime_1527613 : Nat.Prime 1527613 := by
  refine primeOfLucasCertificate 1527613 7 [(2, 2), (3, 1), (127301, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_127301, by reduce_mod_char; decide⟩

private theorem prime_1528019 : Nat.Prime 1528019 := by
  refine primeOfLucasCertificate 1528019 2 [(2, 1), (19, 1), (79, 1), (509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩

private theorem prime_1528427 : Nat.Prime 1528427 := by
  refine primeOfLucasCertificate 1528427 2 [(2, 1), (607, 1), (1259, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_607, by reduce_mod_char; decide⟩
  · exact ⟨prime_1259, by reduce_mod_char; decide⟩

private theorem prime_1528831 : Nat.Prime 1528831 := by
  refine primeOfLucasCertificate 1528831 13 [(2, 1), (3, 2), (5, 1), (16987, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_16987, by reduce_mod_char; decide⟩

private theorem prime_1529243 : Nat.Prime 1529243 := by
  refine primeOfLucasCertificate 1529243 2 [(2, 1), (11, 1), (13, 1), (5347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_5347, by reduce_mod_char; decide⟩

private theorem prime_1529629 : Nat.Prime 1529629 := by
  refine primeOfLucasCertificate 1529629 2 [(2, 2), (3, 1), (41, 1), (3109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_3109, by reduce_mod_char; decide⟩

private theorem prime_1530037 : Nat.Prime 1530037 := by
  refine primeOfLucasCertificate 1530037 2 [(2, 2), (3, 3), (31, 1), (457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_457, by reduce_mod_char; decide⟩

private theorem prime_1530409 : Nat.Prime 1530409 := by
  refine primeOfLucasCertificate 1530409 21 [(2, 3), (3, 1), (11, 2), (17, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1530803 : Nat.Prime 1530803 := by
  refine primeOfLucasCertificate 1530803 2 [(2, 1), (7, 1), (13, 2), (647, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_647, by reduce_mod_char; decide⟩

private theorem prime_1531199 : Nat.Prime 1531199 := by
  refine primeOfLucasCertificate 1531199 13 [(2, 1), (103, 1), (7433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_7433, by reduce_mod_char; decide⟩

private theorem prime_1531591 : Nat.Prime 1531591 := by
  refine primeOfLucasCertificate 1531591 15 [(2, 1), (3, 1), (5, 1), (19, 1), (2687, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_2687, by reduce_mod_char; decide⟩

private theorem prime_1531997 : Nat.Prime 1531997 := by
  refine primeOfLucasCertificate 1531997 2 [(2, 2), (382999, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_382999, by reduce_mod_char; decide⟩

private theorem prime_1532371 : Nat.Prime 1532371 := by
  refine primeOfLucasCertificate 1532371 2 [(2, 1), (3, 1), (5, 1), (7, 1), (7297, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_7297, by reduce_mod_char; decide⟩

private theorem prime_1532779 : Nat.Prime 1532779 := by
  refine primeOfLucasCertificate 1532779 3 [(2, 1), (3, 1), (13, 1), (43, 1), (457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_457, by reduce_mod_char; decide⟩

private theorem prime_1533163 : Nat.Prime 1533163 := by
  refine primeOfLucasCertificate 1533163 5 [(2, 1), (3, 1), (17, 1), (15031, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_15031, by reduce_mod_char; decide⟩

private theorem prime_1533557 : Nat.Prime 1533557 := by
  refine primeOfLucasCertificate 1533557 2 [(2, 2), (151, 1), (2539, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩
  · exact ⟨prime_2539, by reduce_mod_char; decide⟩

private theorem prime_1533953 : Nat.Prime 1533953 := by
  refine primeOfLucasCertificate 1533953 3 [(2, 11), (7, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_1534349 : Nat.Prime 1534349 := by
  refine primeOfLucasCertificate 1534349 2 [(2, 2), (383587, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_383587, by reduce_mod_char; decide⟩

private theorem prime_1534751 : Nat.Prime 1534751 := by
  refine primeOfLucasCertificate 1534751 11 [(2, 1), (5, 3), (7, 1), (877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_877, by reduce_mod_char; decide⟩

private theorem prime_1535153 : Nat.Prime 1535153 := by
  refine primeOfLucasCertificate 1535153 3 [(2, 4), (95947, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_95947, by reduce_mod_char; decide⟩

private theorem prime_1535563 : Nat.Prime 1535563 := by
  refine primeOfLucasCertificate 1535563 2 [(2, 1), (3, 2), (7, 2), (1741, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1741, by reduce_mod_char; decide⟩

private theorem prime_1535971 : Nat.Prime 1535971 := by
  refine primeOfLucasCertificate 1535971 10 [(2, 1), (3, 1), (5, 1), (51199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_51199, by reduce_mod_char; decide⟩

private theorem prime_1536373 : Nat.Prime 1536373 := by
  refine primeOfLucasCertificate 1536373 2 [(2, 2), (3, 2), (42677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_42677, by reduce_mod_char; decide⟩

private theorem prime_1536781 : Nat.Prime 1536781 := by
  refine primeOfLucasCertificate 1536781 6 [(2, 2), (3, 1), (5, 1), (7, 1), (3659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3659, by reduce_mod_char; decide⟩

private theorem prime_1537183 : Nat.Prime 1537183 := by
  refine primeOfLucasCertificate 1537183 6 [(2, 1), (3, 2), (23, 1), (47, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_1537561 : Nat.Prime 1537561 := by
  refine primeOfLucasCertificate 1537561 23 [(2, 3), (3, 2), (5, 1), (4271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_4271, by reduce_mod_char; decide⟩

private theorem prime_1537969 : Nat.Prime 1537969 := by
  refine primeOfLucasCertificate 1537969 7 [(2, 4), (3, 1), (179, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_1538353 : Nat.Prime 1538353 := by
  refine primeOfLucasCertificate 1538353 5 [(2, 4), (3, 4), (1187, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1187, by reduce_mod_char; decide⟩

private theorem prime_1538743 : Nat.Prime 1538743 := by
  refine primeOfLucasCertificate 1538743 5 [(2, 1), (3, 1), (337, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_1539149 : Nat.Prime 1539149 := by
  refine primeOfLucasCertificate 1539149 2 [(2, 2), (13, 1), (29599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_29599, by reduce_mod_char; decide⟩

private theorem prime_1539563 : Nat.Prime 1539563 := by
  refine primeOfLucasCertificate 1539563 2 [(2, 1), (769781, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_769781, by reduce_mod_char; decide⟩

private theorem prime_1539973 : Nat.Prime 1539973 := by
  refine primeOfLucasCertificate 1539973 2 [(2, 2), (3, 4), (7, 2), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_1540367 : Nat.Prime 1540367 := by
  refine primeOfLucasCertificate 1540367 5 [(2, 1), (770183, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_770183, by reduce_mod_char; decide⟩

private theorem prime_1540753 : Nat.Prime 1540753 := by
  refine primeOfLucasCertificate 1540753 10 [(2, 4), (3, 1), (32099, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_32099, by reduce_mod_char; decide⟩

private theorem prime_1541143 : Nat.Prime 1541143 := by
  refine primeOfLucasCertificate 1541143 3 [(2, 1), (3, 2), (85619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_85619, by reduce_mod_char; decide⟩

private theorem prime_1541539 : Nat.Prime 1541539 := by
  refine primeOfLucasCertificate 1541539 2 [(2, 1), (3, 3), (28547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_28547, by reduce_mod_char; decide⟩

private theorem prime_1541941 : Nat.Prime 1541941 := by
  refine primeOfLucasCertificate 1541941 2 [(2, 2), (3, 1), (5, 1), (31, 1), (829, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_829, by reduce_mod_char; decide⟩

private theorem prime_1542349 : Nat.Prime 1542349 := by
  refine primeOfLucasCertificate 1542349 11 [(2, 2), (3, 3), (14281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_14281, by reduce_mod_char; decide⟩

private theorem prime_1542727 : Nat.Prime 1542727 := by
  refine primeOfLucasCertificate 1542727 3 [(2, 1), (3, 4), (89, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_1543133 : Nat.Prime 1543133 := by
  refine primeOfLucasCertificate 1543133 2 [(2, 2), (385783, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_385783, by reduce_mod_char; decide⟩

private theorem prime_1543543 : Nat.Prime 1543543 := by
  refine primeOfLucasCertificate 1543543 3 [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_1543951 : Nat.Prime 1543951 := by
  refine primeOfLucasCertificate 1543951 6 [(2, 1), (3, 2), (5, 2), (47, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_1544363 : Nat.Prime 1544363 := by
  refine primeOfLucasCertificate 1544363 2 [(2, 1), (772181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_772181, by reduce_mod_char; decide⟩

private theorem prime_1544729 : Nat.Prime 1544729 := by
  refine primeOfLucasCertificate 1544729 3 [(2, 3), (353, 1), (547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩
  · exact ⟨prime_547, by reduce_mod_char; decide⟩

private theorem prime_1545143 : Nat.Prime 1545143 := by
  refine primeOfLucasCertificate 1545143 5 [(2, 1), (772571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_772571, by reduce_mod_char; decide⟩

private theorem prime_1545553 : Nat.Prime 1545553 := by
  refine primeOfLucasCertificate 1545553 10 [(2, 4), (3, 2), (10733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_10733, by reduce_mod_char; decide⟩

private theorem prime_1545959 : Nat.Prime 1545959 := by
  refine primeOfLucasCertificate 1545959 7 [(2, 1), (67, 1), (83, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_1546361 : Nat.Prime 1546361 := by
  refine primeOfLucasCertificate 1546361 3 [(2, 3), (5, 1), (67, 1), (577, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_577, by reduce_mod_char; decide⟩

private theorem prime_1546759 : Nat.Prime 1546759 := by
  refine primeOfLucasCertificate 1546759 3 [(2, 1), (3, 2), (85931, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_85931, by reduce_mod_char; decide⟩

private theorem prime_1547173 : Nat.Prime 1547173 := by
  refine primeOfLucasCertificate 1547173 2 [(2, 2), (3, 2), (11, 1), (3907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_3907, by reduce_mod_char; decide⟩

private theorem prime_1547573 : Nat.Prime 1547573 := by
  refine primeOfLucasCertificate 1547573 2 [(2, 2), (13, 1), (29761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_29761, by reduce_mod_char; decide⟩

private theorem prime_1547951 : Nat.Prime 1547951 := by
  refine primeOfLucasCertificate 1547951 22 [(2, 1), (5, 2), (83, 1), (373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_373, by reduce_mod_char; decide⟩

private theorem prime_1548359 : Nat.Prime 1548359 := by
  refine primeOfLucasCertificate 1548359 7 [(2, 1), (7, 1), (110597, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_110597, by reduce_mod_char; decide⟩

private theorem prime_1548769 : Nat.Prime 1548769 := by
  refine primeOfLucasCertificate 1548769 7 [(2, 5), (3, 1), (13, 1), (17, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_1549183 : Nat.Prime 1549183 := by
  refine primeOfLucasCertificate 1549183 6 [(2, 1), (3, 1), (258197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_258197, by reduce_mod_char; decide⟩

private theorem prime_1549577 : Nat.Prime 1549577 := by
  refine primeOfLucasCertificate 1549577 3 [(2, 3), (7, 2), (59, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_1549987 : Nat.Prime 1549987 := by
  refine primeOfLucasCertificate 1549987 2 [(2, 1), (3, 1), (258331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_258331, by reduce_mod_char; decide⟩

private theorem prime_1550401 : Nat.Prime 1550401 := by
  refine primeOfLucasCertificate 1550401 14 [(2, 6), (3, 1), (5, 2), (17, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_1550789 : Nat.Prime 1550789 := by
  refine primeOfLucasCertificate 1550789 2 [(2, 2), (229, 1), (1693, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩
  · exact ⟨prime_1693, by reduce_mod_char; decide⟩

private theorem prime_1551203 : Nat.Prime 1551203 := by
  refine primeOfLucasCertificate 1551203 2 [(2, 1), (775601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_775601, by reduce_mod_char; decide⟩

private theorem prime_1551619 : Nat.Prime 1551619 := by
  refine primeOfLucasCertificate 1551619 3 [(2, 1), (3, 2), (86201, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_86201, by reduce_mod_char; decide⟩

private theorem prime_1552007 : Nat.Prime 1552007 := by
  refine primeOfLucasCertificate 1552007 5 [(2, 1), (776003, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_776003, by reduce_mod_char; decide⟩

private theorem prime_1552417 : Nat.Prime 1552417 := by
  refine primeOfLucasCertificate 1552417 5 [(2, 5), (3, 1), (103, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_1552819 : Nat.Prime 1552819 := by
  refine primeOfLucasCertificate 1552819 2 [(2, 1), (3, 1), (258803, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_258803, by reduce_mod_char; decide⟩

private theorem prime_1553191 : Nat.Prime 1553191 := by
  refine primeOfLucasCertificate 1553191 6 [(2, 1), (3, 1), (5, 1), (23, 1), (2251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_2251, by reduce_mod_char; decide⟩

private theorem prime_1553597 : Nat.Prime 1553597 := by
  refine primeOfLucasCertificate 1553597 2 [(2, 2), (11, 1), (17, 1), (31, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_1553983 : Nat.Prime 1553983 := by
  refine primeOfLucasCertificate 1553983 3 [(2, 1), (3, 1), (41, 1), (6317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_6317, by reduce_mod_char; decide⟩

private theorem prime_1554391 : Nat.Prime 1554391 := by
  refine primeOfLucasCertificate 1554391 3 [(2, 1), (3, 4), (5, 1), (19, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_1554797 : Nat.Prime 1554797 := by
  refine primeOfLucasCertificate 1554797 2 [(2, 2), (388699, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_388699, by reduce_mod_char; decide⟩

private theorem prime_1555199 : Nat.Prime 1555199 := by
  refine primeOfLucasCertificate 1555199 7 [(2, 1), (101, 1), (7699, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_7699, by reduce_mod_char; decide⟩

private theorem prime_1555613 : Nat.Prime 1555613 := by
  refine primeOfLucasCertificate 1555613 2 [(2, 2), (388903, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_388903, by reduce_mod_char; decide⟩

private theorem prime_1556017 : Nat.Prime 1556017 := by
  refine primeOfLucasCertificate 1556017 10 [(2, 4), (3, 1), (7, 1), (11, 1), (421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_421, by reduce_mod_char; decide⟩

private theorem prime_1556431 : Nat.Prime 1556431 := by
  refine primeOfLucasCertificate 1556431 3 [(2, 1), (3, 1), (5, 1), (29, 1), (1789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1789, by reduce_mod_char; decide⟩

private theorem prime_1556839 : Nat.Prime 1556839 := by
  refine primeOfLucasCertificate 1556839 6 [(2, 1), (3, 2), (86491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_86491, by reduce_mod_char; decide⟩

private theorem prime_1557247 : Nat.Prime 1557247 := by
  refine primeOfLucasCertificate 1557247 3 [(2, 1), (3, 1), (53, 1), (59, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_1557653 : Nat.Prime 1557653 := by
  refine primeOfLucasCertificate 1557653 2 [(2, 2), (23, 1), (16931, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_16931, by reduce_mod_char; decide⟩

private theorem prime_1558061 : Nat.Prime 1558061 := by
  refine primeOfLucasCertificate 1558061 3 [(2, 2), (5, 1), (7, 1), (31, 1), (359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩

private theorem prime_1558439 : Nat.Prime 1558439 := by
  refine primeOfLucasCertificate 1558439 11 [(2, 1), (7, 1), (111317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_111317, by reduce_mod_char; decide⟩

private theorem prime_1558841 : Nat.Prime 1558841 := by
  refine primeOfLucasCertificate 1558841 3 [(2, 3), (5, 1), (38971, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_38971, by reduce_mod_char; decide⟩

private theorem prime_1559227 : Nat.Prime 1559227 := by
  refine primeOfLucasCertificate 1559227 3 [(2, 1), (3, 1), (151, 1), (1721, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩
  · exact ⟨prime_1721, by reduce_mod_char; decide⟩

private theorem prime_1559617 : Nat.Prime 1559617 := by
  refine primeOfLucasCertificate 1559617 5 [(2, 6), (3, 1), (8123, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_8123, by reduce_mod_char; decide⟩

private theorem prime_1560023 : Nat.Prime 1560023 := by
  refine primeOfLucasCertificate 1560023 5 [(2, 1), (17, 2), (2699, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_2699, by reduce_mod_char; decide⟩

private theorem prime_1560421 : Nat.Prime 1560421 := by
  refine primeOfLucasCertificate 1560421 2 [(2, 2), (3, 2), (5, 1), (8669, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_8669, by reduce_mod_char; decide⟩

private theorem prime_1560817 : Nat.Prime 1560817 := by
  refine primeOfLucasCertificate 1560817 5 [(2, 4), (3, 3), (3613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_3613, by reduce_mod_char; decide⟩

private theorem prime_1561213 : Nat.Prime 1561213 := by
  refine primeOfLucasCertificate 1561213 2 [(2, 2), (3, 2), (17, 1), (2551, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_2551, by reduce_mod_char; decide⟩

private theorem prime_1561607 : Nat.Prime 1561607 := by
  refine primeOfLucasCertificate 1561607 5 [(2, 1), (780803, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_780803, by reduce_mod_char; decide⟩

private theorem prime_1561919 : Nat.Prime 1561919 := by
  refine primeOfLucasCertificate 1561919 7 [(2, 1), (37, 1), (21107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_21107, by reduce_mod_char; decide⟩

private theorem prime_1562293 : Nat.Prime 1562293 := by
  refine primeOfLucasCertificate 1562293 5 [(2, 2), (3, 2), (43397, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43397, by reduce_mod_char; decide⟩

private theorem prime_1562707 : Nat.Prime 1562707 := by
  refine primeOfLucasCertificate 1562707 2 [(2, 1), (3, 3), (43, 1), (673, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_673, by reduce_mod_char; decide⟩

private theorem prime_1563119 : Nat.Prime 1563119 := by
  refine primeOfLucasCertificate 1563119 17 [(2, 1), (781559, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_781559, by reduce_mod_char; decide⟩

private theorem prime_1563533 : Nat.Prime 1563533 := by
  refine primeOfLucasCertificate 1563533 2 [(2, 2), (390883, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_390883, by reduce_mod_char; decide⟩

private theorem prime_1563943 : Nat.Prime 1563943 := by
  refine primeOfLucasCertificate 1563943 3 [(2, 1), (3, 1), (277, 1), (941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩
  · exact ⟨prime_941, by reduce_mod_char; decide⟩

private theorem prime_1564349 : Nat.Prime 1564349 := by
  refine primeOfLucasCertificate 1564349 2 [(2, 2), (47, 1), (53, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_1564751 : Nat.Prime 1564751 := by
  refine primeOfLucasCertificate 1564751 11 [(2, 1), (5, 3), (11, 1), (569, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_569, by reduce_mod_char; decide⟩

private theorem prime_1565167 : Nat.Prime 1565167 := by
  refine primeOfLucasCertificate 1565167 3 [(2, 1), (3, 1), (260861, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_260861, by reduce_mod_char; decide⟩

private theorem prime_1565579 : Nat.Prime 1565579 := by
  refine primeOfLucasCertificate 1565579 2 [(2, 1), (7, 1), (111827, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_111827, by reduce_mod_char; decide⟩

private theorem prime_1565987 : Nat.Prime 1565987 := by
  refine primeOfLucasCertificate 1565987 2 [(2, 1), (782993, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_782993, by reduce_mod_char; decide⟩

private theorem prime_1566403 : Nat.Prime 1566403 := by
  refine primeOfLucasCertificate 1566403 2 [(2, 1), (3, 1), (71, 1), (3677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_3677, by reduce_mod_char; decide⟩

private theorem prime_1566821 : Nat.Prime 1566821 := by
  refine primeOfLucasCertificate 1566821 2 [(2, 2), (5, 1), (78341, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_78341, by reduce_mod_char; decide⟩

private theorem prime_1567219 : Nat.Prime 1567219 := by
  refine primeOfLucasCertificate 1567219 10 [(2, 1), (3, 1), (29, 1), (9007, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_9007, by reduce_mod_char; decide⟩

private theorem prime_1567637 : Nat.Prime 1567637 := by
  refine primeOfLucasCertificate 1567637 2 [(2, 2), (7, 1), (55987, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_55987, by reduce_mod_char; decide⟩

private theorem prime_1568053 : Nat.Prime 1568053 := by
  refine primeOfLucasCertificate 1568053 2 [(2, 2), (3, 3), (14519, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_14519, by reduce_mod_char; decide⟩

private theorem prime_1568459 : Nat.Prime 1568459 := by
  refine primeOfLucasCertificate 1568459 2 [(2, 1), (784229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_784229, by reduce_mod_char; decide⟩

private theorem prime_1568873 : Nat.Prime 1568873 := by
  refine primeOfLucasCertificate 1568873 3 [(2, 3), (67, 1), (2927, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_2927, by reduce_mod_char; decide⟩

private theorem prime_1569289 : Nat.Prime 1569289 := by
  refine primeOfLucasCertificate 1569289 11 [(2, 3), (3, 1), (7, 1), (9341, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_9341, by reduce_mod_char; decide⟩

private theorem prime_1569703 : Nat.Prime 1569703 := by
  refine primeOfLucasCertificate 1569703 3 [(2, 1), (3, 1), (431, 1), (607, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩
  · exact ⟨prime_607, by reduce_mod_char; decide⟩

private theorem prime_1570117 : Nat.Prime 1570117 := by
  refine primeOfLucasCertificate 1570117 5 [(2, 2), (3, 1), (130843, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_130843, by reduce_mod_char; decide⟩

private theorem prime_1570531 : Nat.Prime 1570531 := by
  refine primeOfLucasCertificate 1570531 7 [(2, 1), (3, 1), (5, 1), (13, 1), (4027, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_4027, by reduce_mod_char; decide⟩

private theorem prime_1570937 : Nat.Prime 1570937 := by
  refine primeOfLucasCertificate 1570937 3 [(2, 3), (17, 1), (11551, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_11551, by reduce_mod_char; decide⟩

private theorem prime_1571329 : Nat.Prime 1571329 := by
  refine primeOfLucasCertificate 1571329 26 [(2, 9), (3, 2), (11, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1571747 : Nat.Prime 1571747 := by
  refine primeOfLucasCertificate 1571747 2 [(2, 1), (11, 1), (71443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_71443, by reduce_mod_char; decide⟩

private theorem prime_1572163 : Nat.Prime 1572163 := by
  refine primeOfLucasCertificate 1572163 2 [(2, 1), (3, 1), (262027, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_262027, by reduce_mod_char; decide⟩

private theorem prime_1572577 : Nat.Prime 1572577 := by
  refine primeOfLucasCertificate 1572577 5 [(2, 5), (3, 1), (16381, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_16381, by reduce_mod_char; decide⟩

private theorem prime_1572929 : Nat.Prime 1572929 := by
  refine primeOfLucasCertificate 1572929 11 [(2, 6), (7, 1), (3511, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3511, by reduce_mod_char; decide⟩

private theorem prime_1573339 : Nat.Prime 1573339 := by
  refine primeOfLucasCertificate 1573339 3 [(2, 1), (3, 1), (13, 1), (23, 1), (877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_877, by reduce_mod_char; decide⟩

private theorem prime_1573753 : Nat.Prime 1573753 := by
  refine primeOfLucasCertificate 1573753 5 [(2, 3), (3, 1), (23, 1), (2851, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_2851, by reduce_mod_char; decide⟩

private theorem prime_1574161 : Nat.Prime 1574161 := by
  refine primeOfLucasCertificate 1574161 11 [(2, 4), (3, 1), (5, 1), (7, 1), (937, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_937, by reduce_mod_char; decide⟩

private theorem prime_1574579 : Nat.Prime 1574579 := by
  refine primeOfLucasCertificate 1574579 2 [(2, 1), (787289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_787289, by reduce_mod_char; decide⟩

private theorem prime_1574987 : Nat.Prime 1574987 := by
  refine primeOfLucasCertificate 1574987 2 [(2, 1), (7, 1), (19, 1), (31, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_1575401 : Nat.Prime 1575401 := by
  refine primeOfLucasCertificate 1575401 3 [(2, 3), (5, 2), (7877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7877, by reduce_mod_char; decide⟩

private theorem prime_1575817 : Nat.Prime 1575817 := by
  refine primeOfLucasCertificate 1575817 7 [(2, 3), (3, 1), (11, 1), (47, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_1576229 : Nat.Prime 1576229 := by
  refine primeOfLucasCertificate 1576229 2 [(2, 2), (389, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_389, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_1576613 : Nat.Prime 1576613 := by
  refine primeOfLucasCertificate 1576613 2 [(2, 2), (394153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_394153, by reduce_mod_char; decide⟩

private theorem prime_1577027 : Nat.Prime 1577027 := by
  refine primeOfLucasCertificate 1577027 2 [(2, 1), (11, 1), (97, 1), (739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_739, by reduce_mod_char; decide⟩

private theorem prime_1577431 : Nat.Prime 1577431 := by
  refine primeOfLucasCertificate 1577431 11 [(2, 1), (3, 2), (5, 1), (17, 1), (1031, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1031, by reduce_mod_char; decide⟩

private theorem prime_1577843 : Nat.Prime 1577843 := by
  refine primeOfLucasCertificate 1577843 2 [(2, 1), (7, 1), (43, 1), (2621, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_2621, by reduce_mod_char; decide⟩

private theorem prime_1578257 : Nat.Prime 1578257 := by
  refine primeOfLucasCertificate 1578257 3 [(2, 4), (98641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_98641, by reduce_mod_char; decide⟩

private theorem prime_1578641 : Nat.Prime 1578641 := by
  refine primeOfLucasCertificate 1578641 3 [(2, 4), (5, 1), (7, 1), (2819, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2819, by reduce_mod_char; decide⟩

private theorem prime_1579057 : Nat.Prime 1579057 := by
  refine primeOfLucasCertificate 1579057 5 [(2, 4), (3, 1), (67, 1), (491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩

private theorem prime_1579469 : Nat.Prime 1579469 := by
  refine primeOfLucasCertificate 1579469 3 [(2, 2), (11, 1), (35897, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_35897, by reduce_mod_char; decide⟩

private theorem prime_1579883 : Nat.Prime 1579883 := by
  refine primeOfLucasCertificate 1579883 2 [(2, 1), (789941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_789941, by reduce_mod_char; decide⟩

private theorem prime_1580279 : Nat.Prime 1580279 := by
  refine primeOfLucasCertificate 1580279 7 [(2, 1), (7, 1), (112877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_112877, by reduce_mod_char; decide⟩

private theorem prime_1580699 : Nat.Prime 1580699 := by
  refine primeOfLucasCertificate 1580699 2 [(2, 1), (7, 1), (23, 1), (4909, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_4909, by reduce_mod_char; decide⟩

private theorem prime_1581113 : Nat.Prime 1581113 := by
  refine primeOfLucasCertificate 1581113 3 [(2, 3), (13, 1), (23, 1), (661, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_661, by reduce_mod_char; decide⟩

private theorem prime_1581533 : Nat.Prime 1581533 := by
  refine primeOfLucasCertificate 1581533 2 [(2, 2), (395383, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_395383, by reduce_mod_char; decide⟩

private theorem prime_1581949 : Nat.Prime 1581949 := by
  refine primeOfLucasCertificate 1581949 2 [(2, 2), (3, 2), (43943, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43943, by reduce_mod_char; decide⟩

private theorem prime_1582363 : Nat.Prime 1582363 := by
  refine primeOfLucasCertificate 1582363 2 [(2, 1), (3, 3), (29303, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29303, by reduce_mod_char; decide⟩

private theorem prime_1582759 : Nat.Prime 1582759 := by
  refine primeOfLucasCertificate 1582759 3 [(2, 1), (3, 2), (87931, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_87931, by reduce_mod_char; decide⟩

private theorem prime_1583177 : Nat.Prime 1583177 := by
  refine primeOfLucasCertificate 1583177 3 [(2, 3), (7, 1), (17, 1), (1663, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1663, by reduce_mod_char; decide⟩

private theorem prime_1583591 : Nat.Prime 1583591 := by
  refine primeOfLucasCertificate 1583591 7 [(2, 1), (5, 1), (158359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_158359, by reduce_mod_char; decide⟩

private theorem prime_1584001 : Nat.Prime 1584001 := by
  refine primeOfLucasCertificate 1584001 7 [(2, 7), (3, 2), (5, 3), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_1584413 : Nat.Prime 1584413 := by
  refine primeOfLucasCertificate 1584413 2 [(2, 2), (396103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_396103, by reduce_mod_char; decide⟩

private theorem prime_1584829 : Nat.Prime 1584829 := by
  refine primeOfLucasCertificate 1584829 2 [(2, 2), (3, 2), (7, 1), (19, 1), (331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩

private theorem prime_1585249 : Nat.Prime 1585249 := by
  refine primeOfLucasCertificate 1585249 33 [(2, 5), (3, 1), (7, 2), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_1585669 : Nat.Prime 1585669 := by
  refine primeOfLucasCertificate 1585669 2 [(2, 2), (3, 1), (7, 1), (43, 1), (439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩

private theorem prime_1586089 : Nat.Prime 1586089 := by
  refine primeOfLucasCertificate 1586089 22 [(2, 3), (3, 3), (7, 1), (1049, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1049, by reduce_mod_char; decide⟩

private theorem prime_1586467 : Nat.Prime 1586467 := by
  refine primeOfLucasCertificate 1586467 3 [(2, 1), (3, 4), (7, 1), (1399, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1399, by reduce_mod_char; decide⟩

private theorem prime_1586887 : Nat.Prime 1586887 := by
  refine primeOfLucasCertificate 1586887 5 [(2, 1), (3, 1), (7, 1), (37783, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_37783, by reduce_mod_char; decide⟩

private theorem prime_1587301 : Nat.Prime 1587301 := by
  refine primeOfLucasCertificate 1587301 6 [(2, 2), (3, 1), (5, 2), (11, 1), (13, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_1587709 : Nat.Prime 1587709 := by
  refine primeOfLucasCertificate 1587709 10 [(2, 2), (3, 3), (61, 1), (241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩

private theorem prime_1588121 : Nat.Prime 1588121 := by
  refine primeOfLucasCertificate 1588121 3 [(2, 3), (5, 1), (39703, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_39703, by reduce_mod_char; decide⟩

private theorem prime_1588523 : Nat.Prime 1588523 := by
  refine primeOfLucasCertificate 1588523 2 [(2, 1), (13, 1), (107, 1), (571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_571, by reduce_mod_char; decide⟩

private theorem prime_1588933 : Nat.Prime 1588933 := by
  refine primeOfLucasCertificate 1588933 2 [(2, 2), (3, 2), (19, 1), (23, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_1589333 : Nat.Prime 1589333 := by
  refine primeOfLucasCertificate 1589333 2 [(2, 2), (251, 1), (1583, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩
  · exact ⟨prime_1583, by reduce_mod_char; decide⟩

private theorem prime_1589747 : Nat.Prime 1589747 := by
  refine primeOfLucasCertificate 1589747 2 [(2, 1), (599, 1), (1327, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_599, by reduce_mod_char; decide⟩
  · exact ⟨prime_1327, by reduce_mod_char; decide⟩

private theorem prime_1590161 : Nat.Prime 1590161 := by
  refine primeOfLucasCertificate 1590161 3 [(2, 4), (5, 1), (11, 1), (13, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_1590559 : Nat.Prime 1590559 := by
  refine primeOfLucasCertificate 1590559 3 [(2, 1), (3, 1), (265093, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_265093, by reduce_mod_char; decide⟩

private theorem prime_1590961 : Nat.Prime 1590961 := by
  refine primeOfLucasCertificate 1590961 19 [(2, 4), (3, 1), (5, 1), (7, 1), (947, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_947, by reduce_mod_char; decide⟩

private theorem prime_1591367 : Nat.Prime 1591367 := by
  refine primeOfLucasCertificate 1591367 7 [(2, 1), (7, 1), (197, 1), (577, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩
  · exact ⟨prime_577, by reduce_mod_char; decide⟩

private theorem prime_1591787 : Nat.Prime 1591787 := by
  refine primeOfLucasCertificate 1591787 2 [(2, 1), (7, 1), (67, 1), (1697, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_1697, by reduce_mod_char; decide⟩

private theorem prime_1592207 : Nat.Prime 1592207 := by
  refine primeOfLucasCertificate 1592207 7 [(2, 1), (7, 3), (11, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_1592623 : Nat.Prime 1592623 := by
  refine primeOfLucasCertificate 1592623 3 [(2, 1), (3, 5), (29, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_1593043 : Nat.Prime 1593043 := by
  refine primeOfLucasCertificate 1593043 2 [(2, 1), (3, 1), (11, 1), (24137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_24137, by reduce_mod_char; decide⟩

private theorem prime_1593433 : Nat.Prime 1593433 := by
  refine primeOfLucasCertificate 1593433 5 [(2, 3), (3, 4), (2459, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2459, by reduce_mod_char; decide⟩

private theorem prime_1593847 : Nat.Prime 1593847 := by
  refine primeOfLucasCertificate 1593847 5 [(2, 1), (3, 2), (88547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_88547, by reduce_mod_char; decide⟩

private theorem prime_1594267 : Nat.Prime 1594267 := by
  refine primeOfLucasCertificate 1594267 2 [(2, 1), (3, 1), (265711, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_265711, by reduce_mod_char; decide⟩

private theorem prime_1594669 : Nat.Prime 1594669 := by
  refine primeOfLucasCertificate 1594669 2 [(2, 2), (3, 1), (17, 1), (7817, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_7817, by reduce_mod_char; decide⟩

private theorem prime_1595081 : Nat.Prime 1595081 := by
  refine primeOfLucasCertificate 1595081 3 [(2, 3), (5, 1), (39877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_39877, by reduce_mod_char; decide⟩

private theorem prime_1595483 : Nat.Prime 1595483 := by
  refine primeOfLucasCertificate 1595483 2 [(2, 1), (7, 1), (113963, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_113963, by reduce_mod_char; decide⟩

private theorem prime_1595903 : Nat.Prime 1595903 := by
  refine primeOfLucasCertificate 1595903 5 [(2, 1), (7, 1), (11, 1), (43, 1), (241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩

private theorem prime_1596319 : Nat.Prime 1596319 := by
  refine primeOfLucasCertificate 1596319 3 [(2, 1), (3, 1), (266053, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_266053, by reduce_mod_char; decide⟩

private theorem prime_1596739 : Nat.Prime 1596739 := by
  refine primeOfLucasCertificate 1596739 2 [(2, 1), (3, 1), (11, 1), (13, 1), (1861, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1861, by reduce_mod_char; decide⟩

private theorem prime_1597157 : Nat.Prime 1597157 := by
  refine primeOfLucasCertificate 1597157 2 [(2, 2), (11, 1), (36299, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_36299, by reduce_mod_char; decide⟩

private theorem prime_1597567 : Nat.Prime 1597567 := by
  refine primeOfLucasCertificate 1597567 3 [(2, 1), (3, 1), (266261, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_266261, by reduce_mod_char; decide⟩

private theorem prime_1597979 : Nat.Prime 1597979 := by
  refine primeOfLucasCertificate 1597979 2 [(2, 1), (97, 1), (8237, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_8237, by reduce_mod_char; decide⟩

private theorem prime_1598381 : Nat.Prime 1598381 := by
  refine primeOfLucasCertificate 1598381 2 [(2, 2), (5, 1), (7, 3), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_1598801 : Nat.Prime 1598801 := by
  refine primeOfLucasCertificate 1598801 3 [(2, 4), (5, 2), (7, 1), (571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_571, by reduce_mod_char; decide⟩

private theorem prime_1599203 : Nat.Prime 1599203 := by
  refine primeOfLucasCertificate 1599203 2 [(2, 1), (11, 1), (157, 1), (463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩
  · exact ⟨prime_463, by reduce_mod_char; decide⟩

private theorem prime_1599617 : Nat.Prime 1599617 := by
  refine primeOfLucasCertificate 1599617 3 [(2, 7), (12497, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_12497, by reduce_mod_char; decide⟩

private theorem prime_1600037 : Nat.Prime 1600037 := by
  refine primeOfLucasCertificate 1600037 2 [(2, 2), (400009, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_400009, by reduce_mod_char; decide⟩

private theorem prime_1600451 : Nat.Prime 1600451 := by
  refine primeOfLucasCertificate 1600451 6 [(2, 1), (5, 2), (32009, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_32009, by reduce_mod_char; decide⟩

private theorem prime_1600861 : Nat.Prime 1600861 := by
  refine primeOfLucasCertificate 1600861 2 [(2, 2), (3, 1), (5, 1), (26681, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_26681, by reduce_mod_char; decide⟩

private theorem prime_1601273 : Nat.Prime 1601273 := by
  refine primeOfLucasCertificate 1601273 3 [(2, 3), (200159, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_200159, by reduce_mod_char; decide⟩

private theorem prime_1601687 : Nat.Prime 1601687 := by
  refine primeOfLucasCertificate 1601687 5 [(2, 1), (241, 1), (3323, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩
  · exact ⟨prime_3323, by reduce_mod_char; decide⟩

private theorem prime_1602103 : Nat.Prime 1602103 := by
  refine primeOfLucasCertificate 1602103 3 [(2, 1), (3, 1), (267017, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_267017, by reduce_mod_char; decide⟩

private theorem prime_1602509 : Nat.Prime 1602509 := by
  refine primeOfLucasCertificate 1602509 2 [(2, 2), (53, 1), (7559, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_7559, by reduce_mod_char; decide⟩

private theorem prime_1602929 : Nat.Prime 1602929 := by
  refine primeOfLucasCertificate 1602929 3 [(2, 4), (100183, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_100183, by reduce_mod_char; decide⟩

private theorem prime_1603339 : Nat.Prime 1603339 := by
  refine primeOfLucasCertificate 1603339 2 [(2, 1), (3, 1), (11, 1), (17, 1), (1429, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1429, by reduce_mod_char; decide⟩

private theorem prime_1603747 : Nat.Prime 1603747 := by
  refine primeOfLucasCertificate 1603747 3 [(2, 1), (3, 3), (17, 1), (1747, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1747, by reduce_mod_char; decide⟩

private theorem prime_1604167 : Nat.Prime 1604167 := by
  refine primeOfLucasCertificate 1604167 3 [(2, 1), (3, 1), (41, 1), (6521, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_6521, by reduce_mod_char; decide⟩

private theorem prime_1604573 : Nat.Prime 1604573 := by
  refine primeOfLucasCertificate 1604573 2 [(2, 2), (23, 1), (107, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_1604983 : Nat.Prime 1604983 := by
  refine primeOfLucasCertificate 1604983 3 [(2, 1), (3, 1), (267497, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_267497, by reduce_mod_char; decide⟩

private theorem prime_1605389 : Nat.Prime 1605389 := by
  refine primeOfLucasCertificate 1605389 2 [(2, 2), (401347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_401347, by reduce_mod_char; decide⟩

private theorem prime_1605811 : Nat.Prime 1605811 := by
  refine primeOfLucasCertificate 1605811 2 [(2, 1), (3, 1), (5, 1), (53527, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53527, by reduce_mod_char; decide⟩

private theorem prime_1606201 : Nat.Prime 1606201 := by
  refine primeOfLucasCertificate 1606201 17 [(2, 3), (3, 1), (5, 2), (2677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2677, by reduce_mod_char; decide⟩

private theorem prime_1606603 : Nat.Prime 1606603 := by
  refine primeOfLucasCertificate 1606603 3 [(2, 1), (3, 1), (17, 1), (19, 1), (829, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_829, by reduce_mod_char; decide⟩

private theorem prime_1607003 : Nat.Prime 1607003 := by
  refine primeOfLucasCertificate 1607003 2 [(2, 1), (803501, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_803501, by reduce_mod_char; decide⟩

private theorem prime_1607407 : Nat.Prime 1607407 := by
  refine primeOfLucasCertificate 1607407 3 [(2, 1), (3, 1), (267901, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_267901, by reduce_mod_char; decide⟩

private theorem prime_1607821 : Nat.Prime 1607821 := by
  refine primeOfLucasCertificate 1607821 2 [(2, 2), (3, 1), (5, 1), (127, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_1608241 : Nat.Prime 1608241 := by
  refine primeOfLucasCertificate 1608241 7 [(2, 4), (3, 1), (5, 1), (6701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_6701, by reduce_mod_char; decide⟩

private theorem prime_1608661 : Nat.Prime 1608661 := by
  refine primeOfLucasCertificate 1608661 10 [(2, 2), (3, 5), (5, 1), (331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩

private theorem prime_1609079 : Nat.Prime 1609079 := by
  refine primeOfLucasCertificate 1609079 17 [(2, 1), (571, 1), (1409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_571, by reduce_mod_char; decide⟩
  · exact ⟨prime_1409, by reduce_mod_char; decide⟩

private theorem prime_1609501 : Nat.Prime 1609501 := by
  refine primeOfLucasCertificate 1609501 23 [(2, 2), (3, 1), (5, 3), (29, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_1609913 : Nat.Prime 1609913 := by
  refine primeOfLucasCertificate 1609913 3 [(2, 3), (61, 1), (3299, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_3299, by reduce_mod_char; decide⟩

private theorem prime_1610333 : Nat.Prime 1610333 := by
  refine primeOfLucasCertificate 1610333 2 [(2, 2), (402583, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_402583, by reduce_mod_char; decide⟩

private theorem prime_1610753 : Nat.Prime 1610753 := by
  refine primeOfLucasCertificate 1610753 3 [(2, 10), (11, 2), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_1611161 : Nat.Prime 1611161 := by
  refine primeOfLucasCertificate 1611161 3 [(2, 3), (5, 1), (47, 1), (857, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_857, by reduce_mod_char; decide⟩

private theorem prime_1611563 : Nat.Prime 1611563 := by
  refine primeOfLucasCertificate 1611563 2 [(2, 1), (131, 1), (6151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_6151, by reduce_mod_char; decide⟩

private theorem prime_1611971 : Nat.Prime 1611971 := by
  refine primeOfLucasCertificate 1611971 2 [(2, 1), (5, 1), (331, 1), (487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩
  · exact ⟨prime_487, by reduce_mod_char; decide⟩

private theorem prime_1612393 : Nat.Prime 1612393 := by
  refine primeOfLucasCertificate 1612393 5 [(2, 3), (3, 1), (23, 2), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_1612781 : Nat.Prime 1612781 := by
  refine primeOfLucasCertificate 1612781 2 [(2, 2), (5, 1), (13, 1), (6203, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_6203, by reduce_mod_char; decide⟩

private theorem prime_1613201 : Nat.Prime 1613201 := by
  refine primeOfLucasCertificate 1613201 3 [(2, 4), (5, 2), (37, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_1613621 : Nat.Prime 1613621 := by
  refine primeOfLucasCertificate 1613621 2 [(2, 2), (5, 1), (80681, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_80681, by reduce_mod_char; decide⟩

private theorem prime_1614037 : Nat.Prime 1614037 := by
  refine primeOfLucasCertificate 1614037 5 [(2, 2), (3, 1), (134503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_134503, by reduce_mod_char; decide⟩

private theorem prime_1614461 : Nat.Prime 1614461 := by
  refine primeOfLucasCertificate 1614461 2 [(2, 2), (5, 1), (89, 1), (907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_907, by reduce_mod_char; decide⟩

private theorem prime_1614871 : Nat.Prime 1614871 := by
  refine primeOfLucasCertificate 1614871 15 [(2, 1), (3, 3), (5, 1), (5981, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5981, by reduce_mod_char; decide⟩

private theorem prime_1615279 : Nat.Prime 1615279 := by
  refine primeOfLucasCertificate 1615279 3 [(2, 1), (3, 1), (7, 1), (38459, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_38459, by reduce_mod_char; decide⟩

private theorem prime_1615699 : Nat.Prime 1615699 := by
  refine primeOfLucasCertificate 1615699 10 [(2, 1), (3, 2), (7, 1), (12823, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_12823, by reduce_mod_char; decide⟩

private theorem prime_1616119 : Nat.Prime 1616119 := by
  refine primeOfLucasCertificate 1616119 3 [(2, 1), (3, 1), (7, 2), (23, 1), (239, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_239, by reduce_mod_char; decide⟩

private theorem prime_1616543 : Nat.Prime 1616543 := by
  refine primeOfLucasCertificate 1616543 5 [(2, 1), (43, 1), (18797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_18797, by reduce_mod_char; decide⟩

private theorem prime_1616963 : Nat.Prime 1616963 := by
  refine primeOfLucasCertificate 1616963 2 [(2, 1), (808481, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_808481, by reduce_mod_char; decide⟩

private theorem prime_1617373 : Nat.Prime 1617373 := by
  refine primeOfLucasCertificate 1617373 2 [(2, 2), (3, 2), (44927, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_44927, by reduce_mod_char; decide⟩

private theorem prime_1617779 : Nat.Prime 1617779 := by
  refine primeOfLucasCertificate 1617779 2 [(2, 1), (41, 1), (109, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_1618189 : Nat.Prime 1618189 := by
  refine primeOfLucasCertificate 1618189 17 [(2, 2), (3, 1), (11, 1), (13, 1), (23, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_1618613 : Nat.Prime 1618613 := by
  refine primeOfLucasCertificate 1618613 2 [(2, 2), (113, 1), (3581, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_3581, by reduce_mod_char; decide⟩

private theorem prime_1619021 : Nat.Prime 1619021 := by
  refine primeOfLucasCertificate 1619021 2 [(2, 2), (5, 1), (13, 2), (479, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_479, by reduce_mod_char; decide⟩

private theorem prime_1619419 : Nat.Prime 1619419 := by
  refine primeOfLucasCertificate 1619419 2 [(2, 1), (3, 1), (29, 1), (41, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_1619837 : Nat.Prime 1619837 := by
  refine primeOfLucasCertificate 1619837 2 [(2, 2), (404959, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_404959, by reduce_mod_char; decide⟩

private theorem prime_1620257 : Nat.Prime 1620257 := by
  refine primeOfLucasCertificate 1620257 6 [(2, 5), (11, 1), (4603, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_4603, by reduce_mod_char; decide⟩

private theorem prime_1620679 : Nat.Prime 1620679 := by
  refine primeOfLucasCertificate 1620679 3 [(2, 1), (3, 1), (17, 1), (15889, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_15889, by reduce_mod_char; decide⟩

private theorem prime_1621097 : Nat.Prime 1621097 := by
  refine primeOfLucasCertificate 1621097 3 [(2, 3), (202637, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_202637, by reduce_mod_char; decide⟩

private theorem prime_1621519 : Nat.Prime 1621519 := by
  refine primeOfLucasCertificate 1621519 3 [(2, 1), (3, 1), (131, 1), (2063, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_2063, by reduce_mod_char; decide⟩

private theorem prime_1621933 : Nat.Prime 1621933 := by
  refine primeOfLucasCertificate 1621933 2 [(2, 2), (3, 1), (13, 1), (37, 1), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_1622333 : Nat.Prime 1622333 := by
  refine primeOfLucasCertificate 1622333 3 [(2, 2), (239, 1), (1697, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_239, by reduce_mod_char; decide⟩
  · exact ⟨prime_1697, by reduce_mod_char; decide⟩

private theorem prime_1622749 : Nat.Prime 1622749 := by
  refine primeOfLucasCertificate 1622749 2 [(2, 2), (3, 1), (271, 1), (499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩
  · exact ⟨prime_499, by reduce_mod_char; decide⟩

private theorem prime_1623173 : Nat.Prime 1623173 := by
  refine primeOfLucasCertificate 1623173 2 [(2, 2), (179, 1), (2267, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩
  · exact ⟨prime_2267, by reduce_mod_char; decide⟩

private theorem prime_1623553 : Nat.Prime 1623553 := by
  refine primeOfLucasCertificate 1623553 10 [(2, 9), (3, 1), (7, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_1623977 : Nat.Prime 1623977 := by
  refine primeOfLucasCertificate 1623977 3 [(2, 3), (17, 1), (11941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_11941, by reduce_mod_char; decide⟩

private theorem prime_1624387 : Nat.Prime 1624387 := by
  refine primeOfLucasCertificate 1624387 5 [(2, 1), (3, 1), (19, 1), (14249, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_14249, by reduce_mod_char; decide⟩

private theorem prime_1624811 : Nat.Prime 1624811 := by
  refine primeOfLucasCertificate 1624811 2 [(2, 1), (5, 1), (11, 1), (14771, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_14771, by reduce_mod_char; decide⟩

private theorem prime_1625227 : Nat.Prime 1625227 := by
  refine primeOfLucasCertificate 1625227 5 [(2, 1), (3, 1), (23, 1), (11777, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_11777, by reduce_mod_char; decide⟩

private theorem prime_1625647 : Nat.Prime 1625647 := by
  refine primeOfLucasCertificate 1625647 19 [(2, 1), (3, 1), (11, 1), (24631, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_24631, by reduce_mod_char; decide⟩

private theorem prime_1626073 : Nat.Prime 1626073 := by
  refine primeOfLucasCertificate 1626073 13 [(2, 3), (3, 1), (7, 1), (9679, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_9679, by reduce_mod_char; decide⟩

private theorem prime_1626497 : Nat.Prime 1626497 := by
  refine primeOfLucasCertificate 1626497 3 [(2, 7), (97, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_1626923 : Nat.Prime 1626923 := by
  refine primeOfLucasCertificate 1626923 2 [(2, 1), (11, 1), (73951, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_73951, by reduce_mod_char; decide⟩

private theorem prime_1627337 : Nat.Prime 1627337 := by
  refine primeOfLucasCertificate 1627337 3 [(2, 3), (203417, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_203417, by reduce_mod_char; decide⟩

private theorem prime_1627763 : Nat.Prime 1627763 := by
  refine primeOfLucasCertificate 1627763 2 [(2, 1), (193, 1), (4217, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩
  · exact ⟨prime_4217, by reduce_mod_char; decide⟩

private theorem prime_1628183 : Nat.Prime 1628183 := by
  refine primeOfLucasCertificate 1628183 5 [(2, 1), (31, 1), (26261, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_26261, by reduce_mod_char; decide⟩

private theorem prime_1628603 : Nat.Prime 1628603 := by
  refine primeOfLucasCertificate 1628603 2 [(2, 1), (41, 1), (19861, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_19861, by reduce_mod_char; decide⟩

private theorem prime_1629013 : Nat.Prime 1629013 := by
  refine primeOfLucasCertificate 1629013 17 [(2, 2), (3, 1), (7, 1), (11, 1), (41, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1629431 : Nat.Prime 1629431 := by
  refine primeOfLucasCertificate 1629431 11 [(2, 1), (5, 1), (11, 1), (14813, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_14813, by reduce_mod_char; decide⟩

private theorem prime_1629853 : Nat.Prime 1629853 := by
  refine primeOfLucasCertificate 1629853 2 [(2, 2), (3, 1), (7, 1), (19403, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19403, by reduce_mod_char; decide⟩

private theorem prime_1630273 : Nat.Prime 1630273 := by
  refine primeOfLucasCertificate 1630273 10 [(2, 6), (3, 1), (7, 1), (1213, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1213, by reduce_mod_char; decide⟩

private theorem prime_1630669 : Nat.Prime 1630669 := by
  refine primeOfLucasCertificate 1630669 2 [(2, 2), (3, 1), (13, 1), (10453, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_10453, by reduce_mod_char; decide⟩

private theorem prime_1631059 : Nat.Prime 1631059 := by
  refine primeOfLucasCertificate 1631059 2 [(2, 1), (3, 1), (11, 1), (13, 1), (1901, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1901, by reduce_mod_char; decide⟩

private theorem prime_1631471 : Nat.Prime 1631471 := by
  refine primeOfLucasCertificate 1631471 7 [(2, 1), (5, 1), (163147, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_163147, by reduce_mod_char; decide⟩

private theorem prime_1631897 : Nat.Prime 1631897 := by
  refine primeOfLucasCertificate 1631897 6 [(2, 3), (7, 2), (23, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_1632317 : Nat.Prime 1632317 := by
  refine primeOfLucasCertificate 1632317 2 [(2, 2), (7, 1), (97, 1), (601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩

private theorem prime_1632703 : Nat.Prime 1632703 := by
  refine primeOfLucasCertificate 1632703 3 [(2, 1), (3, 1), (41, 1), (6637, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_6637, by reduce_mod_char; decide⟩

private theorem prime_1633129 : Nat.Prime 1633129 := by
  refine primeOfLucasCertificate 1633129 19 [(2, 3), (3, 1), (7, 1), (9721, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_9721, by reduce_mod_char; decide⟩

private theorem prime_1633553 : Nat.Prime 1633553 := by
  refine primeOfLucasCertificate 1633553 3 [(2, 4), (23, 2), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_1633967 : Nat.Prime 1633967 := by
  refine primeOfLucasCertificate 1633967 5 [(2, 1), (23, 1), (35521, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_35521, by reduce_mod_char; decide⟩

private theorem prime_1634393 : Nat.Prime 1634393 := by
  refine primeOfLucasCertificate 1634393 3 [(2, 3), (204299, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_204299, by reduce_mod_char; decide⟩

private theorem prime_1634819 : Nat.Prime 1634819 := by
  refine primeOfLucasCertificate 1634819 2 [(2, 1), (817409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_817409, by reduce_mod_char; decide⟩

private theorem prime_1635241 : Nat.Prime 1635241 := by
  refine primeOfLucasCertificate 1635241 7 [(2, 3), (3, 1), (5, 1), (13627, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13627, by reduce_mod_char; decide⟩

private theorem prime_1635661 : Nat.Prime 1635661 := by
  refine primeOfLucasCertificate 1635661 2 [(2, 2), (3, 3), (5, 1), (13, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_1636079 : Nat.Prime 1636079 := by
  refine primeOfLucasCertificate 1636079 7 [(2, 1), (563, 1), (1453, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_563, by reduce_mod_char; decide⟩
  · exact ⟨prime_1453, by reduce_mod_char; decide⟩

private theorem prime_1636501 : Nat.Prime 1636501 := by
  refine primeOfLucasCertificate 1636501 6 [(2, 2), (3, 1), (5, 3), (1091, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1091, by reduce_mod_char; decide⟩

theorem gapBatch030 : ∀ x : ℕ, 1519702 ≤ x → x ≤ 1538766 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1519702 1538766 [
    (⟨1519691, prime_1519691⟩, 1520101), (⟨1520083, prime_1520083⟩, 1520493), (⟨1520483, prime_1520483⟩, 1520894),
    (⟨1520887, prime_1520887⟩, 1521298), (⟨1521293, prime_1521293⟩, 1521704), (⟨1521677, prime_1521677⟩, 1522088),
    (⟨1522067, prime_1522067⟩, 1522478), (⟨1522463, prime_1522463⟩, 1522874), (⟨1522841, prime_1522841⟩, 1523252),
    (⟨1523233, prime_1523233⟩, 1523644), (⟨1523633, prime_1523633⟩, 1524044), (⟨1524023, prime_1524023⟩, 1524434),
    (⟨1524433, prime_1524433⟩, 1524844), (⟨1524841, prime_1524841⟩, 1525252), (⟨1525243, prime_1525243⟩, 1525654),
    (⟨1525639, prime_1525639⟩, 1526050), (⟨1525999, prime_1525999⟩, 1526410), (⟨1526411, prime_1526411⟩, 1526822),
    (⟨1526813, prime_1526813⟩, 1527224), (⟨1527203, prime_1527203⟩, 1527614), (⟨1527613, prime_1527613⟩, 1528024),
    (⟨1528019, prime_1528019⟩, 1528431), (⟨1528427, prime_1528427⟩, 1528839), (⟨1528831, prime_1528831⟩, 1529243),
    (⟨1529243, prime_1529243⟩, 1529655), (⟨1529629, prime_1529629⟩, 1530041), (⟨1530037, prime_1530037⟩, 1530449),
    (⟨1530409, prime_1530409⟩, 1530821), (⟨1530803, prime_1530803⟩, 1531215), (⟨1531199, prime_1531199⟩, 1531611),
    (⟨1531591, prime_1531591⟩, 1532003), (⟨1531997, prime_1531997⟩, 1532409), (⟨1532371, prime_1532371⟩, 1532783),
    (⟨1532779, prime_1532779⟩, 1533191), (⟨1533163, prime_1533163⟩, 1533575), (⟨1533557, prime_1533557⟩, 1533969),
    (⟨1533953, prime_1533953⟩, 1534365), (⟨1534349, prime_1534349⟩, 1534761), (⟨1534751, prime_1534751⟩, 1535163),
    (⟨1535153, prime_1535153⟩, 1535566), (⟨1535563, prime_1535563⟩, 1535976), (⟨1535971, prime_1535971⟩, 1536384),
    (⟨1536373, prime_1536373⟩, 1536786), (⟨1536781, prime_1536781⟩, 1537194), (⟨1537183, prime_1537183⟩, 1537596),
    (⟨1537561, prime_1537561⟩, 1537974), (⟨1537969, prime_1537969⟩, 1538382), (⟨1538353, prime_1538353⟩, 1538766)] (by decide +kernel)

theorem gapBatch031 : ∀ x : ℕ, 1538767 ≤ x → x ≤ 1558069 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1538767 1558069 [
    (⟨1538743, prime_1538743⟩, 1539156), (⟨1539149, prime_1539149⟩, 1539562), (⟨1539563, prime_1539563⟩, 1539976),
    (⟨1539973, prime_1539973⟩, 1540386), (⟨1540367, prime_1540367⟩, 1540780), (⟨1540753, prime_1540753⟩, 1541166),
    (⟨1541143, prime_1541143⟩, 1541556), (⟨1541539, prime_1541539⟩, 1541952), (⟨1541941, prime_1541941⟩, 1542354),
    (⟨1542349, prime_1542349⟩, 1542762), (⟨1542727, prime_1542727⟩, 1543141), (⟨1543133, prime_1543133⟩, 1543547),
    (⟨1543543, prime_1543543⟩, 1543957), (⟨1543951, prime_1543951⟩, 1544365), (⟨1544363, prime_1544363⟩, 1544777),
    (⟨1544729, prime_1544729⟩, 1545143), (⟨1545143, prime_1545143⟩, 1545557), (⟨1545553, prime_1545553⟩, 1545967),
    (⟨1545959, prime_1545959⟩, 1546373), (⟨1546361, prime_1546361⟩, 1546775), (⟨1546759, prime_1546759⟩, 1547173),
    (⟨1547173, prime_1547173⟩, 1547587), (⟨1547573, prime_1547573⟩, 1547987), (⟨1547951, prime_1547951⟩, 1548365),
    (⟨1548359, prime_1548359⟩, 1548773), (⟨1548769, prime_1548769⟩, 1549183), (⟨1549183, prime_1549183⟩, 1549597),
    (⟨1549577, prime_1549577⟩, 1549991), (⟨1549987, prime_1549987⟩, 1550401), (⟨1550401, prime_1550401⟩, 1550816),
    (⟨1550789, prime_1550789⟩, 1551204), (⟨1551203, prime_1551203⟩, 1551618), (⟨1551619, prime_1551619⟩, 1552034),
    (⟨1552007, prime_1552007⟩, 1552422), (⟨1552417, prime_1552417⟩, 1552832), (⟨1552819, prime_1552819⟩, 1553234),
    (⟨1553191, prime_1553191⟩, 1553606), (⟨1553597, prime_1553597⟩, 1554012), (⟨1553983, prime_1553983⟩, 1554398),
    (⟨1554391, prime_1554391⟩, 1554806), (⟨1554797, prime_1554797⟩, 1555212), (⟨1555199, prime_1555199⟩, 1555614),
    (⟨1555613, prime_1555613⟩, 1556028), (⟨1556017, prime_1556017⟩, 1556432), (⟨1556431, prime_1556431⟩, 1556846),
    (⟨1556839, prime_1556839⟩, 1557254), (⟨1557247, prime_1557247⟩, 1557662), (⟨1557653, prime_1557653⟩, 1558069)] (by decide +kernel)

theorem gapBatch032 : ∀ x : ℕ, 1558070 ≤ x → x ≤ 1577445 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1558070 1577445 [
    (⟨1558061, prime_1558061⟩, 1558477), (⟨1558439, prime_1558439⟩, 1558855), (⟨1558841, prime_1558841⟩, 1559257),
    (⟨1559227, prime_1559227⟩, 1559643), (⟨1559617, prime_1559617⟩, 1560033), (⟨1560023, prime_1560023⟩, 1560439),
    (⟨1560421, prime_1560421⟩, 1560837), (⟨1560817, prime_1560817⟩, 1561233), (⟨1561213, prime_1561213⟩, 1561629),
    (⟨1561607, prime_1561607⟩, 1562023), (⟨1561919, prime_1561919⟩, 1562335), (⟨1562293, prime_1562293⟩, 1562709),
    (⟨1562707, prime_1562707⟩, 1563123), (⟨1563119, prime_1563119⟩, 1563535), (⟨1563533, prime_1563533⟩, 1563949),
    (⟨1563943, prime_1563943⟩, 1564359), (⟨1564349, prime_1564349⟩, 1564765), (⟨1564751, prime_1564751⟩, 1565167),
    (⟨1565167, prime_1565167⟩, 1565584), (⟨1565579, prime_1565579⟩, 1565996), (⟨1565987, prime_1565987⟩, 1566404),
    (⟨1566403, prime_1566403⟩, 1566820), (⟨1566821, prime_1566821⟩, 1567238), (⟨1567219, prime_1567219⟩, 1567636),
    (⟨1567637, prime_1567637⟩, 1568054), (⟨1568053, prime_1568053⟩, 1568470), (⟨1568459, prime_1568459⟩, 1568876),
    (⟨1568873, prime_1568873⟩, 1569290), (⟨1569289, prime_1569289⟩, 1569706), (⟨1569703, prime_1569703⟩, 1570120),
    (⟨1570117, prime_1570117⟩, 1570534), (⟨1570531, prime_1570531⟩, 1570948), (⟨1570937, prime_1570937⟩, 1571354),
    (⟨1571329, prime_1571329⟩, 1571746), (⟨1571747, prime_1571747⟩, 1572164), (⟨1572163, prime_1572163⟩, 1572580),
    (⟨1572577, prime_1572577⟩, 1572995), (⟨1572929, prime_1572929⟩, 1573347), (⟨1573339, prime_1573339⟩, 1573757),
    (⟨1573753, prime_1573753⟩, 1574171), (⟨1574161, prime_1574161⟩, 1574579), (⟨1574579, prime_1574579⟩, 1574997),
    (⟨1574987, prime_1574987⟩, 1575405), (⟨1575401, prime_1575401⟩, 1575819), (⟨1575817, prime_1575817⟩, 1576235),
    (⟨1576229, prime_1576229⟩, 1576647), (⟨1576613, prime_1576613⟩, 1577031), (⟨1577027, prime_1577027⟩, 1577445)] (by decide +kernel)

theorem gapBatch033 : ∀ x : ℕ, 1577446 ≤ x → x ≤ 1597160 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1577446 1597160 [
    (⟨1577431, prime_1577431⟩, 1577849), (⟨1577843, prime_1577843⟩, 1578261), (⟨1578257, prime_1578257⟩, 1578675),
    (⟨1578641, prime_1578641⟩, 1579059), (⟨1579057, prime_1579057⟩, 1579475), (⟨1579469, prime_1579469⟩, 1579887),
    (⟨1579883, prime_1579883⟩, 1580301), (⟨1580279, prime_1580279⟩, 1580698), (⟨1580699, prime_1580699⟩, 1581118),
    (⟨1581113, prime_1581113⟩, 1581532), (⟨1581533, prime_1581533⟩, 1581952), (⟨1581949, prime_1581949⟩, 1582368),
    (⟨1582363, prime_1582363⟩, 1582782), (⟨1582759, prime_1582759⟩, 1583178), (⟨1583177, prime_1583177⟩, 1583596),
    (⟨1583591, prime_1583591⟩, 1584010), (⟨1584001, prime_1584001⟩, 1584420), (⟨1584413, prime_1584413⟩, 1584832),
    (⟨1584829, prime_1584829⟩, 1585248), (⟨1585249, prime_1585249⟩, 1585668), (⟨1585669, prime_1585669⟩, 1586088),
    (⟨1586089, prime_1586089⟩, 1586508), (⟨1586467, prime_1586467⟩, 1586886), (⟨1586887, prime_1586887⟩, 1587306),
    (⟨1587301, prime_1587301⟩, 1587720), (⟨1587709, prime_1587709⟩, 1588129), (⟨1588121, prime_1588121⟩, 1588541),
    (⟨1588523, prime_1588523⟩, 1588943), (⟨1588933, prime_1588933⟩, 1589353), (⟨1589333, prime_1589333⟩, 1589753),
    (⟨1589747, prime_1589747⟩, 1590167), (⟨1590161, prime_1590161⟩, 1590581), (⟨1590559, prime_1590559⟩, 1590979),
    (⟨1590961, prime_1590961⟩, 1591381), (⟨1591367, prime_1591367⟩, 1591787), (⟨1591787, prime_1591787⟩, 1592207),
    (⟨1592207, prime_1592207⟩, 1592627), (⟨1592623, prime_1592623⟩, 1593043), (⟨1593043, prime_1593043⟩, 1593463),
    (⟨1593433, prime_1593433⟩, 1593853), (⟨1593847, prime_1593847⟩, 1594267), (⟨1594267, prime_1594267⟩, 1594687),
    (⟨1594669, prime_1594669⟩, 1595089), (⟨1595081, prime_1595081⟩, 1595501), (⟨1595483, prime_1595483⟩, 1595904),
    (⟨1595903, prime_1595903⟩, 1596324), (⟨1596319, prime_1596319⟩, 1596740), (⟨1596739, prime_1596739⟩, 1597160)] (by decide +kernel)

theorem gapBatch034 : ∀ x : ℕ, 1597161 ≤ x → x ≤ 1616966 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1597161 1616966 [
    (⟨1597157, prime_1597157⟩, 1597578), (⟨1597567, prime_1597567⟩, 1597988), (⟨1597979, prime_1597979⟩, 1598400),
    (⟨1598381, prime_1598381⟩, 1598802), (⟨1598801, prime_1598801⟩, 1599222), (⟨1599203, prime_1599203⟩, 1599624),
    (⟨1599617, prime_1599617⟩, 1600038), (⟨1600037, prime_1600037⟩, 1600458), (⟨1600451, prime_1600451⟩, 1600872),
    (⟨1600861, prime_1600861⟩, 1601282), (⟨1601273, prime_1601273⟩, 1601694), (⟨1601687, prime_1601687⟩, 1602108),
    (⟨1602103, prime_1602103⟩, 1602524), (⟨1602509, prime_1602509⟩, 1602930), (⟨1602929, prime_1602929⟩, 1603351),
    (⟨1603339, prime_1603339⟩, 1603761), (⟨1603747, prime_1603747⟩, 1604169), (⟨1604167, prime_1604167⟩, 1604589),
    (⟨1604573, prime_1604573⟩, 1604995), (⟨1604983, prime_1604983⟩, 1605405), (⟨1605389, prime_1605389⟩, 1605811),
    (⟨1605811, prime_1605811⟩, 1606233), (⟨1606201, prime_1606201⟩, 1606623), (⟨1606603, prime_1606603⟩, 1607025),
    (⟨1607003, prime_1607003⟩, 1607425), (⟨1607407, prime_1607407⟩, 1607829), (⟨1607821, prime_1607821⟩, 1608243),
    (⟨1608241, prime_1608241⟩, 1608663), (⟨1608661, prime_1608661⟩, 1609083), (⟨1609079, prime_1609079⟩, 1609501),
    (⟨1609501, prime_1609501⟩, 1609923), (⟨1609913, prime_1609913⟩, 1610335), (⟨1610333, prime_1610333⟩, 1610755),
    (⟨1610753, prime_1610753⟩, 1611176), (⟨1611161, prime_1611161⟩, 1611584), (⟨1611563, prime_1611563⟩, 1611986),
    (⟨1611971, prime_1611971⟩, 1612394), (⟨1612393, prime_1612393⟩, 1612816), (⟨1612781, prime_1612781⟩, 1613204),
    (⟨1613201, prime_1613201⟩, 1613624), (⟨1613621, prime_1613621⟩, 1614044), (⟨1614037, prime_1614037⟩, 1614460),
    (⟨1614461, prime_1614461⟩, 1614884), (⟨1614871, prime_1614871⟩, 1615294), (⟨1615279, prime_1615279⟩, 1615702),
    (⟨1615699, prime_1615699⟩, 1616122), (⟨1616119, prime_1616119⟩, 1616542), (⟨1616543, prime_1616543⟩, 1616966)] (by decide +kernel)

theorem gapBatch035 : ∀ x : ℕ, 1616967 ≤ x → x ≤ 1636927 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1616967 1636927 [
    (⟨1616963, prime_1616963⟩, 1617386), (⟨1617373, prime_1617373⟩, 1617796), (⟨1617779, prime_1617779⟩, 1618202),
    (⟨1618189, prime_1618189⟩, 1618613), (⟨1618613, prime_1618613⟩, 1619037), (⟨1619021, prime_1619021⟩, 1619445),
    (⟨1619419, prime_1619419⟩, 1619843), (⟨1619837, prime_1619837⟩, 1620261), (⟨1620257, prime_1620257⟩, 1620681),
    (⟨1620679, prime_1620679⟩, 1621103), (⟨1621097, prime_1621097⟩, 1621521), (⟨1621519, prime_1621519⟩, 1621943),
    (⟨1621933, prime_1621933⟩, 1622357), (⟨1622333, prime_1622333⟩, 1622757), (⟨1622749, prime_1622749⟩, 1623173),
    (⟨1623173, prime_1623173⟩, 1623597), (⟨1623553, prime_1623553⟩, 1623977), (⟨1623977, prime_1623977⟩, 1624401),
    (⟨1624387, prime_1624387⟩, 1624811), (⟨1624811, prime_1624811⟩, 1625235), (⟨1625227, prime_1625227⟩, 1625651),
    (⟨1625647, prime_1625647⟩, 1626072), (⟨1626073, prime_1626073⟩, 1626498), (⟨1626497, prime_1626497⟩, 1626922),
    (⟨1626923, prime_1626923⟩, 1627348), (⟨1627337, prime_1627337⟩, 1627762), (⟨1627763, prime_1627763⟩, 1628188),
    (⟨1628183, prime_1628183⟩, 1628608), (⟨1628603, prime_1628603⟩, 1629028), (⟨1629013, prime_1629013⟩, 1629438),
    (⟨1629431, prime_1629431⟩, 1629856), (⟨1629853, prime_1629853⟩, 1630278), (⟨1630273, prime_1630273⟩, 1630698),
    (⟨1630669, prime_1630669⟩, 1631094), (⟨1631059, prime_1631059⟩, 1631484), (⟨1631471, prime_1631471⟩, 1631896),
    (⟨1631897, prime_1631897⟩, 1632322), (⟨1632317, prime_1632317⟩, 1632742), (⟨1632703, prime_1632703⟩, 1633128),
    (⟨1633129, prime_1633129⟩, 1633554), (⟨1633553, prime_1633553⟩, 1633979), (⟨1633967, prime_1633967⟩, 1634393),
    (⟨1634393, prime_1634393⟩, 1634819), (⟨1634819, prime_1634819⟩, 1635245), (⟨1635241, prime_1635241⟩, 1635667),
    (⟨1635661, prime_1635661⟩, 1636087), (⟨1636079, prime_1636079⟩, 1636505), (⟨1636501, prime_1636501⟩, 1636927)] (by decide +kernel)

end GrahamPrimeGaps.Part05
