import GrahamGapCore

namespace GrahamPrimeGaps.Part13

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
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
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

private theorem prime_571 : Nat.Prime 571 := by
  refine primeOfLucasCertificate 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_587 : Nat.Prime 587 := by
  refine primeOfLucasCertificate 587 2 [(2, 1), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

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

private theorem prime_613 : Nat.Prime 613 := by
  refine primeOfLucasCertificate 613 2 [(2, 2), (3, 2), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_617 : Nat.Prime 617 := by
  refine primeOfLucasCertificate 617 3 [(2, 3), (7, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_619 : Nat.Prime 619 := by
  refine primeOfLucasCertificate 619 2 [(2, 1), (3, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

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

private theorem prime_691 : Nat.Prime 691 := by
  refine primeOfLucasCertificate 691 3 [(2, 1), (3, 1), (5, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_709 : Nat.Prime 709 := by
  refine primeOfLucasCertificate 709 2 [(2, 2), (3, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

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

private theorem prime_769 : Nat.Prime 769 := by
  refine primeOfLucasCertificate 769 11 [(2, 8), (3, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_773 : Nat.Prime 773 := by
  refine primeOfLucasCertificate 773 2 [(2, 2), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_811 : Nat.Prime 811 := by
  refine primeOfLucasCertificate 811 3 [(2, 1), (3, 4), (5, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_827 : Nat.Prime 827 := by
  refine primeOfLucasCertificate 827 2 [(2, 1), (7, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_839 : Nat.Prime 839 := by
  refine primeOfLucasCertificate 839 11 [(2, 1), (419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩

private theorem prime_853 : Nat.Prime 853 := by
  refine primeOfLucasCertificate 853 2 [(2, 2), (3, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_859 : Nat.Prime 859 := by
  refine primeOfLucasCertificate 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_863 : Nat.Prime 863 := by
  refine primeOfLucasCertificate 863 5 [(2, 1), (431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩

private theorem prime_887 : Nat.Prime 887 := by
  refine primeOfLucasCertificate 887 5 [(2, 1), (443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_443, by reduce_mod_char; decide⟩

private theorem prime_907 : Nat.Prime 907 := by
  refine primeOfLucasCertificate 907 2 [(2, 1), (3, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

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

private theorem prime_983 : Nat.Prime 983 := by
  refine primeOfLucasCertificate 983 5 [(2, 1), (491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩

private theorem prime_1009 : Nat.Prime 1009 := by
  refine primeOfLucasCertificate 1009 11 [(2, 4), (3, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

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

private theorem prime_1033 : Nat.Prime 1033 := by
  refine primeOfLucasCertificate 1033 5 [(2, 3), (3, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1063 : Nat.Prime 1063 := by
  refine primeOfLucasCertificate 1063 3 [(2, 1), (3, 2), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1087 : Nat.Prime 1087 := by
  refine primeOfLucasCertificate 1087 3 [(2, 1), (3, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_1129 : Nat.Prime 1129 := by
  refine primeOfLucasCertificate 1129 11 [(2, 3), (3, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_1153 : Nat.Prime 1153 := by
  refine primeOfLucasCertificate 1153 5 [(2, 7), (3, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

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

private theorem prime_1213 : Nat.Prime 1213 := by
  refine primeOfLucasCertificate 1213 2 [(2, 2), (3, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_1223 : Nat.Prime 1223 := by
  refine primeOfLucasCertificate 1223 5 [(2, 1), (13, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_1249 : Nat.Prime 1249 := by
  refine primeOfLucasCertificate 1249 7 [(2, 5), (3, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_1277 : Nat.Prime 1277 := by
  refine primeOfLucasCertificate 1277 2 [(2, 2), (11, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_1279 : Nat.Prime 1279 := by
  refine primeOfLucasCertificate 1279 3 [(2, 1), (3, 2), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_1283 : Nat.Prime 1283 := by
  refine primeOfLucasCertificate 1283 2 [(2, 1), (641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_641, by reduce_mod_char; decide⟩

private theorem prime_1289 : Nat.Prime 1289 := by
  refine primeOfLucasCertificate 1289 6 [(2, 3), (7, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_1297 : Nat.Prime 1297 := by
  refine primeOfLucasCertificate 1297 10 [(2, 4), (3, 4)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_1321 : Nat.Prime 1321 := by
  refine primeOfLucasCertificate 1321 13 [(2, 3), (3, 1), (5, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_1361 : Nat.Prime 1361 := by
  refine primeOfLucasCertificate 1361 3 [(2, 4), (5, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1409 : Nat.Prime 1409 := by
  refine primeOfLucasCertificate 1409 3 [(2, 7), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_1427 : Nat.Prime 1427 := by
  refine primeOfLucasCertificate 1427 2 [(2, 1), (23, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1483 : Nat.Prime 1483 := by
  refine primeOfLucasCertificate 1483 2 [(2, 1), (3, 1), (13, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_1489 : Nat.Prime 1489 := by
  refine primeOfLucasCertificate 1489 14 [(2, 4), (3, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1499 : Nat.Prime 1499 := by
  refine primeOfLucasCertificate 1499 2 [(2, 1), (7, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_1511 : Nat.Prime 1511 := by
  refine primeOfLucasCertificate 1511 11 [(2, 1), (5, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_1523 : Nat.Prime 1523 := by
  refine primeOfLucasCertificate 1523 2 [(2, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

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

private theorem prime_1613 : Nat.Prime 1613 := by
  refine primeOfLucasCertificate 1613 3 [(2, 2), (13, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1663 : Nat.Prime 1663 := by
  refine primeOfLucasCertificate 1663 3 [(2, 1), (3, 1), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_1667 : Nat.Prime 1667 := by
  refine primeOfLucasCertificate 1667 2 [(2, 1), (7, 2), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1669 : Nat.Prime 1669 := by
  refine primeOfLucasCertificate 1669 2 [(2, 2), (3, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_1759 : Nat.Prime 1759 := by
  refine primeOfLucasCertificate 1759 6 [(2, 1), (3, 1), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

private theorem prime_1811 : Nat.Prime 1811 := by
  refine primeOfLucasCertificate 1811 6 [(2, 1), (5, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_1877 : Nat.Prime 1877 := by
  refine primeOfLucasCertificate 1877 2 [(2, 2), (7, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_1889 : Nat.Prime 1889 := by
  refine primeOfLucasCertificate 1889 3 [(2, 5), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1949 : Nat.Prime 1949 := by
  refine primeOfLucasCertificate 1949 2 [(2, 2), (487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_487, by reduce_mod_char; decide⟩

private theorem prime_1997 : Nat.Prime 1997 := by
  refine primeOfLucasCertificate 1997 2 [(2, 2), (499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_499, by reduce_mod_char; decide⟩

private theorem prime_2017 : Nat.Prime 2017 := by
  refine primeOfLucasCertificate 2017 5 [(2, 5), (3, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_2081 : Nat.Prime 2081 := by
  refine primeOfLucasCertificate 2081 3 [(2, 5), (5, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_2083 : Nat.Prime 2083 := by
  refine primeOfLucasCertificate 2083 2 [(2, 1), (3, 1), (347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_347, by reduce_mod_char; decide⟩

private theorem prime_2281 : Nat.Prime 2281 := by
  refine primeOfLucasCertificate 2281 7 [(2, 3), (3, 1), (5, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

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

private theorem prime_2399 : Nat.Prime 2399 := by
  refine primeOfLucasCertificate 2399 11 [(2, 1), (11, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_2447 : Nat.Prime 2447 := by
  refine primeOfLucasCertificate 2447 5 [(2, 1), (1223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1223, by reduce_mod_char; decide⟩

private theorem prime_2557 : Nat.Prime 2557 := by
  refine primeOfLucasCertificate 2557 2 [(2, 2), (3, 2), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_2621 : Nat.Prime 2621 := by
  refine primeOfLucasCertificate 2621 2 [(2, 2), (5, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_2633 : Nat.Prime 2633 := by
  refine primeOfLucasCertificate 2633 3 [(2, 3), (7, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2647 : Nat.Prime 2647 := by
  refine primeOfLucasCertificate 2647 3 [(2, 1), (3, 3), (7, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_2699 : Nat.Prime 2699 := by
  refine primeOfLucasCertificate 2699 2 [(2, 1), (19, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_2729 : Nat.Prime 2729 := by
  refine primeOfLucasCertificate 2729 3 [(2, 3), (11, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_2797 : Nat.Prime 2797 := by
  refine primeOfLucasCertificate 2797 2 [(2, 2), (3, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_2837 : Nat.Prime 2837 := by
  refine primeOfLucasCertificate 2837 2 [(2, 2), (709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_709, by reduce_mod_char; decide⟩

private theorem prime_2861 : Nat.Prime 2861 := by
  refine primeOfLucasCertificate 2861 2 [(2, 2), (5, 1), (11, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_2939 : Nat.Prime 2939 := by
  refine primeOfLucasCertificate 2939 2 [(2, 1), (13, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_2953 : Nat.Prime 2953 := by
  refine primeOfLucasCertificate 2953 13 [(2, 3), (3, 2), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_2999 : Nat.Prime 2999 := by
  refine primeOfLucasCertificate 2999 17 [(2, 1), (1499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1499, by reduce_mod_char; decide⟩

private theorem prime_3037 : Nat.Prime 3037 := by
  refine primeOfLucasCertificate 3037 2 [(2, 2), (3, 1), (11, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_3163 : Nat.Prime 3163 := by
  refine primeOfLucasCertificate 3163 3 [(2, 1), (3, 1), (17, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_3187 : Nat.Prime 3187 := by
  refine primeOfLucasCertificate 3187 2 [(2, 1), (3, 3), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_3203 : Nat.Prime 3203 := by
  refine primeOfLucasCertificate 3203 2 [(2, 1), (1601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1601, by reduce_mod_char; decide⟩

private theorem prime_3221 : Nat.Prime 3221 := by
  refine primeOfLucasCertificate 3221 10 [(2, 2), (5, 1), (7, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_3307 : Nat.Prime 3307 := by
  refine primeOfLucasCertificate 3307 2 [(2, 1), (3, 1), (19, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_3319 : Nat.Prime 3319 := by
  refine primeOfLucasCertificate 3319 6 [(2, 1), (3, 1), (7, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_3323 : Nat.Prime 3323 := by
  refine primeOfLucasCertificate 3323 2 [(2, 1), (11, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_3413 : Nat.Prime 3413 := by
  refine primeOfLucasCertificate 3413 2 [(2, 2), (853, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_853, by reduce_mod_char; decide⟩

private theorem prime_3449 : Nat.Prime 3449 := by
  refine primeOfLucasCertificate 3449 3 [(2, 3), (431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩

private theorem prime_3469 : Nat.Prime 3469 := by
  refine primeOfLucasCertificate 3469 2 [(2, 2), (3, 1), (17, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_3539 : Nat.Prime 3539 := by
  refine primeOfLucasCertificate 3539 2 [(2, 1), (29, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_3671 : Nat.Prime 3671 := by
  refine primeOfLucasCertificate 3671 13 [(2, 1), (5, 1), (367, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_367, by reduce_mod_char; decide⟩

private theorem prime_3701 : Nat.Prime 3701 := by
  refine primeOfLucasCertificate 3701 2 [(2, 2), (5, 2), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_3719 : Nat.Prime 3719 := by
  refine primeOfLucasCertificate 3719 7 [(2, 1), (11, 1), (13, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_3769 : Nat.Prime 3769 := by
  refine primeOfLucasCertificate 3769 7 [(2, 3), (3, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_3779 : Nat.Prime 3779 := by
  refine primeOfLucasCertificate 3779 2 [(2, 1), (1889, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1889, by reduce_mod_char; decide⟩

private theorem prime_4133 : Nat.Prime 4133 := by
  refine primeOfLucasCertificate 4133 2 [(2, 2), (1033, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1033, by reduce_mod_char; decide⟩

private theorem prime_4241 : Nat.Prime 4241 := by
  refine primeOfLucasCertificate 4241 3 [(2, 4), (5, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_4243 : Nat.Prime 4243 := by
  refine primeOfLucasCertificate 4243 2 [(2, 1), (3, 1), (7, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_4517 : Nat.Prime 4517 := by
  refine primeOfLucasCertificate 4517 2 [(2, 2), (1129, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1129, by reduce_mod_char; decide⟩

private theorem prime_4523 : Nat.Prime 4523 := by
  refine primeOfLucasCertificate 4523 5 [(2, 1), (7, 1), (17, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_4567 : Nat.Prime 4567 := by
  refine primeOfLucasCertificate 4567 3 [(2, 1), (3, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_4639 : Nat.Prime 4639 := by
  refine primeOfLucasCertificate 4639 3 [(2, 1), (3, 1), (773, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_773, by reduce_mod_char; decide⟩

private theorem prime_4649 : Nat.Prime 4649 := by
  refine primeOfLucasCertificate 4649 3 [(2, 3), (7, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_4663 : Nat.Prime 4663 := by
  refine primeOfLucasCertificate 4663 3 [(2, 1), (3, 2), (7, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_4691 : Nat.Prime 4691 := by
  refine primeOfLucasCertificate 4691 2 [(2, 1), (5, 1), (7, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_4703 : Nat.Prime 4703 := by
  refine primeOfLucasCertificate 4703 5 [(2, 1), (2351, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2351, by reduce_mod_char; decide⟩

private theorem prime_4831 : Nat.Prime 4831 := by
  refine primeOfLucasCertificate 4831 3 [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_5021 : Nat.Prime 5021 := by
  refine primeOfLucasCertificate 5021 3 [(2, 2), (5, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_5153 : Nat.Prime 5153 := by
  refine primeOfLucasCertificate 5153 5 [(2, 5), (7, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_5231 : Nat.Prime 5231 := by
  refine primeOfLucasCertificate 5231 7 [(2, 1), (5, 1), (523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_523, by reduce_mod_char; decide⟩

private theorem prime_5399 : Nat.Prime 5399 := by
  refine primeOfLucasCertificate 5399 7 [(2, 1), (2699, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2699, by reduce_mod_char; decide⟩

private theorem prime_5437 : Nat.Prime 5437 := by
  refine primeOfLucasCertificate 5437 5 [(2, 2), (3, 2), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_5443 : Nat.Prime 5443 := by
  refine primeOfLucasCertificate 5443 2 [(2, 1), (3, 1), (907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_907, by reduce_mod_char; decide⟩

private theorem prime_5701 : Nat.Prime 5701 := by
  refine primeOfLucasCertificate 5701 2 [(2, 2), (3, 1), (5, 2), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_5749 : Nat.Prime 5749 := by
  refine primeOfLucasCertificate 5749 2 [(2, 2), (3, 1), (479, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_479, by reduce_mod_char; decide⟩

private theorem prime_5879 : Nat.Prime 5879 := by
  refine primeOfLucasCertificate 5879 11 [(2, 1), (2939, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2939, by reduce_mod_char; decide⟩

private theorem prime_6067 : Nat.Prime 6067 := by
  refine primeOfLucasCertificate 6067 2 [(2, 1), (3, 2), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_6079 : Nat.Prime 6079 := by
  refine primeOfLucasCertificate 6079 17 [(2, 1), (3, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_6217 : Nat.Prime 6217 := by
  refine primeOfLucasCertificate 6217 5 [(2, 3), (3, 1), (7, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_6343 : Nat.Prime 6343 := by
  refine primeOfLucasCertificate 6343 3 [(2, 1), (3, 1), (7, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_6359 : Nat.Prime 6359 := by
  refine primeOfLucasCertificate 6359 13 [(2, 1), (11, 1), (17, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_6553 : Nat.Prime 6553 := by
  refine primeOfLucasCertificate 6553 10 [(2, 3), (3, 2), (7, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_6899 : Nat.Prime 6899 := by
  refine primeOfLucasCertificate 6899 2 [(2, 1), (3449, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3449, by reduce_mod_char; decide⟩

private theorem prime_6947 : Nat.Prime 6947 := by
  refine primeOfLucasCertificate 6947 2 [(2, 1), (23, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_6959 : Nat.Prime 6959 := by
  refine primeOfLucasCertificate 6959 7 [(2, 1), (7, 2), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_6961 : Nat.Prime 6961 := by
  refine primeOfLucasCertificate 6961 13 [(2, 4), (3, 1), (5, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_7079 : Nat.Prime 7079 := by
  refine primeOfLucasCertificate 7079 7 [(2, 1), (3539, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3539, by reduce_mod_char; decide⟩

private theorem prime_7417 : Nat.Prime 7417 := by
  refine primeOfLucasCertificate 7417 5 [(2, 3), (3, 2), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_7433 : Nat.Prime 7433 := by
  refine primeOfLucasCertificate 7433 3 [(2, 3), (929, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_929, by reduce_mod_char; decide⟩

private theorem prime_7457 : Nat.Prime 7457 := by
  refine primeOfLucasCertificate 7457 3 [(2, 5), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_7487 : Nat.Prime 7487 := by
  refine primeOfLucasCertificate 7487 5 [(2, 1), (19, 1), (197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩

private theorem prime_7507 : Nat.Prime 7507 := by
  refine primeOfLucasCertificate 7507 2 [(2, 1), (3, 3), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_7547 : Nat.Prime 7547 := by
  refine primeOfLucasCertificate 7547 2 [(2, 1), (7, 3), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_7559 : Nat.Prime 7559 := by
  refine primeOfLucasCertificate 7559 13 [(2, 1), (3779, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3779, by reduce_mod_char; decide⟩

private theorem prime_7691 : Nat.Prime 7691 := by
  refine primeOfLucasCertificate 7691 2 [(2, 1), (5, 1), (769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_769, by reduce_mod_char; decide⟩

private theorem prime_7699 : Nat.Prime 7699 := by
  refine primeOfLucasCertificate 7699 3 [(2, 1), (3, 1), (1283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1283, by reduce_mod_char; decide⟩

private theorem prime_8009 : Nat.Prime 8009 := by
  refine primeOfLucasCertificate 8009 3 [(2, 3), (7, 1), (11, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_8069 : Nat.Prime 8069 := by
  refine primeOfLucasCertificate 8069 2 [(2, 2), (2017, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2017, by reduce_mod_char; decide⟩

private theorem prime_8101 : Nat.Prime 8101 := by
  refine primeOfLucasCertificate 8101 6 [(2, 2), (3, 4), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_8111 : Nat.Prime 8111 := by
  refine primeOfLucasCertificate 8111 11 [(2, 1), (5, 1), (811, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_811, by reduce_mod_char; decide⟩

private theorem prime_8167 : Nat.Prime 8167 := by
  refine primeOfLucasCertificate 8167 3 [(2, 1), (3, 1), (1361, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1361, by reduce_mod_char; decide⟩

private theorem prime_8893 : Nat.Prime 8893 := by
  refine primeOfLucasCertificate 8893 5 [(2, 2), (3, 2), (13, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_9029 : Nat.Prime 9029 := by
  refine primeOfLucasCertificate 9029 2 [(2, 2), (37, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_9293 : Nat.Prime 9293 := by
  refine primeOfLucasCertificate 9293 2 [(2, 2), (23, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_9437 : Nat.Prime 9437 := by
  refine primeOfLucasCertificate 9437 2 [(2, 2), (7, 1), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_9679 : Nat.Prime 9679 := by
  refine primeOfLucasCertificate 9679 3 [(2, 1), (3, 1), (1613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1613, by reduce_mod_char; decide⟩

private theorem prime_9697 : Nat.Prime 9697 := by
  refine primeOfLucasCertificate 9697 10 [(2, 5), (3, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_9719 : Nat.Prime 9719 := by
  refine primeOfLucasCertificate 9719 17 [(2, 1), (43, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_10099 : Nat.Prime 10099 := by
  refine primeOfLucasCertificate 10099 2 [(2, 1), (3, 3), (11, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_10313 : Nat.Prime 10313 := by
  refine primeOfLucasCertificate 10313 3 [(2, 3), (1289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1289, by reduce_mod_char; decide⟩

private theorem prime_10463 : Nat.Prime 10463 := by
  refine primeOfLucasCertificate 10463 5 [(2, 1), (5231, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5231, by reduce_mod_char; decide⟩

private theorem prime_10651 : Nat.Prime 10651 := by
  refine primeOfLucasCertificate 10651 7 [(2, 1), (3, 1), (5, 2), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_10657 : Nat.Prime 10657 := by
  refine primeOfLucasCertificate 10657 7 [(2, 5), (3, 2), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_10687 : Nat.Prime 10687 := by
  refine primeOfLucasCertificate 10687 5 [(2, 1), (3, 1), (13, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_10771 : Nat.Prime 10771 := by
  refine primeOfLucasCertificate 10771 3 [(2, 1), (3, 1), (5, 1), (359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩

private theorem prime_10799 : Nat.Prime 10799 := by
  refine primeOfLucasCertificate 10799 19 [(2, 1), (5399, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5399, by reduce_mod_char; decide⟩

private theorem prime_11059 : Nat.Prime 11059 := by
  refine primeOfLucasCertificate 11059 10 [(2, 1), (3, 1), (19, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_11197 : Nat.Prime 11197 := by
  refine primeOfLucasCertificate 11197 2 [(2, 2), (3, 2), (311, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_311, by reduce_mod_char; decide⟩

private theorem prime_11243 : Nat.Prime 11243 := by
  refine primeOfLucasCertificate 11243 5 [(2, 1), (7, 1), (11, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_11329 : Nat.Prime 11329 := by
  refine primeOfLucasCertificate 11329 7 [(2, 6), (3, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_11491 : Nat.Prime 11491 := by
  refine primeOfLucasCertificate 11491 3 [(2, 1), (3, 1), (5, 1), (383, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_383, by reduce_mod_char; decide⟩

private theorem prime_11887 : Nat.Prime 11887 := by
  refine primeOfLucasCertificate 11887 3 [(2, 1), (3, 1), (7, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_12491 : Nat.Prime 12491 := by
  refine primeOfLucasCertificate 12491 2 [(2, 1), (5, 1), (1249, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1249, by reduce_mod_char; decide⟩

private theorem prime_12601 : Nat.Prime 12601 := by
  refine primeOfLucasCertificate 12601 11 [(2, 3), (3, 2), (5, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_12653 : Nat.Prime 12653 := by
  refine primeOfLucasCertificate 12653 2 [(2, 2), (3163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3163, by reduce_mod_char; decide⟩

private theorem prime_12703 : Nat.Prime 12703 := by
  refine primeOfLucasCertificate 12703 3 [(2, 1), (3, 1), (29, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_12713 : Nat.Prime 12713 := by
  refine primeOfLucasCertificate 12713 3 [(2, 3), (7, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_12757 : Nat.Prime 12757 := by
  refine primeOfLucasCertificate 12757 2 [(2, 2), (3, 1), (1063, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1063, by reduce_mod_char; decide⟩

private theorem prime_13807 : Nat.Prime 13807 := by
  refine primeOfLucasCertificate 13807 5 [(2, 1), (3, 2), (13, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_13877 : Nat.Prime 13877 := by
  refine primeOfLucasCertificate 13877 2 [(2, 2), (3469, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3469, by reduce_mod_char; decide⟩

private theorem prime_14159 : Nat.Prime 14159 := by
  refine primeOfLucasCertificate 14159 13 [(2, 1), (7079, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7079, by reduce_mod_char; decide⟩

private theorem prime_14249 : Nat.Prime 14249 := by
  refine primeOfLucasCertificate 14249 3 [(2, 3), (13, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_14489 : Nat.Prime 14489 := by
  refine primeOfLucasCertificate 14489 3 [(2, 3), (1811, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1811, by reduce_mod_char; decide⟩

private theorem prime_14657 : Nat.Prime 14657 := by
  refine primeOfLucasCertificate 14657 3 [(2, 6), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_14867 : Nat.Prime 14867 := by
  refine primeOfLucasCertificate 14867 2 [(2, 1), (7433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7433, by reduce_mod_char; decide⟩

private theorem prime_15199 : Nat.Prime 15199 := by
  refine primeOfLucasCertificate 15199 6 [(2, 1), (3, 1), (17, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_16139 : Nat.Prime 16139 := by
  refine primeOfLucasCertificate 16139 2 [(2, 1), (8069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_8069, by reduce_mod_char; decide⟩

private theorem prime_16223 : Nat.Prime 16223 := by
  refine primeOfLucasCertificate 16223 5 [(2, 1), (8111, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_8111, by reduce_mod_char; decide⟩

private theorem prime_16273 : Nat.Prime 16273 := by
  refine primeOfLucasCertificate 16273 7 [(2, 4), (3, 2), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_18059 : Nat.Prime 18059 := by
  refine primeOfLucasCertificate 18059 2 [(2, 1), (9029, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_9029, by reduce_mod_char; decide⟩

private theorem prime_18587 : Nat.Prime 18587 := by
  refine primeOfLucasCertificate 18587 2 [(2, 1), (9293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_9293, by reduce_mod_char; decide⟩

private theorem prime_19267 : Nat.Prime 19267 := by
  refine primeOfLucasCertificate 19267 3 [(2, 1), (3, 1), (13, 2), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_19477 : Nat.Prime 19477 := by
  refine primeOfLucasCertificate 19477 6 [(2, 2), (3, 2), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_20023 : Nat.Prime 20023 := by
  refine primeOfLucasCertificate 20023 3 [(2, 1), (3, 1), (47, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_20051 : Nat.Prime 20051 := by
  refine primeOfLucasCertificate 20051 2 [(2, 1), (5, 2), (401, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_401, by reduce_mod_char; decide⟩

private theorem prime_21187 : Nat.Prime 21187 := by
  refine primeOfLucasCertificate 21187 2 [(2, 1), (3, 2), (11, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_21599 : Nat.Prime 21599 := by
  refine primeOfLucasCertificate 21599 7 [(2, 1), (10799, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_10799, by reduce_mod_char; decide⟩

private theorem prime_21647 : Nat.Prime 21647 := by
  refine primeOfLucasCertificate 21647 5 [(2, 1), (79, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_22669 : Nat.Prime 22669 := by
  refine primeOfLucasCertificate 22669 2 [(2, 2), (3, 1), (1889, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1889, by reduce_mod_char; decide⟩

private theorem prime_23027 : Nat.Prime 23027 := by
  refine primeOfLucasCertificate 23027 2 [(2, 1), (29, 1), (397, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_397, by reduce_mod_char; decide⟩

private theorem prime_24061 : Nat.Prime 24061 := by
  refine primeOfLucasCertificate 24061 10 [(2, 2), (3, 1), (5, 1), (401, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_401, by reduce_mod_char; decide⟩

private theorem prime_24977 : Nat.Prime 24977 := by
  refine primeOfLucasCertificate 24977 3 [(2, 4), (7, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_25087 : Nat.Prime 25087 := by
  refine primeOfLucasCertificate 25087 3 [(2, 1), (3, 1), (37, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_25307 : Nat.Prime 25307 := by
  refine primeOfLucasCertificate 25307 2 [(2, 1), (12653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_12653, by reduce_mod_char; decide⟩

private theorem prime_25373 : Nat.Prime 25373 := by
  refine primeOfLucasCertificate 25373 2 [(2, 2), (6343, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_6343, by reduce_mod_char; decide⟩

private theorem prime_25819 : Nat.Prime 25819 := by
  refine primeOfLucasCertificate 25819 3 [(2, 1), (3, 1), (13, 1), (331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩

private theorem prime_27427 : Nat.Prime 27427 := by
  refine primeOfLucasCertificate 27427 5 [(2, 1), (3, 1), (7, 1), (653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_653, by reduce_mod_char; decide⟩

private theorem prime_27449 : Nat.Prime 27449 := by
  refine primeOfLucasCertificate 27449 3 [(2, 3), (47, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_27509 : Nat.Prime 27509 := by
  refine primeOfLucasCertificate 27509 2 [(2, 2), (13, 1), (23, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_31667 : Nat.Prime 31667 := by
  refine primeOfLucasCertificate 31667 2 [(2, 1), (71, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_32833 : Nat.Prime 32833 := by
  refine primeOfLucasCertificate 32833 5 [(2, 6), (3, 3), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_33071 : Nat.Prime 33071 := by
  refine primeOfLucasCertificate 33071 11 [(2, 1), (5, 1), (3307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3307, by reduce_mod_char; decide⟩

private theorem prime_33587 : Nat.Prime 33587 := by
  refine primeOfLucasCertificate 33587 6 [(2, 1), (7, 1), (2399, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2399, by reduce_mod_char; decide⟩

private theorem prime_35437 : Nat.Prime 35437 := by
  refine primeOfLucasCertificate 35437 6 [(2, 2), (3, 1), (2953, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2953, by reduce_mod_char; decide⟩

private theorem prime_35671 : Nat.Prime 35671 := by
  refine primeOfLucasCertificate 35671 3 [(2, 1), (3, 1), (5, 1), (29, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_35933 : Nat.Prime 35933 := by
  refine primeOfLucasCertificate 35933 2 [(2, 2), (13, 1), (691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_691, by reduce_mod_char; decide⟩

private theorem prime_35977 : Nat.Prime 35977 := by
  refine primeOfLucasCertificate 35977 10 [(2, 3), (3, 1), (1499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1499, by reduce_mod_char; decide⟩

private theorem prime_36497 : Nat.Prime 36497 := by
  refine primeOfLucasCertificate 36497 3 [(2, 4), (2281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2281, by reduce_mod_char; decide⟩

private theorem prime_37571 : Nat.Prime 37571 := by
  refine primeOfLucasCertificate 37571 2 [(2, 1), (5, 1), (13, 1), (17, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_37967 : Nat.Prime 37967 := by
  refine primeOfLucasCertificate 37967 5 [(2, 1), (41, 1), (463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_463, by reduce_mod_char; decide⟩

private theorem prime_40169 : Nat.Prime 40169 := by
  refine primeOfLucasCertificate 40169 3 [(2, 3), (5021, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5021, by reduce_mod_char; decide⟩

private theorem prime_47093 : Nat.Prime 47093 := by
  refine primeOfLucasCertificate 47093 2 [(2, 2), (61, 1), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_48353 : Nat.Prime 48353 := by
  refine primeOfLucasCertificate 48353 3 [(2, 5), (1511, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1511, by reduce_mod_char; decide⟩

private theorem prime_48593 : Nat.Prime 48593 := by
  refine primeOfLucasCertificate 48593 3 [(2, 4), (3037, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3037, by reduce_mod_char; decide⟩

private theorem prime_49043 : Nat.Prime 49043 := by
  refine primeOfLucasCertificate 49043 2 [(2, 1), (7, 1), (31, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_50423 : Nat.Prime 50423 := by
  refine primeOfLucasCertificate 50423 5 [(2, 1), (17, 1), (1483, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1483, by reduce_mod_char; decide⟩

private theorem prime_52301 : Nat.Prime 52301 := by
  refine primeOfLucasCertificate 52301 2 [(2, 2), (5, 2), (523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_523, by reduce_mod_char; decide⟩

private theorem prime_52691 : Nat.Prime 52691 := by
  refine primeOfLucasCertificate 52691 2 [(2, 1), (5, 1), (11, 1), (479, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_479, by reduce_mod_char; decide⟩

private theorem prime_54293 : Nat.Prime 54293 := by
  refine primeOfLucasCertificate 54293 2 [(2, 2), (7, 2), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_55639 : Nat.Prime 55639 := by
  refine primeOfLucasCertificate 55639 3 [(2, 1), (3, 2), (11, 1), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_56311 : Nat.Prime 56311 := by
  refine primeOfLucasCertificate 56311 6 [(2, 1), (3, 1), (5, 1), (1877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1877, by reduce_mod_char; decide⟩

private theorem prime_62213 : Nat.Prime 62213 := by
  refine primeOfLucasCertificate 62213 2 [(2, 2), (103, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_64627 : Nat.Prime 64627 := by
  refine primeOfLucasCertificate 64627 5 [(2, 1), (3, 1), (10771, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_10771, by reduce_mod_char; decide⟩

private theorem prime_64849 : Nat.Prime 64849 := by
  refine primeOfLucasCertificate 64849 13 [(2, 4), (3, 1), (7, 1), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_65099 : Nat.Prime 65099 := by
  refine primeOfLucasCertificate 65099 2 [(2, 1), (11, 2), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_70379 : Nat.Prime 70379 := by
  refine primeOfLucasCertificate 70379 6 [(2, 1), (7, 1), (11, 1), (457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_457, by reduce_mod_char; decide⟩

private theorem prime_71597 : Nat.Prime 71597 := by
  refine primeOfLucasCertificate 71597 2 [(2, 2), (7, 1), (2557, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2557, by reduce_mod_char; decide⟩

private theorem prime_71867 : Nat.Prime 71867 := by
  refine primeOfLucasCertificate 71867 2 [(2, 1), (35933, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_35933, by reduce_mod_char; decide⟩

private theorem prime_81013 : Nat.Prime 81013 := by
  refine primeOfLucasCertificate 81013 6 [(2, 2), (3, 1), (43, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_83009 : Nat.Prime 83009 := by
  refine primeOfLucasCertificate 83009 3 [(2, 6), (1297, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1297, by reduce_mod_char; decide⟩

private theorem prime_86993 : Nat.Prime 86993 := by
  refine primeOfLucasCertificate 86993 3 [(2, 4), (5437, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5437, by reduce_mod_char; decide⟩

private theorem prime_102677 : Nat.Prime 102677 := by
  refine primeOfLucasCertificate 102677 3 [(2, 2), (7, 1), (19, 1), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_108191 : Nat.Prime 108191 := by
  refine primeOfLucasCertificate 108191 13 [(2, 1), (5, 1), (31, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

private theorem prime_110017 : Nat.Prime 110017 := by
  refine primeOfLucasCertificate 110017 5 [(2, 6), (3, 2), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_110083 : Nat.Prime 110083 := by
  refine primeOfLucasCertificate 110083 2 [(2, 1), (3, 1), (7, 1), (2621, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2621, by reduce_mod_char; decide⟩

private theorem prime_112577 : Nat.Prime 112577 := by
  refine primeOfLucasCertificate 112577 3 [(2, 6), (1759, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1759, by reduce_mod_char; decide⟩

private theorem prime_118603 : Nat.Prime 118603 := by
  refine primeOfLucasCertificate 118603 2 [(2, 1), (3, 2), (11, 1), (599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_599, by reduce_mod_char; decide⟩

private theorem prime_124183 : Nat.Prime 124183 := by
  refine primeOfLucasCertificate 124183 3 [(2, 1), (3, 2), (6899, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_6899, by reduce_mod_char; decide⟩

private theorem prime_130199 : Nat.Prime 130199 := by
  refine primeOfLucasCertificate 130199 11 [(2, 1), (65099, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_65099, by reduce_mod_char; decide⟩

private theorem prime_132257 : Nat.Prime 132257 := by
  refine primeOfLucasCertificate 132257 3 [(2, 5), (4133, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_4133, by reduce_mod_char; decide⟩

private theorem prime_132761 : Nat.Prime 132761 := by
  refine primeOfLucasCertificate 132761 3 [(2, 3), (5, 1), (3319, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3319, by reduce_mod_char; decide⟩

private theorem prime_136709 : Nat.Prime 136709 := by
  refine primeOfLucasCertificate 136709 3 [(2, 2), (11, 1), (13, 1), (239, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_239, by reduce_mod_char; decide⟩

private theorem prime_150881 : Nat.Prime 150881 := by
  refine primeOfLucasCertificate 150881 6 [(2, 5), (5, 1), (23, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_151631 : Nat.Prime 151631 := by
  refine primeOfLucasCertificate 151631 7 [(2, 1), (5, 1), (59, 1), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_167017 : Nat.Prime 167017 := by
  refine primeOfLucasCertificate 167017 5 [(2, 3), (3, 1), (6959, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_6959, by reduce_mod_char; decide⟩

private theorem prime_185063 : Nat.Prime 185063 := by
  refine primeOfLucasCertificate 185063 5 [(2, 1), (17, 1), (5443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_5443, by reduce_mod_char; decide⟩

private theorem prime_193337 : Nat.Prime 193337 := by
  refine primeOfLucasCertificate 193337 3 [(2, 3), (11, 1), (13, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_193373 : Nat.Prime 193373 := by
  refine primeOfLucasCertificate 193373 2 [(2, 2), (29, 1), (1667, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1667, by reduce_mod_char; decide⟩

private theorem prime_219019 : Nat.Prime 219019 := by
  refine primeOfLucasCertificate 219019 2 [(2, 1), (3, 1), (173, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_219679 : Nat.Prime 219679 := by
  refine primeOfLucasCertificate 219679 6 [(2, 1), (3, 1), (19, 1), (41, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_223403 : Nat.Prime 223403 := by
  refine primeOfLucasCertificate 223403 2 [(2, 1), (19, 1), (5879, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_5879, by reduce_mod_char; decide⟩

private theorem prime_224929 : Nat.Prime 224929 := by
  refine primeOfLucasCertificate 224929 7 [(2, 5), (3, 2), (11, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_227533 : Nat.Prime 227533 := by
  refine primeOfLucasCertificate 227533 2 [(2, 2), (3, 1), (67, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_263827 : Nat.Prime 263827 := by
  refine primeOfLucasCertificate 263827 7 [(2, 1), (3, 2), (14657, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_14657, by reduce_mod_char; decide⟩

private theorem prime_326681 : Nat.Prime 326681 := by
  refine primeOfLucasCertificate 326681 3 [(2, 3), (5, 1), (8167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_8167, by reduce_mod_char; decide⟩

private theorem prime_327407 : Nat.Prime 327407 := by
  refine primeOfLucasCertificate 327407 5 [(2, 1), (127, 1), (1289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_1289, by reduce_mod_char; decide⟩

private theorem prime_327673 : Nat.Prime 327673 := by
  refine primeOfLucasCertificate 327673 5 [(2, 3), (3, 3), (37, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_328331 : Nat.Prime 328331 := by
  refine primeOfLucasCertificate 328331 2 [(2, 1), (5, 1), (32833, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_32833, by reduce_mod_char; decide⟩

private theorem prime_330907 : Nat.Prime 330907 := by
  refine primeOfLucasCertificate 330907 2 [(2, 1), (3, 1), (131, 1), (421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_421, by reduce_mod_char; decide⟩

private theorem prime_332837 : Nat.Prime 332837 := by
  refine primeOfLucasCertificate 332837 2 [(2, 2), (7, 1), (11887, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11887, by reduce_mod_char; decide⟩

private theorem prime_337529 : Nat.Prime 337529 := by
  refine primeOfLucasCertificate 337529 3 [(2, 3), (31, 1), (1361, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_1361, by reduce_mod_char; decide⟩

private theorem prime_339749 : Nat.Prime 339749 := by
  refine primeOfLucasCertificate 339749 2 [(2, 2), (157, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_431903 : Nat.Prime 431903 := by
  refine primeOfLucasCertificate 431903 5 [(2, 1), (17, 1), (12703, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_12703, by reduce_mod_char; decide⟩

private theorem prime_432413 : Nat.Prime 432413 := by
  refine primeOfLucasCertificate 432413 2 [(2, 2), (17, 1), (6359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_6359, by reduce_mod_char; decide⟩

private theorem prime_433207 : Nat.Prime 433207 := by
  refine primeOfLucasCertificate 433207 5 [(2, 1), (3, 2), (41, 1), (587, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_587, by reduce_mod_char; decide⟩

private theorem prime_438211 : Nat.Prime 438211 := by
  refine primeOfLucasCertificate 438211 2 [(2, 1), (3, 4), (5, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_438833 : Nat.Prime 438833 := by
  refine primeOfLucasCertificate 438833 3 [(2, 4), (27427, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_27427, by reduce_mod_char; decide⟩

private theorem prime_444671 : Nat.Prime 444671 := by
  refine primeOfLucasCertificate 444671 23 [(2, 1), (5, 1), (53, 1), (839, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_839, by reduce_mod_char; decide⟩

private theorem prime_446273 : Nat.Prime 446273 := by
  refine primeOfLucasCertificate 446273 3 [(2, 6), (19, 1), (367, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_367, by reduce_mod_char; decide⟩

private theorem prime_447257 : Nat.Prime 447257 := by
  refine primeOfLucasCertificate 447257 5 [(2, 3), (37, 1), (1511, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_1511, by reduce_mod_char; decide⟩

private theorem prime_447611 : Nat.Prime 447611 := by
  refine primeOfLucasCertificate 447611 2 [(2, 1), (5, 1), (17, 1), (2633, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_2633, by reduce_mod_char; decide⟩

private theorem prime_447793 : Nat.Prime 447793 := by
  refine primeOfLucasCertificate 447793 5 [(2, 4), (3, 1), (19, 1), (491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩

private theorem prime_449677 : Nat.Prime 449677 := by
  refine primeOfLucasCertificate 449677 13 [(2, 2), (3, 2), (12491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_12491, by reduce_mod_char; decide⟩

private theorem prime_450761 : Nat.Prime 450761 := by
  refine primeOfLucasCertificate 450761 3 [(2, 3), (5, 1), (59, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_452821 : Nat.Prime 452821 := by
  refine primeOfLucasCertificate 452821 2 [(2, 2), (3, 1), (5, 1), (7547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7547, by reduce_mod_char; decide⟩

private theorem prime_454351 : Nat.Prime 454351 := by
  refine primeOfLucasCertificate 454351 3 [(2, 1), (3, 1), (5, 2), (13, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_646927 : Nat.Prime 646927 := by
  refine primeOfLucasCertificate 646927 5 [(2, 1), (3, 1), (7, 1), (73, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_647587 : Nat.Prime 647587 := by
  refine primeOfLucasCertificate 647587 2 [(2, 1), (3, 2), (35977, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_35977, by reduce_mod_char; decide⟩

private theorem prime_649147 : Nat.Prime 649147 := by
  refine primeOfLucasCertificate 649147 2 [(2, 1), (3, 1), (108191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_108191, by reduce_mod_char; decide⟩

private theorem prime_649279 : Nat.Prime 649279 := by
  refine primeOfLucasCertificate 649279 7 [(2, 1), (3, 2), (7, 1), (5153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_5153, by reduce_mod_char; decide⟩

private theorem prime_651127 : Nat.Prime 651127 := by
  refine primeOfLucasCertificate 651127 3 [(2, 1), (3, 1), (7, 1), (37, 1), (419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩

private theorem prime_651517 : Nat.Prime 651517 := by
  refine primeOfLucasCertificate 651517 2 [(2, 2), (3, 1), (54293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_54293, by reduce_mod_char; decide⟩

private theorem prime_654149 : Nat.Prime 654149 := by
  refine primeOfLucasCertificate 654149 2 [(2, 2), (11, 1), (14867, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_14867, by reduce_mod_char; decide⟩

private theorem prime_654679 : Nat.Prime 654679 := by
  refine primeOfLucasCertificate 654679 6 [(2, 1), (3, 2), (37, 1), (983, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_983, by reduce_mod_char; decide⟩

private theorem prime_657187 : Nat.Prime 657187 := by
  refine primeOfLucasCertificate 657187 3 [(2, 1), (3, 1), (17, 2), (379, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_379, by reduce_mod_char; decide⟩

private theorem prime_666073 : Nat.Prime 666073 := by
  refine primeOfLucasCertificate 666073 5 [(2, 3), (3, 2), (11, 1), (29, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_669943 : Nat.Prime 669943 := by
  refine primeOfLucasCertificate 669943 6 [(2, 1), (3, 2), (7, 1), (13, 1), (409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_409, by reduce_mod_char; decide⟩

private theorem prime_678289 : Nat.Prime 678289 := by
  refine primeOfLucasCertificate 678289 7 [(2, 4), (3, 1), (13, 1), (1087, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1087, by reduce_mod_char; decide⟩

private theorem prime_679633 : Nat.Prime 679633 := by
  refine primeOfLucasCertificate 679633 5 [(2, 4), (3, 1), (14159, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_14159, by reduce_mod_char; decide⟩

private theorem prime_680443 : Nat.Prime 680443 := by
  refine primeOfLucasCertificate 680443 7 [(2, 1), (3, 1), (7, 1), (17, 1), (953, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_953, by reduce_mod_char; decide⟩

private theorem prime_682069 : Nat.Prime 682069 := by
  refine primeOfLucasCertificate 682069 6 [(2, 2), (3, 1), (113, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_683407 : Nat.Prime 683407 := by
  refine primeOfLucasCertificate 683407 3 [(2, 1), (3, 2), (37967, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37967, by reduce_mod_char; decide⟩

private theorem prime_1292801 : Nat.Prime 1292801 := by
  refine primeOfLucasCertificate 1292801 3 [(2, 9), (5, 2), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_1296209 : Nat.Prime 1296209 := by
  refine primeOfLucasCertificate 1296209 3 [(2, 4), (81013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_81013, by reduce_mod_char; decide⟩

private theorem prime_1308299 : Nat.Prime 1308299 := by
  refine primeOfLucasCertificate 1308299 2 [(2, 1), (654149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_654149, by reduce_mod_char; decide⟩

private theorem prime_1310693 : Nat.Prime 1310693 := by
  refine primeOfLucasCertificate 1310693 2 [(2, 2), (327673, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_327673, by reduce_mod_char; decide⟩

private theorem prime_1314893 : Nat.Prime 1314893 := by
  refine primeOfLucasCertificate 1314893 2 [(2, 2), (271, 1), (1213, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩
  · exact ⟨prime_1213, by reduce_mod_char; decide⟩

private theorem prime_1323629 : Nat.Prime 1323629 := by
  refine primeOfLucasCertificate 1323629 2 [(2, 2), (330907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_330907, by reduce_mod_char; decide⟩

private theorem prime_1333751 : Nat.Prime 1333751 := by
  refine primeOfLucasCertificate 1333751 11 [(2, 1), (5, 4), (11, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_1346333 : Nat.Prime 1346333 := by
  refine primeOfLucasCertificate 1346333 3 [(2, 2), (13, 1), (17, 1), (1523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1523, by reduce_mod_char; decide⟩

private theorem prime_1360613 : Nat.Prime 1360613 := by
  refine primeOfLucasCertificate 1360613 3 [(2, 2), (11, 1), (17, 2), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_2584033 : Nat.Prime 2584033 := by
  refine primeOfLucasCertificate 2584033 10 [(2, 5), (3, 1), (11, 1), (2447, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_2447, by reduce_mod_char; decide⟩

private theorem prime_2584559 : Nat.Prime 2584559 := by
  refine primeOfLucasCertificate 2584559 23 [(2, 1), (41, 1), (43, 1), (733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_733, by reduce_mod_char; decide⟩

private theorem prime_2585081 : Nat.Prime 2585081 := by
  refine primeOfLucasCertificate 2585081 13 [(2, 3), (5, 1), (64627, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_64627, by reduce_mod_char; decide⟩

private theorem prime_2585603 : Nat.Prime 2585603 := by
  refine primeOfLucasCertificate 2585603 2 [(2, 1), (1292801, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1292801, by reduce_mod_char; decide⟩

private theorem prime_2586139 : Nat.Prime 2586139 := by
  refine primeOfLucasCertificate 2586139 3 [(2, 1), (3, 1), (337, 1), (1279, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩
  · exact ⟨prime_1279, by reduce_mod_char; decide⟩

private theorem prime_2586673 : Nat.Prime 2586673 := by
  refine primeOfLucasCertificate 2586673 5 [(2, 4), (3, 2), (11, 1), (23, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_2587187 : Nat.Prime 2587187 := by
  refine primeOfLucasCertificate 2587187 2 [(2, 1), (7, 1), (283, 1), (653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩
  · exact ⟨prime_653, by reduce_mod_char; decide⟩

private theorem prime_2587709 : Nat.Prime 2587709 := by
  refine primeOfLucasCertificate 2587709 2 [(2, 2), (646927, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_646927, by reduce_mod_char; decide⟩

private theorem prime_2588231 : Nat.Prime 2588231 := by
  refine primeOfLucasCertificate 2588231 7 [(2, 1), (5, 1), (61, 1), (4243, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_4243, by reduce_mod_char; decide⟩

private theorem prime_2588767 : Nat.Prime 2588767 := by
  refine primeOfLucasCertificate 2588767 3 [(2, 1), (3, 1), (163, 1), (2647, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩
  · exact ⟨prime_2647, by reduce_mod_char; decide⟩

private theorem prime_2589289 : Nat.Prime 2589289 := by
  refine primeOfLucasCertificate 2589289 7 [(2, 3), (3, 1), (13, 1), (43, 1), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_2589817 : Nat.Prime 2589817 := by
  refine primeOfLucasCertificate 2589817 5 [(2, 3), (3, 1), (29, 1), (61, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_2590349 : Nat.Prime 2590349 := by
  refine primeOfLucasCertificate 2590349 2 [(2, 2), (647587, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_647587, by reduce_mod_char; decide⟩

private theorem prime_2590883 : Nat.Prime 2590883 := by
  refine primeOfLucasCertificate 2590883 2 [(2, 1), (7, 1), (185063, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_185063, by reduce_mod_char; decide⟩

private theorem prime_2591419 : Nat.Prime 2591419 := by
  refine primeOfLucasCertificate 2591419 2 [(2, 1), (3, 1), (431903, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_431903, by reduce_mod_char; decide⟩

private theorem prime_2591921 : Nat.Prime 2591921 := by
  refine primeOfLucasCertificate 2591921 3 [(2, 4), (5, 1), (179, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_2592419 : Nat.Prime 2592419 := by
  refine primeOfLucasCertificate 2592419 2 [(2, 1), (1296209, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1296209, by reduce_mod_char; decide⟩

private theorem prime_2592929 : Nat.Prime 2592929 := by
  refine primeOfLucasCertificate 2592929 3 [(2, 5), (13, 1), (23, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_2593453 : Nat.Prime 2593453 := by
  refine primeOfLucasCertificate 2593453 5 [(2, 2), (3, 1), (17, 1), (12713, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_12713, by reduce_mod_char; decide⟩

private theorem prime_2593961 : Nat.Prime 2593961 := by
  refine primeOfLucasCertificate 2593961 3 [(2, 3), (5, 1), (64849, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_64849, by reduce_mod_char; decide⟩

private theorem prime_2594479 : Nat.Prime 2594479 := by
  refine primeOfLucasCertificate 2594479 15 [(2, 1), (3, 1), (432413, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_432413, by reduce_mod_char; decide⟩

private theorem prime_2594989 : Nat.Prime 2594989 := by
  refine primeOfLucasCertificate 2594989 6 [(2, 2), (3, 2), (11, 1), (6553, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_6553, by reduce_mod_char; decide⟩

private theorem prime_2595521 : Nat.Prime 2595521 := by
  refine primeOfLucasCertificate 2595521 3 [(2, 6), (5, 1), (8111, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_8111, by reduce_mod_char; decide⟩

private theorem prime_2596057 : Nat.Prime 2596057 := by
  refine primeOfLucasCertificate 2596057 10 [(2, 3), (3, 1), (23, 1), (4703, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_4703, by reduce_mod_char; decide⟩

private theorem prime_2596589 : Nat.Prime 2596589 := by
  refine primeOfLucasCertificate 2596589 2 [(2, 2), (649147, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_649147, by reduce_mod_char; decide⟩

private theorem prime_2597117 : Nat.Prime 2597117 := by
  refine primeOfLucasCertificate 2597117 2 [(2, 2), (649279, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_649279, by reduce_mod_char; decide⟩

private theorem prime_2597641 : Nat.Prime 2597641 := by
  refine primeOfLucasCertificate 2597641 11 [(2, 3), (3, 1), (5, 1), (21647, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_21647, by reduce_mod_char; decide⟩

private theorem prime_2598179 : Nat.Prime 2598179 := by
  refine primeOfLucasCertificate 2598179 2 [(2, 1), (11, 1), (17, 1), (6947, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_6947, by reduce_mod_char; decide⟩

private theorem prime_2598707 : Nat.Prime 2598707 := by
  refine primeOfLucasCertificate 2598707 2 [(2, 1), (11, 1), (19, 1), (6217, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_6217, by reduce_mod_char; decide⟩

private theorem prime_2599243 : Nat.Prime 2599243 := by
  refine primeOfLucasCertificate 2599243 2 [(2, 1), (3, 1), (433207, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_433207, by reduce_mod_char; decide⟩

private theorem prime_2599777 : Nat.Prime 2599777 := by
  refine primeOfLucasCertificate 2599777 5 [(2, 5), (3, 4), (17, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_2600309 : Nat.Prime 2600309 := by
  refine primeOfLucasCertificate 2600309 2 [(2, 2), (61, 1), (10657, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_10657, by reduce_mod_char; decide⟩

private theorem prime_2600837 : Nat.Prime 2600837 := by
  refine primeOfLucasCertificate 2600837 2 [(2, 2), (7, 1), (29, 1), (3203, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_3203, by reduce_mod_char; decide⟩

private theorem prime_2601367 : Nat.Prime 2601367 := by
  refine primeOfLucasCertificate 2601367 3 [(2, 1), (3, 1), (19, 2), (1201, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_1201, by reduce_mod_char; decide⟩

private theorem prime_2601899 : Nat.Prime 2601899 := by
  refine primeOfLucasCertificate 2601899 2 [(2, 1), (13, 1), (19, 1), (23, 1), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_2602429 : Nat.Prime 2602429 := by
  refine primeOfLucasCertificate 2602429 2 [(2, 2), (3, 1), (17, 1), (12757, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_12757, by reduce_mod_char; decide⟩

private theorem prime_2602939 : Nat.Prime 2602939 := by
  refine primeOfLucasCertificate 2602939 3 [(2, 1), (3, 1), (13, 2), (17, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_2603467 : Nat.Prime 2603467 := by
  refine primeOfLucasCertificate 2603467 3 [(2, 1), (3, 2), (53, 1), (2729, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_2729, by reduce_mod_char; decide⟩

private theorem prime_2603981 : Nat.Prime 2603981 := by
  refine primeOfLucasCertificate 2603981 2 [(2, 2), (5, 1), (130199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_130199, by reduce_mod_char; decide⟩

private theorem prime_2604509 : Nat.Prime 2604509 := by
  refine primeOfLucasCertificate 2604509 2 [(2, 2), (651127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_651127, by reduce_mod_char; decide⟩

private theorem prime_2605039 : Nat.Prime 2605039 := by
  refine primeOfLucasCertificate 2605039 3 [(2, 1), (3, 1), (83, 1), (5231, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_5231, by reduce_mod_char; decide⟩

private theorem prime_2605543 : Nat.Prime 2605543 := by
  refine primeOfLucasCertificate 2605543 5 [(2, 1), (3, 1), (43, 1), (10099, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_10099, by reduce_mod_char; decide⟩

private theorem prime_2606069 : Nat.Prime 2606069 := by
  refine primeOfLucasCertificate 2606069 2 [(2, 2), (651517, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_651517, by reduce_mod_char; decide⟩

private theorem prime_2606603 : Nat.Prime 2606603 := by
  refine primeOfLucasCertificate 2606603 2 [(2, 1), (1019, 1), (1279, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1019, by reduce_mod_char; decide⟩
  · exact ⟨prime_1279, by reduce_mod_char; decide⟩

private theorem prime_2607139 : Nat.Prime 2607139 := by
  refine primeOfLucasCertificate 2607139 3 [(2, 1), (3, 2), (241, 1), (601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩

private theorem prime_2607677 : Nat.Prime 2607677 := by
  refine primeOfLucasCertificate 2607677 2 [(2, 2), (479, 1), (1361, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_479, by reduce_mod_char; decide⟩
  · exact ⟨prime_1361, by reduce_mod_char; decide⟩

private theorem prime_2608211 : Nat.Prime 2608211 := by
  refine primeOfLucasCertificate 2608211 2 [(2, 1), (5, 1), (11, 1), (131, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_2608741 : Nat.Prime 2608741 := by
  refine primeOfLucasCertificate 2608741 6 [(2, 2), (3, 3), (5, 1), (4831, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_4831, by reduce_mod_char; decide⟩

private theorem prime_2609267 : Nat.Prime 2609267 := by
  refine primeOfLucasCertificate 2609267 2 [(2, 1), (11, 1), (118603, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_118603, by reduce_mod_char; decide⟩

private theorem prime_2609791 : Nat.Prime 2609791 := by
  refine primeOfLucasCertificate 2609791 3 [(2, 1), (3, 1), (5, 1), (86993, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_86993, by reduce_mod_char; decide⟩

private theorem prime_2610317 : Nat.Prime 2610317 := by
  refine primeOfLucasCertificate 2610317 2 [(2, 2), (17, 1), (23, 1), (1669, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_1669, by reduce_mod_char; decide⟩

private theorem prime_2610827 : Nat.Prime 2610827 := by
  refine primeOfLucasCertificate 2610827 2 [(2, 1), (17, 2), (4517, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_4517, by reduce_mod_char; decide⟩

private theorem prime_2611361 : Nat.Prime 2611361 := by
  refine primeOfLucasCertificate 2611361 6 [(2, 5), (5, 1), (19, 1), (859, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_859, by reduce_mod_char; decide⟩

private theorem prime_2611879 : Nat.Prime 2611879 := by
  refine primeOfLucasCertificate 2611879 3 [(2, 1), (3, 1), (131, 1), (3323, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_3323, by reduce_mod_char; decide⟩

private theorem prime_2612413 : Nat.Prime 2612413 := by
  refine primeOfLucasCertificate 2612413 2 [(2, 2), (3, 4), (11, 1), (733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_733, by reduce_mod_char; decide⟩

private theorem prime_2612947 : Nat.Prime 2612947 := by
  refine primeOfLucasCertificate 2612947 2 [(2, 1), (3, 1), (7, 1), (62213, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_62213, by reduce_mod_char; decide⟩

private theorem prime_2613449 : Nat.Prime 2613449 := by
  refine primeOfLucasCertificate 2613449 3 [(2, 3), (326681, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_326681, by reduce_mod_char; decide⟩

private theorem prime_2613983 : Nat.Prime 2613983 := by
  refine primeOfLucasCertificate 2613983 5 [(2, 1), (7, 1), (19, 1), (31, 1), (317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩

private theorem prime_2614519 : Nat.Prime 2614519 := by
  refine primeOfLucasCertificate 2614519 3 [(2, 1), (3, 4), (16139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_16139, by reduce_mod_char; decide⟩

private theorem prime_2615051 : Nat.Prime 2615051 := by
  refine primeOfLucasCertificate 2615051 6 [(2, 1), (5, 2), (52301, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_52301, by reduce_mod_char; decide⟩

private theorem prime_2615581 : Nat.Prime 2615581 := by
  refine primeOfLucasCertificate 2615581 2 [(2, 2), (3, 2), (5, 1), (11, 1), (1321, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1321, by reduce_mod_char; decide⟩

private theorem prime_2616071 : Nat.Prime 2616071 := by
  refine primeOfLucasCertificate 2616071 47 [(2, 1), (5, 1), (131, 1), (1997, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_1997, by reduce_mod_char; decide⟩

private theorem prime_2616599 : Nat.Prime 2616599 := by
  refine primeOfLucasCertificate 2616599 13 [(2, 1), (1308299, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1308299, by reduce_mod_char; decide⟩

private theorem prime_2617129 : Nat.Prime 2617129 := by
  refine primeOfLucasCertificate 2617129 19 [(2, 3), (3, 2), (163, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_2617651 : Nat.Prime 2617651 := by
  refine primeOfLucasCertificate 2617651 2 [(2, 1), (3, 3), (5, 2), (7, 1), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_2618191 : Nat.Prime 2618191 := by
  refine primeOfLucasCertificate 2618191 3 [(2, 1), (3, 3), (5, 1), (9697, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_9697, by reduce_mod_char; decide⟩

private theorem prime_2618717 : Nat.Prime 2618717 := by
  refine primeOfLucasCertificate 2618717 2 [(2, 2), (654679, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_654679, by reduce_mod_char; decide⟩

private theorem prime_2619257 : Nat.Prime 2619257 := by
  refine primeOfLucasCertificate 2619257 3 [(2, 3), (327407, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_327407, by reduce_mod_char; decide⟩

private theorem prime_2619787 : Nat.Prime 2619787 := by
  refine primeOfLucasCertificate 2619787 5 [(2, 1), (3, 1), (13, 1), (33587, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_33587, by reduce_mod_char; decide⟩

private theorem prime_2620313 : Nat.Prime 2620313 := by
  refine primeOfLucasCertificate 2620313 3 [(2, 3), (17, 1), (19267, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19267, by reduce_mod_char; decide⟩

private theorem prime_2620847 : Nat.Prime 2620847 := by
  refine primeOfLucasCertificate 2620847 5 [(2, 1), (29, 1), (73, 1), (619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_619, by reduce_mod_char; decide⟩

private theorem prime_2621387 : Nat.Prime 2621387 := by
  refine primeOfLucasCertificate 2621387 2 [(2, 1), (1310693, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1310693, by reduce_mod_char; decide⟩

private theorem prime_2621923 : Nat.Prime 2621923 := by
  refine primeOfLucasCertificate 2621923 5 [(2, 1), (3, 1), (379, 1), (1153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_379, by reduce_mod_char; decide⟩
  · exact ⟨prime_1153, by reduce_mod_char; decide⟩

private theorem prime_2622461 : Nat.Prime 2622461 := by
  refine primeOfLucasCertificate 2622461 2 [(2, 2), (5, 1), (23, 1), (5701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_5701, by reduce_mod_char; decide⟩

private theorem prime_2622959 : Nat.Prime 2622959 := by
  refine primeOfLucasCertificate 2622959 11 [(2, 1), (13, 1), (79, 1), (1277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_1277, by reduce_mod_char; decide⟩

private theorem prime_2623487 : Nat.Prime 2623487 := by
  refine primeOfLucasCertificate 2623487 5 [(2, 1), (139, 1), (9437, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩
  · exact ⟨prime_9437, by reduce_mod_char; decide⟩

private theorem prime_2624023 : Nat.Prime 2624023 := by
  refine primeOfLucasCertificate 2624023 3 [(2, 1), (3, 3), (48593, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_48593, by reduce_mod_char; decide⟩

private theorem prime_2624563 : Nat.Prime 2624563 := by
  refine primeOfLucasCertificate 2624563 2 [(2, 1), (3, 4), (17, 1), (953, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_953, by reduce_mod_char; decide⟩

private theorem prime_2625079 : Nat.Prime 2625079 := by
  refine primeOfLucasCertificate 2625079 3 [(2, 1), (3, 1), (19, 1), (23027, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_23027, by reduce_mod_char; decide⟩

private theorem prime_2625619 : Nat.Prime 2625619 := by
  refine primeOfLucasCertificate 2625619 2 [(2, 1), (3, 1), (59, 1), (7417, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_7417, by reduce_mod_char; decide⟩

private theorem prime_2626121 : Nat.Prime 2626121 := by
  refine primeOfLucasCertificate 2626121 6 [(2, 3), (5, 1), (7, 1), (83, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_2626649 : Nat.Prime 2626649 := by
  refine primeOfLucasCertificate 2626649 3 [(2, 3), (328331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_328331, by reduce_mod_char; decide⟩

private theorem prime_2627189 : Nat.Prime 2627189 := by
  refine primeOfLucasCertificate 2627189 2 [(2, 2), (31, 1), (21187, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_21187, by reduce_mod_char; decide⟩

private theorem prime_2627711 : Nat.Prime 2627711 := by
  refine primeOfLucasCertificate 2627711 7 [(2, 1), (5, 1), (71, 1), (3701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_3701, by reduce_mod_char; decide⟩

private theorem prime_2628229 : Nat.Prime 2628229 := by
  refine primeOfLucasCertificate 2628229 2 [(2, 2), (3, 1), (219019, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_219019, by reduce_mod_char; decide⟩

private theorem prime_2628749 : Nat.Prime 2628749 := by
  refine primeOfLucasCertificate 2628749 2 [(2, 2), (657187, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_657187, by reduce_mod_char; decide⟩

private theorem prime_2629267 : Nat.Prime 2629267 := by
  refine primeOfLucasCertificate 2629267 2 [(2, 1), (3, 1), (438211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_438211, by reduce_mod_char; decide⟩

private theorem prime_2629787 : Nat.Prime 2629787 := by
  refine primeOfLucasCertificate 2629787 2 [(2, 1), (1314893, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1314893, by reduce_mod_char; decide⟩

private theorem prime_2630323 : Nat.Prime 2630323 := by
  refine primeOfLucasCertificate 2630323 3 [(2, 1), (3, 2), (19, 1), (7691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_7691, by reduce_mod_char; decide⟩

private theorem prime_2630863 : Nat.Prime 2630863 := by
  refine primeOfLucasCertificate 2630863 6 [(2, 1), (3, 2), (13, 1), (11243, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_11243, by reduce_mod_char; decide⟩

private theorem prime_2631401 : Nat.Prime 2631401 := by
  refine primeOfLucasCertificate 2631401 6 [(2, 3), (5, 2), (59, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_2631929 : Nat.Prime 2631929 := by
  refine primeOfLucasCertificate 2631929 3 [(2, 3), (13, 1), (25307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_25307, by reduce_mod_char; decide⟩

private theorem prime_2632463 : Nat.Prime 2632463 := by
  refine primeOfLucasCertificate 2632463 5 [(2, 1), (7, 1), (59, 1), (3187, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_3187, by reduce_mod_char; decide⟩

private theorem prime_2632999 : Nat.Prime 2632999 := by
  refine primeOfLucasCertificate 2632999 3 [(2, 1), (3, 1), (438833, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_438833, by reduce_mod_char; decide⟩

private theorem prime_2633539 : Nat.Prime 2633539 := by
  refine primeOfLucasCertificate 2633539 2 [(2, 1), (3, 1), (17, 1), (25819, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_25819, by reduce_mod_char; decide⟩

private theorem prime_2634013 : Nat.Prime 2634013 := by
  refine primeOfLucasCertificate 2634013 5 [(2, 2), (3, 3), (29, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_2634551 : Nat.Prime 2634551 := by
  refine primeOfLucasCertificate 2634551 19 [(2, 1), (5, 2), (52691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_52691, by reduce_mod_char; decide⟩

private theorem prime_2635079 : Nat.Prime 2635079 := by
  refine primeOfLucasCertificate 2635079 13 [(2, 1), (61, 1), (21599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_21599, by reduce_mod_char; decide⟩

private theorem prime_2635613 : Nat.Prime 2635613 := by
  refine primeOfLucasCertificate 2635613 2 [(2, 2), (7, 3), (17, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_2636149 : Nat.Prime 2636149 := by
  refine primeOfLucasCertificate 2636149 2 [(2, 2), (3, 1), (219679, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_219679, by reduce_mod_char; decide⟩

private theorem prime_2636677 : Nat.Prime 2636677 := by
  refine primeOfLucasCertificate 2636677 2 [(2, 2), (3, 2), (7, 1), (10463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_10463, by reduce_mod_char; decide⟩

private theorem prime_2637209 : Nat.Prime 2637209 := by
  refine primeOfLucasCertificate 2637209 3 [(2, 3), (7, 1), (47093, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47093, by reduce_mod_char; decide⟩

private theorem prime_2637743 : Nat.Prime 2637743 := by
  refine primeOfLucasCertificate 2637743 5 [(2, 1), (349, 1), (3779, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩
  · exact ⟨prime_3779, by reduce_mod_char; decide⟩

private theorem prime_2638271 : Nat.Prime 2638271 := by
  refine primeOfLucasCertificate 2638271 17 [(2, 1), (5, 1), (263827, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_263827, by reduce_mod_char; decide⟩

private theorem prime_2638793 : Nat.Prime 2638793 := by
  refine primeOfLucasCertificate 2638793 5 [(2, 3), (13, 1), (25373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_25373, by reduce_mod_char; decide⟩

private theorem prime_2639333 : Nat.Prime 2639333 := by
  refine primeOfLucasCertificate 2639333 2 [(2, 2), (47, 1), (101, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_2639873 : Nat.Prime 2639873 := by
  refine primeOfLucasCertificate 2639873 3 [(2, 11), (1289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1289, by reduce_mod_char; decide⟩

private theorem prime_2640409 : Nat.Prime 2640409 := by
  refine primeOfLucasCertificate 2640409 17 [(2, 3), (3, 1), (110017, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_110017, by reduce_mod_char; decide⟩

private theorem prime_2640947 : Nat.Prime 2640947 := by
  refine primeOfLucasCertificate 2640947 5 [(2, 1), (7, 1), (11, 2), (1559, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1559, by reduce_mod_char; decide⟩

private theorem prime_2641487 : Nat.Prime 2641487 := by
  refine primeOfLucasCertificate 2641487 5 [(2, 1), (887, 1), (1489, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_887, by reduce_mod_char; decide⟩
  · exact ⟨prime_1489, by reduce_mod_char; decide⟩

private theorem prime_2641993 : Nat.Prime 2641993 := by
  refine primeOfLucasCertificate 2641993 10 [(2, 3), (3, 1), (110083, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_110083, by reduce_mod_char; decide⟩

private theorem prime_2642513 : Nat.Prime 2642513 := by
  refine primeOfLucasCertificate 2642513 3 [(2, 4), (317, 1), (521, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩
  · exact ⟨prime_521, by reduce_mod_char; decide⟩

private theorem prime_2643037 : Nat.Prime 2643037 := by
  refine primeOfLucasCertificate 2643037 5 [(2, 2), (3, 1), (11, 1), (20023, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_20023, by reduce_mod_char; decide⟩

private theorem prime_2643569 : Nat.Prime 2643569 := by
  refine primeOfLucasCertificate 2643569 3 [(2, 4), (17, 1), (9719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_9719, by reduce_mod_char; decide⟩

private theorem prime_2644093 : Nat.Prime 2644093 := by
  refine primeOfLucasCertificate 2644093 2 [(2, 2), (3, 2), (11, 2), (607, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_607, by reduce_mod_char; decide⟩

private theorem prime_2644627 : Nat.Prime 2644627 := by
  refine primeOfLucasCertificate 2644627 3 [(2, 1), (3, 1), (29, 1), (15199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_15199, by reduce_mod_char; decide⟩

private theorem prime_2645141 : Nat.Prime 2645141 := by
  refine primeOfLucasCertificate 2645141 2 [(2, 2), (5, 1), (132257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_132257, by reduce_mod_char; decide⟩

private theorem prime_2645681 : Nat.Prime 2645681 := by
  refine primeOfLucasCertificate 2645681 3 [(2, 4), (5, 1), (33071, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_33071, by reduce_mod_char; decide⟩

private theorem prime_2646211 : Nat.Prime 2646211 := by
  refine primeOfLucasCertificate 2646211 2 [(2, 1), (3, 1), (5, 1), (7, 1), (12601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_12601, by reduce_mod_char; decide⟩

private theorem prime_2646733 : Nat.Prime 2646733 := by
  refine primeOfLucasCertificate 2646733 2 [(2, 2), (3, 1), (11, 1), (20051, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_20051, by reduce_mod_char; decide⟩

private theorem prime_2647259 : Nat.Prime 2647259 := by
  refine primeOfLucasCertificate 2647259 2 [(2, 1), (1323629, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1323629, by reduce_mod_char; decide⟩

private theorem prime_2647793 : Nat.Prime 2647793 := by
  refine primeOfLucasCertificate 2647793 3 [(2, 4), (7, 1), (47, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_2648323 : Nat.Prime 2648323 := by
  refine primeOfLucasCertificate 2648323 2 [(2, 1), (3, 3), (49043, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_49043, by reduce_mod_char; decide⟩

private theorem prime_2648861 : Nat.Prime 2648861 := by
  refine primeOfLucasCertificate 2648861 2 [(2, 2), (5, 1), (29, 1), (4567, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_4567, by reduce_mod_char; decide⟩

private theorem prime_2649403 : Nat.Prime 2649403 := by
  refine primeOfLucasCertificate 2649403 2 [(2, 1), (3, 3), (7, 1), (43, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_2649931 : Nat.Prime 2649931 := by
  refine primeOfLucasCertificate 2649931 3 [(2, 1), (3, 1), (5, 1), (19, 1), (4649, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_4649, by reduce_mod_char; decide⟩

private theorem prime_2650463 : Nat.Prime 2650463 := by
  refine primeOfLucasCertificate 2650463 5 [(2, 1), (19, 2), (3671, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_3671, by reduce_mod_char; decide⟩

private theorem prime_2650987 : Nat.Prime 2650987 := by
  refine primeOfLucasCertificate 2650987 2 [(2, 1), (3, 2), (13, 1), (11329, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_11329, by reduce_mod_char; decide⟩

private theorem prime_2651513 : Nat.Prime 2651513 := by
  refine primeOfLucasCertificate 2651513 3 [(2, 3), (431, 1), (769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩
  · exact ⟨prime_769, by reduce_mod_char; decide⟩

private theorem prime_2652047 : Nat.Prime 2652047 := by
  refine primeOfLucasCertificate 2652047 5 [(2, 1), (137, 1), (9679, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_9679, by reduce_mod_char; decide⟩

private theorem prime_2652569 : Nat.Prime 2652569 := by
  refine primeOfLucasCertificate 2652569 3 [(2, 3), (251, 1), (1321, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩
  · exact ⟨prime_1321, by reduce_mod_char; decide⟩

private theorem prime_2653111 : Nat.Prime 2653111 := by
  refine primeOfLucasCertificate 2653111 3 [(2, 1), (3, 2), (5, 1), (41, 1), (719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_719, by reduce_mod_char; decide⟩

private theorem prime_2653633 : Nat.Prime 2653633 := by
  refine primeOfLucasCertificate 2653633 5 [(2, 6), (3, 2), (17, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_2654161 : Nat.Prime 2654161 := by
  refine primeOfLucasCertificate 2654161 7 [(2, 4), (3, 1), (5, 1), (11059, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11059, by reduce_mod_char; decide⟩

private theorem prime_2654693 : Nat.Prime 2654693 := by
  refine primeOfLucasCertificate 2654693 2 [(2, 2), (89, 1), (7457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_7457, by reduce_mod_char; decide⟩

private theorem prime_2655221 : Nat.Prime 2655221 := by
  refine primeOfLucasCertificate 2655221 2 [(2, 2), (5, 1), (132761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_132761, by reduce_mod_char; decide⟩

private theorem prime_2655761 : Nat.Prime 2655761 := by
  refine primeOfLucasCertificate 2655761 3 [(2, 4), (5, 1), (89, 1), (373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_373, by reduce_mod_char; decide⟩

private theorem prime_2656289 : Nat.Prime 2656289 := by
  refine primeOfLucasCertificate 2656289 3 [(2, 5), (83009, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83009, by reduce_mod_char; decide⟩

private theorem prime_2656831 : Nat.Prime 2656831 := by
  refine primeOfLucasCertificate 2656831 3 [(2, 1), (3, 1), (5, 1), (11, 1), (83, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_2657371 : Nat.Prime 2657371 := by
  refine primeOfLucasCertificate 2657371 13 [(2, 1), (3, 1), (5, 1), (283, 1), (313, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩
  · exact ⟨prime_313, by reduce_mod_char; decide⟩

private theorem prime_2657911 : Nat.Prime 2657911 := by
  refine primeOfLucasCertificate 2657911 6 [(2, 1), (3, 1), (5, 1), (19, 1), (4663, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_4663, by reduce_mod_char; decide⟩

private theorem prime_2658451 : Nat.Prime 2658451 := by
  refine primeOfLucasCertificate 2658451 2 [(2, 1), (3, 1), (5, 2), (37, 1), (479, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_479, by reduce_mod_char; decide⟩

private theorem prime_2658989 : Nat.Prime 2658989 := by
  refine primeOfLucasCertificate 2658989 2 [(2, 2), (83, 1), (8009, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_8009, by reduce_mod_char; decide⟩

private theorem prime_2659519 : Nat.Prime 2659519 := by
  refine primeOfLucasCertificate 2659519 3 [(2, 1), (3, 2), (71, 1), (2081, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_2081, by reduce_mod_char; decide⟩

private theorem prime_2660029 : Nat.Prime 2660029 := by
  refine primeOfLucasCertificate 2660029 2 [(2, 2), (3, 1), (7, 1), (31667, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31667, by reduce_mod_char; decide⟩

private theorem prime_2660573 : Nat.Prime 2660573 := by
  refine primeOfLucasCertificate 2660573 2 [(2, 2), (41, 1), (16223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_16223, by reduce_mod_char; decide⟩

private theorem prime_2661107 : Nat.Prime 2661107 := by
  refine primeOfLucasCertificate 2661107 2 [(2, 1), (7, 1), (67, 1), (2837, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_2837, by reduce_mod_char; decide⟩

private theorem prime_2661647 : Nat.Prime 2661647 := by
  refine primeOfLucasCertificate 2661647 5 [(2, 1), (13, 1), (167, 1), (613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩
  · exact ⟨prime_613, by reduce_mod_char; decide⟩

private theorem prime_2662159 : Nat.Prime 2662159 := by
  refine primeOfLucasCertificate 2662159 3 [(2, 1), (3, 1), (23, 1), (101, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_2662697 : Nat.Prime 2662697 := by
  refine primeOfLucasCertificate 2662697 3 [(2, 3), (332837, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_332837, by reduce_mod_char; decide⟩

private theorem prime_2663231 : Nat.Prime 2663231 := by
  refine primeOfLucasCertificate 2663231 7 [(2, 1), (5, 1), (19, 1), (107, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_2663761 : Nat.Prime 2663761 := by
  refine primeOfLucasCertificate 2663761 17 [(2, 4), (3, 1), (5, 1), (11, 1), (1009, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1009, by reduce_mod_char; decide⟩

private theorem prime_2664293 : Nat.Prime 2664293 := by
  refine primeOfLucasCertificate 2664293 2 [(2, 2), (666073, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_666073, by reduce_mod_char; decide⟩

private theorem prime_2664829 : Nat.Prime 2664829 := by
  refine primeOfLucasCertificate 2664829 2 [(2, 2), (3, 2), (79, 1), (937, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_937, by reduce_mod_char; decide⟩

private theorem prime_2665373 : Nat.Prime 2665373 := by
  refine primeOfLucasCertificate 2665373 2 [(2, 2), (89, 1), (7487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_7487, by reduce_mod_char; decide⟩

private theorem prime_2665913 : Nat.Prime 2665913 := by
  refine primeOfLucasCertificate 2665913 3 [(2, 3), (29, 1), (11491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_11491, by reduce_mod_char; decide⟩

private theorem prime_2666453 : Nat.Prime 2666453 := by
  refine primeOfLucasCertificate 2666453 2 [(2, 2), (233, 1), (2861, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩
  · exact ⟨prime_2861, by reduce_mod_char; decide⟩

private theorem prime_2666987 : Nat.Prime 2666987 := by
  refine primeOfLucasCertificate 2666987 5 [(2, 1), (7, 1), (197, 1), (967, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩
  · exact ⟨prime_967, by reduce_mod_char; decide⟩

private theorem prime_2667503 : Nat.Prime 2667503 := by
  refine primeOfLucasCertificate 2667503 5 [(2, 1), (1333751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1333751, by reduce_mod_char; decide⟩

private theorem prime_2668027 : Nat.Prime 2668027 := by
  refine primeOfLucasCertificate 2668027 2 [(2, 1), (3, 1), (444671, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_444671, by reduce_mod_char; decide⟩

private theorem prime_2668571 : Nat.Prime 2668571 := by
  refine primeOfLucasCertificate 2668571 2 [(2, 1), (5, 1), (59, 1), (4523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_4523, by reduce_mod_char; decide⟩

private theorem prime_2669111 : Nat.Prime 2669111 := by
  refine primeOfLucasCertificate 2669111 7 [(2, 1), (5, 1), (89, 1), (2999, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_2999, by reduce_mod_char; decide⟩

private theorem prime_2669603 : Nat.Prime 2669603 := by
  refine primeOfLucasCertificate 2669603 2 [(2, 1), (13, 1), (102677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_102677, by reduce_mod_char; decide⟩

private theorem prime_2670131 : Nat.Prime 2670131 := by
  refine primeOfLucasCertificate 2670131 2 [(2, 1), (5, 1), (137, 1), (1949, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_1949, by reduce_mod_char; decide⟩

private theorem prime_2670673 : Nat.Prime 2670673 := by
  refine primeOfLucasCertificate 2670673 5 [(2, 4), (3, 1), (55639, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_55639, by reduce_mod_char; decide⟩

private theorem prime_2671211 : Nat.Prime 2671211 := by
  refine primeOfLucasCertificate 2671211 7 [(2, 1), (5, 1), (17, 1), (19, 1), (827, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_827, by reduce_mod_char; decide⟩

private theorem prime_2671751 : Nat.Prime 2671751 := by
  refine primeOfLucasCertificate 2671751 11 [(2, 1), (5, 3), (10687, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_10687, by reduce_mod_char; decide⟩

private theorem prime_2672273 : Nat.Prime 2672273 := by
  refine primeOfLucasCertificate 2672273 3 [(2, 4), (167017, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_167017, by reduce_mod_char; decide⟩

private theorem prime_2672797 : Nat.Prime 2672797 := by
  refine primeOfLucasCertificate 2672797 5 [(2, 2), (3, 1), (7, 1), (47, 1), (677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_677, by reduce_mod_char; decide⟩

private theorem prime_2673331 : Nat.Prime 2673331 := by
  refine primeOfLucasCertificate 2673331 10 [(2, 1), (3, 1), (5, 1), (11, 1), (8101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_8101, by reduce_mod_char; decide⟩

private theorem prime_2673871 : Nat.Prime 2673871 := by
  refine primeOfLucasCertificate 2673871 6 [(2, 1), (3, 1), (5, 1), (19, 1), (4691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_4691, by reduce_mod_char; decide⟩

private theorem prime_2674403 : Nat.Prime 2674403 := by
  refine primeOfLucasCertificate 2674403 2 [(2, 1), (19, 1), (70379, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_70379, by reduce_mod_char; decide⟩

private theorem prime_2674943 : Nat.Prime 2674943 := by
  refine primeOfLucasCertificate 2674943 5 [(2, 1), (59, 1), (22669, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_22669, by reduce_mod_char; decide⟩

private theorem prime_2675483 : Nat.Prime 2675483 := by
  refine primeOfLucasCertificate 2675483 2 [(2, 1), (29, 1), (163, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_2676001 : Nat.Prime 2676001 := by
  refine primeOfLucasCertificate 2676001 21 [(2, 5), (3, 1), (5, 3), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_2676547 : Nat.Prime 2676547 := by
  refine primeOfLucasCertificate 2676547 2 [(2, 1), (3, 2), (241, 1), (617, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩
  · exact ⟨prime_617, by reduce_mod_char; decide⟩

private theorem prime_2677093 : Nat.Prime 2677093 := by
  refine primeOfLucasCertificate 2677093 2 [(2, 2), (3, 1), (11, 1), (17, 1), (1193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1193, by reduce_mod_char; decide⟩

private theorem prime_2677639 : Nat.Prime 2677639 := by
  refine primeOfLucasCertificate 2677639 6 [(2, 1), (3, 1), (446273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_446273, by reduce_mod_char; decide⟩

private theorem prime_2678177 : Nat.Prime 2678177 := by
  refine primeOfLucasCertificate 2678177 3 [(2, 5), (127, 1), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

private theorem prime_2678719 : Nat.Prime 2678719 := by
  refine primeOfLucasCertificate 2678719 3 [(2, 1), (3, 1), (7, 1), (23, 1), (47, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_2679253 : Nat.Prime 2679253 := by
  refine primeOfLucasCertificate 2679253 5 [(2, 2), (3, 1), (29, 1), (7699, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_7699, by reduce_mod_char; decide⟩

private theorem prime_2679773 : Nat.Prime 2679773 := by
  refine primeOfLucasCertificate 2679773 2 [(2, 2), (669943, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_669943, by reduce_mod_char; decide⟩

private theorem prime_2680313 : Nat.Prime 2680313 := by
  refine primeOfLucasCertificate 2680313 3 [(2, 3), (79, 1), (4241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_4241, by reduce_mod_char; decide⟩

private theorem prime_2680837 : Nat.Prime 2680837 := by
  refine primeOfLucasCertificate 2680837 2 [(2, 2), (3, 1), (223403, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_223403, by reduce_mod_char; decide⟩

private theorem prime_2681381 : Nat.Prime 2681381 := by
  refine primeOfLucasCertificate 2681381 2 [(2, 2), (5, 1), (13, 1), (10313, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_10313, by reduce_mod_char; decide⟩

private theorem prime_2681927 : Nat.Prime 2681927 := by
  refine primeOfLucasCertificate 2681927 5 [(2, 1), (13, 1), (19, 1), (61, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_2682457 : Nat.Prime 2682457 := by
  refine primeOfLucasCertificate 2682457 10 [(2, 3), (3, 1), (7, 2), (2281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2281, by reduce_mod_char; decide⟩

private theorem prime_2683003 : Nat.Prime 2683003 := by
  refine primeOfLucasCertificate 2683003 2 [(2, 1), (3, 1), (7, 1), (127, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_2683543 : Nat.Prime 2683543 := by
  refine primeOfLucasCertificate 2683543 3 [(2, 1), (3, 1), (447257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_447257, by reduce_mod_char; decide⟩

private theorem prime_2684083 : Nat.Prime 2684083 := by
  refine primeOfLucasCertificate 2684083 2 [(2, 1), (3, 1), (269, 1), (1663, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩
  · exact ⟨prime_1663, by reduce_mod_char; decide⟩

private theorem prime_2684611 : Nat.Prime 2684611 := by
  refine primeOfLucasCertificate 2684611 2 [(2, 1), (3, 3), (5, 1), (61, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_2685121 : Nat.Prime 2685121 := by
  refine primeOfLucasCertificate 2685121 11 [(2, 6), (3, 1), (5, 1), (2797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2797, by reduce_mod_char; decide⟩

private theorem prime_2685667 : Nat.Prime 2685667 := by
  refine primeOfLucasCertificate 2685667 14 [(2, 1), (3, 1), (447611, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_447611, by reduce_mod_char; decide⟩

private theorem prime_2686213 : Nat.Prime 2686213 := by
  refine primeOfLucasCertificate 2686213 5 [(2, 2), (3, 2), (29, 1), (31, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_2686759 : Nat.Prime 2686759 := by
  refine primeOfLucasCertificate 2686759 3 [(2, 1), (3, 1), (447793, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_447793, by reduce_mod_char; decide⟩

private theorem prime_2687281 : Nat.Prime 2687281 := by
  refine primeOfLucasCertificate 2687281 17 [(2, 4), (3, 1), (5, 1), (11197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11197, by reduce_mod_char; decide⟩

private theorem prime_2687827 : Nat.Prime 2687827 := by
  refine primeOfLucasCertificate 2687827 2 [(2, 1), (3, 1), (23, 1), (19477, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_19477, by reduce_mod_char; decide⟩

private theorem prime_2688373 : Nat.Prime 2688373 := by
  refine primeOfLucasCertificate 2688373 2 [(2, 2), (3, 2), (53, 1), (1409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_1409, by reduce_mod_char; decide⟩

private theorem prime_2688913 : Nat.Prime 2688913 := by
  refine primeOfLucasCertificate 2688913 5 [(2, 4), (3, 2), (71, 1), (263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩

private theorem prime_2689457 : Nat.Prime 2689457 := by
  refine primeOfLucasCertificate 2689457 3 [(2, 4), (7, 1), (11, 1), (37, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_2690003 : Nat.Prime 2690003 := by
  refine primeOfLucasCertificate 2690003 2 [(2, 1), (7, 2), (27449, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_27449, by reduce_mod_char; decide⟩

private theorem prime_2690531 : Nat.Prime 2690531 := by
  refine primeOfLucasCertificate 2690531 7 [(2, 1), (5, 1), (113, 1), (2381, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_2381, by reduce_mod_char; decide⟩

private theorem prime_2691067 : Nat.Prime 2691067 := by
  refine primeOfLucasCertificate 2691067 2 [(2, 1), (3, 1), (7, 1), (17, 1), (3769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3769, by reduce_mod_char; decide⟩

private theorem prime_2691599 : Nat.Prime 2691599 := by
  refine primeOfLucasCertificate 2691599 11 [(2, 1), (7, 1), (13, 1), (23, 1), (643, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_643, by reduce_mod_char; decide⟩

private theorem prime_2692139 : Nat.Prime 2692139 := by
  refine primeOfLucasCertificate 2692139 2 [(2, 1), (97, 1), (13877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_13877, by reduce_mod_char; decide⟩

private theorem prime_2692667 : Nat.Prime 2692667 := by
  refine primeOfLucasCertificate 2692667 2 [(2, 1), (1346333, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1346333, by reduce_mod_char; decide⟩

private theorem prime_2693213 : Nat.Prime 2693213 := by
  refine primeOfLucasCertificate 2693213 2 [(2, 2), (19, 1), (35437, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_35437, by reduce_mod_char; decide⟩

private theorem prime_2693749 : Nat.Prime 2693749 := by
  refine primeOfLucasCertificate 2693749 2 [(2, 2), (3, 1), (37, 1), (6067, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_6067, by reduce_mod_char; decide⟩

private theorem prime_2694287 : Nat.Prime 2694287 := by
  refine primeOfLucasCertificate 2694287 10 [(2, 1), (7, 1), (223, 1), (863, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩
  · exact ⟨prime_863, by reduce_mod_char; decide⟩

private theorem prime_2694833 : Nat.Prime 2694833 := by
  refine primeOfLucasCertificate 2694833 3 [(2, 4), (7, 1), (24061, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_24061, by reduce_mod_char; decide⟩

private theorem prime_2695351 : Nat.Prime 2695351 := by
  refine primeOfLucasCertificate 2695351 3 [(2, 1), (3, 1), (5, 2), (7, 1), (17, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_2695883 : Nat.Prime 2695883 := by
  refine primeOfLucasCertificate 2695883 2 [(2, 1), (7, 2), (27509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_27509, by reduce_mod_char; decide⟩

private theorem prime_2696429 : Nat.Prime 2696429 := by
  refine primeOfLucasCertificate 2696429 2 [(2, 2), (7, 1), (23, 1), (53, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_2696977 : Nat.Prime 2696977 := by
  refine primeOfLucasCertificate 2696977 5 [(2, 4), (3, 4), (2081, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2081, by reduce_mod_char; decide⟩

private theorem prime_2697517 : Nat.Prime 2697517 := by
  refine primeOfLucasCertificate 2697517 2 [(2, 2), (3, 3), (24977, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_24977, by reduce_mod_char; decide⟩

private theorem prime_2698063 : Nat.Prime 2698063 := by
  refine primeOfLucasCertificate 2698063 3 [(2, 1), (3, 1), (449677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_449677, by reduce_mod_char; decide⟩

private theorem prime_2698609 : Nat.Prime 2698609 := by
  refine primeOfLucasCertificate 2698609 17 [(2, 4), (3, 1), (11, 1), (19, 1), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_2699149 : Nat.Prime 2699149 := by
  refine primeOfLucasCertificate 2699149 6 [(2, 2), (3, 1), (224929, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_224929, by reduce_mod_char; decide⟩

private theorem prime_2699689 : Nat.Prime 2699689 := by
  refine primeOfLucasCertificate 2699689 7 [(2, 3), (3, 1), (197, 1), (571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩
  · exact ⟨prime_571, by reduce_mod_char; decide⟩

private theorem prime_2700233 : Nat.Prime 2700233 := by
  refine primeOfLucasCertificate 2700233 3 [(2, 3), (337529, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_337529, by reduce_mod_char; decide⟩

private theorem prime_2700779 : Nat.Prime 2700779 := by
  refine primeOfLucasCertificate 2700779 2 [(2, 1), (37, 1), (36497, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_36497, by reduce_mod_char; decide⟩

private theorem prime_2701319 : Nat.Prime 2701319 := by
  refine primeOfLucasCertificate 2701319 11 [(2, 1), (83, 1), (16273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_16273, by reduce_mod_char; decide⟩

private theorem prime_2701849 : Nat.Prime 2701849 := by
  refine primeOfLucasCertificate 2701849 7 [(2, 3), (3, 1), (112577, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_112577, by reduce_mod_char; decide⟩

private theorem prime_2702393 : Nat.Prime 2702393 := by
  refine primeOfLucasCertificate 2702393 3 [(2, 3), (7, 1), (11, 1), (41, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_2702929 : Nat.Prime 2702929 := by
  refine primeOfLucasCertificate 2702929 13 [(2, 4), (3, 1), (56311, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_56311, by reduce_mod_char; decide⟩

private theorem prime_2703473 : Nat.Prime 2703473 := by
  refine primeOfLucasCertificate 2703473 3 [(2, 4), (19, 1), (8893, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_8893, by reduce_mod_char; decide⟩

private theorem prime_2704021 : Nat.Prime 2704021 := by
  refine primeOfLucasCertificate 2704021 2 [(2, 2), (3, 1), (5, 1), (11, 1), (17, 1), (241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩

private theorem prime_2704567 : Nat.Prime 2704567 := by
  refine primeOfLucasCertificate 2704567 3 [(2, 1), (3, 1), (450761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_450761, by reduce_mod_char; decide⟩

private theorem prime_2705113 : Nat.Prime 2705113 := by
  refine primeOfLucasCertificate 2705113 5 [(2, 3), (3, 2), (37571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37571, by reduce_mod_char; decide⟩

private theorem prime_2705641 : Nat.Prime 2705641 := by
  refine primeOfLucasCertificate 2705641 17 [(2, 3), (3, 1), (5, 1), (7, 1), (3221, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3221, by reduce_mod_char; decide⟩

private theorem prime_2706173 : Nat.Prime 2706173 := by
  refine primeOfLucasCertificate 2706173 2 [(2, 2), (7, 2), (13807, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13807, by reduce_mod_char; decide⟩

private theorem prime_2706719 : Nat.Prime 2706719 := by
  refine primeOfLucasCertificate 2706719 7 [(2, 1), (7, 1), (193337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_193337, by reduce_mod_char; decide⟩

private theorem prime_2707223 : Nat.Prime 2707223 := by
  refine primeOfLucasCertificate 2707223 5 [(2, 1), (7, 1), (193373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_193373, by reduce_mod_char; decide⟩

private theorem prime_2707769 : Nat.Prime 2707769 := by
  refine primeOfLucasCertificate 2707769 3 [(2, 3), (7, 1), (48353, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_48353, by reduce_mod_char; decide⟩

private theorem prime_2708311 : Nat.Prime 2708311 := by
  refine primeOfLucasCertificate 2708311 7 [(2, 1), (3, 1), (5, 1), (11, 1), (29, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_2708851 : Nat.Prime 2708851 := by
  refine primeOfLucasCertificate 2708851 2 [(2, 1), (3, 1), (5, 2), (18059, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_18059, by reduce_mod_char; decide⟩

private theorem prime_2709397 : Nat.Prime 2709397 := by
  refine primeOfLucasCertificate 2709397 2 [(2, 2), (3, 3), (25087, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_25087, by reduce_mod_char; decide⟩

private theorem prime_2709923 : Nat.Prime 2709923 := by
  refine primeOfLucasCertificate 2709923 2 [(2, 1), (397, 1), (3413, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_397, by reduce_mod_char; decide⟩
  · exact ⟨prime_3413, by reduce_mod_char; decide⟩

private theorem prime_2710457 : Nat.Prime 2710457 := by
  refine primeOfLucasCertificate 2710457 3 [(2, 3), (7, 1), (29, 1), (1669, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1669, by reduce_mod_char; decide⟩

private theorem prime_2710997 : Nat.Prime 2710997 := by
  refine primeOfLucasCertificate 2710997 2 [(2, 2), (19, 1), (35671, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_35671, by reduce_mod_char; decide⟩

private theorem prime_2711521 : Nat.Prime 2711521 := by
  refine primeOfLucasCertificate 2711521 19 [(2, 5), (3, 2), (5, 1), (7, 1), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_2712067 : Nat.Prime 2712067 := by
  refine primeOfLucasCertificate 2712067 3 [(2, 1), (3, 1), (7, 1), (31, 1), (2083, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_2083, by reduce_mod_char; decide⟩

private theorem prime_2712613 : Nat.Prime 2712613 := by
  refine primeOfLucasCertificate 2712613 2 [(2, 2), (3, 1), (7, 1), (43, 1), (751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_751, by reduce_mod_char; decide⟩

private theorem prime_2713157 : Nat.Prime 2713157 := by
  refine primeOfLucasCertificate 2713157 2 [(2, 2), (678289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_678289, by reduce_mod_char; decide⟩

private theorem prime_2713703 : Nat.Prime 2713703 := by
  refine primeOfLucasCertificate 2713703 5 [(2, 1), (73, 1), (18587, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_18587, by reduce_mod_char; decide⟩

private theorem prime_2714249 : Nat.Prime 2714249 := by
  refine primeOfLucasCertificate 2714249 3 [(2, 3), (491, 1), (691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩
  · exact ⟨prime_691, by reduce_mod_char; decide⟩

private theorem prime_2714791 : Nat.Prime 2714791 := by
  refine primeOfLucasCertificate 2714791 3 [(2, 1), (3, 1), (5, 1), (13, 1), (6961, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_6961, by reduce_mod_char; decide⟩

private theorem prime_2715337 : Nat.Prime 2715337 := by
  refine primeOfLucasCertificate 2715337 5 [(2, 3), (3, 3), (13, 1), (967, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_967, by reduce_mod_char; decide⟩

private theorem prime_2715859 : Nat.Prime 2715859 := by
  refine primeOfLucasCertificate 2715859 2 [(2, 1), (3, 2), (150881, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_150881, by reduce_mod_char; decide⟩

private theorem prime_2716397 : Nat.Prime 2716397 := by
  refine primeOfLucasCertificate 2716397 2 [(2, 2), (17, 1), (43, 1), (929, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_929, by reduce_mod_char; decide⟩

private theorem prime_2716927 : Nat.Prime 2716927 := by
  refine primeOfLucasCertificate 2716927 6 [(2, 1), (3, 1), (452821, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_452821, by reduce_mod_char; decide⟩

private theorem prime_2717461 : Nat.Prime 2717461 := by
  refine primeOfLucasCertificate 2717461 10 [(2, 2), (3, 2), (5, 1), (31, 1), (487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_487, by reduce_mod_char; decide⟩

private theorem prime_2717993 : Nat.Prime 2717993 := by
  refine primeOfLucasCertificate 2717993 3 [(2, 3), (339749, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_339749, by reduce_mod_char; decide⟩

private theorem prime_2718533 : Nat.Prime 2718533 := by
  refine primeOfLucasCertificate 2718533 2 [(2, 2), (679633, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_679633, by reduce_mod_char; decide⟩

private theorem prime_2719081 : Nat.Prime 2719081 := by
  refine primeOfLucasCertificate 2719081 22 [(2, 3), (3, 2), (5, 1), (7, 1), (13, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_2719631 : Nat.Prime 2719631 := by
  refine primeOfLucasCertificate 2719631 19 [(2, 1), (5, 1), (31, 2), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_2720149 : Nat.Prime 2720149 := by
  refine primeOfLucasCertificate 2720149 6 [(2, 2), (3, 1), (419, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_2720687 : Nat.Prime 2720687 := by
  refine primeOfLucasCertificate 2720687 5 [(2, 1), (19, 1), (71597, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_71597, by reduce_mod_char; decide⟩

private theorem prime_2721227 : Nat.Prime 2721227 := by
  refine primeOfLucasCertificate 2721227 2 [(2, 1), (1360613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1360613, by reduce_mod_char; decide⟩

private theorem prime_2721773 : Nat.Prime 2721773 := by
  refine primeOfLucasCertificate 2721773 2 [(2, 2), (680443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_680443, by reduce_mod_char; decide⟩

private theorem prime_2722309 : Nat.Prime 2722309 := by
  refine primeOfLucasCertificate 2722309 2 [(2, 2), (3, 1), (61, 1), (3719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_3719, by reduce_mod_char; decide⟩

private theorem prime_2722843 : Nat.Prime 2722843 := by
  refine primeOfLucasCertificate 2722843 2 [(2, 1), (3, 3), (50423, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_50423, by reduce_mod_char; decide⟩

private theorem prime_2723393 : Nat.Prime 2723393 := by
  refine primeOfLucasCertificate 2723393 5 [(2, 6), (7, 1), (6079, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_6079, by reduce_mod_char; decide⟩

private theorem prime_2723933 : Nat.Prime 2723933 := by
  refine primeOfLucasCertificate 2723933 2 [(2, 2), (47, 1), (14489, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_14489, by reduce_mod_char; decide⟩

private theorem prime_2724481 : Nat.Prime 2724481 := by
  refine primeOfLucasCertificate 2724481 13 [(2, 7), (3, 2), (5, 1), (11, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_2725027 : Nat.Prime 2725027 := by
  refine primeOfLucasCertificate 2725027 2 [(2, 1), (3, 1), (79, 1), (5749, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_5749, by reduce_mod_char; decide⟩

private theorem prime_2725571 : Nat.Prime 2725571 := by
  refine primeOfLucasCertificate 2725571 2 [(2, 1), (5, 1), (191, 1), (1427, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩
  · exact ⟨prime_1427, by reduce_mod_char; decide⟩

private theorem prime_2726107 : Nat.Prime 2726107 := by
  refine primeOfLucasCertificate 2726107 5 [(2, 1), (3, 1), (454351, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_454351, by reduce_mod_char; decide⟩

private theorem prime_2726657 : Nat.Prime 2726657 := by
  refine primeOfLucasCertificate 2726657 3 [(2, 8), (10651, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_10651, by reduce_mod_char; decide⟩

private theorem prime_2727199 : Nat.Prime 2727199 := by
  refine primeOfLucasCertificate 2727199 6 [(2, 1), (3, 2), (127, 1), (1193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_1193, by reduce_mod_char; decide⟩

private theorem prime_2727733 : Nat.Prime 2727733 := by
  refine primeOfLucasCertificate 2727733 6 [(2, 2), (3, 1), (7, 2), (4639, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_4639, by reduce_mod_char; decide⟩

private theorem prime_2728277 : Nat.Prime 2728277 := by
  refine primeOfLucasCertificate 2728277 2 [(2, 2), (682069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_682069, by reduce_mod_char; decide⟩

private theorem prime_2728819 : Nat.Prime 2728819 := by
  refine primeOfLucasCertificate 2728819 7 [(2, 1), (3, 2), (19, 1), (79, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_2729359 : Nat.Prime 2729359 := by
  refine primeOfLucasCertificate 2729359 6 [(2, 1), (3, 2), (151631, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_151631, by reduce_mod_char; decide⟩

private theorem prime_2729887 : Nat.Prime 2729887 := by
  refine primeOfLucasCertificate 2729887 3 [(2, 1), (3, 1), (29, 2), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_2730397 : Nat.Prime 2730397 := by
  refine primeOfLucasCertificate 2730397 5 [(2, 2), (3, 1), (227533, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_227533, by reduce_mod_char; decide⟩

private theorem prime_2730947 : Nat.Prime 2730947 := by
  refine primeOfLucasCertificate 2730947 2 [(2, 1), (19, 1), (71867, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_71867, by reduce_mod_char; decide⟩

private theorem prime_2731493 : Nat.Prime 2731493 := by
  refine primeOfLucasCertificate 2731493 2 [(2, 2), (17, 1), (40169, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_40169, by reduce_mod_char; decide⟩

private theorem prime_2732027 : Nat.Prime 2732027 := by
  refine primeOfLucasCertificate 2732027 2 [(2, 1), (11, 1), (124183, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_124183, by reduce_mod_char; decide⟩

private theorem prime_2732549 : Nat.Prime 2732549 := by
  refine primeOfLucasCertificate 2732549 10 [(2, 2), (7, 1), (13, 1), (7507, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_7507, by reduce_mod_char; decide⟩

private theorem prime_2733091 : Nat.Prime 2733091 := by
  refine primeOfLucasCertificate 2733091 3 [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_2733629 : Nat.Prime 2733629 := by
  refine primeOfLucasCertificate 2733629 2 [(2, 2), (683407, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_683407, by reduce_mod_char; decide⟩

private theorem prime_2734181 : Nat.Prime 2734181 := by
  refine primeOfLucasCertificate 2734181 3 [(2, 2), (5, 1), (136709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_136709, by reduce_mod_char; decide⟩

private theorem prime_2734733 : Nat.Prime 2734733 := by
  refine primeOfLucasCertificate 2734733 2 [(2, 2), (7, 1), (11, 1), (13, 1), (683, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_683, by reduce_mod_char; decide⟩

private theorem prime_2735281 : Nat.Prime 2735281 := by
  refine primeOfLucasCertificate 2735281 7 [(2, 4), (3, 2), (5, 1), (29, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_2735809 : Nat.Prime 2735809 := by
  refine primeOfLucasCertificate 2735809 11 [(2, 6), (3, 1), (14249, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_14249, by reduce_mod_char; decide⟩

private theorem prime_2736359 : Nat.Prime 2736359 := by
  refine primeOfLucasCertificate 2736359 13 [(2, 1), (181, 1), (7559, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩
  · exact ⟨prime_7559, by reduce_mod_char; decide⟩

private theorem prime_2736911 : Nat.Prime 2736911 := by
  refine primeOfLucasCertificate 2736911 13 [(2, 1), (5, 1), (11, 1), (139, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

theorem gapBatch078 : ∀ x : ℕ, 2584035 ≤ x → x ≤ 2609279 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2584035 2609279 [
    (⟨2584033, prime_2584033⟩, 2584568), (⟨2584559, prime_2584559⟩, 2585094), (⟨2585081, prime_2585081⟩, 2585616),
    (⟨2585603, prime_2585603⟩, 2586138), (⟨2586139, prime_2586139⟩, 2586675), (⟨2586673, prime_2586673⟩, 2587209),
    (⟨2587187, prime_2587187⟩, 2587723), (⟨2587709, prime_2587709⟩, 2588245), (⟨2588231, prime_2588231⟩, 2588767),
    (⟨2588767, prime_2588767⟩, 2589303), (⟨2589289, prime_2589289⟩, 2589825), (⟨2589817, prime_2589817⟩, 2590353),
    (⟨2590349, prime_2590349⟩, 2590885), (⟨2590883, prime_2590883⟩, 2591419), (⟨2591419, prime_2591419⟩, 2591955),
    (⟨2591921, prime_2591921⟩, 2592457), (⟨2592419, prime_2592419⟩, 2592955), (⟨2592929, prime_2592929⟩, 2593465),
    (⟨2593453, prime_2593453⟩, 2593989), (⟨2593961, prime_2593961⟩, 2594497), (⟨2594479, prime_2594479⟩, 2595015),
    (⟨2594989, prime_2594989⟩, 2595525), (⟨2595521, prime_2595521⟩, 2596058), (⟨2596057, prime_2596057⟩, 2596594),
    (⟨2596589, prime_2596589⟩, 2597126), (⟨2597117, prime_2597117⟩, 2597654), (⟨2597641, prime_2597641⟩, 2598178),
    (⟨2598179, prime_2598179⟩, 2598716), (⟨2598707, prime_2598707⟩, 2599244), (⟨2599243, prime_2599243⟩, 2599780),
    (⟨2599777, prime_2599777⟩, 2600314), (⟨2600309, prime_2600309⟩, 2600846), (⟨2600837, prime_2600837⟩, 2601374),
    (⟨2601367, prime_2601367⟩, 2601904), (⟨2601899, prime_2601899⟩, 2602436), (⟨2602429, prime_2602429⟩, 2602966),
    (⟨2602939, prime_2602939⟩, 2603476), (⟨2603467, prime_2603467⟩, 2604004), (⟨2603981, prime_2603981⟩, 2604518),
    (⟨2604509, prime_2604509⟩, 2605046), (⟨2605039, prime_2605039⟩, 2605577), (⟨2605543, prime_2605543⟩, 2606081),
    (⟨2606069, prime_2606069⟩, 2606607), (⟨2606603, prime_2606603⟩, 2607141), (⟨2607139, prime_2607139⟩, 2607677),
    (⟨2607677, prime_2607677⟩, 2608215), (⟨2608211, prime_2608211⟩, 2608749), (⟨2608741, prime_2608741⟩, 2609279)] (by decide +kernel)

theorem gapBatch079 : ∀ x : ℕ, 2609280 ≤ x → x ≤ 2634553 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2609280 2634553 [
    (⟨2609267, prime_2609267⟩, 2609805), (⟨2609791, prime_2609791⟩, 2610329), (⟨2610317, prime_2610317⟩, 2610855),
    (⟨2610827, prime_2610827⟩, 2611365), (⟨2611361, prime_2611361⟩, 2611899), (⟨2611879, prime_2611879⟩, 2612417),
    (⟨2612413, prime_2612413⟩, 2612951), (⟨2612947, prime_2612947⟩, 2613485), (⟨2613449, prime_2613449⟩, 2613987),
    (⟨2613983, prime_2613983⟩, 2614521), (⟨2614519, prime_2614519⟩, 2615057), (⟨2615051, prime_2615051⟩, 2615590),
    (⟨2615581, prime_2615581⟩, 2616120), (⟨2616071, prime_2616071⟩, 2616610), (⟨2616599, prime_2616599⟩, 2617138),
    (⟨2617129, prime_2617129⟩, 2617668), (⟨2617651, prime_2617651⟩, 2618190), (⟨2618191, prime_2618191⟩, 2618730),
    (⟨2618717, prime_2618717⟩, 2619256), (⟨2619257, prime_2619257⟩, 2619796), (⟨2619787, prime_2619787⟩, 2620326),
    (⟨2620313, prime_2620313⟩, 2620852), (⟨2620847, prime_2620847⟩, 2621386), (⟨2621387, prime_2621387⟩, 2621926),
    (⟨2621923, prime_2621923⟩, 2622462), (⟨2622461, prime_2622461⟩, 2623000), (⟨2622959, prime_2622959⟩, 2623498),
    (⟨2623487, prime_2623487⟩, 2624026), (⟨2624023, prime_2624023⟩, 2624562), (⟨2624563, prime_2624563⟩, 2625103),
    (⟨2625079, prime_2625079⟩, 2625619), (⟨2625619, prime_2625619⟩, 2626159), (⟨2626121, prime_2626121⟩, 2626661),
    (⟨2626649, prime_2626649⟩, 2627189), (⟨2627189, prime_2627189⟩, 2627729), (⟨2627711, prime_2627711⟩, 2628251),
    (⟨2628229, prime_2628229⟩, 2628769), (⟨2628749, prime_2628749⟩, 2629289), (⟨2629267, prime_2629267⟩, 2629807),
    (⟨2629787, prime_2629787⟩, 2630327), (⟨2630323, prime_2630323⟩, 2630863), (⟨2630863, prime_2630863⟩, 2631403),
    (⟨2631401, prime_2631401⟩, 2631941), (⟨2631929, prime_2631929⟩, 2632469), (⟨2632463, prime_2632463⟩, 2633003),
    (⟨2632999, prime_2632999⟩, 2633539), (⟨2633539, prime_2633539⟩, 2634079), (⟨2634013, prime_2634013⟩, 2634553)] (by decide +kernel)

theorem gapBatch080 : ∀ x : ℕ, 2634554 ≤ x → x ≤ 2660062 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2634554 2660062 [
    (⟨2634551, prime_2634551⟩, 2635092), (⟨2635079, prime_2635079⟩, 2635620), (⟨2635613, prime_2635613⟩, 2636154),
    (⟨2636149, prime_2636149⟩, 2636690), (⟨2636677, prime_2636677⟩, 2637218), (⟨2637209, prime_2637209⟩, 2637750),
    (⟨2637743, prime_2637743⟩, 2638284), (⟨2638271, prime_2638271⟩, 2638812), (⟨2638793, prime_2638793⟩, 2639334),
    (⟨2639333, prime_2639333⟩, 2639874), (⟨2639873, prime_2639873⟩, 2640414), (⟨2640409, prime_2640409⟩, 2640950),
    (⟨2640947, prime_2640947⟩, 2641488), (⟨2641487, prime_2641487⟩, 2642028), (⟨2641993, prime_2641993⟩, 2642534),
    (⟨2642513, prime_2642513⟩, 2643054), (⟨2643037, prime_2643037⟩, 2643578), (⟨2643569, prime_2643569⟩, 2644110),
    (⟨2644093, prime_2644093⟩, 2644635), (⟨2644627, prime_2644627⟩, 2645169), (⟨2645141, prime_2645141⟩, 2645683),
    (⟨2645681, prime_2645681⟩, 2646223), (⟨2646211, prime_2646211⟩, 2646753), (⟨2646733, prime_2646733⟩, 2647275),
    (⟨2647259, prime_2647259⟩, 2647801), (⟨2647793, prime_2647793⟩, 2648335), (⟨2648323, prime_2648323⟩, 2648865),
    (⟨2648861, prime_2648861⟩, 2649403), (⟨2649403, prime_2649403⟩, 2649945), (⟨2649931, prime_2649931⟩, 2650473),
    (⟨2650463, prime_2650463⟩, 2651005), (⟨2650987, prime_2650987⟩, 2651529), (⟨2651513, prime_2651513⟩, 2652055),
    (⟨2652047, prime_2652047⟩, 2652589), (⟨2652569, prime_2652569⟩, 2653111), (⟨2653111, prime_2653111⟩, 2653653),
    (⟨2653633, prime_2653633⟩, 2654175), (⟨2654161, prime_2654161⟩, 2654704), (⟨2654693, prime_2654693⟩, 2655236),
    (⟨2655221, prime_2655221⟩, 2655764), (⟨2655761, prime_2655761⟩, 2656304), (⟨2656289, prime_2656289⟩, 2656832),
    (⟨2656831, prime_2656831⟩, 2657374), (⟨2657371, prime_2657371⟩, 2657914), (⟨2657911, prime_2657911⟩, 2658454),
    (⟨2658451, prime_2658451⟩, 2658994), (⟨2658989, prime_2658989⟩, 2659532), (⟨2659519, prime_2659519⟩, 2660062)] (by decide +kernel)

theorem gapBatch081 : ∀ x : ℕ, 2660063 ≤ x → x ≤ 2685667 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2660063 2685667 [
    (⟨2660029, prime_2660029⟩, 2660572), (⟨2660573, prime_2660573⟩, 2661116), (⟨2661107, prime_2661107⟩, 2661650),
    (⟨2661647, prime_2661647⟩, 2662190), (⟨2662159, prime_2662159⟩, 2662702), (⟨2662697, prime_2662697⟩, 2663240),
    (⟨2663231, prime_2663231⟩, 2663774), (⟨2663761, prime_2663761⟩, 2664305), (⟨2664293, prime_2664293⟩, 2664837),
    (⟨2664829, prime_2664829⟩, 2665373), (⟨2665373, prime_2665373⟩, 2665917), (⟨2665913, prime_2665913⟩, 2666457),
    (⟨2666453, prime_2666453⟩, 2666997), (⟨2666987, prime_2666987⟩, 2667531), (⟨2667503, prime_2667503⟩, 2668047),
    (⟨2668027, prime_2668027⟩, 2668571), (⟨2668571, prime_2668571⟩, 2669115), (⟨2669111, prime_2669111⟩, 2669655),
    (⟨2669603, prime_2669603⟩, 2670147), (⟨2670131, prime_2670131⟩, 2670675), (⟨2670673, prime_2670673⟩, 2671217),
    (⟨2671211, prime_2671211⟩, 2671755), (⟨2671751, prime_2671751⟩, 2672295), (⟨2672273, prime_2672273⟩, 2672817),
    (⟨2672797, prime_2672797⟩, 2673341), (⟨2673331, prime_2673331⟩, 2673876), (⟨2673871, prime_2673871⟩, 2674416),
    (⟨2674403, prime_2674403⟩, 2674948), (⟨2674943, prime_2674943⟩, 2675488), (⟨2675483, prime_2675483⟩, 2676028),
    (⟨2676001, prime_2676001⟩, 2676546), (⟨2676547, prime_2676547⟩, 2677092), (⟨2677093, prime_2677093⟩, 2677638),
    (⟨2677639, prime_2677639⟩, 2678184), (⟨2678177, prime_2678177⟩, 2678722), (⟨2678719, prime_2678719⟩, 2679264),
    (⟨2679253, prime_2679253⟩, 2679798), (⟨2679773, prime_2679773⟩, 2680318), (⟨2680313, prime_2680313⟩, 2680858),
    (⟨2680837, prime_2680837⟩, 2681382), (⟨2681381, prime_2681381⟩, 2681926), (⟨2681927, prime_2681927⟩, 2682472),
    (⟨2682457, prime_2682457⟩, 2683002), (⟨2683003, prime_2683003⟩, 2683548), (⟨2683543, prime_2683543⟩, 2684089),
    (⟨2684083, prime_2684083⟩, 2684629), (⟨2684611, prime_2684611⟩, 2685157), (⟨2685121, prime_2685121⟩, 2685667)] (by decide +kernel)

theorem gapBatch082 : ∀ x : ℕ, 2685668 ≤ x → x ≤ 2711545 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2685668 2711545 [
    (⟨2685667, prime_2685667⟩, 2686213), (⟨2686213, prime_2686213⟩, 2686759), (⟨2686759, prime_2686759⟩, 2687305),
    (⟨2687281, prime_2687281⟩, 2687827), (⟨2687827, prime_2687827⟩, 2688373), (⟨2688373, prime_2688373⟩, 2688919),
    (⟨2688913, prime_2688913⟩, 2689459), (⟨2689457, prime_2689457⟩, 2690003), (⟨2690003, prime_2690003⟩, 2690549),
    (⟨2690531, prime_2690531⟩, 2691077), (⟨2691067, prime_2691067⟩, 2691613), (⟨2691599, prime_2691599⟩, 2692145),
    (⟨2692139, prime_2692139⟩, 2692685), (⟨2692667, prime_2692667⟩, 2693213), (⟨2693213, prime_2693213⟩, 2693760),
    (⟨2693749, prime_2693749⟩, 2694296), (⟨2694287, prime_2694287⟩, 2694834), (⟨2694833, prime_2694833⟩, 2695380),
    (⟨2695351, prime_2695351⟩, 2695898), (⟨2695883, prime_2695883⟩, 2696430), (⟨2696429, prime_2696429⟩, 2696976),
    (⟨2696977, prime_2696977⟩, 2697524), (⟨2697517, prime_2697517⟩, 2698064), (⟨2698063, prime_2698063⟩, 2698610),
    (⟨2698609, prime_2698609⟩, 2699156), (⟨2699149, prime_2699149⟩, 2699696), (⟨2699689, prime_2699689⟩, 2700236),
    (⟨2700233, prime_2700233⟩, 2700780), (⟨2700779, prime_2700779⟩, 2701326), (⟨2701319, prime_2701319⟩, 2701866),
    (⟨2701849, prime_2701849⟩, 2702396), (⟨2702393, prime_2702393⟩, 2702940), (⟨2702929, prime_2702929⟩, 2703477),
    (⟨2703473, prime_2703473⟩, 2704021), (⟨2704021, prime_2704021⟩, 2704569), (⟨2704567, prime_2704567⟩, 2705115),
    (⟨2705113, prime_2705113⟩, 2705661), (⟨2705641, prime_2705641⟩, 2706189), (⟨2706173, prime_2706173⟩, 2706721),
    (⟨2706719, prime_2706719⟩, 2707267), (⟨2707223, prime_2707223⟩, 2707771), (⟨2707769, prime_2707769⟩, 2708317),
    (⟨2708311, prime_2708311⟩, 2708859), (⟨2708851, prime_2708851⟩, 2709399), (⟨2709397, prime_2709397⟩, 2709945),
    (⟨2709923, prime_2709923⟩, 2710471), (⟨2710457, prime_2710457⟩, 2711005), (⟨2710997, prime_2710997⟩, 2711545)] (by decide +kernel)

theorem gapBatch083 : ∀ x : ℕ, 2711546 ≤ x → x ≤ 2737462 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2711546 2737462 [
    (⟨2711521, prime_2711521⟩, 2712069), (⟨2712067, prime_2712067⟩, 2712615), (⟨2712613, prime_2712613⟩, 2713162),
    (⟨2713157, prime_2713157⟩, 2713706), (⟨2713703, prime_2713703⟩, 2714252), (⟨2714249, prime_2714249⟩, 2714798),
    (⟨2714791, prime_2714791⟩, 2715340), (⟨2715337, prime_2715337⟩, 2715886), (⟨2715859, prime_2715859⟩, 2716408),
    (⟨2716397, prime_2716397⟩, 2716946), (⟨2716927, prime_2716927⟩, 2717476), (⟨2717461, prime_2717461⟩, 2718010),
    (⟨2717993, prime_2717993⟩, 2718542), (⟨2718533, prime_2718533⟩, 2719082), (⟨2719081, prime_2719081⟩, 2719630),
    (⟨2719631, prime_2719631⟩, 2720180), (⟨2720149, prime_2720149⟩, 2720698), (⟨2720687, prime_2720687⟩, 2721236),
    (⟨2721227, prime_2721227⟩, 2721776), (⟨2721773, prime_2721773⟩, 2722322), (⟨2722309, prime_2722309⟩, 2722858),
    (⟨2722843, prime_2722843⟩, 2723393), (⟨2723393, prime_2723393⟩, 2723943), (⟨2723933, prime_2723933⟩, 2724483),
    (⟨2724481, prime_2724481⟩, 2725031), (⟨2725027, prime_2725027⟩, 2725577), (⟨2725571, prime_2725571⟩, 2726121),
    (⟨2726107, prime_2726107⟩, 2726657), (⟨2726657, prime_2726657⟩, 2727207), (⟨2727199, prime_2727199⟩, 2727749),
    (⟨2727733, prime_2727733⟩, 2728283), (⟨2728277, prime_2728277⟩, 2728827), (⟨2728819, prime_2728819⟩, 2729369),
    (⟨2729359, prime_2729359⟩, 2729909), (⟨2729887, prime_2729887⟩, 2730437), (⟨2730397, prime_2730397⟩, 2730947),
    (⟨2730947, prime_2730947⟩, 2731497), (⟨2731493, prime_2731493⟩, 2732043), (⟨2732027, prime_2732027⟩, 2732577),
    (⟨2732549, prime_2732549⟩, 2733100), (⟨2733091, prime_2733091⟩, 2733642), (⟨2733629, prime_2733629⟩, 2734180),
    (⟨2734181, prime_2734181⟩, 2734732), (⟨2734733, prime_2734733⟩, 2735284), (⟨2735281, prime_2735281⟩, 2735832),
    (⟨2735809, prime_2735809⟩, 2736360), (⟨2736359, prime_2736359⟩, 2736910), (⟨2736911, prime_2736911⟩, 2737462)] (by decide +kernel)

end GrahamPrimeGaps.Part13
