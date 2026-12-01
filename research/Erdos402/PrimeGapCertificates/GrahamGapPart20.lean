import GrahamGapCore

namespace GrahamPrimeGaps.Part20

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
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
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

private theorem prime_523 : Nat.Prime 523 := by
  refine primeOfLucasCertificate 523 2 [(2, 1), (3, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_547 : Nat.Prime 547 := by
  refine primeOfLucasCertificate 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_557 : Nat.Prime 557 := by
  refine primeOfLucasCertificate 557 2 [(2, 2), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_563 : Nat.Prime 563 := by
  refine primeOfLucasCertificate 563 2 [(2, 1), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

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

private theorem prime_631 : Nat.Prime 631 := by
  refine primeOfLucasCertificate 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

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

private theorem prime_659 : Nat.Prime 659 := by
  refine primeOfLucasCertificate 659 2 [(2, 1), (7, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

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

private theorem prime_691 : Nat.Prime 691 := by
  refine primeOfLucasCertificate 691 3 [(2, 1), (3, 1), (5, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_701 : Nat.Prime 701 := by
  refine primeOfLucasCertificate 701 2 [(2, 2), (5, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_727 : Nat.Prime 727 := by
  refine primeOfLucasCertificate 727 5 [(2, 1), (3, 1), (11, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_733 : Nat.Prime 733 := by
  refine primeOfLucasCertificate 733 6 [(2, 2), (3, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_739 : Nat.Prime 739 := by
  refine primeOfLucasCertificate 739 3 [(2, 1), (3, 2), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_743 : Nat.Prime 743 := by
  refine primeOfLucasCertificate 743 5 [(2, 1), (7, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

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

private theorem prime_821 : Nat.Prime 821 := by
  refine primeOfLucasCertificate 821 2 [(2, 2), (5, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_823 : Nat.Prime 823 := by
  refine primeOfLucasCertificate 823 3 [(2, 1), (3, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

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

private theorem prime_863 : Nat.Prime 863 := by
  refine primeOfLucasCertificate 863 5 [(2, 1), (431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩

private theorem prime_883 : Nat.Prime 883 := by
  refine primeOfLucasCertificate 883 2 [(2, 1), (3, 2), (7, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_887 : Nat.Prime 887 := by
  refine primeOfLucasCertificate 887 5 [(2, 1), (443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_443, by reduce_mod_char; decide⟩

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

private theorem prime_1093 : Nat.Prime 1093 := by
  refine primeOfLucasCertificate 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_1103 : Nat.Prime 1103 := by
  refine primeOfLucasCertificate 1103 5 [(2, 1), (19, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_1117 : Nat.Prime 1117 := by
  refine primeOfLucasCertificate 1117 2 [(2, 2), (3, 2), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1181 : Nat.Prime 1181 := by
  refine primeOfLucasCertificate 1181 7 [(2, 2), (5, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1259 : Nat.Prime 1259 := by
  refine primeOfLucasCertificate 1259 2 [(2, 1), (17, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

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

private theorem prime_1303 : Nat.Prime 1303 := by
  refine primeOfLucasCertificate 1303 6 [(2, 1), (3, 1), (7, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1327 : Nat.Prime 1327 := by
  refine primeOfLucasCertificate 1327 3 [(2, 1), (3, 1), (13, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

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

private theorem prime_1429 : Nat.Prime 1429 := by
  refine primeOfLucasCertificate 1429 6 [(2, 2), (3, 1), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1481 : Nat.Prime 1481 := by
  refine primeOfLucasCertificate 1481 3 [(2, 3), (5, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_1487 : Nat.Prime 1487 := by
  refine primeOfLucasCertificate 1487 5 [(2, 1), (743, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_743, by reduce_mod_char; decide⟩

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

private theorem prime_1549 : Nat.Prime 1549 := by
  refine primeOfLucasCertificate 1549 2 [(2, 2), (3, 2), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1597 : Nat.Prime 1597 := by
  refine primeOfLucasCertificate 1597 11 [(2, 2), (3, 1), (7, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_1601 : Nat.Prime 1601 := by
  refine primeOfLucasCertificate 1601 3 [(2, 6), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_1627 : Nat.Prime 1627 := by
  refine primeOfLucasCertificate 1627 3 [(2, 1), (3, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_1637 : Nat.Prime 1637 := by
  refine primeOfLucasCertificate 1637 2 [(2, 2), (409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_409, by reduce_mod_char; decide⟩

private theorem prime_1657 : Nat.Prime 1657 := by
  refine primeOfLucasCertificate 1657 11 [(2, 3), (3, 2), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_1721 : Nat.Prime 1721 := by
  refine primeOfLucasCertificate 1721 3 [(2, 3), (5, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1733 : Nat.Prime 1733 := by
  refine primeOfLucasCertificate 1733 2 [(2, 2), (433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_433, by reduce_mod_char; decide⟩

private theorem prime_1861 : Nat.Prime 1861 := by
  refine primeOfLucasCertificate 1861 2 [(2, 2), (3, 1), (5, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1901 : Nat.Prime 1901 := by
  refine primeOfLucasCertificate 1901 2 [(2, 2), (5, 2), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_2027 : Nat.Prime 2027 := by
  refine primeOfLucasCertificate 2027 2 [(2, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_2099 : Nat.Prime 2099 := by
  refine primeOfLucasCertificate 2099 2 [(2, 1), (1049, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1049, by reduce_mod_char; decide⟩

private theorem prime_2111 : Nat.Prime 2111 := by
  refine primeOfLucasCertificate 2111 7 [(2, 1), (5, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_2137 : Nat.Prime 2137 := by
  refine primeOfLucasCertificate 2137 10 [(2, 3), (3, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_2141 : Nat.Prime 2141 := by
  refine primeOfLucasCertificate 2141 2 [(2, 2), (5, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_2153 : Nat.Prime 2153 := by
  refine primeOfLucasCertificate 2153 3 [(2, 3), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_2273 : Nat.Prime 2273 := by
  refine primeOfLucasCertificate 2273 3 [(2, 5), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_2297 : Nat.Prime 2297 := by
  refine primeOfLucasCertificate 2297 5 [(2, 3), (7, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_2311 : Nat.Prime 2311 := by
  refine primeOfLucasCertificate 2311 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_2341 : Nat.Prime 2341 := by
  refine primeOfLucasCertificate 2341 7 [(2, 2), (3, 2), (5, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_2351 : Nat.Prime 2351 := by
  refine primeOfLucasCertificate 2351 13 [(2, 1), (5, 2), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2357 : Nat.Prime 2357 := by
  refine primeOfLucasCertificate 2357 2 [(2, 2), (19, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_2389 : Nat.Prime 2389 := by
  refine primeOfLucasCertificate 2389 2 [(2, 2), (3, 1), (199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩

private theorem prime_2399 : Nat.Prime 2399 := by
  refine primeOfLucasCertificate 2399 11 [(2, 1), (11, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_2441 : Nat.Prime 2441 := by
  refine primeOfLucasCertificate 2441 6 [(2, 3), (5, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_2521 : Nat.Prime 2521 := by
  refine primeOfLucasCertificate 2521 17 [(2, 3), (3, 2), (5, 1), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_2551 : Nat.Prime 2551 := by
  refine primeOfLucasCertificate 2551 6 [(2, 1), (3, 1), (5, 2), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_2671 : Nat.Prime 2671 := by
  refine primeOfLucasCertificate 2671 7 [(2, 1), (3, 1), (5, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_2683 : Nat.Prime 2683 := by
  refine primeOfLucasCertificate 2683 2 [(2, 1), (3, 2), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_2729 : Nat.Prime 2729 := by
  refine primeOfLucasCertificate 2729 3 [(2, 3), (11, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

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

private theorem prime_2791 : Nat.Prime 2791 := by
  refine primeOfLucasCertificate 2791 6 [(2, 1), (3, 2), (5, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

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

private theorem prime_3019 : Nat.Prime 3019 := by
  refine primeOfLucasCertificate 3019 2 [(2, 1), (3, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_3023 : Nat.Prime 3023 := by
  refine primeOfLucasCertificate 3023 5 [(2, 1), (1511, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1511, by reduce_mod_char; decide⟩

private theorem prime_3187 : Nat.Prime 3187 := by
  refine primeOfLucasCertificate 3187 2 [(2, 1), (3, 3), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_3271 : Nat.Prime 3271 := by
  refine primeOfLucasCertificate 3271 3 [(2, 1), (3, 1), (5, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_3329 : Nat.Prime 3329 := by
  refine primeOfLucasCertificate 3329 3 [(2, 8), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_3343 : Nat.Prime 3343 := by
  refine primeOfLucasCertificate 3343 5 [(2, 1), (3, 1), (557, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_557, by reduce_mod_char; decide⟩

private theorem prime_3491 : Nat.Prime 3491 := by
  refine primeOfLucasCertificate 3491 2 [(2, 1), (5, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

private theorem prime_3541 : Nat.Prime 3541 := by
  refine primeOfLucasCertificate 3541 7 [(2, 2), (3, 1), (5, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_3607 : Nat.Prime 3607 := by
  refine primeOfLucasCertificate 3607 5 [(2, 1), (3, 1), (601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩

private theorem prime_3617 : Nat.Prime 3617 := by
  refine primeOfLucasCertificate 3617 3 [(2, 5), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_3643 : Nat.Prime 3643 := by
  refine primeOfLucasCertificate 3643 2 [(2, 1), (3, 1), (607, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_607, by reduce_mod_char; decide⟩

private theorem prime_3691 : Nat.Prime 3691 := by
  refine primeOfLucasCertificate 3691 2 [(2, 1), (3, 2), (5, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_3803 : Nat.Prime 3803 := by
  refine primeOfLucasCertificate 3803 2 [(2, 1), (1901, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1901, by reduce_mod_char; decide⟩

private theorem prime_3853 : Nat.Prime 3853 := by
  refine primeOfLucasCertificate 3853 2 [(2, 2), (3, 2), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_3911 : Nat.Prime 3911 := by
  refine primeOfLucasCertificate 3911 13 [(2, 1), (5, 1), (17, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_4057 : Nat.Prime 4057 := by
  refine primeOfLucasCertificate 4057 5 [(2, 3), (3, 1), (13, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_4073 : Nat.Prime 4073 := by
  refine primeOfLucasCertificate 4073 3 [(2, 3), (509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩

private theorem prime_4391 : Nat.Prime 4391 := by
  refine primeOfLucasCertificate 4391 14 [(2, 1), (5, 1), (439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩

private theorem prime_4597 : Nat.Prime 4597 := by
  refine primeOfLucasCertificate 4597 5 [(2, 2), (3, 1), (383, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_383, by reduce_mod_char; decide⟩

private theorem prime_4639 : Nat.Prime 4639 := by
  refine primeOfLucasCertificate 4639 3 [(2, 1), (3, 1), (773, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_773, by reduce_mod_char; decide⟩

private theorem prime_4793 : Nat.Prime 4793 := by
  refine primeOfLucasCertificate 4793 3 [(2, 3), (599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_599, by reduce_mod_char; decide⟩

private theorem prime_4799 : Nat.Prime 4799 := by
  refine primeOfLucasCertificate 4799 7 [(2, 1), (2399, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2399, by reduce_mod_char; decide⟩

private theorem prime_4871 : Nat.Prime 4871 := by
  refine primeOfLucasCertificate 4871 11 [(2, 1), (5, 1), (487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_487, by reduce_mod_char; decide⟩

private theorem prime_4951 : Nat.Prime 4951 := by
  refine primeOfLucasCertificate 4951 6 [(2, 1), (3, 2), (5, 2), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_4993 : Nat.Prime 4993 := by
  refine primeOfLucasCertificate 4993 5 [(2, 7), (3, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_5077 : Nat.Prime 5077 := by
  refine primeOfLucasCertificate 5077 2 [(2, 2), (3, 3), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_5209 : Nat.Prime 5209 := by
  refine primeOfLucasCertificate 5209 17 [(2, 3), (3, 1), (7, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_5309 : Nat.Prime 5309 := by
  refine primeOfLucasCertificate 5309 2 [(2, 2), (1327, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1327, by reduce_mod_char; decide⟩

private theorem prime_5323 : Nat.Prime 5323 := by
  refine primeOfLucasCertificate 5323 5 [(2, 1), (3, 1), (887, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_887, by reduce_mod_char; decide⟩

private theorem prime_5563 : Nat.Prime 5563 := by
  refine primeOfLucasCertificate 5563 2 [(2, 1), (3, 3), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_5591 : Nat.Prime 5591 := by
  refine primeOfLucasCertificate 5591 11 [(2, 1), (5, 1), (13, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_5623 : Nat.Prime 5623 := by
  refine primeOfLucasCertificate 5623 5 [(2, 1), (3, 1), (937, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_937, by reduce_mod_char; decide⟩

private theorem prime_5867 : Nat.Prime 5867 := by
  refine primeOfLucasCertificate 5867 5 [(2, 1), (7, 1), (419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩

private theorem prime_6007 : Nat.Prime 6007 := by
  refine primeOfLucasCertificate 6007 3 [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_6659 : Nat.Prime 6659 := by
  refine primeOfLucasCertificate 6659 2 [(2, 1), (3329, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3329, by reduce_mod_char; decide⟩

private theorem prime_7121 : Nat.Prime 7121 := by
  refine primeOfLucasCertificate 7121 3 [(2, 4), (5, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_7229 : Nat.Prime 7229 := by
  refine primeOfLucasCertificate 7229 2 [(2, 2), (13, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_7331 : Nat.Prime 7331 := by
  refine primeOfLucasCertificate 7331 2 [(2, 1), (5, 1), (733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_733, by reduce_mod_char; decide⟩

private theorem prime_7507 : Nat.Prime 7507 := by
  refine primeOfLucasCertificate 7507 2 [(2, 1), (3, 3), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_7621 : Nat.Prime 7621 := by
  refine primeOfLucasCertificate 7621 2 [(2, 2), (3, 1), (5, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_7717 : Nat.Prime 7717 := by
  refine primeOfLucasCertificate 7717 2 [(2, 2), (3, 1), (643, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_643, by reduce_mod_char; decide⟩

private theorem prime_7823 : Nat.Prime 7823 := by
  refine primeOfLucasCertificate 7823 5 [(2, 1), (3911, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3911, by reduce_mod_char; decide⟩

private theorem prime_7951 : Nat.Prime 7951 := by
  refine primeOfLucasCertificate 7951 6 [(2, 1), (3, 1), (5, 2), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_8221 : Nat.Prime 8221 := by
  refine primeOfLucasCertificate 8221 2 [(2, 2), (3, 1), (5, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_8467 : Nat.Prime 8467 := by
  refine primeOfLucasCertificate 8467 2 [(2, 1), (3, 1), (17, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_8513 : Nat.Prime 8513 := by
  refine primeOfLucasCertificate 8513 5 [(2, 6), (7, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_8693 : Nat.Prime 8693 := by
  refine primeOfLucasCertificate 8693 2 [(2, 2), (41, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_8887 : Nat.Prime 8887 := by
  refine primeOfLucasCertificate 8887 3 [(2, 1), (3, 1), (1481, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1481, by reduce_mod_char; decide⟩

private theorem prime_8933 : Nat.Prime 8933 := by
  refine primeOfLucasCertificate 8933 2 [(2, 2), (7, 1), (11, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_9103 : Nat.Prime 9103 := by
  refine primeOfLucasCertificate 9103 6 [(2, 1), (3, 1), (37, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_9311 : Nat.Prime 9311 := by
  refine primeOfLucasCertificate 9311 7 [(2, 1), (5, 1), (7, 2), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_10009 : Nat.Prime 10009 := by
  refine primeOfLucasCertificate 10009 11 [(2, 3), (3, 2), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_10091 : Nat.Prime 10091 := by
  refine primeOfLucasCertificate 10091 2 [(2, 1), (5, 1), (1009, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1009, by reduce_mod_char; decide⟩

private theorem prime_10729 : Nat.Prime 10729 := by
  refine primeOfLucasCertificate 10729 7 [(2, 3), (3, 2), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_11329 : Nat.Prime 11329 := by
  refine primeOfLucasCertificate 11329 7 [(2, 6), (3, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_11351 : Nat.Prime 11351 := by
  refine primeOfLucasCertificate 11351 7 [(2, 1), (5, 2), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_11471 : Nat.Prime 11471 := by
  refine primeOfLucasCertificate 11471 11 [(2, 1), (5, 1), (31, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_13183 : Nat.Prime 13183 := by
  refine primeOfLucasCertificate 13183 3 [(2, 1), (3, 1), (13, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_14243 : Nat.Prime 14243 := by
  refine primeOfLucasCertificate 14243 2 [(2, 1), (7121, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7121, by reduce_mod_char; decide⟩

private theorem prime_14939 : Nat.Prime 14939 := by
  refine primeOfLucasCertificate 14939 2 [(2, 1), (7, 1), (11, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_15233 : Nat.Prime 15233 := by
  refine primeOfLucasCertificate 15233 3 [(2, 7), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_15439 : Nat.Prime 15439 := by
  refine primeOfLucasCertificate 15439 3 [(2, 1), (3, 1), (31, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_15667 : Nat.Prime 15667 := by
  refine primeOfLucasCertificate 15667 2 [(2, 1), (3, 1), (7, 1), (373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_373, by reduce_mod_char; decide⟩

private theorem prime_15737 : Nat.Prime 15737 := by
  refine primeOfLucasCertificate 15737 3 [(2, 3), (7, 1), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_16141 : Nat.Prime 16141 := by
  refine primeOfLucasCertificate 16141 6 [(2, 2), (3, 1), (5, 1), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_16339 : Nat.Prime 16339 := by
  refine primeOfLucasCertificate 16339 2 [(2, 1), (3, 1), (7, 1), (389, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_389, by reduce_mod_char; decide⟩

private theorem prime_16811 : Nat.Prime 16811 := by
  refine primeOfLucasCertificate 16811 7 [(2, 1), (5, 1), (41, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_17317 : Nat.Prime 17317 := by
  refine primeOfLucasCertificate 17317 2 [(2, 2), (3, 2), (13, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_17351 : Nat.Prime 17351 := by
  refine primeOfLucasCertificate 17351 11 [(2, 1), (5, 2), (347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_347, by reduce_mod_char; decide⟩

private theorem prime_18181 : Nat.Prime 18181 := by
  refine primeOfLucasCertificate 18181 2 [(2, 2), (3, 2), (5, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_18553 : Nat.Prime 18553 := by
  refine primeOfLucasCertificate 18553 5 [(2, 3), (3, 1), (773, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_773, by reduce_mod_char; decide⟩

private theorem prime_20149 : Nat.Prime 20149 := by
  refine primeOfLucasCertificate 20149 2 [(2, 2), (3, 1), (23, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_20183 : Nat.Prime 20183 := by
  refine primeOfLucasCertificate 20183 5 [(2, 1), (10091, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_10091, by reduce_mod_char; decide⟩

private theorem prime_20341 : Nat.Prime 20341 := by
  refine primeOfLucasCertificate 20341 2 [(2, 2), (3, 2), (5, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_20681 : Nat.Prime 20681 := by
  refine primeOfLucasCertificate 20681 3 [(2, 3), (5, 1), (11, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_20879 : Nat.Prime 20879 := by
  refine primeOfLucasCertificate 20879 11 [(2, 1), (11, 1), (13, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_21011 : Nat.Prime 21011 := by
  refine primeOfLucasCertificate 21011 2 [(2, 1), (5, 1), (11, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_21247 : Nat.Prime 21247 := by
  refine primeOfLucasCertificate 21247 3 [(2, 1), (3, 1), (3541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_3541, by reduce_mod_char; decide⟩

private theorem prime_21529 : Nat.Prime 21529 := by
  refine primeOfLucasCertificate 21529 11 [(2, 3), (3, 2), (13, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_21859 : Nat.Prime 21859 := by
  refine primeOfLucasCertificate 21859 2 [(2, 1), (3, 1), (3643, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_3643, by reduce_mod_char; decide⟩

private theorem prime_22943 : Nat.Prime 22943 := by
  refine primeOfLucasCertificate 22943 5 [(2, 1), (11471, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11471, by reduce_mod_char; decide⟩

private theorem prime_23593 : Nat.Prime 23593 := by
  refine primeOfLucasCertificate 23593 5 [(2, 3), (3, 1), (983, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_983, by reduce_mod_char; decide⟩

private theorem prime_23671 : Nat.Prime 23671 := by
  refine primeOfLucasCertificate 23671 3 [(2, 1), (3, 2), (5, 1), (263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩

private theorem prime_26849 : Nat.Prime 26849 := by
  refine primeOfLucasCertificate 26849 3 [(2, 5), (839, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_839, by reduce_mod_char; decide⟩

private theorem prime_26879 : Nat.Prime 26879 := by
  refine primeOfLucasCertificate 26879 13 [(2, 1), (89, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_28789 : Nat.Prime 28789 := by
  refine primeOfLucasCertificate 28789 7 [(2, 2), (3, 1), (2399, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2399, by reduce_mod_char; decide⟩

private theorem prime_29863 : Nat.Prime 29863 := by
  refine primeOfLucasCertificate 29863 10 [(2, 1), (3, 3), (7, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_30029 : Nat.Prime 30029 := by
  refine primeOfLucasCertificate 30029 2 [(2, 2), (7507, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7507, by reduce_mod_char; decide⟩

private theorem prime_30431 : Nat.Prime 30431 := by
  refine primeOfLucasCertificate 30431 11 [(2, 1), (5, 1), (17, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_31477 : Nat.Prime 31477 := by
  refine primeOfLucasCertificate 31477 6 [(2, 2), (3, 1), (43, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_31511 : Nat.Prime 31511 := by
  refine primeOfLucasCertificate 31511 7 [(2, 1), (5, 1), (23, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_33623 : Nat.Prime 33623 := by
  refine primeOfLucasCertificate 33623 5 [(2, 1), (16811, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_16811, by reduce_mod_char; decide⟩

private theorem prime_33739 : Nat.Prime 33739 := by
  refine primeOfLucasCertificate 33739 2 [(2, 1), (3, 1), (5623, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5623, by reduce_mod_char; decide⟩

private theorem prime_35437 : Nat.Prime 35437 := by
  refine primeOfLucasCertificate 35437 6 [(2, 2), (3, 1), (2953, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2953, by reduce_mod_char; decide⟩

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

private theorem prime_35911 : Nat.Prime 35911 := by
  refine primeOfLucasCertificate 35911 12 [(2, 1), (3, 3), (5, 1), (7, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_37021 : Nat.Prime 37021 := by
  refine primeOfLucasCertificate 37021 6 [(2, 2), (3, 1), (5, 1), (617, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_617, by reduce_mod_char; decide⟩

private theorem prime_40151 : Nat.Prime 40151 := by
  refine primeOfLucasCertificate 40151 11 [(2, 1), (5, 2), (11, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_41981 : Nat.Prime 41981 := by
  refine primeOfLucasCertificate 41981 2 [(2, 2), (5, 1), (2099, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2099, by reduce_mod_char; decide⟩

private theorem prime_42023 : Nat.Prime 42023 := by
  refine primeOfLucasCertificate 42023 5 [(2, 1), (21011, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_21011, by reduce_mod_char; decide⟩

private theorem prime_42139 : Nat.Prime 42139 := by
  refine primeOfLucasCertificate 42139 2 [(2, 1), (3, 2), (2341, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2341, by reduce_mod_char; decide⟩

private theorem prime_42437 : Nat.Prime 42437 := by
  refine primeOfLucasCertificate 42437 2 [(2, 2), (103, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_44657 : Nat.Prime 44657 := by
  refine primeOfLucasCertificate 44657 3 [(2, 4), (2791, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2791, by reduce_mod_char; decide⟩

private theorem prime_45971 : Nat.Prime 45971 := by
  refine primeOfLucasCertificate 45971 2 [(2, 1), (5, 1), (4597, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_4597, by reduce_mod_char; decide⟩

private theorem prime_49069 : Nat.Prime 49069 := by
  refine primeOfLucasCertificate 49069 2 [(2, 2), (3, 2), (29, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_49433 : Nat.Prime 49433 := by
  refine primeOfLucasCertificate 49433 3 [(2, 3), (37, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_52733 : Nat.Prime 52733 := by
  refine primeOfLucasCertificate 52733 2 [(2, 2), (13183, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13183, by reduce_mod_char; decide⟩

private theorem prime_53411 : Nat.Prime 53411 := by
  refine primeOfLucasCertificate 53411 2 [(2, 1), (5, 1), (7, 2), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_53759 : Nat.Prime 53759 := by
  refine primeOfLucasCertificate 53759 17 [(2, 1), (26879, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_26879, by reduce_mod_char; decide⟩

private theorem prime_54151 : Nat.Prime 54151 := by
  refine primeOfLucasCertificate 54151 6 [(2, 1), (3, 1), (5, 2), (19, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_54251 : Nat.Prime 54251 := by
  refine primeOfLucasCertificate 54251 2 [(2, 1), (5, 3), (7, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_54413 : Nat.Prime 54413 := by
  refine primeOfLucasCertificate 54413 2 [(2, 2), (61, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_54727 : Nat.Prime 54727 := by
  refine primeOfLucasCertificate 54727 3 [(2, 1), (3, 1), (7, 1), (1303, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1303, by reduce_mod_char; decide⟩

private theorem prime_63709 : Nat.Prime 63709 := by
  refine primeOfLucasCertificate 63709 6 [(2, 2), (3, 1), (5309, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5309, by reduce_mod_char; decide⟩

private theorem prime_67247 : Nat.Prime 67247 := by
  refine primeOfLucasCertificate 67247 5 [(2, 1), (33623, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_33623, by reduce_mod_char; decide⟩

private theorem prime_67369 : Nat.Prime 67369 := by
  refine primeOfLucasCertificate 67369 19 [(2, 3), (3, 1), (7, 1), (401, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_401, by reduce_mod_char; decide⟩

private theorem prime_69467 : Nat.Prime 69467 := by
  refine primeOfLucasCertificate 69467 2 [(2, 1), (47, 1), (739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_739, by reduce_mod_char; decide⟩

private theorem prime_72493 : Nat.Prime 72493 := by
  refine primeOfLucasCertificate 72493 2 [(2, 2), (3, 1), (7, 1), (863, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_863, by reduce_mod_char; decide⟩

private theorem prime_72719 : Nat.Prime 72719 := by
  refine primeOfLucasCertificate 72719 11 [(2, 1), (103, 1), (353, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩

private theorem prime_73043 : Nat.Prime 73043 := by
  refine primeOfLucasCertificate 73043 2 [(2, 1), (59, 1), (619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_619, by reduce_mod_char; decide⟩

private theorem prime_75403 : Nat.Prime 75403 := by
  refine primeOfLucasCertificate 75403 3 [(2, 1), (3, 2), (59, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_77813 : Nat.Prime 77813 := by
  refine primeOfLucasCertificate 77813 2 [(2, 2), (7, 2), (397, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_397, by reduce_mod_char; decide⟩

private theorem prime_81203 : Nat.Prime 81203 := by
  refine primeOfLucasCertificate 81203 2 [(2, 1), (11, 1), (3691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_3691, by reduce_mod_char; decide⟩

private theorem prime_81931 : Nat.Prime 81931 := by
  refine primeOfLucasCertificate 81931 3 [(2, 1), (3, 1), (5, 1), (2731, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2731, by reduce_mod_char; decide⟩

private theorem prime_82903 : Nat.Prime 82903 := by
  refine primeOfLucasCertificate 82903 3 [(2, 1), (3, 1), (41, 1), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_89603 : Nat.Prime 89603 := by
  refine primeOfLucasCertificate 89603 2 [(2, 1), (71, 1), (631, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_631, by reduce_mod_char; decide⟩

private theorem prime_91943 : Nat.Prime 91943 := by
  refine primeOfLucasCertificate 91943 5 [(2, 1), (45971, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_45971, by reduce_mod_char; decide⟩

private theorem prime_95467 : Nat.Prime 95467 := by
  refine primeOfLucasCertificate 95467 5 [(2, 1), (3, 1), (7, 1), (2273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2273, by reduce_mod_char; decide⟩

private theorem prime_98867 : Nat.Prime 98867 := by
  refine primeOfLucasCertificate 98867 2 [(2, 1), (49433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_49433, by reduce_mod_char; decide⟩

private theorem prime_99551 : Nat.Prime 99551 := by
  refine primeOfLucasCertificate 99551 7 [(2, 1), (5, 2), (11, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_105967 : Nat.Prime 105967 := by
  refine primeOfLucasCertificate 105967 3 [(2, 1), (3, 2), (7, 1), (29, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_108127 : Nat.Prime 108127 := by
  refine primeOfLucasCertificate 108127 6 [(2, 1), (3, 2), (6007, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_6007, by reduce_mod_char; decide⟩

private theorem prime_108217 : Nat.Prime 108217 := by
  refine primeOfLucasCertificate 108217 5 [(2, 3), (3, 4), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_108359 : Nat.Prime 108359 := by
  refine primeOfLucasCertificate 108359 11 [(2, 1), (17, 1), (3187, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3187, by reduce_mod_char; decide⟩

private theorem prime_108503 : Nat.Prime 108503 := by
  refine primeOfLucasCertificate 108503 5 [(2, 1), (54251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_54251, by reduce_mod_char; decide⟩

private theorem prime_111337 : Nat.Prime 111337 := by
  refine primeOfLucasCertificate 111337 5 [(2, 3), (3, 1), (4639, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_4639, by reduce_mod_char; decide⟩

private theorem prime_113899 : Nat.Prime 113899 := by
  refine primeOfLucasCertificate 113899 2 [(2, 1), (3, 1), (41, 1), (463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_463, by reduce_mod_char; decide⟩

private theorem prime_115057 : Nat.Prime 115057 := by
  refine primeOfLucasCertificate 115057 5 [(2, 4), (3, 2), (17, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_115399 : Nat.Prime 115399 := by
  refine primeOfLucasCertificate 115399 3 [(2, 1), (3, 3), (2137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2137, by reduce_mod_char; decide⟩

private theorem prime_119233 : Nat.Prime 119233 := by
  refine primeOfLucasCertificate 119233 15 [(2, 6), (3, 4), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_121139 : Nat.Prime 121139 := by
  refine primeOfLucasCertificate 121139 2 [(2, 1), (37, 1), (1637, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_1637, by reduce_mod_char; decide⟩

private theorem prime_135469 : Nat.Prime 135469 := by
  refine primeOfLucasCertificate 135469 2 [(2, 2), (3, 2), (53, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_135787 : Nat.Prime 135787 := by
  refine primeOfLucasCertificate 135787 2 [(2, 1), (3, 1), (7, 1), (53, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_156671 : Nat.Prime 156671 := by
  refine primeOfLucasCertificate 156671 7 [(2, 1), (5, 1), (15667, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_15667, by reduce_mod_char; decide⟩

private theorem prime_161947 : Nat.Prime 161947 := by
  refine primeOfLucasCertificate 161947 2 [(2, 1), (3, 3), (2999, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2999, by reduce_mod_char; decide⟩

private theorem prime_172009 : Nat.Prime 172009 := by
  refine primeOfLucasCertificate 172009 7 [(2, 3), (3, 2), (2389, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2389, by reduce_mod_char; decide⟩

private theorem prime_196277 : Nat.Prime 196277 := by
  refine primeOfLucasCertificate 196277 2 [(2, 2), (49069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_49069, by reduce_mod_char; decide⟩

private theorem prime_210659 : Nat.Prime 210659 := by
  refine primeOfLucasCertificate 210659 2 [(2, 1), (7, 1), (41, 1), (367, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_367, by reduce_mod_char; decide⟩

private theorem prime_212969 : Nat.Prime 212969 := by
  refine primeOfLucasCertificate 212969 3 [(2, 3), (7, 1), (3803, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3803, by reduce_mod_char; decide⟩

private theorem prime_213289 : Nat.Prime 213289 := by
  refine primeOfLucasCertificate 213289 11 [(2, 3), (3, 1), (8887, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_8887, by reduce_mod_char; decide⟩

private theorem prime_214031 : Nat.Prime 214031 := by
  refine primeOfLucasCertificate 214031 11 [(2, 1), (5, 1), (17, 1), (1259, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1259, by reduce_mod_char; decide⟩

private theorem prime_214211 : Nat.Prime 214211 := by
  refine primeOfLucasCertificate 214211 2 [(2, 1), (5, 1), (31, 1), (691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_691, by reduce_mod_char; decide⟩

private theorem prime_216719 : Nat.Prime 216719 := by
  refine primeOfLucasCertificate 216719 17 [(2, 1), (108359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_108359, by reduce_mod_char; decide⟩

private theorem prime_218591 : Nat.Prime 218591 := by
  refine primeOfLucasCertificate 218591 7 [(2, 1), (5, 1), (21859, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_21859, by reduce_mod_char; decide⟩

private theorem prime_238109 : Nat.Prime 238109 := by
  refine primeOfLucasCertificate 238109 2 [(2, 2), (13, 1), (19, 1), (241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩

private theorem prime_238627 : Nat.Prime 238627 := by
  refine primeOfLucasCertificate 238627 2 [(2, 1), (3, 5), (491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩

private theorem prime_270029 : Nat.Prime 270029 := by
  refine primeOfLucasCertificate 270029 3 [(2, 2), (11, 1), (17, 1), (19, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_275003 : Nat.Prime 275003 := by
  refine primeOfLucasCertificate 275003 2 [(2, 1), (7, 1), (13, 1), (1511, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1511, by reduce_mod_char; decide⟩

private theorem prime_277073 : Nat.Prime 277073 := by
  refine primeOfLucasCertificate 277073 3 [(2, 4), (17317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17317, by reduce_mod_char; decide⟩

private theorem prime_277577 : Nat.Prime 277577 := by
  refine primeOfLucasCertificate 277577 5 [(2, 3), (13, 1), (17, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_313343 : Nat.Prime 313343 := by
  refine primeOfLucasCertificate 313343 5 [(2, 1), (156671, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_156671, by reduce_mod_char; decide⟩

private theorem prime_314243 : Nat.Prime 314243 := by
  refine primeOfLucasCertificate 314243 2 [(2, 1), (47, 1), (3343, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_3343, by reduce_mod_char; decide⟩

private theorem prime_314771 : Nat.Prime 314771 := by
  refine primeOfLucasCertificate 314771 2 [(2, 1), (5, 1), (31477, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31477, by reduce_mod_char; decide⟩

private theorem prime_318919 : Nat.Prime 318919 := by
  refine primeOfLucasCertificate 318919 6 [(2, 1), (3, 1), (23, 1), (2311, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_2311, by reduce_mod_char; decide⟩

private theorem prime_321961 : Nat.Prime 321961 := by
  refine primeOfLucasCertificate 321961 7 [(2, 3), (3, 1), (5, 1), (2683, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2683, by reduce_mod_char; decide⟩

private theorem prime_325349 : Nat.Prime 325349 := by
  refine primeOfLucasCertificate 325349 2 [(2, 2), (163, 1), (499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩
  · exact ⟨prime_499, by reduce_mod_char; decide⟩

private theorem prime_326153 : Nat.Prime 326153 := by
  refine primeOfLucasCertificate 326153 3 [(2, 3), (59, 1), (691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_691, by reduce_mod_char; decide⟩

private theorem prime_383281 : Nat.Prime 383281 := by
  refine primeOfLucasCertificate 383281 7 [(2, 4), (3, 1), (5, 1), (1597, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1597, by reduce_mod_char; decide⟩

private theorem prime_385321 : Nat.Prime 385321 := by
  refine primeOfLucasCertificate 385321 7 [(2, 3), (3, 1), (5, 1), (13, 2), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_476219 : Nat.Prime 476219 := by
  refine primeOfLucasCertificate 476219 2 [(2, 1), (238109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_238109, by reduce_mod_char; decide⟩

private theorem prime_480937 : Nat.Prime 480937 := by
  refine primeOfLucasCertificate 480937 10 [(2, 3), (3, 1), (29, 1), (691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_691, by reduce_mod_char; decide⟩

private theorem prime_484151 : Nat.Prime 484151 := by
  refine primeOfLucasCertificate 484151 13 [(2, 1), (5, 2), (23, 1), (421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_421, by reduce_mod_char; decide⟩

private theorem prime_485113 : Nat.Prime 485113 := by
  refine primeOfLucasCertificate 485113 5 [(2, 3), (3, 1), (17, 1), (29, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_487457 : Nat.Prime 487457 := by
  refine primeOfLucasCertificate 487457 3 [(2, 5), (15233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_15233, by reduce_mod_char; decide⟩

private theorem prime_626581 : Nat.Prime 626581 := by
  refine primeOfLucasCertificate 626581 2 [(2, 2), (3, 2), (5, 1), (59, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_626687 : Nat.Prime 626687 := by
  refine primeOfLucasCertificate 626687 5 [(2, 1), (313343, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_313343, by reduce_mod_char; decide⟩

private theorem prime_629963 : Nat.Prime 629963 := by
  refine primeOfLucasCertificate 629963 2 [(2, 1), (37, 1), (8513, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_8513, by reduce_mod_char; decide⟩

private theorem prime_634531 : Nat.Prime 634531 := by
  refine primeOfLucasCertificate 634531 7 [(2, 1), (3, 1), (5, 1), (13, 1), (1627, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1627, by reduce_mod_char; decide⟩

private theorem prime_638587 : Nat.Prime 638587 := by
  refine primeOfLucasCertificate 638587 2 [(2, 1), (3, 2), (13, 1), (2729, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_2729, by reduce_mod_char; decide⟩

private theorem prime_643061 : Nat.Prime 643061 := by
  refine primeOfLucasCertificate 643061 2 [(2, 2), (5, 1), (11, 1), (37, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_643493 : Nat.Prime 643493 := by
  refine primeOfLucasCertificate 643493 2 [(2, 2), (19, 1), (8467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_8467, by reduce_mod_char; decide⟩

private theorem prime_644783 : Nat.Prime 644783 := by
  refine primeOfLucasCertificate 644783 5 [(2, 1), (23, 1), (107, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_645641 : Nat.Prime 645641 := by
  refine primeOfLucasCertificate 645641 7 [(2, 3), (5, 1), (16141, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_16141, by reduce_mod_char; decide⟩

private theorem prime_645857 : Nat.Prime 645857 := by
  refine primeOfLucasCertificate 645857 3 [(2, 5), (20183, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_20183, by reduce_mod_char; decide⟩

private theorem prime_652411 : Nat.Prime 652411 := by
  refine primeOfLucasCertificate 652411 2 [(2, 1), (3, 2), (5, 1), (11, 1), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

private theorem prime_653281 : Nat.Prime 653281 := by
  refine primeOfLucasCertificate 653281 7 [(2, 5), (3, 1), (5, 1), (1361, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1361, by reduce_mod_char; decide⟩

private theorem prime_941299 : Nat.Prime 941299 := by
  refine primeOfLucasCertificate 941299 2 [(2, 1), (3, 1), (19, 1), (23, 1), (359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩

private theorem prime_951637 : Nat.Prime 951637 := by
  refine primeOfLucasCertificate 951637 13 [(2, 2), (3, 1), (7, 1), (11329, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11329, by reduce_mod_char; decide⟩

private theorem prime_952753 : Nat.Prime 952753 := by
  refine primeOfLucasCertificate 952753 5 [(2, 4), (3, 1), (23, 1), (863, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_863, by reduce_mod_char; decide⟩

private theorem prime_967663 : Nat.Prime 967663 := by
  refine primeOfLucasCertificate 967663 3 [(2, 1), (3, 2), (53759, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53759, by reduce_mod_char; decide⟩

private theorem prime_969433 : Nat.Prime 969433 := by
  refine primeOfLucasCertificate 969433 5 [(2, 3), (3, 1), (31, 1), (1303, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_1303, by reduce_mod_char; decide⟩

private theorem prime_971683 : Nat.Prime 971683 := by
  refine primeOfLucasCertificate 971683 2 [(2, 1), (3, 1), (161947, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_161947, by reduce_mod_char; decide⟩

private theorem prime_974437 : Nat.Prime 974437 := by
  refine primeOfLucasCertificate 974437 5 [(2, 2), (3, 1), (81203, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_81203, by reduce_mod_char; decide⟩

private theorem prime_976369 : Nat.Prime 976369 := by
  refine primeOfLucasCertificate 976369 29 [(2, 4), (3, 1), (20341, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_20341, by reduce_mod_char; decide⟩

private theorem prime_979273 : Nat.Prime 979273 := by
  refine primeOfLucasCertificate 979273 5 [(2, 3), (3, 2), (7, 1), (29, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_1878791 : Nat.Prime 1878791 := by
  refine primeOfLucasCertificate 1878791 26 [(2, 1), (5, 1), (89, 1), (2111, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_2111, by reduce_mod_char; decide⟩

private theorem prime_1886723 : Nat.Prime 1886723 := by
  refine primeOfLucasCertificate 1886723 2 [(2, 1), (31, 1), (30431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_30431, by reduce_mod_char; decide⟩

private theorem prime_1894643 : Nat.Prime 1894643 := by
  refine primeOfLucasCertificate 1894643 2 [(2, 1), (19, 1), (73, 1), (683, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_683, by reduce_mod_char; decide⟩

private theorem prime_1895609 : Nat.Prime 1895609 := by
  refine primeOfLucasCertificate 1895609 6 [(2, 3), (11, 1), (13, 1), (1657, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1657, by reduce_mod_char; decide⟩

private theorem prime_1898153 : Nat.Prime 1898153 := by
  refine primeOfLucasCertificate 1898153 3 [(2, 3), (17, 2), (821, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_821, by reduce_mod_char; decide⟩

private theorem prime_1899119 : Nat.Prime 1899119 := by
  refine primeOfLucasCertificate 1899119 31 [(2, 1), (13, 1), (73043, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_73043, by reduce_mod_char; decide⟩

private theorem prime_1900709 : Nat.Prime 1900709 := by
  refine primeOfLucasCertificate 1900709 2 [(2, 2), (643, 1), (739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_643, by reduce_mod_char; decide⟩
  · exact ⟨prime_739, by reduce_mod_char; decide⟩

private theorem prime_1902311 : Nat.Prime 1902311 := by
  refine primeOfLucasCertificate 1902311 11 [(2, 1), (5, 1), (181, 1), (1051, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩
  · exact ⟨prime_1051, by reduce_mod_char; decide⟩

private theorem prime_1907729 : Nat.Prime 1907729 := by
  refine primeOfLucasCertificate 1907729 3 [(2, 4), (119233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_119233, by reduce_mod_char; decide⟩

private theorem prime_1909991 : Nat.Prime 1909991 := by
  refine primeOfLucasCertificate 1909991 17 [(2, 1), (5, 1), (389, 1), (491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_389, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩

private theorem prime_1923749 : Nat.Prime 1923749 := by
  refine primeOfLucasCertificate 1923749 2 [(2, 2), (480937, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_480937, by reduce_mod_char; decide⟩

private theorem prime_1929509 : Nat.Prime 1929509 := by
  refine primeOfLucasCertificate 1929509 2 [(2, 2), (7, 1), (137, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_1940453 : Nat.Prime 1940453 := by
  refine primeOfLucasCertificate 1940453 2 [(2, 2), (485113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_485113, by reduce_mod_char; decide⟩

private theorem prime_1956599 : Nat.Prime 1956599 := by
  refine primeOfLucasCertificate 1956599 7 [(2, 1), (7, 1), (17, 1), (8221, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_8221, by reduce_mod_char; decide⟩

private theorem prime_3751219 : Nat.Prime 3751219 := by
  refine primeOfLucasCertificate 3751219 2 [(2, 1), (3, 3), (69467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_69467, by reduce_mod_char; decide⟩

private theorem prime_3751861 : Nat.Prime 3751861 := by
  refine primeOfLucasCertificate 3751861 6 [(2, 2), (3, 1), (5, 1), (7, 1), (8933, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_8933, by reduce_mod_char; decide⟩

private theorem prime_3752477 : Nat.Prime 3752477 := by
  refine primeOfLucasCertificate 3752477 2 [(2, 2), (7, 1), (13, 3), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_3753109 : Nat.Prime 3753109 := by
  refine primeOfLucasCertificate 3753109 6 [(2, 2), (3, 3), (19, 1), (31, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_3753751 : Nat.Prime 3753751 := by
  refine primeOfLucasCertificate 3753751 6 [(2, 1), (3, 1), (5, 4), (7, 1), (11, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_3754397 : Nat.Prime 3754397 := by
  refine primeOfLucasCertificate 3754397 2 [(2, 2), (79, 1), (109, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_3755041 : Nat.Prime 3755041 := by
  refine primeOfLucasCertificate 3755041 7 [(2, 5), (3, 1), (5, 1), (7823, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7823, by reduce_mod_char; decide⟩

private theorem prime_3755677 : Nat.Prime 3755677 := by
  refine primeOfLucasCertificate 3755677 5 [(2, 2), (3, 1), (47, 1), (6659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_6659, by reduce_mod_char; decide⟩

private theorem prime_3756323 : Nat.Prime 3756323 := by
  refine primeOfLucasCertificate 3756323 2 [(2, 1), (53, 1), (35437, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_35437, by reduce_mod_char; decide⟩

private theorem prime_3756947 : Nat.Prime 3756947 := by
  refine primeOfLucasCertificate 3756947 2 [(2, 1), (19, 1), (98867, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_98867, by reduce_mod_char; decide⟩

private theorem prime_3757583 : Nat.Prime 3757583 := by
  refine primeOfLucasCertificate 3757583 5 [(2, 1), (1878791, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1878791, by reduce_mod_char; decide⟩

private theorem prime_3758221 : Nat.Prime 3758221 := by
  refine primeOfLucasCertificate 3758221 6 [(2, 2), (3, 2), (5, 1), (20879, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_20879, by reduce_mod_char; decide⟩

private theorem prime_3758861 : Nat.Prime 3758861 := by
  refine primeOfLucasCertificate 3758861 2 [(2, 2), (5, 1), (7, 1), (26849, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_26849, by reduce_mod_char; decide⟩

private theorem prime_3759487 : Nat.Prime 3759487 := by
  refine primeOfLucasCertificate 3759487 3 [(2, 1), (3, 1), (626581, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_626581, by reduce_mod_char; decide⟩

private theorem prime_3760123 : Nat.Prime 3760123 := by
  refine primeOfLucasCertificate 3760123 3 [(2, 1), (3, 1), (626687, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_626687, by reduce_mod_char; decide⟩

private theorem prime_3760769 : Nat.Prime 3760769 := by
  refine primeOfLucasCertificate 3760769 3 [(2, 7), (11, 1), (2671, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_2671, by reduce_mod_char; decide⟩

private theorem prime_3761413 : Nat.Prime 3761413 := by
  refine primeOfLucasCertificate 3761413 5 [(2, 2), (3, 1), (463, 1), (677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_463, by reduce_mod_char; decide⟩
  · exact ⟨prime_677, by reduce_mod_char; decide⟩

private theorem prime_3762047 : Nat.Prime 3762047 := by
  refine primeOfLucasCertificate 3762047 5 [(2, 1), (53, 1), (35491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_35491, by reduce_mod_char; decide⟩

private theorem prime_3762683 : Nat.Prime 3762683 := by
  refine primeOfLucasCertificate 3762683 2 [(2, 1), (7, 1), (11, 1), (53, 1), (461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_461, by reduce_mod_char; decide⟩

private theorem prime_3763327 : Nat.Prime 3763327 := by
  refine primeOfLucasCertificate 3763327 3 [(2, 1), (3, 1), (7, 1), (89603, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_89603, by reduce_mod_char; decide⟩

private theorem prime_3763937 : Nat.Prime 3763937 := by
  refine primeOfLucasCertificate 3763937 3 [(2, 5), (11, 1), (17, 2), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_3764569 : Nat.Prime 3764569 := by
  refine primeOfLucasCertificate 3764569 11 [(2, 3), (3, 1), (227, 1), (691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩
  · exact ⟨prime_691, by reduce_mod_char; decide⟩

private theorem prime_3765197 : Nat.Prime 3765197 := by
  refine primeOfLucasCertificate 3765197 2 [(2, 2), (941299, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_941299, by reduce_mod_char; decide⟩

private theorem prime_3765833 : Nat.Prime 3765833 := by
  refine primeOfLucasCertificate 3765833 3 [(2, 3), (7, 1), (67247, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_67247, by reduce_mod_char; decide⟩

private theorem prime_3766471 : Nat.Prime 3766471 := by
  refine primeOfLucasCertificate 3766471 3 [(2, 1), (3, 1), (5, 1), (223, 1), (563, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩
  · exact ⟨prime_563, by reduce_mod_char; decide⟩

private theorem prime_3767117 : Nat.Prime 3767117 := by
  refine primeOfLucasCertificate 3767117 2 [(2, 2), (61, 1), (15439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_15439, by reduce_mod_char; decide⟩

private theorem prime_3767741 : Nat.Prime 3767741 := by
  refine primeOfLucasCertificate 3767741 2 [(2, 2), (5, 1), (31, 1), (59, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_3768377 : Nat.Prime 3768377 := by
  refine primeOfLucasCertificate 3768377 3 [(2, 3), (29, 1), (37, 1), (439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩

private theorem prime_3768991 : Nat.Prime 3768991 := by
  refine primeOfLucasCertificate 3768991 7 [(2, 1), (3, 1), (5, 1), (73, 1), (1721, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_1721, by reduce_mod_char; decide⟩

private theorem prime_3769637 : Nat.Prime 3769637 := by
  refine primeOfLucasCertificate 3769637 3 [(2, 2), (13, 1), (72493, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_72493, by reduce_mod_char; decide⟩

private theorem prime_3770281 : Nat.Prime 3770281 := by
  refine primeOfLucasCertificate 3770281 13 [(2, 3), (3, 3), (5, 1), (3491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3491, by reduce_mod_char; decide⟩

private theorem prime_3770917 : Nat.Prime 3770917 := by
  refine primeOfLucasCertificate 3770917 2 [(2, 2), (3, 1), (314243, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_314243, by reduce_mod_char; decide⟩

private theorem prime_3771529 : Nat.Prime 3771529 := by
  refine primeOfLucasCertificate 3771529 13 [(2, 3), (3, 1), (167, 1), (941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩
  · exact ⟨prime_941, by reduce_mod_char; decide⟩

private theorem prime_3772177 : Nat.Prime 3772177 := by
  refine primeOfLucasCertificate 3772177 7 [(2, 4), (3, 1), (89, 1), (883, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_883, by reduce_mod_char; decide⟩

private theorem prime_3772801 : Nat.Prime 3772801 := by
  refine primeOfLucasCertificate 3772801 13 [(2, 7), (3, 2), (5, 2), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_3773447 : Nat.Prime 3773447 := by
  refine primeOfLucasCertificate 3773447 5 [(2, 1), (1886723, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1886723, by reduce_mod_char; decide⟩

private theorem prime_3774079 : Nat.Prime 3774079 := by
  refine primeOfLucasCertificate 3774079 3 [(2, 1), (3, 2), (7, 2), (11, 1), (389, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_389, by reduce_mod_char; decide⟩

private theorem prime_3774709 : Nat.Prime 3774709 := by
  refine primeOfLucasCertificate 3774709 2 [(2, 2), (3, 3), (7, 1), (4993, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_4993, by reduce_mod_char; decide⟩

private theorem prime_3775339 : Nat.Prime 3775339 := by
  refine primeOfLucasCertificate 3775339 2 [(2, 1), (3, 2), (7, 1), (19, 2), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_3775987 : Nat.Prime 3775987 := by
  refine primeOfLucasCertificate 3775987 2 [(2, 1), (3, 2), (31, 1), (67, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_3776609 : Nat.Prime 3776609 := by
  refine primeOfLucasCertificate 3776609 3 [(2, 5), (11, 1), (10729, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_10729, by reduce_mod_char; decide⟩

private theorem prime_3777253 : Nat.Prime 3777253 := by
  refine primeOfLucasCertificate 3777253 2 [(2, 2), (3, 1), (314771, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_314771, by reduce_mod_char; decide⟩

private theorem prime_3777901 : Nat.Prime 3777901 := by
  refine primeOfLucasCertificate 3777901 10 [(2, 2), (3, 1), (5, 2), (7, 2), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_3778531 : Nat.Prime 3778531 := by
  refine primeOfLucasCertificate 3778531 2 [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (947, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_947, by reduce_mod_char; decide⟩

private theorem prime_3779161 : Nat.Prime 3779161 := by
  refine primeOfLucasCertificate 3779161 31 [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_409, by reduce_mod_char; decide⟩

private theorem prime_3779779 : Nat.Prime 3779779 := by
  refine primeOfLucasCertificate 3779779 2 [(2, 1), (3, 1), (629963, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_629963, by reduce_mod_char; decide⟩

private theorem prime_3780407 : Nat.Prime 3780407 := by
  refine primeOfLucasCertificate 3780407 7 [(2, 1), (7, 1), (270029, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_270029, by reduce_mod_char; decide⟩

private theorem prime_3781007 : Nat.Prime 3781007 := by
  refine primeOfLucasCertificate 3781007 5 [(2, 1), (883, 1), (2141, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_883, by reduce_mod_char; decide⟩
  · exact ⟨prime_2141, by reduce_mod_char; decide⟩

private theorem prime_3781649 : Nat.Prime 3781649 := by
  refine primeOfLucasCertificate 3781649 3 [(2, 4), (13, 1), (18181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_18181, by reduce_mod_char; decide⟩

private theorem prime_3782297 : Nat.Prime 3782297 := by
  refine primeOfLucasCertificate 3782297 3 [(2, 3), (7, 1), (17, 1), (29, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_3782939 : Nat.Prime 3782939 := by
  refine primeOfLucasCertificate 3782939 2 [(2, 1), (19, 1), (99551, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_99551, by reduce_mod_char; decide⟩

private theorem prime_3783551 : Nat.Prime 3783551 := by
  refine primeOfLucasCertificate 3783551 7 [(2, 1), (5, 2), (31, 1), (2441, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_2441, by reduce_mod_char; decide⟩

private theorem prime_3784199 : Nat.Prime 3784199 := by
  refine primeOfLucasCertificate 3784199 11 [(2, 1), (11, 1), (172009, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_172009, by reduce_mod_char; decide⟩

private theorem prime_3784813 : Nat.Prime 3784813 := by
  refine primeOfLucasCertificate 3784813 5 [(2, 2), (3, 1), (17, 1), (18553, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_18553, by reduce_mod_char; decide⟩

private theorem prime_3785459 : Nat.Prime 3785459 := by
  refine primeOfLucasCertificate 3785459 2 [(2, 1), (17, 1), (111337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_111337, by reduce_mod_char; decide⟩

private theorem prime_3786091 : Nat.Prime 3786091 := by
  refine primeOfLucasCertificate 3786091 10 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 2), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_3786703 : Nat.Prime 3786703 := by
  refine primeOfLucasCertificate 3786703 3 [(2, 1), (3, 1), (457, 1), (1381, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_457, by reduce_mod_char; decide⟩
  · exact ⟨prime_1381, by reduce_mod_char; decide⟩

private theorem prime_3787351 : Nat.Prime 3787351 := by
  refine primeOfLucasCertificate 3787351 3 [(2, 1), (3, 1), (5, 2), (7, 1), (3607, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3607, by reduce_mod_char; decide⟩

private theorem prime_3787997 : Nat.Prime 3787997 := by
  refine primeOfLucasCertificate 3787997 2 [(2, 2), (131, 1), (7229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_7229, by reduce_mod_char; decide⟩

private theorem prime_3788639 : Nat.Prime 3788639 := by
  refine primeOfLucasCertificate 3788639 7 [(2, 1), (7, 1), (19, 1), (14243, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_14243, by reduce_mod_char; decide⟩

private theorem prime_3789287 : Nat.Prime 3789287 := by
  refine primeOfLucasCertificate 3789287 5 [(2, 1), (1894643, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1894643, by reduce_mod_char; decide⟩

private theorem prime_3789931 : Nat.Prime 3789931 := by
  refine primeOfLucasCertificate 3789931 13 [(2, 1), (3, 1), (5, 1), (19, 1), (61, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_3790571 : Nat.Prime 3790571 := by
  refine primeOfLucasCertificate 3790571 2 [(2, 1), (5, 1), (7, 1), (54151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_54151, by reduce_mod_char; decide⟩

private theorem prime_3791219 : Nat.Prime 3791219 := by
  refine primeOfLucasCertificate 3791219 2 [(2, 1), (1895609, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1895609, by reduce_mod_char; decide⟩

private theorem prime_3791863 : Nat.Prime 3791863 := by
  refine primeOfLucasCertificate 3791863 3 [(2, 1), (3, 2), (210659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_210659, by reduce_mod_char; decide⟩

private theorem prime_3792511 : Nat.Prime 3792511 := by
  refine primeOfLucasCertificate 3792511 3 [(2, 1), (3, 2), (5, 1), (42139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_42139, by reduce_mod_char; decide⟩

private theorem prime_3793133 : Nat.Prime 3793133 := by
  refine primeOfLucasCertificate 3793133 2 [(2, 2), (7, 1), (135469, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_135469, by reduce_mod_char; decide⟩

private theorem prime_3793763 : Nat.Prime 3793763 := by
  refine primeOfLucasCertificate 3793763 2 [(2, 1), (7, 1), (101, 1), (2683, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_2683, by reduce_mod_char; decide⟩

private theorem prime_3794377 : Nat.Prime 3794377 := by
  refine primeOfLucasCertificate 3794377 5 [(2, 3), (3, 1), (19, 1), (53, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_3795013 : Nat.Prime 3795013 := by
  refine primeOfLucasCertificate 3795013 2 [(2, 2), (3, 4), (13, 1), (17, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_3795661 : Nat.Prime 3795661 := by
  refine primeOfLucasCertificate 3795661 6 [(2, 2), (3, 5), (5, 1), (11, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_3796307 : Nat.Prime 3796307 := by
  refine primeOfLucasCertificate 3796307 2 [(2, 1), (1898153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1898153, by reduce_mod_char; decide⟩

private theorem prime_3796951 : Nat.Prime 3796951 := by
  refine primeOfLucasCertificate 3796951 12 [(2, 1), (3, 1), (5, 2), (17, 1), (1489, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1489, by reduce_mod_char; decide⟩

private theorem prime_3797597 : Nat.Prime 3797597 := by
  refine primeOfLucasCertificate 3797597 2 [(2, 2), (11, 1), (17, 1), (5077, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_5077, by reduce_mod_char; decide⟩

private theorem prime_3798239 : Nat.Prime 3798239 := by
  refine primeOfLucasCertificate 3798239 7 [(2, 1), (1899119, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1899119, by reduce_mod_char; decide⟩

private theorem prime_3798889 : Nat.Prime 3798889 := by
  refine primeOfLucasCertificate 3798889 14 [(2, 3), (3, 1), (17, 1), (9311, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_9311, by reduce_mod_char; decide⟩

private theorem prime_3799513 : Nat.Prime 3799513 := by
  refine primeOfLucasCertificate 3799513 5 [(2, 3), (3, 2), (113, 1), (467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_467, by reduce_mod_char; decide⟩

private theorem prime_3800149 : Nat.Prime 3800149 := by
  refine primeOfLucasCertificate 3800149 10 [(2, 2), (3, 1), (11, 1), (28789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_28789, by reduce_mod_char; decide⟩

private theorem prime_3800777 : Nat.Prime 3800777 := by
  refine primeOfLucasCertificate 3800777 3 [(2, 3), (7, 1), (67, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_3801419 : Nat.Prime 3801419 := by
  refine primeOfLucasCertificate 3801419 2 [(2, 1), (1900709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1900709, by reduce_mod_char; decide⟩

private theorem prime_3802037 : Nat.Prime 3802037 := by
  refine primeOfLucasCertificate 3802037 2 [(2, 2), (7, 1), (135787, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_135787, by reduce_mod_char; decide⟩

private theorem prime_3802681 : Nat.Prime 3802681 := by
  refine primeOfLucasCertificate 3802681 19 [(2, 3), (3, 3), (5, 1), (7, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_3803329 : Nat.Prime 3803329 := by
  refine primeOfLucasCertificate 3803329 11 [(2, 6), (3, 3), (31, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_3803977 : Nat.Prime 3803977 := by
  refine primeOfLucasCertificate 3803977 13 [(2, 3), (3, 3), (11, 1), (1601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1601, by reduce_mod_char; decide⟩

private theorem prime_3804623 : Nat.Prime 3804623 := by
  refine primeOfLucasCertificate 3804623 5 [(2, 1), (1902311, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1902311, by reduce_mod_char; decide⟩

private theorem prime_3805273 : Nat.Prime 3805273 := by
  refine primeOfLucasCertificate 3805273 7 [(2, 3), (3, 3), (79, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_3805903 : Nat.Prime 3805903 := by
  refine primeOfLucasCertificate 3805903 3 [(2, 1), (3, 2), (23, 1), (29, 1), (317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩

private theorem prime_3806549 : Nat.Prime 3806549 := by
  refine primeOfLucasCertificate 3806549 2 [(2, 2), (951637, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_951637, by reduce_mod_char; decide⟩

private theorem prime_3807187 : Nat.Prime 3807187 := by
  refine primeOfLucasCertificate 3807187 5 [(2, 1), (3, 1), (634531, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_634531, by reduce_mod_char; decide⟩

private theorem prime_3807833 : Nat.Prime 3807833 := by
  refine primeOfLucasCertificate 3807833 3 [(2, 3), (7, 1), (97, 1), (701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_701, by reduce_mod_char; decide⟩

private theorem prime_3808477 : Nat.Prime 3808477 := by
  refine primeOfLucasCertificate 3808477 2 [(2, 2), (3, 2), (7, 2), (17, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_3809123 : Nat.Prime 3809123 := by
  refine primeOfLucasCertificate 3809123 5 [(2, 1), (17, 1), (23, 1), (4871, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_4871, by reduce_mod_char; decide⟩

private theorem prime_3809753 : Nat.Prime 3809753 := by
  refine primeOfLucasCertificate 3809753 3 [(2, 3), (476219, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_476219, by reduce_mod_char; decide⟩

private theorem prime_3810403 : Nat.Prime 3810403 := by
  refine primeOfLucasCertificate 3810403 2 [(2, 1), (3, 4), (43, 1), (547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_547, by reduce_mod_char; decide⟩

private theorem prime_3811013 : Nat.Prime 3811013 := by
  refine primeOfLucasCertificate 3811013 2 [(2, 2), (952753, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_952753, by reduce_mod_char; decide⟩

private theorem prime_3811657 : Nat.Prime 3811657 := by
  refine primeOfLucasCertificate 3811657 5 [(2, 3), (3, 1), (241, 1), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

private theorem prime_3812269 : Nat.Prime 3812269 := by
  refine primeOfLucasCertificate 3812269 2 [(2, 2), (3, 1), (269, 1), (1181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩
  · exact ⟨prime_1181, by reduce_mod_char; decide⟩

private theorem prime_3812911 : Nat.Prime 3812911 := by
  refine primeOfLucasCertificate 3812911 6 [(2, 1), (3, 1), (5, 1), (149, 1), (853, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩
  · exact ⟨prime_853, by reduce_mod_char; decide⟩

private theorem prime_3813539 : Nat.Prime 3813539 := by
  refine primeOfLucasCertificate 3813539 2 [(2, 1), (23, 1), (82903, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_82903, by reduce_mod_char; decide⟩

private theorem prime_3814183 : Nat.Prime 3814183 := by
  refine primeOfLucasCertificate 3814183 3 [(2, 1), (3, 3), (23, 1), (37, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_3814813 : Nat.Prime 3814813 := by
  refine primeOfLucasCertificate 3814813 2 [(2, 2), (3, 2), (105967, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_105967, by reduce_mod_char; decide⟩

private theorem prime_3815459 : Nat.Prime 3815459 := by
  refine primeOfLucasCertificate 3815459 2 [(2, 1), (1907729, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1907729, by reduce_mod_char; decide⟩

private theorem prime_3816107 : Nat.Prime 3816107 := by
  refine primeOfLucasCertificate 3816107 2 [(2, 1), (7, 1), (37, 1), (53, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_3816737 : Nat.Prime 3816737 := by
  refine primeOfLucasCertificate 3816737 3 [(2, 5), (7, 1), (11, 1), (1549, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1549, by reduce_mod_char; decide⟩

private theorem prime_3817381 : Nat.Prime 3817381 := by
  refine primeOfLucasCertificate 3817381 10 [(2, 2), (3, 1), (5, 1), (7, 1), (61, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_3818033 : Nat.Prime 3818033 := by
  refine primeOfLucasCertificate 3818033 3 [(2, 4), (238627, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_238627, by reduce_mod_char; decide⟩

private theorem prime_3818681 : Nat.Prime 3818681 := by
  refine primeOfLucasCertificate 3818681 3 [(2, 3), (5, 1), (95467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_95467, by reduce_mod_char; decide⟩

private theorem prime_3819331 : Nat.Prime 3819331 := by
  refine primeOfLucasCertificate 3819331 3 [(2, 1), (3, 2), (5, 1), (42437, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_42437, by reduce_mod_char; decide⟩

private theorem prime_3819983 : Nat.Prime 3819983 := by
  refine primeOfLucasCertificate 3819983 5 [(2, 1), (1909991, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1909991, by reduce_mod_char; decide⟩

private theorem prime_3820627 : Nat.Prime 3820627 := by
  refine primeOfLucasCertificate 3820627 2 [(2, 1), (3, 2), (31, 1), (41, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_3821273 : Nat.Prime 3821273 := by
  refine primeOfLucasCertificate 3821273 5 [(2, 3), (7, 1), (13, 1), (29, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_3821911 : Nat.Prime 3821911 := by
  refine primeOfLucasCertificate 3821911 3 [(2, 1), (3, 1), (5, 1), (23, 1), (29, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_3822541 : Nat.Prime 3822541 := by
  refine primeOfLucasCertificate 3822541 6 [(2, 2), (3, 1), (5, 1), (63709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_63709, by reduce_mod_char; decide⟩

private theorem prime_3823187 : Nat.Prime 3823187 := by
  refine primeOfLucasCertificate 3823187 2 [(2, 1), (29, 2), (2273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_2273, by reduce_mod_char; decide⟩

private theorem prime_3823811 : Nat.Prime 3823811 := by
  refine primeOfLucasCertificate 3823811 6 [(2, 1), (5, 1), (17, 1), (83, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_3824461 : Nat.Prime 3824461 := by
  refine primeOfLucasCertificate 3824461 6 [(2, 2), (3, 2), (5, 1), (21247, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_21247, by reduce_mod_char; decide⟩

private theorem prime_3825109 : Nat.Prime 3825109 := by
  refine primeOfLucasCertificate 3825109 2 [(2, 2), (3, 2), (7, 1), (43, 1), (353, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩

private theorem prime_3825743 : Nat.Prime 3825743 := by
  refine primeOfLucasCertificate 3825743 5 [(2, 1), (251, 1), (7621, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩
  · exact ⟨prime_7621, by reduce_mod_char; decide⟩

private theorem prime_3826393 : Nat.Prime 3826393 := by
  refine primeOfLucasCertificate 3826393 5 [(2, 3), (3, 1), (31, 1), (37, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_3827029 : Nat.Prime 3827029 := by
  refine primeOfLucasCertificate 3827029 2 [(2, 2), (3, 1), (318919, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_318919, by reduce_mod_char; decide⟩

private theorem prime_3827671 : Nat.Prime 3827671 := by
  refine primeOfLucasCertificate 3827671 12 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (1657, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1657, by reduce_mod_char; decide⟩

private theorem prime_3828311 : Nat.Prime 3828311 := by
  refine primeOfLucasCertificate 3828311 7 [(2, 1), (5, 1), (19, 1), (20149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_20149, by reduce_mod_char; decide⟩

private theorem prime_3828953 : Nat.Prime 3828953 := by
  refine primeOfLucasCertificate 3828953 3 [(2, 3), (109, 1), (4391, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩
  · exact ⟨prime_4391, by reduce_mod_char; decide⟩

private theorem prime_3829603 : Nat.Prime 3829603 := by
  refine primeOfLucasCertificate 3829603 2 [(2, 1), (3, 1), (7, 1), (19, 1), (4799, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_4799, by reduce_mod_char; decide⟩

private theorem prime_3830243 : Nat.Prime 3830243 := by
  refine primeOfLucasCertificate 3830243 5 [(2, 1), (13, 1), (179, 1), (823, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩
  · exact ⟨prime_823, by reduce_mod_char; decide⟩

private theorem prime_3830891 : Nat.Prime 3830891 := by
  refine primeOfLucasCertificate 3830891 2 [(2, 1), (5, 1), (7, 1), (54727, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_54727, by reduce_mod_char; decide⟩

private theorem prime_3831523 : Nat.Prime 3831523 := by
  refine primeOfLucasCertificate 3831523 2 [(2, 1), (3, 1), (638587, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_638587, by reduce_mod_char; decide⟩

private theorem prime_3832163 : Nat.Prime 3832163 := by
  refine primeOfLucasCertificate 3832163 2 [(2, 1), (89, 1), (21529, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_21529, by reduce_mod_char; decide⟩

private theorem prime_3832811 : Nat.Prime 3832811 := by
  refine primeOfLucasCertificate 3832811 6 [(2, 1), (5, 1), (383281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_383281, by reduce_mod_char; decide⟩

private theorem prime_3833443 : Nat.Prime 3833443 := by
  refine primeOfLucasCertificate 3833443 2 [(2, 1), (3, 2), (212969, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_212969, by reduce_mod_char; decide⟩

private theorem prime_3834091 : Nat.Prime 3834091 := by
  refine primeOfLucasCertificate 3834091 2 [(2, 1), (3, 2), (5, 1), (13, 1), (29, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_3834703 : Nat.Prime 3834703 := by
  refine primeOfLucasCertificate 3834703 3 [(2, 1), (3, 4), (23671, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23671, by reduce_mod_char; decide⟩

private theorem prime_3835343 : Nat.Prime 3835343 := by
  refine primeOfLucasCertificate 3835343 5 [(2, 1), (7, 1), (23, 1), (43, 1), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_3835991 : Nat.Prime 3835991 := by
  refine primeOfLucasCertificate 3835991 11 [(2, 1), (5, 1), (167, 1), (2297, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩
  · exact ⟨prime_2297, by reduce_mod_char; decide⟩

private theorem prime_3836639 : Nat.Prime 3836639 := by
  refine primeOfLucasCertificate 3836639 7 [(2, 1), (13, 2), (11351, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_11351, by reduce_mod_char; decide⟩

private theorem prime_3837289 : Nat.Prime 3837289 := by
  refine primeOfLucasCertificate 3837289 23 [(2, 3), (3, 1), (7, 2), (13, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_3837923 : Nat.Prime 3837923 := by
  refine primeOfLucasCertificate 3837923 2 [(2, 1), (11, 1), (43, 1), (4057, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_4057, by reduce_mod_char; decide⟩

private theorem prime_3838561 : Nat.Prime 3838561 := by
  refine primeOfLucasCertificate 3838561 14 [(2, 5), (3, 1), (5, 1), (11, 1), (727, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_727, by reduce_mod_char; decide⟩

private theorem prime_3839203 : Nat.Prime 3839203 := by
  refine primeOfLucasCertificate 3839203 2 [(2, 1), (3, 2), (213289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_213289, by reduce_mod_char; decide⟩

private theorem prime_3839851 : Nat.Prime 3839851 := by
  refine primeOfLucasCertificate 3839851 3 [(2, 1), (3, 2), (5, 2), (7, 1), (23, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_3840503 : Nat.Prime 3840503 := by
  refine primeOfLucasCertificate 3840503 5 [(2, 1), (43, 1), (44657, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_44657, by reduce_mod_char; decide⟩

private theorem prime_3841153 : Nat.Prime 3841153 := by
  refine primeOfLucasCertificate 3841153 5 [(2, 7), (3, 1), (7, 1), (1429, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1429, by reduce_mod_char; decide⟩

private theorem prime_3841807 : Nat.Prime 3841807 := by
  refine primeOfLucasCertificate 3841807 3 [(2, 1), (3, 1), (251, 1), (2551, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩
  · exact ⟨prime_2551, by reduce_mod_char; decide⟩

private theorem prime_3842431 : Nat.Prime 3842431 := by
  refine primeOfLucasCertificate 3842431 3 [(2, 1), (3, 1), (5, 1), (263, 1), (487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩
  · exact ⟨prime_487, by reduce_mod_char; decide⟩

private theorem prime_3843067 : Nat.Prime 3843067 := by
  refine primeOfLucasCertificate 3843067 5 [(2, 1), (3, 1), (83, 1), (7717, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_7717, by reduce_mod_char; decide⟩

private theorem prime_3843713 : Nat.Prime 3843713 := by
  refine primeOfLucasCertificate 3843713 3 [(2, 7), (30029, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_30029, by reduce_mod_char; decide⟩

private theorem prime_3844343 : Nat.Prime 3844343 := by
  refine primeOfLucasCertificate 3844343 5 [(2, 1), (61, 1), (31511, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_31511, by reduce_mod_char; decide⟩

private theorem prime_3844987 : Nat.Prime 3844987 := by
  refine primeOfLucasCertificate 3844987 2 [(2, 1), (3, 1), (509, 1), (1259, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩
  · exact ⟨prime_1259, by reduce_mod_char; decide⟩

private theorem prime_3845593 : Nat.Prime 3845593 := by
  refine primeOfLucasCertificate 3845593 13 [(2, 3), (3, 2), (53411, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53411, by reduce_mod_char; decide⟩

private theorem prime_3846247 : Nat.Prime 3846247 := by
  refine primeOfLucasCertificate 3846247 3 [(2, 1), (3, 1), (19, 1), (33739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_33739, by reduce_mod_char; decide⟩

private theorem prime_3846877 : Nat.Prime 3846877 := by
  refine primeOfLucasCertificate 3846877 6 [(2, 2), (3, 1), (11, 1), (151, 1), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_3847499 : Nat.Prime 3847499 := by
  refine primeOfLucasCertificate 3847499 2 [(2, 1), (1923749, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1923749, by reduce_mod_char; decide⟩

private theorem prime_3848101 : Nat.Prime 3848101 := by
  refine primeOfLucasCertificate 3848101 7 [(2, 2), (3, 1), (5, 2), (101, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_3848753 : Nat.Prime 3848753 := by
  refine primeOfLucasCertificate 3848753 3 [(2, 4), (41, 1), (5867, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_5867, by reduce_mod_char; decide⟩

private theorem prime_3849401 : Nat.Prime 3849401 := by
  refine primeOfLucasCertificate 3849401 3 [(2, 3), (5, 2), (19, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_3850043 : Nat.Prime 3850043 := by
  refine primeOfLucasCertificate 3850043 5 [(2, 1), (7, 1), (275003, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_275003, by reduce_mod_char; decide⟩

private theorem prime_3850661 : Nat.Prime 3850661 := by
  refine primeOfLucasCertificate 3850661 2 [(2, 2), (5, 1), (11, 1), (23, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_3851303 : Nat.Prime 3851303 := by
  refine primeOfLucasCertificate 3851303 5 [(2, 1), (7, 2), (13, 1), (3023, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_3023, by reduce_mod_char; decide⟩

private theorem prime_3851923 : Nat.Prime 3851923 := by
  refine primeOfLucasCertificate 3851923 3 [(2, 1), (3, 1), (37, 1), (17351, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_17351, by reduce_mod_char; decide⟩

private theorem prime_3852559 : Nat.Prime 3852559 := by
  refine primeOfLucasCertificate 3852559 3 [(2, 1), (3, 2), (214031, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_214031, by reduce_mod_char; decide⟩

private theorem prime_3853211 : Nat.Prime 3853211 := by
  refine primeOfLucasCertificate 3853211 2 [(2, 1), (5, 1), (385321, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_385321, by reduce_mod_char; decide⟩

private theorem prime_3853853 : Nat.Prime 3853853 := by
  refine primeOfLucasCertificate 3853853 2 [(2, 2), (181, 1), (5323, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩
  · exact ⟨prime_5323, by reduce_mod_char; decide⟩

private theorem prime_3854497 : Nat.Prime 3854497 := by
  refine primeOfLucasCertificate 3854497 5 [(2, 5), (3, 1), (40151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_40151, by reduce_mod_char; decide⟩

private theorem prime_3855151 : Nat.Prime 3855151 := by
  refine primeOfLucasCertificate 3855151 6 [(2, 1), (3, 2), (5, 2), (13, 1), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

private theorem prime_3855799 : Nat.Prime 3855799 := by
  refine primeOfLucasCertificate 3855799 17 [(2, 1), (3, 2), (214211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_214211, by reduce_mod_char; decide⟩

private theorem prime_3856451 : Nat.Prime 3856451 := by
  refine primeOfLucasCertificate 3856451 7 [(2, 1), (5, 2), (13, 1), (17, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

private theorem prime_3857081 : Nat.Prime 3857081 := by
  refine primeOfLucasCertificate 3857081 3 [(2, 3), (5, 1), (211, 1), (457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩
  · exact ⟨prime_457, by reduce_mod_char; decide⟩

private theorem prime_3857723 : Nat.Prime 3857723 := by
  refine primeOfLucasCertificate 3857723 2 [(2, 1), (11, 2), (19, 1), (839, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_839, by reduce_mod_char; decide⟩

private theorem prime_3858367 : Nat.Prime 3858367 := by
  refine primeOfLucasCertificate 3858367 5 [(2, 1), (3, 1), (643061, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_643061, by reduce_mod_char; decide⟩

private theorem prime_3859019 : Nat.Prime 3859019 := by
  refine primeOfLucasCertificate 3859019 2 [(2, 1), (1929509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1929509, by reduce_mod_char; decide⟩

private theorem prime_3859673 : Nat.Prime 3859673 := by
  refine primeOfLucasCertificate 3859673 5 [(2, 3), (53, 1), (9103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_9103, by reduce_mod_char; decide⟩

private theorem prime_3860317 : Nat.Prime 3860317 := by
  refine primeOfLucasCertificate 3860317 5 [(2, 2), (3, 2), (157, 1), (683, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩
  · exact ⟨prime_683, by reduce_mod_char; decide⟩

private theorem prime_3860959 : Nat.Prime 3860959 := by
  refine primeOfLucasCertificate 3860959 3 [(2, 1), (3, 1), (643493, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_643493, by reduce_mod_char; decide⟩

private theorem prime_3861607 : Nat.Prime 3861607 := by
  refine primeOfLucasCertificate 3861607 6 [(2, 1), (3, 1), (7, 1), (91943, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_91943, by reduce_mod_char; decide⟩

private theorem prime_3862253 : Nat.Prime 3862253 := by
  refine primeOfLucasCertificate 3862253 2 [(2, 2), (23, 1), (41981, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_41981, by reduce_mod_char; decide⟩

private theorem prime_3862891 : Nat.Prime 3862891 := by
  refine primeOfLucasCertificate 3862891 3 [(2, 1), (3, 4), (5, 1), (19, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_3863533 : Nat.Prime 3863533 := by
  refine primeOfLucasCertificate 3863533 5 [(2, 2), (3, 1), (321961, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_321961, by reduce_mod_char; decide⟩

private theorem prime_3864187 : Nat.Prime 3864187 := by
  refine primeOfLucasCertificate 3864187 3 [(2, 1), (3, 5), (7951, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7951, by reduce_mod_char; decide⟩

private theorem prime_3864841 : Nat.Prime 3864841 := by
  refine primeOfLucasCertificate 3864841 17 [(2, 3), (3, 1), (5, 1), (7, 1), (43, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_3865481 : Nat.Prime 3865481 := by
  refine primeOfLucasCertificate 3865481 3 [(2, 3), (5, 1), (41, 1), (2357, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_2357, by reduce_mod_char; decide⟩

private theorem prime_3866117 : Nat.Prime 3866117 := by
  refine primeOfLucasCertificate 3866117 2 [(2, 2), (23, 1), (42023, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_42023, by reduce_mod_char; decide⟩

private theorem prime_3866767 : Nat.Prime 3866767 := by
  refine primeOfLucasCertificate 3866767 3 [(2, 1), (3, 1), (19, 1), (107, 1), (317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩

private theorem prime_3867421 : Nat.Prime 3867421 := by
  refine primeOfLucasCertificate 3867421 2 [(2, 2), (3, 1), (5, 1), (43, 1), (1499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_1499, by reduce_mod_char; decide⟩

private theorem prime_3868057 : Nat.Prime 3868057 := by
  refine primeOfLucasCertificate 3868057 5 [(2, 3), (3, 2), (31, 1), (1733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_1733, by reduce_mod_char; decide⟩

private theorem prime_3868699 : Nat.Prime 3868699 := by
  refine primeOfLucasCertificate 3868699 7 [(2, 1), (3, 1), (644783, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_644783, by reduce_mod_char; decide⟩

private theorem prime_3869351 : Nat.Prime 3869351 := by
  refine primeOfLucasCertificate 3869351 13 [(2, 1), (5, 2), (19, 1), (4073, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_4073, by reduce_mod_char; decide⟩

private theorem prime_3870001 : Nat.Prime 3870001 := by
  refine primeOfLucasCertificate 3870001 13 [(2, 4), (3, 2), (5, 4), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_3870653 : Nat.Prime 3870653 := by
  refine primeOfLucasCertificate 3870653 2 [(2, 2), (967663, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_967663, by reduce_mod_char; decide⟩

private theorem prime_3871303 : Nat.Prime 3871303 := by
  refine primeOfLucasCertificate 3871303 5 [(2, 1), (3, 1), (41, 1), (15737, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_15737, by reduce_mod_char; decide⟩

private theorem prime_3871921 : Nat.Prime 3871921 := by
  refine primeOfLucasCertificate 3871921 37 [(2, 4), (3, 1), (5, 1), (13, 1), (17, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_3872567 : Nat.Prime 3872567 := by
  refine primeOfLucasCertificate 3872567 5 [(2, 1), (17, 1), (113899, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_113899, by reduce_mod_char; decide⟩

private theorem prime_3873209 : Nat.Prime 3873209 := by
  refine primeOfLucasCertificate 3873209 3 [(2, 3), (484151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_484151, by reduce_mod_char; decide⟩

private theorem prime_3873847 : Nat.Prime 3873847 := by
  refine primeOfLucasCertificate 3873847 5 [(2, 1), (3, 1), (645641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_645641, by reduce_mod_char; decide⟩

private theorem prime_3874501 : Nat.Prime 3874501 := by
  refine primeOfLucasCertificate 3874501 13 [(2, 2), (3, 3), (5, 3), (7, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_3875143 : Nat.Prime 3875143 := by
  refine primeOfLucasCertificate 3875143 3 [(2, 1), (3, 1), (645857, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_645857, by reduce_mod_char; decide⟩

private theorem prime_3875797 : Nat.Prime 3875797 := by
  refine primeOfLucasCertificate 3875797 2 [(2, 2), (3, 3), (17, 1), (2111, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_2111, by reduce_mod_char; decide⟩

private theorem prime_3876449 : Nat.Prime 3876449 := by
  refine primeOfLucasCertificate 3876449 3 [(2, 5), (121139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_121139, by reduce_mod_char; decide⟩

private theorem prime_3877079 : Nat.Prime 3877079 := by
  refine primeOfLucasCertificate 3877079 13 [(2, 1), (223, 1), (8693, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩
  · exact ⟨prime_8693, by reduce_mod_char; decide⟩

private theorem prime_3877733 : Nat.Prime 3877733 := by
  refine primeOfLucasCertificate 3877733 2 [(2, 2), (969433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_969433, by reduce_mod_char; decide⟩

private theorem prime_3878389 : Nat.Prime 3878389 := by
  refine primeOfLucasCertificate 3878389 6 [(2, 2), (3, 3), (35911, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_35911, by reduce_mod_char; decide⟩

private theorem prime_3879023 : Nat.Prime 3879023 := by
  refine primeOfLucasCertificate 3879023 5 [(2, 1), (7, 1), (277073, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_277073, by reduce_mod_char; decide⟩

private theorem prime_3879679 : Nat.Prime 3879679 := by
  refine primeOfLucasCertificate 3879679 3 [(2, 1), (3, 1), (11, 1), (29, 1), (2027, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_2027, by reduce_mod_char; decide⟩

private theorem prime_3880259 : Nat.Prime 3880259 := by
  refine primeOfLucasCertificate 3880259 2 [(2, 1), (29, 1), (149, 1), (449, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩
  · exact ⟨prime_449, by reduce_mod_char; decide⟩

private theorem prime_3880907 : Nat.Prime 3880907 := by
  refine primeOfLucasCertificate 3880907 2 [(2, 1), (1940453, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1940453, by reduce_mod_char; decide⟩

private theorem prime_3881543 : Nat.Prime 3881543 := by
  refine primeOfLucasCertificate 3881543 5 [(2, 1), (7, 1), (17, 1), (47, 1), (347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_347, by reduce_mod_char; decide⟩

private theorem prime_3882191 : Nat.Prime 3882191 := by
  refine primeOfLucasCertificate 3882191 11 [(2, 1), (5, 1), (13, 1), (29863, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_29863, by reduce_mod_char; decide⟩

private theorem prime_3882841 : Nat.Prime 3882841 := by
  refine primeOfLucasCertificate 3882841 11 [(2, 3), (3, 1), (5, 1), (13, 1), (19, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_3883493 : Nat.Prime 3883493 := by
  refine primeOfLucasCertificate 3883493 2 [(2, 2), (97, 1), (10009, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_10009, by reduce_mod_char; decide⟩

private theorem prime_3884141 : Nat.Prime 3884141 := by
  refine primeOfLucasCertificate 3884141 2 [(2, 2), (5, 1), (13, 1), (14939, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_14939, by reduce_mod_char; decide⟩

private theorem prime_3884767 : Nat.Prime 3884767 := by
  refine primeOfLucasCertificate 3884767 6 [(2, 1), (3, 1), (587, 1), (1103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_587, by reduce_mod_char; decide⟩
  · exact ⟨prime_1103, by reduce_mod_char; decide⟩

private theorem prime_3885421 : Nat.Prime 3885421 := by
  refine primeOfLucasCertificate 3885421 2 [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (29, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_3886079 : Nat.Prime 3886079 := by
  refine primeOfLucasCertificate 3886079 7 [(2, 1), (7, 1), (277577, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_277577, by reduce_mod_char; decide⟩

private theorem prime_3886733 : Nat.Prime 3886733 := by
  refine primeOfLucasCertificate 3886733 2 [(2, 2), (971683, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_971683, by reduce_mod_char; decide⟩

private theorem prime_3887383 : Nat.Prime 3887383 := by
  refine primeOfLucasCertificate 3887383 3 [(2, 1), (3, 1), (257, 1), (2521, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩
  · exact ⟨prime_2521, by reduce_mod_char; decide⟩

private theorem prime_3888029 : Nat.Prime 3888029 := by
  refine primeOfLucasCertificate 3888029 2 [(2, 2), (47, 1), (20681, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_20681, by reduce_mod_char; decide⟩

private theorem prime_3888683 : Nat.Prime 3888683 := by
  refine primeOfLucasCertificate 3888683 5 [(2, 1), (7, 1), (17, 1), (16339, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_16339, by reduce_mod_char; decide⟩

private theorem prime_3889337 : Nat.Prime 3889337 := by
  refine primeOfLucasCertificate 3889337 3 [(2, 3), (11, 1), (193, 1), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_3889993 : Nat.Prime 3889993 := by
  refine primeOfLucasCertificate 3889993 5 [(2, 3), (3, 1), (109, 1), (1487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩
  · exact ⟨prime_1487, by reduce_mod_char; decide⟩

private theorem prime_3890651 : Nat.Prime 3890651 := by
  refine primeOfLucasCertificate 3890651 2 [(2, 1), (5, 2), (77813, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_77813, by reduce_mod_char; decide⟩

private theorem prime_3891287 : Nat.Prime 3891287 := by
  refine primeOfLucasCertificate 3891287 5 [(2, 1), (7, 2), (59, 1), (673, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_673, by reduce_mod_char; decide⟩

private theorem prime_3891917 : Nat.Prime 3891917 := by
  refine primeOfLucasCertificate 3891917 2 [(2, 2), (7, 1), (29, 1), (4793, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_4793, by reduce_mod_char; decide⟩

private theorem prime_3892573 : Nat.Prime 3892573 := by
  refine primeOfLucasCertificate 3892573 2 [(2, 2), (3, 2), (108127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_108127, by reduce_mod_char; decide⟩

private theorem prime_3893213 : Nat.Prime 3893213 := by
  refine primeOfLucasCertificate 3893213 2 [(2, 2), (523, 1), (1861, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_523, by reduce_mod_char; decide⟩
  · exact ⟨prime_1861, by reduce_mod_char; decide⟩

private theorem prime_3893863 : Nat.Prime 3893863 := by
  refine primeOfLucasCertificate 3893863 3 [(2, 1), (3, 1), (7, 1), (83, 1), (1117, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_1117, by reduce_mod_char; decide⟩

private theorem prime_3894511 : Nat.Prime 3894511 := by
  refine primeOfLucasCertificate 3894511 6 [(2, 1), (3, 1), (5, 1), (43, 1), (3019, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_3019, by reduce_mod_char; decide⟩

private theorem prime_3895169 : Nat.Prime 3895169 := by
  refine primeOfLucasCertificate 3895169 3 [(2, 7), (30431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_30431, by reduce_mod_char; decide⟩

private theorem prime_3895813 : Nat.Prime 3895813 := by
  refine primeOfLucasCertificate 3895813 2 [(2, 2), (3, 2), (108217, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_108217, by reduce_mod_char; decide⟩

private theorem prime_3896467 : Nat.Prime 3896467 := by
  refine primeOfLucasCertificate 3896467 2 [(2, 1), (3, 1), (7, 1), (113, 1), (821, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_821, by reduce_mod_char; decide⟩

private theorem prime_3897121 : Nat.Prime 3897121 := by
  refine primeOfLucasCertificate 3897121 11 [(2, 5), (3, 1), (5, 1), (23, 1), (353, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩

private theorem prime_3897749 : Nat.Prime 3897749 := by
  refine primeOfLucasCertificate 3897749 2 [(2, 2), (974437, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_974437, by reduce_mod_char; decide⟩

private theorem prime_3898393 : Nat.Prime 3898393 := by
  refine primeOfLucasCertificate 3898393 10 [(2, 3), (3, 1), (127, 1), (1279, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_1279, by reduce_mod_char; decide⟩

private theorem prime_3899033 : Nat.Prime 3899033 := by
  refine primeOfLucasCertificate 3899033 3 [(2, 3), (149, 1), (3271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩
  · exact ⟨prime_3271, by reduce_mod_char; decide⟩

private theorem prime_3899657 : Nat.Prime 3899657 := by
  refine primeOfLucasCertificate 3899657 3 [(2, 3), (487457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_487457, by reduce_mod_char; decide⟩

private theorem prime_3900311 : Nat.Prime 3900311 := by
  refine primeOfLucasCertificate 3900311 7 [(2, 1), (5, 1), (17, 1), (22943, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_22943, by reduce_mod_char; decide⟩

private theorem prime_3900943 : Nat.Prime 3900943 := by
  refine primeOfLucasCertificate 3900943 3 [(2, 1), (3, 2), (216719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_216719, by reduce_mod_char; decide⟩

private theorem prime_3901589 : Nat.Prime 3901589 := by
  refine primeOfLucasCertificate 3901589 2 [(2, 2), (293, 1), (3329, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩
  · exact ⟨prime_3329, by reduce_mod_char; decide⟩

private theorem prime_3902243 : Nat.Prime 3902243 := by
  refine primeOfLucasCertificate 3902243 2 [(2, 1), (37, 1), (52733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_52733, by reduce_mod_char; decide⟩

private theorem prime_3902887 : Nat.Prime 3902887 := by
  refine primeOfLucasCertificate 3902887 3 [(2, 1), (3, 2), (13, 2), (1283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1283, by reduce_mod_char; decide⟩

private theorem prime_3903539 : Nat.Prime 3903539 := by
  refine primeOfLucasCertificate 3903539 2 [(2, 1), (47, 1), (131, 1), (317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩

private theorem prime_3904189 : Nat.Prime 3904189 := by
  refine primeOfLucasCertificate 3904189 2 [(2, 2), (3, 1), (325349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_325349, by reduce_mod_char; decide⟩

private theorem prime_3904829 : Nat.Prime 3904829 := by
  refine primeOfLucasCertificate 3904829 2 [(2, 2), (53, 1), (113, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_3905477 : Nat.Prime 3905477 := by
  refine primeOfLucasCertificate 3905477 2 [(2, 2), (976369, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_976369, by reduce_mod_char; decide⟩

private theorem prime_3906109 : Nat.Prime 3906109 := by
  refine primeOfLucasCertificate 3906109 2 [(2, 2), (3, 2), (108503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_108503, by reduce_mod_char; decide⟩

private theorem prime_3906751 : Nat.Prime 3906751 := by
  refine primeOfLucasCertificate 3906751 7 [(2, 1), (3, 1), (5, 3), (5209, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5209, by reduce_mod_char; decide⟩

private theorem prime_3907403 : Nat.Prime 3907403 := by
  refine primeOfLucasCertificate 3907403 2 [(2, 1), (29, 1), (67369, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_67369, by reduce_mod_char; decide⟩

private theorem prime_3908059 : Nat.Prime 3908059 := by
  refine primeOfLucasCertificate 3908059 2 [(2, 1), (3, 1), (7, 1), (11, 2), (769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_769, by reduce_mod_char; decide⟩

private theorem prime_3908711 : Nat.Prime 3908711 := by
  refine primeOfLucasCertificate 3908711 7 [(2, 1), (5, 1), (13, 1), (107, 1), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_3909361 : Nat.Prime 3909361 := by
  refine primeOfLucasCertificate 3909361 17 [(2, 4), (3, 1), (5, 1), (7, 1), (13, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_3910019 : Nat.Prime 3910019 := by
  refine primeOfLucasCertificate 3910019 2 [(2, 1), (7, 1), (367, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_367, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_3910661 : Nat.Prime 3910661 := by
  refine primeOfLucasCertificate 3910661 3 [(2, 2), (5, 1), (13, 3), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_3911291 : Nat.Prime 3911291 := by
  refine primeOfLucasCertificate 3911291 2 [(2, 1), (5, 1), (79, 1), (4951, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_4951, by reduce_mod_char; decide⟩

private theorem prime_3911939 : Nat.Prime 3911939 := by
  refine primeOfLucasCertificate 3911939 2 [(2, 1), (17, 1), (115057, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_115057, by reduce_mod_char; decide⟩

private theorem prime_3912569 : Nat.Prime 3912569 := by
  refine primeOfLucasCertificate 3912569 3 [(2, 3), (11, 1), (173, 1), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_3913199 : Nat.Prime 3913199 := by
  refine primeOfLucasCertificate 3913199 11 [(2, 1), (1956599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1956599, by reduce_mod_char; decide⟩

private theorem prime_3913837 : Nat.Prime 3913837 := by
  refine primeOfLucasCertificate 3913837 13 [(2, 2), (3, 1), (326153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_326153, by reduce_mod_char; decide⟩

private theorem prime_3914467 : Nat.Prime 3914467 := by
  refine primeOfLucasCertificate 3914467 5 [(2, 1), (3, 1), (652411, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_652411, by reduce_mod_char; decide⟩

private theorem prime_3915127 : Nat.Prime 3915127 := by
  refine primeOfLucasCertificate 3915127 6 [(2, 1), (3, 2), (199, 1), (1093, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩
  · exact ⟨prime_1093, by reduce_mod_char; decide⟩

private theorem prime_3915781 : Nat.Prime 3915781 := by
  refine primeOfLucasCertificate 3915781 6 [(2, 2), (3, 1), (5, 1), (11, 1), (17, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

private theorem prime_3916439 : Nat.Prime 3916439 := by
  refine primeOfLucasCertificate 3916439 7 [(2, 1), (83, 1), (23593, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_23593, by reduce_mod_char; decide⟩

private theorem prime_3917093 : Nat.Prime 3917093 := by
  refine primeOfLucasCertificate 3917093 2 [(2, 2), (979273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_979273, by reduce_mod_char; decide⟩

private theorem prime_3917737 : Nat.Prime 3917737 := by
  refine primeOfLucasCertificate 3917737 10 [(2, 3), (3, 2), (54413, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_54413, by reduce_mod_char; decide⟩

private theorem prime_3918391 : Nat.Prime 3918391 := by
  refine primeOfLucasCertificate 3918391 6 [(2, 1), (3, 1), (5, 1), (7, 1), (47, 1), (397, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_397, by reduce_mod_char; decide⟩

private theorem prime_3919049 : Nat.Prime 3919049 := by
  refine primeOfLucasCertificate 3919049 6 [(2, 3), (7, 1), (47, 1), (1489, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_1489, by reduce_mod_char; decide⟩

private theorem prime_3919687 : Nat.Prime 3919687 := by
  refine primeOfLucasCertificate 3919687 3 [(2, 1), (3, 1), (653281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_653281, by reduce_mod_char; decide⟩

private theorem prime_3920311 : Nat.Prime 3920311 := by
  refine primeOfLucasCertificate 3920311 3 [(2, 1), (3, 2), (5, 1), (43, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_3920957 : Nat.Prime 3920957 := by
  refine primeOfLucasCertificate 3920957 2 [(2, 2), (13, 1), (75403, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_75403, by reduce_mod_char; decide⟩

private theorem prime_3921601 : Nat.Prime 3921601 := by
  refine primeOfLucasCertificate 3921601 11 [(2, 6), (3, 1), (5, 2), (19, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_3922249 : Nat.Prime 3922249 := by
  refine primeOfLucasCertificate 3922249 19 [(2, 3), (3, 1), (11, 1), (83, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_3922909 : Nat.Prime 3922909 := by
  refine primeOfLucasCertificate 3922909 2 [(2, 2), (3, 1), (11, 1), (113, 1), (263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩

private theorem prime_3923567 : Nat.Prime 3923567 := by
  refine primeOfLucasCertificate 3923567 5 [(2, 1), (17, 1), (115399, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_115399, by reduce_mod_char; decide⟩

private theorem prime_3924227 : Nat.Prime 3924227 := by
  refine primeOfLucasCertificate 3924227 2 [(2, 1), (53, 1), (37021, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_37021, by reduce_mod_char; decide⟩

private theorem prime_3924883 : Nat.Prime 3924883 := by
  refine primeOfLucasCertificate 3924883 3 [(2, 1), (3, 3), (13, 1), (5591, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_5591, by reduce_mod_char; decide⟩

private theorem prime_3925541 : Nat.Prime 3925541 := by
  refine primeOfLucasCertificate 3925541 3 [(2, 2), (5, 1), (196277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_196277, by reduce_mod_char; decide⟩

private theorem prime_3926171 : Nat.Prime 3926171 := by
  refine primeOfLucasCertificate 3926171 2 [(2, 1), (5, 1), (167, 1), (2351, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩
  · exact ⟨prime_2351, by reduce_mod_char; decide⟩

private theorem prime_3926827 : Nat.Prime 3926827 := by
  refine primeOfLucasCertificate 3926827 2 [(2, 1), (3, 3), (72719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_72719, by reduce_mod_char; decide⟩

private theorem prime_3927479 : Nat.Prime 3927479 := by
  refine primeOfLucasCertificate 3927479 17 [(2, 1), (353, 1), (5563, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩
  · exact ⟨prime_5563, by reduce_mod_char; decide⟩

private theorem prime_3928123 : Nat.Prime 3928123 := by
  refine primeOfLucasCertificate 3928123 5 [(2, 1), (3, 3), (11, 1), (17, 1), (389, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_389, by reduce_mod_char; decide⟩

private theorem prime_3928783 : Nat.Prime 3928783 := by
  refine primeOfLucasCertificate 3928783 3 [(2, 1), (3, 1), (11, 1), (13, 1), (19, 1), (241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩

private theorem prime_3929417 : Nat.Prime 3929417 := by
  refine primeOfLucasCertificate 3929417 3 [(2, 3), (67, 1), (7331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_7331, by reduce_mod_char; decide⟩

private theorem prime_3930061 : Nat.Prime 3930061 := by
  refine primeOfLucasCertificate 3930061 2 [(2, 2), (3, 1), (5, 1), (17, 1), (3853, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3853, by reduce_mod_char; decide⟩

private theorem prime_3930721 : Nat.Prime 3930721 := by
  refine primeOfLucasCertificate 3930721 23 [(2, 5), (3, 1), (5, 1), (19, 1), (431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩

private theorem prime_3931379 : Nat.Prime 3931379 := by
  refine primeOfLucasCertificate 3931379 2 [(2, 1), (11, 1), (83, 1), (2153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_2153, by reduce_mod_char; decide⟩

private theorem prime_3932039 : Nat.Prime 3932039 := by
  refine primeOfLucasCertificate 3932039 11 [(2, 1), (11, 1), (367, 1), (487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_367, by reduce_mod_char; decide⟩
  · exact ⟨prime_487, by reduce_mod_char; decide⟩

private theorem prime_3932689 : Nat.Prime 3932689 := by
  refine primeOfLucasCertificate 3932689 7 [(2, 4), (3, 1), (81931, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_81931, by reduce_mod_char; decide⟩

private theorem prime_3933343 : Nat.Prime 3933343 := by
  refine primeOfLucasCertificate 3933343 5 [(2, 1), (3, 2), (7, 1), (19, 1), (31, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_3934001 : Nat.Prime 3934001 := by
  refine primeOfLucasCertificate 3934001 3 [(2, 4), (5, 3), (7, 1), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_3934639 : Nat.Prime 3934639 := by
  refine primeOfLucasCertificate 3934639 6 [(2, 1), (3, 2), (218591, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_218591, by reduce_mod_char; decide⟩

private theorem prime_3935297 : Nat.Prime 3935297 := by
  refine primeOfLucasCertificate 3935297 3 [(2, 6), (17, 1), (3617, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3617, by reduce_mod_char; decide⟩

theorem gapBatch120 : ∀ x : ℕ, 3751223 ≤ x → x ≤ 3781655 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 3751223 3781655 [
    (⟨3751219, prime_3751219⟩, 3751864), (⟨3751861, prime_3751861⟩, 3752506), (⟨3752477, prime_3752477⟩, 3753122),
    (⟨3753109, prime_3753109⟩, 3753754), (⟨3753751, prime_3753751⟩, 3754396), (⟨3754397, prime_3754397⟩, 3755042),
    (⟨3755041, prime_3755041⟩, 3755686), (⟨3755677, prime_3755677⟩, 3756322), (⟨3756323, prime_3756323⟩, 3756969),
    (⟨3756947, prime_3756947⟩, 3757593), (⟨3757583, prime_3757583⟩, 3758229), (⟨3758221, prime_3758221⟩, 3758867),
    (⟨3758861, prime_3758861⟩, 3759507), (⟨3759487, prime_3759487⟩, 3760133), (⟨3760123, prime_3760123⟩, 3760769),
    (⟨3760769, prime_3760769⟩, 3761415), (⟨3761413, prime_3761413⟩, 3762059), (⟨3762047, prime_3762047⟩, 3762693),
    (⟨3762683, prime_3762683⟩, 3763329), (⟨3763327, prime_3763327⟩, 3763973), (⟨3763937, prime_3763937⟩, 3764583),
    (⟨3764569, prime_3764569⟩, 3765215), (⟨3765197, prime_3765197⟩, 3765843), (⟨3765833, prime_3765833⟩, 3766479),
    (⟨3766471, prime_3766471⟩, 3767117), (⟨3767117, prime_3767117⟩, 3767763), (⟨3767741, prime_3767741⟩, 3768388),
    (⟨3768377, prime_3768377⟩, 3769024), (⟨3768991, prime_3768991⟩, 3769638), (⟨3769637, prime_3769637⟩, 3770284),
    (⟨3770281, prime_3770281⟩, 3770928), (⟨3770917, prime_3770917⟩, 3771564), (⟨3771529, prime_3771529⟩, 3772176),
    (⟨3772177, prime_3772177⟩, 3772824), (⟨3772801, prime_3772801⟩, 3773448), (⟨3773447, prime_3773447⟩, 3774094),
    (⟨3774079, prime_3774079⟩, 3774726), (⟨3774709, prime_3774709⟩, 3775356), (⟨3775339, prime_3775339⟩, 3775986),
    (⟨3775987, prime_3775987⟩, 3776634), (⟨3776609, prime_3776609⟩, 3777256), (⟨3777253, prime_3777253⟩, 3777900),
    (⟨3777901, prime_3777901⟩, 3778548), (⟨3778531, prime_3778531⟩, 3779178), (⟨3779161, prime_3779161⟩, 3779809),
    (⟨3779779, prime_3779779⟩, 3780427), (⟨3780407, prime_3780407⟩, 3781055), (⟨3781007, prime_3781007⟩, 3781655)] (by decide +kernel)

theorem gapBatch121 : ∀ x : ℕ, 3781656 ≤ x → x ≤ 3812307 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 3781656 3812307 [
    (⟨3781649, prime_3781649⟩, 3782297), (⟨3782297, prime_3782297⟩, 3782945), (⟨3782939, prime_3782939⟩, 3783587),
    (⟨3783551, prime_3783551⟩, 3784199), (⟨3784199, prime_3784199⟩, 3784847), (⟨3784813, prime_3784813⟩, 3785461),
    (⟨3785459, prime_3785459⟩, 3786107), (⟨3786091, prime_3786091⟩, 3786739), (⟨3786703, prime_3786703⟩, 3787351),
    (⟨3787351, prime_3787351⟩, 3787999), (⟨3787997, prime_3787997⟩, 3788645), (⟨3788639, prime_3788639⟩, 3789287),
    (⟨3789287, prime_3789287⟩, 3789935), (⟨3789931, prime_3789931⟩, 3790579), (⟨3790571, prime_3790571⟩, 3791219),
    (⟨3791219, prime_3791219⟩, 3791868), (⟨3791863, prime_3791863⟩, 3792512), (⟨3792511, prime_3792511⟩, 3793160),
    (⟨3793133, prime_3793133⟩, 3793782), (⟨3793763, prime_3793763⟩, 3794412), (⟨3794377, prime_3794377⟩, 3795026),
    (⟨3795013, prime_3795013⟩, 3795662), (⟨3795661, prime_3795661⟩, 3796310), (⟨3796307, prime_3796307⟩, 3796956),
    (⟨3796951, prime_3796951⟩, 3797600), (⟨3797597, prime_3797597⟩, 3798246), (⟨3798239, prime_3798239⟩, 3798888),
    (⟨3798889, prime_3798889⟩, 3799538), (⟨3799513, prime_3799513⟩, 3800162), (⟨3800149, prime_3800149⟩, 3800798),
    (⟨3800777, prime_3800777⟩, 3801426), (⟨3801419, prime_3801419⟩, 3802068), (⟨3802037, prime_3802037⟩, 3802686),
    (⟨3802681, prime_3802681⟩, 3803331), (⟨3803329, prime_3803329⟩, 3803979), (⟨3803977, prime_3803977⟩, 3804627),
    (⟨3804623, prime_3804623⟩, 3805273), (⟨3805273, prime_3805273⟩, 3805923), (⟨3805903, prime_3805903⟩, 3806553),
    (⟨3806549, prime_3806549⟩, 3807199), (⟨3807187, prime_3807187⟩, 3807837), (⟨3807833, prime_3807833⟩, 3808483),
    (⟨3808477, prime_3808477⟩, 3809127), (⟨3809123, prime_3809123⟩, 3809773), (⟨3809753, prime_3809753⟩, 3810403),
    (⟨3810403, prime_3810403⟩, 3811053), (⟨3811013, prime_3811013⟩, 3811663), (⟨3811657, prime_3811657⟩, 3812307)] (by decide +kernel)

theorem gapBatch122 : ∀ x : ℕ, 3812308 ≤ x → x ≤ 3843084 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 3812308 3843084 [
    (⟨3812269, prime_3812269⟩, 3812919), (⟨3812911, prime_3812911⟩, 3813561), (⟨3813539, prime_3813539⟩, 3814189),
    (⟨3814183, prime_3814183⟩, 3814833), (⟨3814813, prime_3814813⟩, 3815464), (⟨3815459, prime_3815459⟩, 3816110),
    (⟨3816107, prime_3816107⟩, 3816758), (⟨3816737, prime_3816737⟩, 3817388), (⟨3817381, prime_3817381⟩, 3818032),
    (⟨3818033, prime_3818033⟩, 3818684), (⟨3818681, prime_3818681⟩, 3819332), (⟨3819331, prime_3819331⟩, 3819982),
    (⟨3819983, prime_3819983⟩, 3820634), (⟨3820627, prime_3820627⟩, 3821278), (⟨3821273, prime_3821273⟩, 3821924),
    (⟨3821911, prime_3821911⟩, 3822562), (⟨3822541, prime_3822541⟩, 3823192), (⟨3823187, prime_3823187⟩, 3823838),
    (⟨3823811, prime_3823811⟩, 3824462), (⟨3824461, prime_3824461⟩, 3825112), (⟨3825109, prime_3825109⟩, 3825760),
    (⟨3825743, prime_3825743⟩, 3826394), (⟨3826393, prime_3826393⟩, 3827045), (⟨3827029, prime_3827029⟩, 3827681),
    (⟨3827671, prime_3827671⟩, 3828323), (⟨3828311, prime_3828311⟩, 3828963), (⟨3828953, prime_3828953⟩, 3829605),
    (⟨3829603, prime_3829603⟩, 3830255), (⟨3830243, prime_3830243⟩, 3830895), (⟨3830891, prime_3830891⟩, 3831543),
    (⟨3831523, prime_3831523⟩, 3832175), (⟨3832163, prime_3832163⟩, 3832815), (⟨3832811, prime_3832811⟩, 3833463),
    (⟨3833443, prime_3833443⟩, 3834095), (⟨3834091, prime_3834091⟩, 3834743), (⟨3834703, prime_3834703⟩, 3835355),
    (⟨3835343, prime_3835343⟩, 3835995), (⟨3835991, prime_3835991⟩, 3836643), (⟨3836639, prime_3836639⟩, 3837291),
    (⟨3837289, prime_3837289⟩, 3837941), (⟨3837923, prime_3837923⟩, 3838576), (⟨3838561, prime_3838561⟩, 3839214),
    (⟨3839203, prime_3839203⟩, 3839856), (⟨3839851, prime_3839851⟩, 3840504), (⟨3840503, prime_3840503⟩, 3841156),
    (⟨3841153, prime_3841153⟩, 3841806), (⟨3841807, prime_3841807⟩, 3842460), (⟨3842431, prime_3842431⟩, 3843084)] (by decide +kernel)

theorem gapBatch123 : ∀ x : ℕ, 3843085 ≤ x → x ≤ 3873865 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 3843085 3873865 [
    (⟨3843067, prime_3843067⟩, 3843720), (⟨3843713, prime_3843713⟩, 3844366), (⟨3844343, prime_3844343⟩, 3844996),
    (⟨3844987, prime_3844987⟩, 3845640), (⟨3845593, prime_3845593⟩, 3846246), (⟨3846247, prime_3846247⟩, 3846900),
    (⟨3846877, prime_3846877⟩, 3847530), (⟨3847499, prime_3847499⟩, 3848152), (⟨3848101, prime_3848101⟩, 3848754),
    (⟨3848753, prime_3848753⟩, 3849406), (⟨3849401, prime_3849401⟩, 3850054), (⟨3850043, prime_3850043⟩, 3850697),
    (⟨3850661, prime_3850661⟩, 3851315), (⟨3851303, prime_3851303⟩, 3851957), (⟨3851923, prime_3851923⟩, 3852577),
    (⟨3852559, prime_3852559⟩, 3853213), (⟨3853211, prime_3853211⟩, 3853865), (⟨3853853, prime_3853853⟩, 3854507),
    (⟨3854497, prime_3854497⟩, 3855151), (⟨3855151, prime_3855151⟩, 3855805), (⟨3855799, prime_3855799⟩, 3856453),
    (⟨3856451, prime_3856451⟩, 3857105), (⟨3857081, prime_3857081⟩, 3857735), (⟨3857723, prime_3857723⟩, 3858377),
    (⟨3858367, prime_3858367⟩, 3859021), (⟨3859019, prime_3859019⟩, 3859673), (⟨3859673, prime_3859673⟩, 3860327),
    (⟨3860317, prime_3860317⟩, 3860971), (⟨3860959, prime_3860959⟩, 3861613), (⟨3861607, prime_3861607⟩, 3862262),
    (⟨3862253, prime_3862253⟩, 3862908), (⟨3862891, prime_3862891⟩, 3863546), (⟨3863533, prime_3863533⟩, 3864188),
    (⟨3864187, prime_3864187⟩, 3864842), (⟨3864841, prime_3864841⟩, 3865496), (⟨3865481, prime_3865481⟩, 3866136),
    (⟨3866117, prime_3866117⟩, 3866772), (⟨3866767, prime_3866767⟩, 3867422), (⟨3867421, prime_3867421⟩, 3868076),
    (⟨3868057, prime_3868057⟩, 3868712), (⟨3868699, prime_3868699⟩, 3869354), (⟨3869351, prime_3869351⟩, 3870006),
    (⟨3870001, prime_3870001⟩, 3870656), (⟨3870653, prime_3870653⟩, 3871308), (⟨3871303, prime_3871303⟩, 3871958),
    (⟨3871921, prime_3871921⟩, 3872576), (⟨3872567, prime_3872567⟩, 3873222), (⟨3873209, prime_3873209⟩, 3873865)] (by decide +kernel)

theorem gapBatch124 : ∀ x : ℕ, 3873866 ≤ x → x ≤ 3904847 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 3873866 3904847 [
    (⟨3873847, prime_3873847⟩, 3874503), (⟨3874501, prime_3874501⟩, 3875157), (⟨3875143, prime_3875143⟩, 3875799),
    (⟨3875797, prime_3875797⟩, 3876453), (⟨3876449, prime_3876449⟩, 3877105), (⟨3877079, prime_3877079⟩, 3877735),
    (⟨3877733, prime_3877733⟩, 3878389), (⟨3878389, prime_3878389⟩, 3879045), (⟨3879023, prime_3879023⟩, 3879679),
    (⟨3879679, prime_3879679⟩, 3880335), (⟨3880259, prime_3880259⟩, 3880915), (⟨3880907, prime_3880907⟩, 3881563),
    (⟨3881543, prime_3881543⟩, 3882199), (⟨3882191, prime_3882191⟩, 3882847), (⟨3882841, prime_3882841⟩, 3883497),
    (⟨3883493, prime_3883493⟩, 3884149), (⟨3884141, prime_3884141⟩, 3884797), (⟨3884767, prime_3884767⟩, 3885423),
    (⟨3885421, prime_3885421⟩, 3886078), (⟨3886079, prime_3886079⟩, 3886736), (⟨3886733, prime_3886733⟩, 3887390),
    (⟨3887383, prime_3887383⟩, 3888040), (⟨3888029, prime_3888029⟩, 3888686), (⟨3888683, prime_3888683⟩, 3889340),
    (⟨3889337, prime_3889337⟩, 3889994), (⟨3889993, prime_3889993⟩, 3890650), (⟨3890651, prime_3890651⟩, 3891308),
    (⟨3891287, prime_3891287⟩, 3891944), (⟨3891917, prime_3891917⟩, 3892574), (⟨3892573, prime_3892573⟩, 3893230),
    (⟨3893213, prime_3893213⟩, 3893870), (⟨3893863, prime_3893863⟩, 3894520), (⟨3894511, prime_3894511⟩, 3895168),
    (⟨3895169, prime_3895169⟩, 3895826), (⟨3895813, prime_3895813⟩, 3896470), (⟨3896467, prime_3896467⟩, 3897124),
    (⟨3897121, prime_3897121⟩, 3897779), (⟨3897749, prime_3897749⟩, 3898407), (⟨3898393, prime_3898393⟩, 3899051),
    (⟨3899033, prime_3899033⟩, 3899691), (⟨3899657, prime_3899657⟩, 3900315), (⟨3900311, prime_3900311⟩, 3900969),
    (⟨3900943, prime_3900943⟩, 3901601), (⟨3901589, prime_3901589⟩, 3902247), (⟨3902243, prime_3902243⟩, 3902901),
    (⟨3902887, prime_3902887⟩, 3903545), (⟨3903539, prime_3903539⟩, 3904197), (⟨3904189, prime_3904189⟩, 3904847)] (by decide +kernel)

theorem gapBatch125 : ∀ x : ℕ, 3904848 ≤ x → x ≤ 3935958 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 3904848 3935958 [
    (⟨3904829, prime_3904829⟩, 3905487), (⟨3905477, prime_3905477⟩, 3906135), (⟨3906109, prime_3906109⟩, 3906767),
    (⟨3906751, prime_3906751⟩, 3907409), (⟨3907403, prime_3907403⟩, 3908061), (⟨3908059, prime_3908059⟩, 3908717),
    (⟨3908711, prime_3908711⟩, 3909370), (⟨3909361, prime_3909361⟩, 3910020), (⟨3910019, prime_3910019⟩, 3910678),
    (⟨3910661, prime_3910661⟩, 3911320), (⟨3911291, prime_3911291⟩, 3911950), (⟨3911939, prime_3911939⟩, 3912598),
    (⟨3912569, prime_3912569⟩, 3913228), (⟨3913199, prime_3913199⟩, 3913858), (⟨3913837, prime_3913837⟩, 3914496),
    (⟨3914467, prime_3914467⟩, 3915126), (⟨3915127, prime_3915127⟩, 3915786), (⟨3915781, prime_3915781⟩, 3916440),
    (⟨3916439, prime_3916439⟩, 3917098), (⟨3917093, prime_3917093⟩, 3917752), (⟨3917737, prime_3917737⟩, 3918396),
    (⟨3918391, prime_3918391⟩, 3919050), (⟨3919049, prime_3919049⟩, 3919708), (⟨3919687, prime_3919687⟩, 3920346),
    (⟨3920311, prime_3920311⟩, 3920970), (⟨3920957, prime_3920957⟩, 3921617), (⟨3921601, prime_3921601⟩, 3922261),
    (⟨3922249, prime_3922249⟩, 3922909), (⟨3922909, prime_3922909⟩, 3923569), (⟨3923567, prime_3923567⟩, 3924227),
    (⟨3924227, prime_3924227⟩, 3924887), (⟨3924883, prime_3924883⟩, 3925543), (⟨3925541, prime_3925541⟩, 3926201),
    (⟨3926171, prime_3926171⟩, 3926831), (⟨3926827, prime_3926827⟩, 3927487), (⟨3927479, prime_3927479⟩, 3928139),
    (⟨3928123, prime_3928123⟩, 3928783), (⟨3928783, prime_3928783⟩, 3929443), (⟨3929417, prime_3929417⟩, 3930077),
    (⟨3930061, prime_3930061⟩, 3930721), (⟨3930721, prime_3930721⟩, 3931381), (⟨3931379, prime_3931379⟩, 3932039),
    (⟨3932039, prime_3932039⟩, 3932699), (⟨3932689, prime_3932689⟩, 3933350), (⟨3933343, prime_3933343⟩, 3934004),
    (⟨3934001, prime_3934001⟩, 3934662), (⟨3934639, prime_3934639⟩, 3935300), (⟨3935297, prime_3935297⟩, 3935958)] (by decide +kernel)

end GrahamPrimeGaps.Part20
