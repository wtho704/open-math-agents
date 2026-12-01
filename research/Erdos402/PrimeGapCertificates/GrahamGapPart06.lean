import GrahamGapCore

namespace GrahamPrimeGaps.Part06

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
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num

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

private theorem prime_557 : Nat.Prime 557 := by
  refine primeOfLucasCertificate 557 2 [(2, 2), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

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

private theorem prime_613 : Nat.Prime 613 := by
  refine primeOfLucasCertificate 613 2 [(2, 2), (3, 2), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_619 : Nat.Prime 619 := by
  refine primeOfLucasCertificate 619 2 [(2, 1), (3, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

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

private theorem prime_727 : Nat.Prime 727 := by
  refine primeOfLucasCertificate 727 5 [(2, 1), (3, 1), (11, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_739 : Nat.Prime 739 := by
  refine primeOfLucasCertificate 739 3 [(2, 1), (3, 2), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_751 : Nat.Prime 751 := by
  refine primeOfLucasCertificate 751 3 [(2, 1), (3, 1), (5, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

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

private theorem prime_787 : Nat.Prime 787 := by
  refine primeOfLucasCertificate 787 2 [(2, 1), (3, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_797 : Nat.Prime 797 := by
  refine primeOfLucasCertificate 797 2 [(2, 2), (199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩

private theorem prime_811 : Nat.Prime 811 := by
  refine primeOfLucasCertificate 811 3 [(2, 1), (3, 4), (5, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_823 : Nat.Prime 823 := by
  refine primeOfLucasCertificate 823 3 [(2, 1), (3, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_827 : Nat.Prime 827 := by
  refine primeOfLucasCertificate 827 2 [(2, 1), (7, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_829 : Nat.Prime 829 := by
  refine primeOfLucasCertificate 829 2 [(2, 2), (3, 2), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_839 : Nat.Prime 839 := by
  refine primeOfLucasCertificate 839 11 [(2, 1), (419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩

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

private theorem prime_977 : Nat.Prime 977 := by
  refine primeOfLucasCertificate 977 3 [(2, 4), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_983 : Nat.Prime 983 := by
  refine primeOfLucasCertificate 983 5 [(2, 1), (491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩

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

private theorem prime_1097 : Nat.Prime 1097 := by
  refine primeOfLucasCertificate 1097 3 [(2, 3), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_1109 : Nat.Prime 1109 := by
  refine primeOfLucasCertificate 1109 2 [(2, 2), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_1163 : Nat.Prime 1163 := by
  refine primeOfLucasCertificate 1163 5 [(2, 1), (7, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_1181 : Nat.Prime 1181 := by
  refine primeOfLucasCertificate 1181 7 [(2, 2), (5, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1187 : Nat.Prime 1187 := by
  refine primeOfLucasCertificate 1187 2 [(2, 1), (593, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_593, by reduce_mod_char; decide⟩

private theorem prime_1193 : Nat.Prime 1193 := by
  refine primeOfLucasCertificate 1193 3 [(2, 3), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_1229 : Nat.Prime 1229 := by
  refine primeOfLucasCertificate 1229 2 [(2, 2), (307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩

private theorem prime_1237 : Nat.Prime 1237 := by
  refine primeOfLucasCertificate 1237 2 [(2, 2), (3, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_1259 : Nat.Prime 1259 := by
  refine primeOfLucasCertificate 1259 2 [(2, 1), (17, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_1291 : Nat.Prime 1291 := by
  refine primeOfLucasCertificate 1291 2 [(2, 1), (3, 1), (5, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1297 : Nat.Prime 1297 := by
  refine primeOfLucasCertificate 1297 10 [(2, 4), (3, 4)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_1303 : Nat.Prime 1303 := by
  refine primeOfLucasCertificate 1303 6 [(2, 1), (3, 1), (7, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1307 : Nat.Prime 1307 := by
  refine primeOfLucasCertificate 1307 2 [(2, 1), (653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_653, by reduce_mod_char; decide⟩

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

private theorem prime_1433 : Nat.Prime 1433 := by
  refine primeOfLucasCertificate 1433 3 [(2, 3), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_1481 : Nat.Prime 1481 := by
  refine primeOfLucasCertificate 1481 3 [(2, 3), (5, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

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

private theorem prime_1531 : Nat.Prime 1531 := by
  refine primeOfLucasCertificate 1531 2 [(2, 1), (3, 2), (5, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1559 : Nat.Prime 1559 := by
  refine primeOfLucasCertificate 1559 19 [(2, 1), (19, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_1567 : Nat.Prime 1567 := by
  refine primeOfLucasCertificate 1567 3 [(2, 1), (3, 3), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_1571 : Nat.Prime 1571 := by
  refine primeOfLucasCertificate 1571 2 [(2, 1), (5, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_1601 : Nat.Prime 1601 := by
  refine primeOfLucasCertificate 1601 3 [(2, 6), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_1621 : Nat.Prime 1621 := by
  refine primeOfLucasCertificate 1621 2 [(2, 2), (3, 4), (5, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_1697 : Nat.Prime 1697 := by
  refine primeOfLucasCertificate 1697 3 [(2, 5), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_1699 : Nat.Prime 1699 := by
  refine primeOfLucasCertificate 1699 3 [(2, 1), (3, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_1721 : Nat.Prime 1721 := by
  refine primeOfLucasCertificate 1721 3 [(2, 3), (5, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1847 : Nat.Prime 1847 := by
  refine primeOfLucasCertificate 1847 5 [(2, 1), (13, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_1871 : Nat.Prime 1871 := by
  refine primeOfLucasCertificate 1871 14 [(2, 1), (5, 1), (11, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1877 : Nat.Prime 1877 := by
  refine primeOfLucasCertificate 1877 2 [(2, 2), (7, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_1933 : Nat.Prime 1933 := by
  refine primeOfLucasCertificate 1933 5 [(2, 2), (3, 1), (7, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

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

private theorem prime_2069 : Nat.Prime 2069 := by
  refine primeOfLucasCertificate 2069 2 [(2, 2), (11, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2081 : Nat.Prime 2081 := by
  refine primeOfLucasCertificate 2081 3 [(2, 5), (5, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_2137 : Nat.Prime 2137 := by
  refine primeOfLucasCertificate 2137 10 [(2, 3), (3, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_2143 : Nat.Prime 2143 := by
  refine primeOfLucasCertificate 2143 3 [(2, 1), (3, 2), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_2221 : Nat.Prime 2221 := by
  refine primeOfLucasCertificate 2221 2 [(2, 2), (3, 1), (5, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_2273 : Nat.Prime 2273 := by
  refine primeOfLucasCertificate 2273 3 [(2, 5), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_2281 : Nat.Prime 2281 := by
  refine primeOfLucasCertificate 2281 7 [(2, 3), (3, 1), (5, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_2357 : Nat.Prime 2357 := by
  refine primeOfLucasCertificate 2357 2 [(2, 2), (19, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_2377 : Nat.Prime 2377 := by
  refine primeOfLucasCertificate 2377 5 [(2, 3), (3, 3), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_2381 : Nat.Prime 2381 := by
  refine primeOfLucasCertificate 2381 3 [(2, 2), (5, 1), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_2383 : Nat.Prime 2383 := by
  refine primeOfLucasCertificate 2383 5 [(2, 1), (3, 1), (397, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_397, by reduce_mod_char; decide⟩

private theorem prime_2459 : Nat.Prime 2459 := by
  refine primeOfLucasCertificate 2459 2 [(2, 1), (1229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1229, by reduce_mod_char; decide⟩

private theorem prime_2593 : Nat.Prime 2593 := by
  refine primeOfLucasCertificate 2593 7 [(2, 5), (3, 4)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_2633 : Nat.Prime 2633 := by
  refine primeOfLucasCertificate 2633 3 [(2, 3), (7, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2789 : Nat.Prime 2789 := by
  refine primeOfLucasCertificate 2789 2 [(2, 2), (17, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_2833 : Nat.Prime 2833 := by
  refine primeOfLucasCertificate 2833 5 [(2, 4), (3, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_2857 : Nat.Prime 2857 := by
  refine primeOfLucasCertificate 2857 11 [(2, 3), (3, 1), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_2887 : Nat.Prime 2887 := by
  refine primeOfLucasCertificate 2887 5 [(2, 1), (3, 1), (13, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_2999 : Nat.Prime 2999 := by
  refine primeOfLucasCertificate 2999 17 [(2, 1), (1499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1499, by reduce_mod_char; decide⟩

private theorem prime_3011 : Nat.Prime 3011 := by
  refine primeOfLucasCertificate 3011 2 [(2, 1), (5, 1), (7, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_3049 : Nat.Prime 3049 := by
  refine primeOfLucasCertificate 3049 11 [(2, 3), (3, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_3083 : Nat.Prime 3083 := by
  refine primeOfLucasCertificate 3083 2 [(2, 1), (23, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_3109 : Nat.Prime 3109 := by
  refine primeOfLucasCertificate 3109 6 [(2, 2), (3, 1), (7, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_3181 : Nat.Prime 3181 := by
  refine primeOfLucasCertificate 3181 7 [(2, 2), (3, 1), (5, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_3271 : Nat.Prime 3271 := by
  refine primeOfLucasCertificate 3271 3 [(2, 1), (3, 1), (5, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_3307 : Nat.Prime 3307 := by
  refine primeOfLucasCertificate 3307 2 [(2, 1), (3, 1), (19, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_3371 : Nat.Prime 3371 := by
  refine primeOfLucasCertificate 3371 2 [(2, 1), (5, 1), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_3469 : Nat.Prime 3469 := by
  refine primeOfLucasCertificate 3469 2 [(2, 2), (3, 1), (17, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_3517 : Nat.Prime 3517 := by
  refine primeOfLucasCertificate 3517 2 [(2, 2), (3, 1), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

private theorem prime_3677 : Nat.Prime 3677 := by
  refine primeOfLucasCertificate 3677 2 [(2, 2), (919, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_919, by reduce_mod_char; decide⟩

private theorem prime_4027 : Nat.Prime 4027 := by
  refine primeOfLucasCertificate 4027 3 [(2, 1), (3, 1), (11, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_4079 : Nat.Prime 4079 := by
  refine primeOfLucasCertificate 4079 11 [(2, 1), (2039, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2039, by reduce_mod_char; decide⟩

private theorem prime_4127 : Nat.Prime 4127 := by
  refine primeOfLucasCertificate 4127 5 [(2, 1), (2063, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2063, by reduce_mod_char; decide⟩

private theorem prime_4273 : Nat.Prime 4273 := by
  refine primeOfLucasCertificate 4273 5 [(2, 4), (3, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_4289 : Nat.Prime 4289 := by
  refine primeOfLucasCertificate 4289 3 [(2, 6), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_4391 : Nat.Prime 4391 := by
  refine primeOfLucasCertificate 4391 14 [(2, 1), (5, 1), (439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩

private theorem prime_4441 : Nat.Prime 4441 := by
  refine primeOfLucasCertificate 4441 21 [(2, 3), (3, 1), (5, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_4481 : Nat.Prime 4481 := by
  refine primeOfLucasCertificate 4481 3 [(2, 7), (5, 1), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_4547 : Nat.Prime 4547 := by
  refine primeOfLucasCertificate 4547 2 [(2, 1), (2273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2273, by reduce_mod_char; decide⟩

private theorem prime_4721 : Nat.Prime 4721 := by
  refine primeOfLucasCertificate 4721 6 [(2, 4), (5, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_4759 : Nat.Prime 4759 := by
  refine primeOfLucasCertificate 4759 3 [(2, 1), (3, 1), (13, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_4919 : Nat.Prime 4919 := by
  refine primeOfLucasCertificate 4919 13 [(2, 1), (2459, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2459, by reduce_mod_char; decide⟩

private theorem prime_4943 : Nat.Prime 4943 := by
  refine primeOfLucasCertificate 4943 7 [(2, 1), (7, 1), (353, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩

private theorem prime_4951 : Nat.Prime 4951 := by
  refine primeOfLucasCertificate 4951 6 [(2, 1), (3, 2), (5, 2), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_4987 : Nat.Prime 4987 := by
  refine primeOfLucasCertificate 4987 2 [(2, 1), (3, 2), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_5059 : Nat.Prime 5059 := by
  refine primeOfLucasCertificate 5059 2 [(2, 1), (3, 2), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_5171 : Nat.Prime 5171 := by
  refine primeOfLucasCertificate 5171 2 [(2, 1), (5, 1), (11, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_5281 : Nat.Prime 5281 := by
  refine primeOfLucasCertificate 5281 7 [(2, 5), (3, 1), (5, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_5333 : Nat.Prime 5333 := by
  refine primeOfLucasCertificate 5333 2 [(2, 2), (31, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_5471 : Nat.Prime 5471 := by
  refine primeOfLucasCertificate 5471 7 [(2, 1), (5, 1), (547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_547, by reduce_mod_char; decide⟩

private theorem prime_5501 : Nat.Prime 5501 := by
  refine primeOfLucasCertificate 5501 2 [(2, 2), (5, 3), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_5519 : Nat.Prime 5519 := by
  refine primeOfLucasCertificate 5519 13 [(2, 1), (31, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_5569 : Nat.Prime 5569 := by
  refine primeOfLucasCertificate 5569 13 [(2, 6), (3, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_5701 : Nat.Prime 5701 := by
  refine primeOfLucasCertificate 5701 2 [(2, 2), (3, 1), (5, 2), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_5821 : Nat.Prime 5821 := by
  refine primeOfLucasCertificate 5821 6 [(2, 2), (3, 1), (5, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_5851 : Nat.Prime 5851 := by
  refine primeOfLucasCertificate 5851 2 [(2, 1), (3, 2), (5, 2), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_5897 : Nat.Prime 5897 := by
  refine primeOfLucasCertificate 5897 3 [(2, 3), (11, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_5987 : Nat.Prime 5987 := by
  refine primeOfLucasCertificate 5987 2 [(2, 1), (41, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_6029 : Nat.Prime 6029 := by
  refine primeOfLucasCertificate 6029 2 [(2, 2), (11, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_6121 : Nat.Prime 6121 := by
  refine primeOfLucasCertificate 6121 7 [(2, 3), (3, 2), (5, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_6359 : Nat.Prime 6359 := by
  refine primeOfLucasCertificate 6359 13 [(2, 1), (11, 1), (17, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_6373 : Nat.Prime 6373 := by
  refine primeOfLucasCertificate 6373 2 [(2, 2), (3, 3), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_6449 : Nat.Prime 6449 := by
  refine primeOfLucasCertificate 6449 3 [(2, 4), (13, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_6547 : Nat.Prime 6547 := by
  refine primeOfLucasCertificate 6547 2 [(2, 1), (3, 1), (1091, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1091, by reduce_mod_char; decide⟩

private theorem prime_6959 : Nat.Prime 6959 := by
  refine primeOfLucasCertificate 6959 7 [(2, 1), (7, 2), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_6997 : Nat.Prime 6997 := by
  refine primeOfLucasCertificate 6997 5 [(2, 2), (3, 1), (11, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_7129 : Nat.Prime 7129 := by
  refine primeOfLucasCertificate 7129 7 [(2, 3), (3, 4), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_7237 : Nat.Prime 7237 := by
  refine primeOfLucasCertificate 7237 2 [(2, 2), (3, 3), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_7393 : Nat.Prime 7393 := by
  refine primeOfLucasCertificate 7393 5 [(2, 5), (3, 1), (7, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_7489 : Nat.Prime 7489 := by
  refine primeOfLucasCertificate 7489 7 [(2, 6), (3, 2), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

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

private theorem prime_7901 : Nat.Prime 7901 := by
  refine primeOfLucasCertificate 7901 2 [(2, 2), (5, 2), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_7907 : Nat.Prime 7907 := by
  refine primeOfLucasCertificate 7907 2 [(2, 1), (59, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_8111 : Nat.Prime 8111 := by
  refine primeOfLucasCertificate 8111 11 [(2, 1), (5, 1), (811, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_811, by reduce_mod_char; decide⟩

private theorem prime_8369 : Nat.Prime 8369 := by
  refine primeOfLucasCertificate 8369 3 [(2, 4), (523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_523, by reduce_mod_char; decide⟩

private theorem prime_8573 : Nat.Prime 8573 := by
  refine primeOfLucasCertificate 8573 2 [(2, 2), (2143, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2143, by reduce_mod_char; decide⟩

private theorem prime_8929 : Nat.Prime 8929 := by
  refine primeOfLucasCertificate 8929 11 [(2, 5), (3, 2), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_9221 : Nat.Prime 9221 := by
  refine primeOfLucasCertificate 9221 2 [(2, 2), (5, 1), (461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_461, by reduce_mod_char; decide⟩

private theorem prime_9281 : Nat.Prime 9281 := by
  refine primeOfLucasCertificate 9281 3 [(2, 6), (5, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_9403 : Nat.Prime 9403 := by
  refine primeOfLucasCertificate 9403 3 [(2, 1), (3, 1), (1567, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1567, by reduce_mod_char; decide⟩

private theorem prime_9619 : Nat.Prime 9619 := by
  refine primeOfLucasCertificate 9619 2 [(2, 1), (3, 1), (7, 1), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_10433 : Nat.Prime 10433 := by
  refine primeOfLucasCertificate 10433 3 [(2, 6), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_10487 : Nat.Prime 10487 := by
  refine primeOfLucasCertificate 10487 5 [(2, 1), (7, 2), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_10667 : Nat.Prime 10667 := by
  refine primeOfLucasCertificate 10667 2 [(2, 1), (5333, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5333, by reduce_mod_char; decide⟩

private theorem prime_10837 : Nat.Prime 10837 := by
  refine primeOfLucasCertificate 10837 2 [(2, 2), (3, 2), (7, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_11003 : Nat.Prime 11003 := by
  refine primeOfLucasCertificate 11003 2 [(2, 1), (5501, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5501, by reduce_mod_char; decide⟩

private theorem prime_11119 : Nat.Prime 11119 := by
  refine primeOfLucasCertificate 11119 3 [(2, 1), (3, 1), (17, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_11161 : Nat.Prime 11161 := by
  refine primeOfLucasCertificate 11161 7 [(2, 3), (3, 2), (5, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_11273 : Nat.Prime 11273 := by
  refine primeOfLucasCertificate 11273 3 [(2, 3), (1409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1409, by reduce_mod_char; decide⟩

private theorem prime_11549 : Nat.Prime 11549 := by
  refine primeOfLucasCertificate 11549 2 [(2, 2), (2887, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2887, by reduce_mod_char; decide⟩

private theorem prime_11831 : Nat.Prime 11831 := by
  refine primeOfLucasCertificate 11831 7 [(2, 1), (5, 1), (7, 1), (13, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_12049 : Nat.Prime 12049 := by
  refine primeOfLucasCertificate 12049 13 [(2, 4), (3, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_12413 : Nat.Prime 12413 := by
  refine primeOfLucasCertificate 12413 2 [(2, 2), (29, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_12497 : Nat.Prime 12497 := by
  refine primeOfLucasCertificate 12497 3 [(2, 4), (11, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_12569 : Nat.Prime 12569 := by
  refine primeOfLucasCertificate 12569 3 [(2, 3), (1571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1571, by reduce_mod_char; decide⟩

private theorem prime_13327 : Nat.Prime 13327 := by
  refine primeOfLucasCertificate 13327 3 [(2, 1), (3, 1), (2221, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2221, by reduce_mod_char; decide⟩

private theorem prime_13879 : Nat.Prime 13879 := by
  refine primeOfLucasCertificate 13879 6 [(2, 1), (3, 3), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_14519 : Nat.Prime 14519 := by
  refine primeOfLucasCertificate 14519 13 [(2, 1), (7, 1), (17, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_15121 : Nat.Prime 15121 := by
  refine primeOfLucasCertificate 15121 11 [(2, 4), (3, 3), (5, 1), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_15289 : Nat.Prime 15289 := by
  refine primeOfLucasCertificate 15289 11 [(2, 3), (3, 1), (7, 2), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_15661 : Nat.Prime 15661 := by
  refine primeOfLucasCertificate 15661 2 [(2, 2), (3, 3), (5, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_15913 : Nat.Prime 15913 := by
  refine primeOfLucasCertificate 15913 5 [(2, 3), (3, 2), (13, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_16223 : Nat.Prime 16223 := by
  refine primeOfLucasCertificate 16223 5 [(2, 1), (8111, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_8111, by reduce_mod_char; decide⟩

private theorem prime_16249 : Nat.Prime 16249 := by
  refine primeOfLucasCertificate 16249 17 [(2, 3), (3, 1), (677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_677, by reduce_mod_char; decide⟩

private theorem prime_16607 : Nat.Prime 16607 := by
  refine primeOfLucasCertificate 16607 5 [(2, 1), (19, 2), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_16763 : Nat.Prime 16763 := by
  refine primeOfLucasCertificate 16763 2 [(2, 1), (17, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_17333 : Nat.Prime 17333 := by
  refine primeOfLucasCertificate 17333 2 [(2, 2), (7, 1), (619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_619, by reduce_mod_char; decide⟩

private theorem prime_17807 : Nat.Prime 17807 := by
  refine primeOfLucasCertificate 17807 5 [(2, 1), (29, 1), (307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩

private theorem prime_17923 : Nat.Prime 17923 := by
  refine primeOfLucasCertificate 17923 2 [(2, 1), (3, 1), (29, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_18133 : Nat.Prime 18133 := by
  refine primeOfLucasCertificate 18133 5 [(2, 2), (3, 1), (1511, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1511, by reduce_mod_char; decide⟩

private theorem prime_18211 : Nat.Prime 18211 := by
  refine primeOfLucasCertificate 18211 7 [(2, 1), (3, 1), (5, 1), (607, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_607, by reduce_mod_char; decide⟩

private theorem prime_19163 : Nat.Prime 19163 := by
  refine primeOfLucasCertificate 19163 2 [(2, 1), (11, 1), (13, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_20063 : Nat.Prime 20063 := by
  refine primeOfLucasCertificate 20063 5 [(2, 1), (7, 1), (1433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1433, by reduce_mod_char; decide⟩

private theorem prime_20441 : Nat.Prime 20441 := by
  refine primeOfLucasCertificate 20441 3 [(2, 3), (5, 1), (7, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_20773 : Nat.Prime 20773 := by
  refine primeOfLucasCertificate 20773 2 [(2, 2), (3, 2), (577, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_577, by reduce_mod_char; decide⟩

private theorem prime_20921 : Nat.Prime 20921 := by
  refine primeOfLucasCertificate 20921 3 [(2, 3), (5, 1), (523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_523, by reduce_mod_char; decide⟩

private theorem prime_22277 : Nat.Prime 22277 := by
  refine primeOfLucasCertificate 22277 2 [(2, 2), (5569, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5569, by reduce_mod_char; decide⟩

private theorem prime_22469 : Nat.Prime 22469 := by
  refine primeOfLucasCertificate 22469 2 [(2, 2), (41, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_23099 : Nat.Prime 23099 := by
  refine primeOfLucasCertificate 23099 2 [(2, 1), (11549, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11549, by reduce_mod_char; decide⟩

private theorem prime_23497 : Nat.Prime 23497 := by
  refine primeOfLucasCertificate 23497 5 [(2, 3), (3, 1), (11, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_23633 : Nat.Prime 23633 := by
  refine primeOfLucasCertificate 23633 5 [(2, 4), (7, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_23663 : Nat.Prime 23663 := by
  refine primeOfLucasCertificate 23663 5 [(2, 1), (11831, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11831, by reduce_mod_char; decide⟩

private theorem prime_23971 : Nat.Prime 23971 := by
  refine primeOfLucasCertificate 23971 10 [(2, 1), (3, 1), (5, 1), (17, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_24121 : Nat.Prime 24121 := by
  refine primeOfLucasCertificate 24121 13 [(2, 3), (3, 2), (5, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_26227 : Nat.Prime 26227 := by
  refine primeOfLucasCertificate 26227 3 [(2, 1), (3, 2), (31, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_26647 : Nat.Prime 26647 := by
  refine primeOfLucasCertificate 26647 3 [(2, 1), (3, 1), (4441, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_4441, by reduce_mod_char; decide⟩

private theorem prime_27337 : Nat.Prime 27337 := by
  refine primeOfLucasCertificate 27337 5 [(2, 3), (3, 1), (17, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_28949 : Nat.Prime 28949 := by
  refine primeOfLucasCertificate 28949 2 [(2, 2), (7237, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7237, by reduce_mod_char; decide⟩

private theorem prime_29327 : Nat.Prime 29327 := by
  refine primeOfLucasCertificate 29327 5 [(2, 1), (11, 1), (31, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_30941 : Nat.Prime 30941 := by
  refine primeOfLucasCertificate 30941 2 [(2, 2), (5, 1), (7, 1), (13, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_32089 : Nat.Prime 32089 := by
  refine primeOfLucasCertificate 32089 13 [(2, 3), (3, 1), (7, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_32633 : Nat.Prime 32633 := by
  refine primeOfLucasCertificate 32633 3 [(2, 3), (4079, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_4079, by reduce_mod_char; decide⟩

private theorem prime_35999 : Nat.Prime 35999 := by
  refine primeOfLucasCertificate 35999 13 [(2, 1), (41, 1), (439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩

private theorem prime_38327 : Nat.Prime 38327 := by
  refine primeOfLucasCertificate 38327 5 [(2, 1), (19163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19163, by reduce_mod_char; decide⟩

private theorem prime_40483 : Nat.Prime 40483 := by
  refine primeOfLucasCertificate 40483 2 [(2, 1), (3, 2), (13, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_41621 : Nat.Prime 41621 := by
  refine primeOfLucasCertificate 41621 3 [(2, 2), (5, 1), (2081, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2081, by reduce_mod_char; decide⟩

private theorem prime_41843 : Nat.Prime 41843 := by
  refine primeOfLucasCertificate 41843 2 [(2, 1), (20921, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_20921, by reduce_mod_char; decide⟩

private theorem prime_42043 : Nat.Prime 42043 := by
  refine primeOfLucasCertificate 42043 5 [(2, 1), (3, 1), (7, 2), (11, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_43691 : Nat.Prime 43691 := by
  refine primeOfLucasCertificate 43691 6 [(2, 1), (5, 1), (17, 1), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_45677 : Nat.Prime 45677 := by
  refine primeOfLucasCertificate 45677 2 [(2, 2), (19, 1), (601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩

private theorem prime_45757 : Nat.Prime 45757 := by
  refine primeOfLucasCertificate 45757 2 [(2, 2), (3, 2), (31, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_47917 : Nat.Prime 47917 := by
  refine primeOfLucasCertificate 47917 5 [(2, 2), (3, 2), (11, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_51427 : Nat.Prime 51427 := by
  refine primeOfLucasCertificate 51427 2 [(2, 1), (3, 2), (2857, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2857, by reduce_mod_char; decide⟩

private theorem prime_53693 : Nat.Prime 53693 := by
  refine primeOfLucasCertificate 53693 2 [(2, 2), (31, 1), (433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_433, by reduce_mod_char; decide⟩

private theorem prime_55117 : Nat.Prime 55117 := by
  refine primeOfLucasCertificate 55117 5 [(2, 2), (3, 2), (1531, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1531, by reduce_mod_char; decide⟩

private theorem prime_57131 : Nat.Prime 57131 := by
  refine primeOfLucasCertificate 57131 2 [(2, 1), (5, 1), (29, 1), (197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩

private theorem prime_57899 : Nat.Prime 57899 := by
  refine primeOfLucasCertificate 57899 2 [(2, 1), (28949, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_28949, by reduce_mod_char; decide⟩

private theorem prime_58511 : Nat.Prime 58511 := by
  refine primeOfLucasCertificate 58511 13 [(2, 1), (5, 1), (5851, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5851, by reduce_mod_char; decide⟩

private theorem prime_60167 : Nat.Prime 60167 := by
  refine primeOfLucasCertificate 60167 5 [(2, 1), (67, 1), (449, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_449, by reduce_mod_char; decide⟩

private theorem prime_65267 : Nat.Prime 65267 := by
  refine primeOfLucasCertificate 65267 2 [(2, 1), (32633, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_32633, by reduce_mod_char; decide⟩

private theorem prime_70423 : Nat.Prime 70423 := by
  refine primeOfLucasCertificate 70423 5 [(2, 1), (3, 1), (11, 2), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_71999 : Nat.Prime 71999 := by
  refine primeOfLucasCertificate 71999 7 [(2, 1), (35999, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_35999, by reduce_mod_char; decide⟩

private theorem prime_72533 : Nat.Prime 72533 := by
  refine primeOfLucasCertificate 72533 2 [(2, 2), (18133, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_18133, by reduce_mod_char; decide⟩

private theorem prime_78583 : Nat.Prime 78583 := by
  refine primeOfLucasCertificate 78583 3 [(2, 1), (3, 1), (7, 1), (1871, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1871, by reduce_mod_char; decide⟩

private theorem prime_83093 : Nat.Prime 83093 := by
  refine primeOfLucasCertificate 83093 2 [(2, 2), (20773, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_20773, by reduce_mod_char; decide⟩

private theorem prime_83537 : Nat.Prime 83537 := by
  refine primeOfLucasCertificate 83537 3 [(2, 4), (23, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_83579 : Nat.Prime 83579 := by
  refine primeOfLucasCertificate 83579 2 [(2, 1), (11, 1), (29, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_87383 : Nat.Prime 87383 := by
  refine primeOfLucasCertificate 87383 5 [(2, 1), (43691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43691, by reduce_mod_char; decide⟩

private theorem prime_93851 : Nat.Prime 93851 := by
  refine primeOfLucasCertificate 93851 2 [(2, 1), (5, 2), (1877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1877, by reduce_mod_char; decide⟩

private theorem prime_102877 : Nat.Prime 102877 := by
  refine primeOfLucasCertificate 102877 2 [(2, 2), (3, 1), (8573, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_8573, by reduce_mod_char; decide⟩

private theorem prime_103421 : Nat.Prime 103421 := by
  refine primeOfLucasCertificate 103421 10 [(2, 2), (5, 1), (5171, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5171, by reduce_mod_char; decide⟩

private theorem prime_108907 : Nat.Prime 108907 := by
  refine primeOfLucasCertificate 108907 12 [(2, 1), (3, 1), (7, 1), (2593, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2593, by reduce_mod_char; decide⟩

private theorem prime_109387 : Nat.Prime 109387 := by
  refine primeOfLucasCertificate 109387 2 [(2, 1), (3, 2), (59, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_121937 : Nat.Prime 121937 := by
  refine primeOfLucasCertificate 121937 3 [(2, 4), (7621, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7621, by reduce_mod_char; decide⟩

private theorem prime_125597 : Nat.Prime 125597 := by
  refine primeOfLucasCertificate 125597 3 [(2, 2), (17, 1), (1847, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1847, by reduce_mod_char; decide⟩

private theorem prime_138629 : Nat.Prime 138629 := by
  refine primeOfLucasCertificate 138629 2 [(2, 2), (7, 1), (4951, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_4951, by reduce_mod_char; decide⟩

private theorem prime_143501 : Nat.Prime 143501 := by
  refine primeOfLucasCertificate 143501 2 [(2, 2), (5, 3), (7, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_143999 : Nat.Prime 143999 := by
  refine primeOfLucasCertificate 143999 7 [(2, 1), (71999, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71999, by reduce_mod_char; decide⟩

private theorem prime_146063 : Nat.Prime 146063 := by
  refine primeOfLucasCertificate 146063 5 [(2, 1), (7, 1), (10433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_10433, by reduce_mod_char; decide⟩

private theorem prime_164023 : Nat.Prime 164023 := by
  refine primeOfLucasCertificate 164023 3 [(2, 1), (3, 1), (27337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_27337, by reduce_mod_char; decide⟩

private theorem prime_169777 : Nat.Prime 169777 := by
  refine primeOfLucasCertificate 169777 5 [(2, 4), (3, 4), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_204821 : Nat.Prime 204821 := by
  refine primeOfLucasCertificate 204821 2 [(2, 2), (5, 1), (7, 2), (11, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_208631 : Nat.Prime 208631 := by
  refine primeOfLucasCertificate 208631 11 [(2, 1), (5, 1), (31, 1), (673, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_673, by reduce_mod_char; decide⟩

private theorem prime_214667 : Nat.Prime 214667 := by
  refine primeOfLucasCertificate 214667 2 [(2, 1), (181, 1), (593, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩
  · exact ⟨prime_593, by reduce_mod_char; decide⟩

private theorem prime_215197 : Nat.Prime 215197 := by
  refine primeOfLucasCertificate 215197 2 [(2, 2), (3, 1), (79, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_216641 : Nat.Prime 216641 := by
  refine primeOfLucasCertificate 216641 3 [(2, 6), (5, 1), (677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_677, by reduce_mod_char; decide⟩

private theorem prime_277751 : Nat.Prime 277751 := by
  refine primeOfLucasCertificate 277751 11 [(2, 1), (5, 3), (11, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_281623 : Nat.Prime 281623 := by
  refine primeOfLucasCertificate 281623 3 [(2, 1), (3, 1), (11, 1), (17, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_285721 : Nat.Prime 285721 := by
  refine primeOfLucasCertificate 285721 22 [(2, 3), (3, 1), (5, 1), (2381, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2381, by reduce_mod_char; decide⟩

private theorem prime_292483 : Nat.Prime 292483 := by
  refine primeOfLucasCertificate 292483 2 [(2, 1), (3, 2), (16249, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_16249, by reduce_mod_char; decide⟩

private theorem prime_411919 : Nat.Prime 411919 := by
  refine primeOfLucasCertificate 411919 23 [(2, 1), (3, 1), (13, 1), (5281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_5281, by reduce_mod_char; decide⟩

private theorem prime_414949 : Nat.Prime 414949 := by
  refine primeOfLucasCertificate 414949 7 [(2, 2), (3, 1), (151, 1), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_415783 : Nat.Prime 415783 := by
  refine primeOfLucasCertificate 415783 6 [(2, 1), (3, 2), (23099, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23099, by reduce_mod_char; decide⟩

private theorem prime_415993 : Nat.Prime 415993 := by
  refine primeOfLucasCertificate 415993 5 [(2, 3), (3, 1), (17333, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17333, by reduce_mod_char; decide⟩

private theorem prime_422857 : Nat.Prime 422857 := by
  refine primeOfLucasCertificate 422857 10 [(2, 3), (3, 2), (7, 1), (839, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_839, by reduce_mod_char; decide⟩

private theorem prime_424339 : Nat.Prime 424339 := by
  refine primeOfLucasCertificate 424339 11 [(2, 1), (3, 1), (197, 1), (359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩

private theorem prime_435839 : Nat.Prime 435839 := by
  refine primeOfLucasCertificate 435839 19 [(2, 1), (13, 1), (16763, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_16763, by reduce_mod_char; decide⟩

private theorem prime_824459 : Nat.Prime 824459 := by
  refine primeOfLucasCertificate 824459 2 [(2, 1), (23, 1), (17923, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_17923, by reduce_mod_char; decide⟩

private theorem prime_825509 : Nat.Prime 825509 := by
  refine primeOfLucasCertificate 825509 2 [(2, 2), (47, 1), (4391, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_4391, by reduce_mod_char; decide⟩

private theorem prime_826541 : Nat.Prime 826541 := by
  refine primeOfLucasCertificate 826541 2 [(2, 2), (5, 1), (11, 1), (13, 1), (17, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_827369 : Nat.Prime 827369 := by
  refine primeOfLucasCertificate 827369 3 [(2, 3), (103421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_103421, by reduce_mod_char; decide⟩

private theorem prime_836861 : Nat.Prime 836861 := by
  refine primeOfLucasCertificate 836861 2 [(2, 2), (5, 1), (41843, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41843, by reduce_mod_char; decide⟩

private theorem prime_838769 : Nat.Prime 838769 := by
  refine primeOfLucasCertificate 838769 3 [(2, 4), (7, 1), (7489, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_7489, by reduce_mod_char; decide⟩

private theorem prime_842339 : Nat.Prime 842339 := by
  refine primeOfLucasCertificate 842339 2 [(2, 1), (7, 1), (60167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_60167, by reduce_mod_char; decide⟩

private theorem prime_842771 : Nat.Prime 842771 := by
  refine primeOfLucasCertificate 842771 6 [(2, 1), (5, 1), (71, 1), (1187, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_1187, by reduce_mod_char; decide⟩

private theorem prime_842981 : Nat.Prime 842981 := by
  refine primeOfLucasCertificate 842981 2 [(2, 2), (5, 1), (113, 1), (373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_373, by reduce_mod_char; decide⟩

private theorem prime_849083 : Nat.Prime 849083 := by
  refine primeOfLucasCertificate 849083 2 [(2, 1), (13, 1), (17, 2), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_854849 : Nat.Prime 854849 := by
  refine primeOfLucasCertificate 854849 3 [(2, 6), (19, 2), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_855269 : Nat.Prime 855269 := by
  refine primeOfLucasCertificate 855269 2 [(2, 2), (29, 1), (73, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_860789 : Nat.Prime 860789 := by
  refine primeOfLucasCertificate 860789 2 [(2, 2), (215197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_215197, by reduce_mod_char; decide⟩

private theorem prime_867413 : Nat.Prime 867413 := by
  refine primeOfLucasCertificate 867413 2 [(2, 2), (7, 1), (13, 1), (2383, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_2383, by reduce_mod_char; decide⟩

private theorem prime_871679 : Nat.Prime 871679 := by
  refine primeOfLucasCertificate 871679 7 [(2, 1), (435839, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_435839, by reduce_mod_char; decide⟩

private theorem prime_874889 : Nat.Prime 874889 := by
  refine primeOfLucasCertificate 874889 3 [(2, 3), (7, 1), (17, 1), (919, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_919, by reduce_mod_char; decide⟩

private theorem prime_1636927 : Nat.Prime 1636927 := by
  refine primeOfLucasCertificate 1636927 6 [(2, 1), (3, 1), (19, 1), (83, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_1637299 : Nat.Prime 1637299 := by
  refine primeOfLucasCertificate 1637299 3 [(2, 1), (3, 2), (13, 1), (6997, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_6997, by reduce_mod_char; decide⟩

private theorem prime_1637723 : Nat.Prime 1637723 := by
  refine primeOfLucasCertificate 1637723 2 [(2, 1), (59, 1), (13879, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_13879, by reduce_mod_char; decide⟩

private theorem prime_1638149 : Nat.Prime 1638149 := by
  refine primeOfLucasCertificate 1638149 2 [(2, 2), (541, 1), (757, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩
  · exact ⟨prime_757, by reduce_mod_char; decide⟩

private theorem prime_1638569 : Nat.Prime 1638569 := by
  refine primeOfLucasCertificate 1638569 3 [(2, 3), (204821, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_204821, by reduce_mod_char; decide⟩

private theorem prime_1638991 : Nat.Prime 1638991 := by
  refine primeOfLucasCertificate 1638991 3 [(2, 1), (3, 2), (5, 1), (18211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_18211, by reduce_mod_char; decide⟩

private theorem prime_1639409 : Nat.Prime 1639409 := by
  refine primeOfLucasCertificate 1639409 3 [(2, 4), (79, 1), (1297, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_1297, by reduce_mod_char; decide⟩

private theorem prime_1639829 : Nat.Prime 1639829 := by
  refine primeOfLucasCertificate 1639829 2 [(2, 2), (197, 1), (2081, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩
  · exact ⟨prime_2081, by reduce_mod_char; decide⟩

private theorem prime_1640231 : Nat.Prime 1640231 := by
  refine primeOfLucasCertificate 1640231 13 [(2, 1), (5, 1), (164023, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_164023, by reduce_mod_char; decide⟩

private theorem prime_1640657 : Nat.Prime 1640657 := by
  refine primeOfLucasCertificate 1640657 3 [(2, 4), (41, 2), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_1641077 : Nat.Prime 1641077 := by
  refine primeOfLucasCertificate 1641077 3 [(2, 2), (83, 1), (4943, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_4943, by reduce_mod_char; decide⟩

private theorem prime_1641473 : Nat.Prime 1641473 := by
  refine primeOfLucasCertificate 1641473 3 [(2, 10), (7, 1), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_1641889 : Nat.Prime 1641889 := by
  refine primeOfLucasCertificate 1641889 13 [(2, 5), (3, 2), (5701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5701, by reduce_mod_char; decide⟩

private theorem prime_1642313 : Nat.Prime 1642313 := by
  refine primeOfLucasCertificate 1642313 3 [(2, 3), (7, 1), (29327, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29327, by reduce_mod_char; decide⟩

private theorem prime_1642741 : Nat.Prime 1642741 := by
  refine primeOfLucasCertificate 1642741 17 [(2, 2), (3, 1), (5, 1), (11, 1), (19, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_1643141 : Nat.Prime 1643141 := by
  refine primeOfLucasCertificate 1643141 2 [(2, 2), (5, 1), (29, 1), (2833, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_2833, by reduce_mod_char; decide⟩

private theorem prime_1643539 : Nat.Prime 1643539 := by
  refine primeOfLucasCertificate 1643539 3 [(2, 1), (3, 1), (13, 1), (19, 1), (1109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_1109, by reduce_mod_char; decide⟩

private theorem prime_1643963 : Nat.Prime 1643963 := by
  refine primeOfLucasCertificate 1643963 2 [(2, 1), (317, 1), (2593, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩
  · exact ⟨prime_2593, by reduce_mod_char; decide⟩

private theorem prime_1644373 : Nat.Prime 1644373 := by
  refine primeOfLucasCertificate 1644373 2 [(2, 2), (3, 2), (45677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_45677, by reduce_mod_char; decide⟩

private theorem prime_1644791 : Nat.Prime 1644791 := by
  refine primeOfLucasCertificate 1644791 7 [(2, 1), (5, 1), (7, 1), (23497, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23497, by reduce_mod_char; decide⟩

private theorem prime_1645211 : Nat.Prime 1645211 := by
  refine primeOfLucasCertificate 1645211 6 [(2, 1), (5, 1), (7, 1), (19, 1), (1237, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_1237, by reduce_mod_char; decide⟩

private theorem prime_1645613 : Nat.Prime 1645613 := by
  refine primeOfLucasCertificate 1645613 2 [(2, 2), (37, 1), (11119, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_11119, by reduce_mod_char; decide⟩

private theorem prime_1646033 : Nat.Prime 1646033 := by
  refine primeOfLucasCertificate 1646033 3 [(2, 4), (102877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_102877, by reduce_mod_char; decide⟩

private theorem prime_1646461 : Nat.Prime 1646461 := by
  refine primeOfLucasCertificate 1646461 2 [(2, 2), (3, 3), (5, 1), (3049, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3049, by reduce_mod_char; decide⟩

private theorem prime_1646861 : Nat.Prime 1646861 := by
  refine primeOfLucasCertificate 1646861 2 [(2, 2), (5, 1), (67, 1), (1229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_1229, by reduce_mod_char; decide⟩

private theorem prime_1647253 : Nat.Prime 1647253 := by
  refine primeOfLucasCertificate 1647253 5 [(2, 2), (3, 2), (45757, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_45757, by reduce_mod_char; decide⟩

private theorem prime_1647677 : Nat.Prime 1647677 := by
  refine primeOfLucasCertificate 1647677 2 [(2, 2), (411919, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_411919, by reduce_mod_char; decide⟩

private theorem prime_1648081 : Nat.Prime 1648081 := by
  refine primeOfLucasCertificate 1648081 11 [(2, 4), (3, 3), (5, 1), (7, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_1648499 : Nat.Prime 1648499 := by
  refine primeOfLucasCertificate 1648499 2 [(2, 1), (37, 1), (22277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_22277, by reduce_mod_char; decide⟩

private theorem prime_1648919 : Nat.Prime 1648919 := by
  refine primeOfLucasCertificate 1648919 19 [(2, 1), (824459, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_824459, by reduce_mod_char; decide⟩

private theorem prime_1649341 : Nat.Prime 1649341 := by
  refine primeOfLucasCertificate 1649341 10 [(2, 2), (3, 2), (5, 1), (7, 2), (11, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1649759 : Nat.Prime 1649759 := by
  refine primeOfLucasCertificate 1649759 17 [(2, 1), (11, 1), (31, 1), (41, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1650179 : Nat.Prime 1650179 := by
  refine primeOfLucasCertificate 1650179 2 [(2, 1), (509, 1), (1621, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩
  · exact ⟨prime_1621, by reduce_mod_char; decide⟩

private theorem prime_1650601 : Nat.Prime 1650601 := by
  refine primeOfLucasCertificate 1650601 11 [(2, 3), (3, 2), (5, 2), (7, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_1651019 : Nat.Prime 1651019 := by
  refine primeOfLucasCertificate 1651019 2 [(2, 1), (825509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_825509, by reduce_mod_char; decide⟩

private theorem prime_1651411 : Nat.Prime 1651411 := by
  refine primeOfLucasCertificate 1651411 2 [(2, 1), (3, 2), (5, 1), (59, 1), (311, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_311, by reduce_mod_char; decide⟩

private theorem prime_1651829 : Nat.Prime 1651829 := by
  refine primeOfLucasCertificate 1651829 2 [(2, 2), (37, 1), (11161, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_11161, by reduce_mod_char; decide⟩

private theorem prime_1652243 : Nat.Prime 1652243 := by
  refine primeOfLucasCertificate 1652243 2 [(2, 1), (151, 1), (5471, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩
  · exact ⟨prime_5471, by reduce_mod_char; decide⟩

private theorem prime_1652671 : Nat.Prime 1652671 := by
  refine primeOfLucasCertificate 1652671 6 [(2, 1), (3, 3), (5, 1), (6121, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_6121, by reduce_mod_char; decide⟩

private theorem prime_1653083 : Nat.Prime 1653083 := by
  refine primeOfLucasCertificate 1653083 2 [(2, 1), (826541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_826541, by reduce_mod_char; decide⟩

private theorem prime_1653511 : Nat.Prime 1653511 := by
  refine primeOfLucasCertificate 1653511 3 [(2, 1), (3, 1), (5, 1), (55117, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_55117, by reduce_mod_char; decide⟩

private theorem prime_1653929 : Nat.Prime 1653929 := by
  refine primeOfLucasCertificate 1653929 3 [(2, 3), (29, 1), (7129, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_7129, by reduce_mod_char; decide⟩

private theorem prime_1654357 : Nat.Prime 1654357 := by
  refine primeOfLucasCertificate 1654357 2 [(2, 2), (3, 1), (11, 1), (83, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_1654739 : Nat.Prime 1654739 := by
  refine primeOfLucasCertificate 1654739 2 [(2, 1), (827369, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_827369, by reduce_mod_char; decide⟩

private theorem prime_1655167 : Nat.Prime 1655167 := by
  refine primeOfLucasCertificate 1655167 21 [(2, 1), (3, 1), (19, 1), (14519, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_14519, by reduce_mod_char; decide⟩

private theorem prime_1655593 : Nat.Prime 1655593 := by
  refine primeOfLucasCertificate 1655593 5 [(2, 3), (3, 1), (101, 1), (683, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_683, by reduce_mod_char; decide⟩

private theorem prime_1656019 : Nat.Prime 1656019 := by
  refine primeOfLucasCertificate 1656019 12 [(2, 1), (3, 3), (7, 1), (13, 1), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_1656427 : Nat.Prime 1656427 := by
  refine primeOfLucasCertificate 1656427 2 [(2, 1), (3, 1), (359, 1), (769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩
  · exact ⟨prime_769, by reduce_mod_char; decide⟩

private theorem prime_1656847 : Nat.Prime 1656847 := by
  refine primeOfLucasCertificate 1656847 3 [(2, 1), (3, 2), (83, 1), (1109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_1109, by reduce_mod_char; decide⟩

private theorem prime_1657277 : Nat.Prime 1657277 := by
  refine primeOfLucasCertificate 1657277 2 [(2, 2), (317, 1), (1307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩
  · exact ⟨prime_1307, by reduce_mod_char; decide⟩

private theorem prime_1657699 : Nat.Prime 1657699 := by
  refine primeOfLucasCertificate 1657699 2 [(2, 1), (3, 1), (7, 1), (29, 1), (1361, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1361, by reduce_mod_char; decide⟩

private theorem prime_1658119 : Nat.Prime 1658119 := by
  refine primeOfLucasCertificate 1658119 6 [(2, 1), (3, 1), (7, 1), (11, 1), (37, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_1658533 : Nat.Prime 1658533 := by
  refine primeOfLucasCertificate 1658533 5 [(2, 2), (3, 1), (41, 1), (3371, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_3371, by reduce_mod_char; decide⟩

private theorem prime_1658963 : Nat.Prime 1658963 := by
  refine primeOfLucasCertificate 1658963 2 [(2, 1), (17, 1), (59, 1), (827, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_827, by reduce_mod_char; decide⟩

private theorem prime_1659373 : Nat.Prime 1659373 := by
  refine primeOfLucasCertificate 1659373 2 [(2, 2), (3, 1), (11, 1), (13, 1), (967, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_967, by reduce_mod_char; decide⟩

private theorem prime_1659797 : Nat.Prime 1659797 := by
  refine primeOfLucasCertificate 1659797 2 [(2, 2), (414949, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_414949, by reduce_mod_char; decide⟩

private theorem prime_1660207 : Nat.Prime 1660207 := by
  refine primeOfLucasCertificate 1660207 6 [(2, 1), (3, 1), (89, 1), (3109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_3109, by reduce_mod_char; decide⟩

private theorem prime_1660609 : Nat.Prime 1660609 := by
  refine primeOfLucasCertificate 1660609 7 [(2, 6), (3, 3), (31, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1661029 : Nat.Prime 1661029 := by
  refine primeOfLucasCertificate 1661029 2 [(2, 2), (3, 1), (97, 1), (1427, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_1427, by reduce_mod_char; decide⟩

private theorem prime_1661447 : Nat.Prime 1661447 := by
  refine primeOfLucasCertificate 1661447 5 [(2, 1), (277, 1), (2999, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩
  · exact ⟨prime_2999, by reduce_mod_char; decide⟩

private theorem prime_1661861 : Nat.Prime 1661861 := by
  refine primeOfLucasCertificate 1661861 3 [(2, 2), (5, 1), (83093, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_83093, by reduce_mod_char; decide⟩

private theorem prime_1662281 : Nat.Prime 1662281 := by
  refine primeOfLucasCertificate 1662281 3 [(2, 3), (5, 1), (29, 1), (1433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1433, by reduce_mod_char; decide⟩

private theorem prime_1662707 : Nat.Prime 1662707 := by
  refine primeOfLucasCertificate 1662707 2 [(2, 1), (37, 1), (22469, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_22469, by reduce_mod_char; decide⟩

private theorem prime_1663133 : Nat.Prime 1663133 := by
  refine primeOfLucasCertificate 1663133 2 [(2, 2), (415783, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_415783, by reduce_mod_char; decide⟩

private theorem prime_1663549 : Nat.Prime 1663549 := by
  refine primeOfLucasCertificate 1663549 2 [(2, 2), (3, 1), (138629, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_138629, by reduce_mod_char; decide⟩

private theorem prime_1663973 : Nat.Prime 1663973 := by
  refine primeOfLucasCertificate 1663973 2 [(2, 2), (415993, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_415993, by reduce_mod_char; decide⟩

private theorem prime_1664387 : Nat.Prime 1664387 := by
  refine primeOfLucasCertificate 1664387 2 [(2, 1), (139, 1), (5987, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩
  · exact ⟨prime_5987, by reduce_mod_char; decide⟩

private theorem prime_1664807 : Nat.Prime 1664807 := by
  refine primeOfLucasCertificate 1664807 5 [(2, 1), (11, 1), (13, 1), (5821, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_5821, by reduce_mod_char; decide⟩

private theorem prime_1665233 : Nat.Prime 1665233 := by
  refine primeOfLucasCertificate 1665233 3 [(2, 4), (199, 1), (523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩
  · exact ⟨prime_523, by reduce_mod_char; decide⟩

private theorem prime_1665659 : Nat.Prime 1665659 := by
  refine primeOfLucasCertificate 1665659 2 [(2, 1), (167, 1), (4987, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩
  · exact ⟨prime_4987, by reduce_mod_char; decide⟩

private theorem prime_1666081 : Nat.Prime 1666081 := by
  refine primeOfLucasCertificate 1666081 11 [(2, 5), (3, 2), (5, 1), (13, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_1666507 : Nat.Prime 1666507 := by
  refine primeOfLucasCertificate 1666507 3 [(2, 1), (3, 1), (277751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_277751, by reduce_mod_char; decide⟩

private theorem prime_1666933 : Nat.Prime 1666933 := by
  refine primeOfLucasCertificate 1666933 2 [(2, 2), (3, 1), (31, 1), (4481, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_4481, by reduce_mod_char; decide⟩

private theorem prime_1667363 : Nat.Prime 1667363 := by
  refine primeOfLucasCertificate 1667363 2 [(2, 1), (23, 1), (67, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_1667791 : Nat.Prime 1667791 := by
  refine primeOfLucasCertificate 1667791 3 [(2, 1), (3, 4), (5, 1), (29, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_1668211 : Nat.Prime 1668211 := by
  refine primeOfLucasCertificate 1668211 2 [(2, 1), (3, 1), (5, 1), (17, 1), (3271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3271, by reduce_mod_char; decide⟩

private theorem prime_1668629 : Nat.Prime 1668629 := by
  refine primeOfLucasCertificate 1668629 2 [(2, 2), (13, 1), (32089, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_32089, by reduce_mod_char; decide⟩

private theorem prime_1669049 : Nat.Prime 1669049 := by
  refine primeOfLucasCertificate 1669049 3 [(2, 3), (208631, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_208631, by reduce_mod_char; decide⟩

private theorem prime_1669471 : Nat.Prime 1669471 := by
  refine primeOfLucasCertificate 1669471 3 [(2, 1), (3, 1), (5, 1), (11, 1), (5059, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_5059, by reduce_mod_char; decide⟩

private theorem prime_1669897 : Nat.Prime 1669897 := by
  refine primeOfLucasCertificate 1669897 5 [(2, 3), (3, 5), (859, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_859, by reduce_mod_char; decide⟩

private theorem prime_1670327 : Nat.Prime 1670327 := by
  refine primeOfLucasCertificate 1670327 5 [(2, 1), (7, 1), (229, 1), (521, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩
  · exact ⟨prime_521, by reduce_mod_char; decide⟩

private theorem prime_1670741 : Nat.Prime 1670741 := by
  refine primeOfLucasCertificate 1670741 2 [(2, 2), (5, 1), (83537, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_83537, by reduce_mod_char; decide⟩

private theorem prime_1671161 : Nat.Prime 1671161 := by
  refine primeOfLucasCertificate 1671161 3 [(2, 3), (5, 1), (41, 1), (1019, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_1019, by reduce_mod_char; decide⟩

private theorem prime_1671581 : Nat.Prime 1671581 := by
  refine primeOfLucasCertificate 1671581 2 [(2, 2), (5, 1), (83579, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_83579, by reduce_mod_char; decide⟩

private theorem prime_1672009 : Nat.Prime 1672009 := by
  refine primeOfLucasCertificate 1672009 7 [(2, 3), (3, 1), (13, 1), (23, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_1672441 : Nat.Prime 1672441 := by
  refine primeOfLucasCertificate 1672441 23 [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_1672873 : Nat.Prime 1672873 := by
  refine primeOfLucasCertificate 1672873 7 [(2, 3), (3, 1), (43, 1), (1621, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_1621, by reduce_mod_char; decide⟩

private theorem prime_1673297 : Nat.Prime 1673297 := by
  refine primeOfLucasCertificate 1673297 3 [(2, 4), (23, 1), (4547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_4547, by reduce_mod_char; decide⟩

private theorem prime_1673723 : Nat.Prime 1673723 := by
  refine primeOfLucasCertificate 1673723 2 [(2, 1), (836861, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_836861, by reduce_mod_char; decide⟩

private theorem prime_1674151 : Nat.Prime 1674151 := by
  refine primeOfLucasCertificate 1674151 3 [(2, 1), (3, 1), (5, 2), (11161, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11161, by reduce_mod_char; decide⟩

private theorem prime_1674581 : Nat.Prime 1674581 := by
  refine primeOfLucasCertificate 1674581 3 [(2, 2), (5, 1), (101, 1), (829, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_829, by reduce_mod_char; decide⟩

private theorem prime_1675013 : Nat.Prime 1675013 := by
  refine primeOfLucasCertificate 1675013 2 [(2, 2), (53, 1), (7901, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_7901, by reduce_mod_char; decide⟩

private theorem prime_1675441 : Nat.Prime 1675441 := by
  refine primeOfLucasCertificate 1675441 7 [(2, 4), (3, 2), (5, 1), (13, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_1675873 : Nat.Prime 1675873 := by
  refine primeOfLucasCertificate 1675873 10 [(2, 5), (3, 2), (11, 1), (23, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_1676303 : Nat.Prime 1676303 := by
  refine primeOfLucasCertificate 1676303 5 [(2, 1), (17, 1), (47, 1), (1049, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_1049, by reduce_mod_char; decide⟩

private theorem prime_1676713 : Nat.Prime 1676713 := by
  refine primeOfLucasCertificate 1676713 5 [(2, 3), (3, 1), (19, 1), (3677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_3677, by reduce_mod_char; decide⟩

private theorem prime_1677133 : Nat.Prime 1677133 := by
  refine primeOfLucasCertificate 1677133 6 [(2, 2), (3, 3), (53, 1), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

private theorem prime_1677539 : Nat.Prime 1677539 := by
  refine primeOfLucasCertificate 1677539 2 [(2, 1), (838769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_838769, by reduce_mod_char; decide⟩

private theorem prime_1677971 : Nat.Prime 1677971 := by
  refine primeOfLucasCertificate 1677971 2 [(2, 1), (5, 1), (7, 1), (23971, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23971, by reduce_mod_char; decide⟩

private theorem prime_1678399 : Nat.Prime 1678399 := by
  refine primeOfLucasCertificate 1678399 3 [(2, 1), (3, 1), (467, 1), (599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_467, by reduce_mod_char; decide⟩
  · exact ⟨prime_599, by reduce_mod_char; decide⟩

private theorem prime_1678777 : Nat.Prime 1678777 := by
  refine primeOfLucasCertificate 1678777 5 [(2, 3), (3, 1), (11, 1), (6359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_6359, by reduce_mod_char; decide⟩

private theorem prime_1679203 : Nat.Prime 1679203 := by
  refine primeOfLucasCertificate 1679203 2 [(2, 1), (3, 2), (7, 1), (13327, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13327, by reduce_mod_char; decide⟩

private theorem prime_1679633 : Nat.Prime 1679633 := by
  refine primeOfLucasCertificate 1679633 3 [(2, 4), (113, 1), (929, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_929, by reduce_mod_char; decide⟩

private theorem prime_1680023 : Nat.Prime 1680023 := by
  refine primeOfLucasCertificate 1680023 5 [(2, 1), (37, 1), (73, 1), (311, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_311, by reduce_mod_char; decide⟩

private theorem prime_1680439 : Nat.Prime 1680439 := by
  refine primeOfLucasCertificate 1680439 3 [(2, 1), (3, 1), (47, 1), (59, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_1680871 : Nat.Prime 1680871 := by
  refine primeOfLucasCertificate 1680871 3 [(2, 1), (3, 1), (5, 1), (43, 1), (1303, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_1303, by reduce_mod_char; decide⟩

private theorem prime_1681289 : Nat.Prime 1681289 := by
  refine primeOfLucasCertificate 1681289 3 [(2, 3), (7, 2), (4289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_4289, by reduce_mod_char; decide⟩

private theorem prime_1681721 : Nat.Prime 1681721 := by
  refine primeOfLucasCertificate 1681721 6 [(2, 3), (5, 1), (42043, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_42043, by reduce_mod_char; decide⟩

private theorem prime_1682143 : Nat.Prime 1682143 := by
  refine primeOfLucasCertificate 1682143 3 [(2, 1), (3, 1), (7, 1), (11, 2), (331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩

private theorem prime_1682573 : Nat.Prime 1682573 := by
  refine primeOfLucasCertificate 1682573 2 [(2, 2), (547, 1), (769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_547, by reduce_mod_char; decide⟩
  · exact ⟨prime_769, by reduce_mod_char; decide⟩

private theorem prime_1682999 : Nat.Prime 1682999 := by
  refine primeOfLucasCertificate 1682999 13 [(2, 1), (883, 1), (953, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_883, by reduce_mod_char; decide⟩
  · exact ⟨prime_953, by reduce_mod_char; decide⟩

private theorem prime_1683403 : Nat.Prime 1683403 := by
  refine primeOfLucasCertificate 1683403 2 [(2, 1), (3, 1), (7, 1), (149, 1), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_1683817 : Nat.Prime 1683817 := by
  refine primeOfLucasCertificate 1683817 5 [(2, 3), (3, 1), (17, 1), (4127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_4127, by reduce_mod_char; decide⟩

private theorem prime_1684247 : Nat.Prime 1684247 := by
  refine primeOfLucasCertificate 1684247 5 [(2, 1), (67, 1), (12569, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_12569, by reduce_mod_char; decide⟩

private theorem prime_1684679 : Nat.Prime 1684679 := by
  refine primeOfLucasCertificate 1684679 19 [(2, 1), (842339, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_842339, by reduce_mod_char; decide⟩

private theorem prime_1685111 : Nat.Prime 1685111 := by
  refine primeOfLucasCertificate 1685111 7 [(2, 1), (5, 1), (7, 2), (19, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_1685543 : Nat.Prime 1685543 := by
  refine primeOfLucasCertificate 1685543 5 [(2, 1), (842771, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_842771, by reduce_mod_char; decide⟩

private theorem prime_1685963 : Nat.Prime 1685963 := by
  refine primeOfLucasCertificate 1685963 2 [(2, 1), (842981, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_842981, by reduce_mod_char; decide⟩

private theorem prime_1686389 : Nat.Prime 1686389 := by
  refine primeOfLucasCertificate 1686389 3 [(2, 2), (11, 1), (38327, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_38327, by reduce_mod_char; decide⟩

private theorem prime_1686779 : Nat.Prime 1686779 := by
  refine primeOfLucasCertificate 1686779 2 [(2, 1), (53, 1), (15913, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_15913, by reduce_mod_char; decide⟩

private theorem prime_1687193 : Nat.Prime 1687193 := by
  refine primeOfLucasCertificate 1687193 3 [(2, 3), (13, 1), (16223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_16223, by reduce_mod_char; decide⟩

private theorem prime_1687613 : Nat.Prime 1687613 := by
  refine primeOfLucasCertificate 1687613 2 [(2, 2), (179, 1), (2357, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩
  · exact ⟨prime_2357, by reduce_mod_char; decide⟩

private theorem prime_1688047 : Nat.Prime 1688047 := by
  refine primeOfLucasCertificate 1688047 3 [(2, 1), (3, 1), (353, 1), (797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩
  · exact ⟨prime_797, by reduce_mod_char; decide⟩

private theorem prime_1688471 : Nat.Prime 1688471 := by
  refine primeOfLucasCertificate 1688471 7 [(2, 1), (5, 1), (7, 1), (24121, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_24121, by reduce_mod_char; decide⟩

private theorem prime_1688903 : Nat.Prime 1688903 := by
  refine primeOfLucasCertificate 1688903 5 [(2, 1), (29, 1), (37, 1), (787, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_787, by reduce_mod_char; decide⟩

private theorem prime_1689319 : Nat.Prime 1689319 := by
  refine primeOfLucasCertificate 1689319 3 [(2, 1), (3, 2), (93851, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_93851, by reduce_mod_char; decide⟩

private theorem prime_1689739 : Nat.Prime 1689739 := by
  refine primeOfLucasCertificate 1689739 2 [(2, 1), (3, 1), (281623, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_281623, by reduce_mod_char; decide⟩

private theorem prime_1690153 : Nat.Prime 1690153 := by
  refine primeOfLucasCertificate 1690153 5 [(2, 3), (3, 1), (70423, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_70423, by reduce_mod_char; decide⟩

private theorem prime_1690573 : Nat.Prime 1690573 := by
  refine primeOfLucasCertificate 1690573 2 [(2, 2), (3, 1), (13, 1), (10837, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_10837, by reduce_mod_char; decide⟩

private theorem prime_1691003 : Nat.Prime 1691003 := by
  refine primeOfLucasCertificate 1691003 2 [(2, 1), (727, 1), (1163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_727, by reduce_mod_char; decide⟩
  · exact ⟨prime_1163, by reduce_mod_char; decide⟩

private theorem prime_1691429 : Nat.Prime 1691429 := by
  refine primeOfLucasCertificate 1691429 2 [(2, 2), (422857, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_422857, by reduce_mod_char; decide⟩

private theorem prime_1691863 : Nat.Prime 1691863 := by
  refine primeOfLucasCertificate 1691863 6 [(2, 1), (3, 1), (37, 1), (7621, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_7621, by reduce_mod_char; decide⟩

private theorem prime_1692293 : Nat.Prime 1692293 := by
  refine primeOfLucasCertificate 1692293 2 [(2, 2), (7, 1), (19, 1), (3181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_3181, by reduce_mod_char; decide⟩

private theorem prime_1692727 : Nat.Prime 1692727 := by
  refine primeOfLucasCertificate 1692727 5 [(2, 1), (3, 1), (7, 1), (41, 1), (983, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_983, by reduce_mod_char; decide⟩

private theorem prime_1693129 : Nat.Prime 1693129 := by
  refine primeOfLucasCertificate 1693129 41 [(2, 3), (3, 1), (19, 1), (47, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_1693553 : Nat.Prime 1693553 := by
  refine primeOfLucasCertificate 1693553 3 [(2, 4), (7, 1), (15121, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_15121, by reduce_mod_char; decide⟩

private theorem prime_1693987 : Nat.Prime 1693987 := by
  refine primeOfLucasCertificate 1693987 3 [(2, 1), (3, 1), (7, 1), (53, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_1694393 : Nat.Prime 1694393 := by
  refine primeOfLucasCertificate 1694393 3 [(2, 3), (7, 1), (79, 1), (383, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_383, by reduce_mod_char; decide⟩

private theorem prime_1694821 : Nat.Prime 1694821 := by
  refine primeOfLucasCertificate 1694821 6 [(2, 2), (3, 1), (5, 1), (47, 1), (601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩

private theorem prime_1695233 : Nat.Prime 1695233 := by
  refine primeOfLucasCertificate 1695233 5 [(2, 9), (7, 1), (11, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1695653 : Nat.Prime 1695653 := by
  refine primeOfLucasCertificate 1695653 2 [(2, 2), (7, 1), (23, 1), (2633, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_2633, by reduce_mod_char; decide⟩

private theorem prime_1696081 : Nat.Prime 1696081 := by
  refine primeOfLucasCertificate 1696081 11 [(2, 4), (3, 1), (5, 1), (37, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_1696511 : Nat.Prime 1696511 := by
  refine primeOfLucasCertificate 1696511 11 [(2, 1), (5, 1), (19, 1), (8929, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_8929, by reduce_mod_char; decide⟩

private theorem prime_1696943 : Nat.Prime 1696943 := by
  refine primeOfLucasCertificate 1696943 10 [(2, 1), (13, 1), (65267, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_65267, by reduce_mod_char; decide⟩

private theorem prime_1697357 : Nat.Prime 1697357 := by
  refine primeOfLucasCertificate 1697357 2 [(2, 2), (424339, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_424339, by reduce_mod_char; decide⟩

private theorem prime_1697771 : Nat.Prime 1697771 := by
  refine primeOfLucasCertificate 1697771 2 [(2, 1), (5, 1), (169777, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_169777, by reduce_mod_char; decide⟩

private theorem prime_1698167 : Nat.Prime 1698167 := by
  refine primeOfLucasCertificate 1698167 5 [(2, 1), (849083, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_849083, by reduce_mod_char; decide⟩

private theorem prime_1698569 : Nat.Prime 1698569 := by
  refine primeOfLucasCertificate 1698569 3 [(2, 3), (241, 1), (881, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩
  · exact ⟨prime_881, by reduce_mod_char; decide⟩

private theorem prime_1699001 : Nat.Prime 1699001 := by
  refine primeOfLucasCertificate 1699001 3 [(2, 3), (5, 3), (1699, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1699, by reduce_mod_char; decide⟩

private theorem prime_1699427 : Nat.Prime 1699427 := by
  refine primeOfLucasCertificate 1699427 2 [(2, 1), (47, 1), (101, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_1699853 : Nat.Prime 1699853 := by
  refine primeOfLucasCertificate 1699853 2 [(2, 2), (7, 1), (11, 1), (5519, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_5519, by reduce_mod_char; decide⟩

private theorem prime_1700287 : Nat.Prime 1700287 := by
  refine primeOfLucasCertificate 1700287 3 [(2, 1), (3, 1), (7, 1), (40483, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_40483, by reduce_mod_char; decide⟩

private theorem prime_1700719 : Nat.Prime 1700719 := by
  refine primeOfLucasCertificate 1700719 6 [(2, 1), (3, 1), (137, 1), (2069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_2069, by reduce_mod_char; decide⟩

private theorem prime_1701151 : Nat.Prime 1701151 := by
  refine primeOfLucasCertificate 1701151 3 [(2, 1), (3, 1), (5, 2), (11, 1), (1031, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1031, by reduce_mod_char; decide⟩

private theorem prime_1701577 : Nat.Prime 1701577 := by
  refine primeOfLucasCertificate 1701577 10 [(2, 3), (3, 2), (23633, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23633, by reduce_mod_char; decide⟩

private theorem prime_1702009 : Nat.Prime 1702009 := by
  refine primeOfLucasCertificate 1702009 17 [(2, 3), (3, 2), (7, 1), (11, 1), (307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩

private theorem prime_1702429 : Nat.Prime 1702429 := by
  refine primeOfLucasCertificate 1702429 2 [(2, 2), (3, 1), (7, 1), (13, 1), (1559, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1559, by reduce_mod_char; decide⟩

private theorem prime_1702849 : Nat.Prime 1702849 := by
  refine primeOfLucasCertificate 1702849 13 [(2, 6), (3, 1), (7, 2), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_1703269 : Nat.Prime 1703269 := by
  refine primeOfLucasCertificate 1703269 2 [(2, 2), (3, 4), (7, 1), (751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_751, by reduce_mod_char; decide⟩

private theorem prime_1703693 : Nat.Prime 1703693 := by
  refine primeOfLucasCertificate 1703693 2 [(2, 2), (19, 1), (29, 1), (773, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_773, by reduce_mod_char; decide⟩

private theorem prime_1704121 : Nat.Prime 1704121 := by
  refine primeOfLucasCertificate 1704121 7 [(2, 3), (3, 1), (5, 1), (11, 1), (1291, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1291, by reduce_mod_char; decide⟩

private theorem prime_1704551 : Nat.Prime 1704551 := by
  refine primeOfLucasCertificate 1704551 17 [(2, 1), (5, 2), (73, 1), (467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_467, by reduce_mod_char; decide⟩

private theorem prime_1704979 : Nat.Prime 1704979 := by
  refine primeOfLucasCertificate 1704979 3 [(2, 1), (3, 2), (11, 1), (79, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_1705409 : Nat.Prime 1705409 := by
  refine primeOfLucasCertificate 1705409 3 [(2, 6), (26647, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_26647, by reduce_mod_char; decide⟩

private theorem prime_1705843 : Nat.Prime 1705843 := by
  refine primeOfLucasCertificate 1705843 3 [(2, 1), (3, 2), (97, 1), (977, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_977, by reduce_mod_char; decide⟩

private theorem prime_1706251 : Nat.Prime 1706251 := by
  refine primeOfLucasCertificate 1706251 7 [(2, 1), (3, 1), (5, 5), (7, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_1706687 : Nat.Prime 1706687 := by
  refine primeOfLucasCertificate 1706687 5 [(2, 1), (359, 1), (2377, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩
  · exact ⟨prime_2377, by reduce_mod_char; decide⟩

private theorem prime_1707119 : Nat.Prime 1707119 := by
  refine primeOfLucasCertificate 1707119 7 [(2, 1), (7, 1), (121937, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_121937, by reduce_mod_char; decide⟩

private theorem prime_1707551 : Nat.Prime 1707551 := by
  refine primeOfLucasCertificate 1707551 31 [(2, 1), (5, 2), (13, 1), (37, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_1707983 : Nat.Prime 1707983 := by
  refine primeOfLucasCertificate 1707983 5 [(2, 1), (277, 1), (3083, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩
  · exact ⟨prime_3083, by reduce_mod_char; decide⟩

private theorem prime_1708411 : Nat.Prime 1708411 := by
  refine primeOfLucasCertificate 1708411 2 [(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_1708829 : Nat.Prime 1708829 := by
  refine primeOfLucasCertificate 1708829 3 [(2, 2), (11, 1), (71, 1), (547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_547, by reduce_mod_char; decide⟩

private theorem prime_1709263 : Nat.Prime 1709263 := by
  refine primeOfLucasCertificate 1709263 6 [(2, 1), (3, 5), (3517, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_3517, by reduce_mod_char; decide⟩

private theorem prime_1709699 : Nat.Prime 1709699 := by
  refine primeOfLucasCertificate 1709699 2 [(2, 1), (854849, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_854849, by reduce_mod_char; decide⟩

private theorem prime_1710131 : Nat.Prime 1710131 := by
  refine primeOfLucasCertificate 1710131 2 [(2, 1), (5, 1), (29, 1), (5897, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_5897, by reduce_mod_char; decide⟩

private theorem prime_1710539 : Nat.Prime 1710539 := by
  refine primeOfLucasCertificate 1710539 2 [(2, 1), (855269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_855269, by reduce_mod_char; decide⟩

private theorem prime_1710959 : Nat.Prime 1710959 := by
  refine primeOfLucasCertificate 1710959 17 [(2, 1), (71, 1), (12049, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_12049, by reduce_mod_char; decide⟩

private theorem prime_1711379 : Nat.Prime 1711379 := by
  refine primeOfLucasCertificate 1711379 2 [(2, 1), (269, 1), (3181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩
  · exact ⟨prime_3181, by reduce_mod_char; decide⟩

private theorem prime_1711813 : Nat.Prime 1711813 := by
  refine primeOfLucasCertificate 1711813 2 [(2, 2), (3, 1), (29, 1), (4919, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_4919, by reduce_mod_char; decide⟩

private theorem prime_1712237 : Nat.Prime 1712237 := by
  refine primeOfLucasCertificate 1712237 2 [(2, 2), (71, 1), (6029, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_6029, by reduce_mod_char; decide⟩

private theorem prime_1712639 : Nat.Prime 1712639 := by
  refine primeOfLucasCertificate 1712639 11 [(2, 1), (443, 1), (1933, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_443, by reduce_mod_char; decide⟩
  · exact ⟨prime_1933, by reduce_mod_char; decide⟩

private theorem prime_1713071 : Nat.Prime 1713071 := by
  refine primeOfLucasCertificate 1713071 29 [(2, 1), (5, 1), (107, 1), (1601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_1601, by reduce_mod_char; decide⟩

private theorem prime_1713497 : Nat.Prime 1713497 := by
  refine primeOfLucasCertificate 1713497 3 [(2, 3), (19, 1), (11273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_11273, by reduce_mod_char; decide⟩

private theorem prime_1713931 : Nat.Prime 1713931 := by
  refine primeOfLucasCertificate 1713931 3 [(2, 1), (3, 1), (5, 1), (57131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_57131, by reduce_mod_char; decide⟩

private theorem prime_1714327 : Nat.Prime 1714327 := by
  refine primeOfLucasCertificate 1714327 6 [(2, 1), (3, 1), (285721, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_285721, by reduce_mod_char; decide⟩

private theorem prime_1714759 : Nat.Prime 1714759 := by
  refine primeOfLucasCertificate 1714759 3 [(2, 1), (3, 1), (227, 1), (1259, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩
  · exact ⟨prime_1259, by reduce_mod_char; decide⟩

private theorem prime_1715177 : Nat.Prime 1715177 := by
  refine primeOfLucasCertificate 1715177 3 [(2, 3), (29, 1), (7393, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_7393, by reduce_mod_char; decide⟩

private theorem prime_1715603 : Nat.Prime 1715603 := by
  refine primeOfLucasCertificate 1715603 5 [(2, 1), (7, 1), (31, 1), (59, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_1716037 : Nat.Prime 1716037 := by
  refine primeOfLucasCertificate 1716037 2 [(2, 2), (3, 1), (7, 1), (31, 1), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

private theorem prime_1716469 : Nat.Prime 1716469 := by
  refine primeOfLucasCertificate 1716469 6 [(2, 2), (3, 1), (13, 1), (11003, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_11003, by reduce_mod_char; decide⟩

private theorem prime_1716901 : Nat.Prime 1716901 := by
  refine primeOfLucasCertificate 1716901 11 [(2, 2), (3, 1), (5, 2), (59, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_1717337 : Nat.Prime 1717337 := by
  refine primeOfLucasCertificate 1717337 3 [(2, 3), (214667, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_214667, by reduce_mod_char; decide⟩

private theorem prime_1717747 : Nat.Prime 1717747 := by
  refine primeOfLucasCertificate 1717747 3 [(2, 1), (3, 1), (67, 1), (4273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_4273, by reduce_mod_char; decide⟩

private theorem prime_1718177 : Nat.Prime 1718177 := by
  refine primeOfLucasCertificate 1718177 3 [(2, 5), (53693, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53693, by reduce_mod_char; decide⟩

private theorem prime_1718599 : Nat.Prime 1718599 := by
  refine primeOfLucasCertificate 1718599 3 [(2, 1), (3, 1), (7, 1), (17, 1), (29, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_1719001 : Nat.Prime 1719001 := by
  refine primeOfLucasCertificate 1719001 13 [(2, 3), (3, 2), (5, 3), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_1719433 : Nat.Prime 1719433 := by
  refine primeOfLucasCertificate 1719433 5 [(2, 3), (3, 2), (11, 1), (13, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_1719869 : Nat.Prime 1719869 := by
  refine primeOfLucasCertificate 1719869 2 [(2, 2), (41, 1), (10487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_10487, by reduce_mod_char; decide⟩

private theorem prime_1720307 : Nat.Prime 1720307 := by
  refine primeOfLucasCertificate 1720307 5 [(2, 1), (7, 1), (103, 1), (1193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_1193, by reduce_mod_char; decide⟩

private theorem prime_1720711 : Nat.Prime 1720711 := by
  refine primeOfLucasCertificate 1720711 3 [(2, 1), (3, 3), (5, 1), (6373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_6373, by reduce_mod_char; decide⟩

private theorem prime_1721149 : Nat.Prime 1721149 := by
  refine primeOfLucasCertificate 1721149 18 [(2, 2), (3, 1), (11, 1), (13, 1), (17, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1721579 : Nat.Prime 1721579 := by
  refine primeOfLucasCertificate 1721579 2 [(2, 1), (860789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_860789, by reduce_mod_char; decide⟩

private theorem prime_1722013 : Nat.Prime 1722013 := by
  refine primeOfLucasCertificate 1722013 2 [(2, 2), (3, 1), (143501, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_143501, by reduce_mod_char; decide⟩

private theorem prime_1722449 : Nat.Prime 1722449 := by
  refine primeOfLucasCertificate 1722449 3 [(2, 4), (7, 2), (13, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_1722883 : Nat.Prime 1722883 := by
  refine primeOfLucasCertificate 1722883 3 [(2, 1), (3, 1), (7, 1), (17, 1), (19, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_1723303 : Nat.Prime 1723303 := by
  refine primeOfLucasCertificate 1723303 5 [(2, 1), (3, 3), (7, 1), (47, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_1723727 : Nat.Prime 1723727 := by
  refine primeOfLucasCertificate 1723727 5 [(2, 1), (109, 1), (7907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩
  · exact ⟨prime_7907, by reduce_mod_char; decide⟩

private theorem prime_1724153 : Nat.Prime 1724153 := by
  refine primeOfLucasCertificate 1724153 3 [(2, 3), (127, 1), (1697, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_1697, by reduce_mod_char; decide⟩

private theorem prime_1724587 : Nat.Prime 1724587 := by
  refine primeOfLucasCertificate 1724587 3 [(2, 1), (3, 1), (23, 1), (12497, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_12497, by reduce_mod_char; decide⟩

private theorem prime_1725013 : Nat.Prime 1725013 := by
  refine primeOfLucasCertificate 1725013 2 [(2, 2), (3, 2), (47917, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47917, by reduce_mod_char; decide⟩

private theorem prime_1725419 : Nat.Prime 1725419 := by
  refine primeOfLucasCertificate 1725419 6 [(2, 1), (43, 1), (20063, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_20063, by reduce_mod_char; decide⟩

private theorem prime_1725833 : Nat.Prime 1725833 := by
  refine primeOfLucasCertificate 1725833 3 [(2, 3), (31, 1), (6959, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_6959, by reduce_mod_char; decide⟩

private theorem prime_1726267 : Nat.Prime 1726267 := by
  refine primeOfLucasCertificate 1726267 2 [(2, 1), (3, 1), (31, 1), (9281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_9281, by reduce_mod_char; decide⟩

private theorem prime_1726693 : Nat.Prime 1726693 := by
  refine primeOfLucasCertificate 1726693 5 [(2, 2), (3, 1), (11, 1), (103, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_1727129 : Nat.Prime 1727129 := by
  refine primeOfLucasCertificate 1727129 3 [(2, 3), (13, 1), (16607, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_16607, by reduce_mod_char; decide⟩

private theorem prime_1727563 : Nat.Prime 1727563 := by
  refine primeOfLucasCertificate 1727563 2 [(2, 1), (3, 1), (83, 1), (3469, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_3469, by reduce_mod_char; decide⟩

private theorem prime_1727989 : Nat.Prime 1727989 := by
  refine primeOfLucasCertificate 1727989 17 [(2, 2), (3, 1), (143999, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_143999, by reduce_mod_char; decide⟩

private theorem prime_1728409 : Nat.Prime 1728409 := by
  refine primeOfLucasCertificate 1728409 13 [(2, 3), (3, 1), (11, 1), (6547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_6547, by reduce_mod_char; decide⟩

private theorem prime_1728827 : Nat.Prime 1728827 := by
  refine primeOfLucasCertificate 1728827 2 [(2, 1), (11, 1), (78583, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_78583, by reduce_mod_char; decide⟩

private theorem prime_1729261 : Nat.Prime 1729261 := by
  refine primeOfLucasCertificate 1729261 6 [(2, 2), (3, 2), (5, 1), (13, 1), (739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_739, by reduce_mod_char; decide⟩

private theorem prime_1729697 : Nat.Prime 1729697 := by
  refine primeOfLucasCertificate 1729697 3 [(2, 5), (191, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_1730119 : Nat.Prime 1730119 := by
  refine primeOfLucasCertificate 1730119 3 [(2, 1), (3, 1), (13, 1), (41, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_1730551 : Nat.Prime 1730551 := by
  refine primeOfLucasCertificate 1730551 6 [(2, 1), (3, 1), (5, 2), (83, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_1730983 : Nat.Prime 1730983 := by
  refine primeOfLucasCertificate 1730983 7 [(2, 1), (3, 1), (11, 1), (26227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_26227, by reduce_mod_char; decide⟩

private theorem prime_1731421 : Nat.Prime 1731421 := by
  refine primeOfLucasCertificate 1731421 10 [(2, 2), (3, 2), (5, 1), (9619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_9619, by reduce_mod_char; decide⟩

private theorem prime_1731857 : Nat.Prime 1731857 := by
  refine primeOfLucasCertificate 1731857 3 [(2, 4), (7, 2), (47, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_1732277 : Nat.Prime 1732277 := by
  refine primeOfLucasCertificate 1732277 2 [(2, 2), (7, 1), (13, 1), (4759, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_4759, by reduce_mod_char; decide⟩

private theorem prime_1732697 : Nat.Prime 1732697 := by
  refine primeOfLucasCertificate 1732697 3 [(2, 3), (7, 1), (30941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_30941, by reduce_mod_char; decide⟩

private theorem prime_1733129 : Nat.Prime 1733129 := by
  refine primeOfLucasCertificate 1733129 3 [(2, 3), (216641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_216641, by reduce_mod_char; decide⟩

private theorem prime_1733549 : Nat.Prime 1733549 := by
  refine primeOfLucasCertificate 1733549 2 [(2, 2), (47, 1), (9221, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_9221, by reduce_mod_char; decide⟩

private theorem prime_1733981 : Nat.Prime 1733981 := by
  refine primeOfLucasCertificate 1733981 2 [(2, 2), (5, 1), (181, 1), (479, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩
  · exact ⟨prime_479, by reduce_mod_char; decide⟩

private theorem prime_1734401 : Nat.Prime 1734401 := by
  refine primeOfLucasCertificate 1734401 3 [(2, 8), (5, 2), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_1734827 : Nat.Prime 1734827 := by
  refine primeOfLucasCertificate 1734827 2 [(2, 1), (867413, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_867413, by reduce_mod_char; decide⟩

private theorem prime_1735259 : Nat.Prime 1735259 := by
  refine primeOfLucasCertificate 1735259 2 [(2, 1), (7, 1), (17, 1), (23, 1), (317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩

private theorem prime_1735687 : Nat.Prime 1735687 := by
  refine primeOfLucasCertificate 1735687 5 [(2, 1), (3, 2), (211, 1), (457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩
  · exact ⟨prime_457, by reduce_mod_char; decide⟩

private theorem prime_1736101 : Nat.Prime 1736101 := by
  refine primeOfLucasCertificate 1736101 2 [(2, 2), (3, 3), (5, 2), (643, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_643, by reduce_mod_char; decide⟩

private theorem prime_1736531 : Nat.Prime 1736531 := by
  refine primeOfLucasCertificate 1736531 2 [(2, 1), (5, 1), (211, 1), (823, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩
  · exact ⟨prime_823, by reduce_mod_char; decide⟩

private theorem prime_1736971 : Nat.Prime 1736971 := by
  refine primeOfLucasCertificate 1736971 2 [(2, 1), (3, 1), (5, 1), (57899, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_57899, by reduce_mod_char; decide⟩

private theorem prime_1737403 : Nat.Prime 1737403 := by
  refine primeOfLucasCertificate 1737403 5 [(2, 1), (3, 1), (47, 1), (61, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_1737821 : Nat.Prime 1737821 := by
  refine primeOfLucasCertificate 1737821 2 [(2, 2), (5, 1), (7, 1), (12413, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_12413, by reduce_mod_char; decide⟩

private theorem prime_1738211 : Nat.Prime 1738211 := by
  refine primeOfLucasCertificate 1738211 6 [(2, 1), (5, 1), (101, 1), (1721, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_1721, by reduce_mod_char; decide⟩

private theorem prime_1738651 : Nat.Prime 1738651 := by
  refine primeOfLucasCertificate 1738651 2 [(2, 1), (3, 1), (5, 2), (67, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_1739063 : Nat.Prime 1739063 := by
  refine primeOfLucasCertificate 1739063 5 [(2, 1), (13, 1), (211, 1), (317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩

private theorem prime_1739483 : Nat.Prime 1739483 := by
  refine primeOfLucasCertificate 1739483 2 [(2, 1), (263, 1), (3307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩
  · exact ⟨prime_3307, by reduce_mod_char; decide⟩

private theorem prime_1739921 : Nat.Prime 1739921 := by
  refine primeOfLucasCertificate 1739921 6 [(2, 4), (5, 1), (7, 1), (13, 1), (239, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_239, by reduce_mod_char; decide⟩

private theorem prime_1740359 : Nat.Prime 1740359 := by
  refine primeOfLucasCertificate 1740359 11 [(2, 1), (17, 2), (3011, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3011, by reduce_mod_char; decide⟩

private theorem prime_1740793 : Nat.Prime 1740793 := by
  refine primeOfLucasCertificate 1740793 7 [(2, 3), (3, 1), (72533, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_72533, by reduce_mod_char; decide⟩

private theorem prime_1741231 : Nat.Prime 1741231 := by
  refine primeOfLucasCertificate 1741231 3 [(2, 1), (3, 3), (5, 1), (6449, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_6449, by reduce_mod_char; decide⟩

private theorem prime_1741657 : Nat.Prime 1741657 := by
  refine primeOfLucasCertificate 1741657 5 [(2, 3), (3, 1), (7, 2), (1481, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1481, by reduce_mod_char; decide⟩

private theorem prime_1742077 : Nat.Prime 1742077 := by
  refine primeOfLucasCertificate 1742077 5 [(2, 2), (3, 2), (7, 1), (31, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_1742513 : Nat.Prime 1742513 := by
  refine primeOfLucasCertificate 1742513 3 [(2, 4), (108907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_108907, by reduce_mod_char; decide⟩

private theorem prime_1742947 : Nat.Prime 1742947 := by
  refine primeOfLucasCertificate 1742947 2 [(2, 1), (3, 1), (19, 1), (15289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_15289, by reduce_mod_char; decide⟩

private theorem prime_1743359 : Nat.Prime 1743359 := by
  refine primeOfLucasCertificate 1743359 7 [(2, 1), (871679, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_871679, by reduce_mod_char; decide⟩

private theorem prime_1743793 : Nat.Prime 1743793 := by
  refine primeOfLucasCertificate 1743793 10 [(2, 4), (3, 1), (17, 1), (2137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_2137, by reduce_mod_char; decide⟩

private theorem prime_1744231 : Nat.Prime 1744231 := by
  refine primeOfLucasCertificate 1744231 3 [(2, 1), (3, 1), (5, 1), (53, 1), (1097, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_1097, by reduce_mod_char; decide⟩

private theorem prime_1744663 : Nat.Prime 1744663 := by
  refine primeOfLucasCertificate 1744663 5 [(2, 1), (3, 1), (313, 1), (929, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_313, by reduce_mod_char; decide⟩
  · exact ⟨prime_929, by reduce_mod_char; decide⟩

private theorem prime_1745087 : Nat.Prime 1745087 := by
  refine primeOfLucasCertificate 1745087 5 [(2, 1), (7, 2), (17807, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17807, by reduce_mod_char; decide⟩

private theorem prime_1745519 : Nat.Prime 1745519 := by
  refine primeOfLucasCertificate 1745519 17 [(2, 1), (739, 1), (1181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_739, by reduce_mod_char; decide⟩
  · exact ⟨prime_1181, by reduce_mod_char; decide⟩

private theorem prime_1745957 : Nat.Prime 1745957 := by
  refine primeOfLucasCertificate 1745957 2 [(2, 2), (37, 1), (47, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_1746397 : Nat.Prime 1746397 := by
  refine primeOfLucasCertificate 1746397 6 [(2, 2), (3, 2), (139, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

private theorem prime_1746821 : Nat.Prime 1746821 := by
  refine primeOfLucasCertificate 1746821 3 [(2, 2), (5, 1), (167, 1), (523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩
  · exact ⟨prime_523, by reduce_mod_char; decide⟩

private theorem prime_1747247 : Nat.Prime 1747247 := by
  refine primeOfLucasCertificate 1747247 5 [(2, 1), (383, 1), (2281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_383, by reduce_mod_char; decide⟩
  · exact ⟨prime_2281, by reduce_mod_char; decide⟩

private theorem prime_1747661 : Nat.Prime 1747661 := by
  refine primeOfLucasCertificate 1747661 2 [(2, 2), (5, 1), (87383, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_87383, by reduce_mod_char; decide⟩

private theorem prime_1748083 : Nat.Prime 1748083 := by
  refine primeOfLucasCertificate 1748083 2 [(2, 1), (3, 1), (7, 1), (41621, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41621, by reduce_mod_char; decide⟩

private theorem prime_1748519 : Nat.Prime 1748519 := by
  refine primeOfLucasCertificate 1748519 11 [(2, 1), (17, 1), (51427, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_51427, by reduce_mod_char; decide⟩

private theorem prime_1748959 : Nat.Prime 1748959 := by
  refine primeOfLucasCertificate 1748959 3 [(2, 1), (3, 1), (31, 1), (9403, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_9403, by reduce_mod_char; decide⟩

private theorem prime_1749389 : Nat.Prime 1749389 := by
  refine primeOfLucasCertificate 1749389 2 [(2, 2), (41, 1), (10667, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_10667, by reduce_mod_char; decide⟩

private theorem prime_1749779 : Nat.Prime 1749779 := by
  refine primeOfLucasCertificate 1749779 2 [(2, 1), (874889, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_874889, by reduce_mod_char; decide⟩

private theorem prime_1750193 : Nat.Prime 1750193 := by
  refine primeOfLucasCertificate 1750193 3 [(2, 4), (109387, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_109387, by reduce_mod_char; decide⟩

private theorem prime_1750631 : Nat.Prime 1750631 := by
  refine primeOfLucasCertificate 1750631 11 [(2, 1), (5, 1), (7, 1), (89, 1), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_1751063 : Nat.Prime 1751063 := by
  refine primeOfLucasCertificate 1751063 5 [(2, 1), (37, 1), (23663, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_23663, by reduce_mod_char; decide⟩

private theorem prime_1751467 : Nat.Prime 1751467 := by
  refine primeOfLucasCertificate 1751467 3 [(2, 1), (3, 1), (83, 1), (3517, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_3517, by reduce_mod_char; decide⟩

private theorem prime_1751891 : Nat.Prime 1751891 := by
  refine primeOfLucasCertificate 1751891 2 [(2, 1), (5, 1), (7, 1), (29, 1), (863, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_863, by reduce_mod_char; decide⟩

private theorem prime_1752323 : Nat.Prime 1752323 := by
  refine primeOfLucasCertificate 1752323 2 [(2, 1), (11, 2), (13, 1), (557, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_557, by reduce_mod_char; decide⟩

private theorem prime_1752757 : Nat.Prime 1752757 := by
  refine primeOfLucasCertificate 1752757 6 [(2, 2), (3, 1), (146063, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_146063, by reduce_mod_char; decide⟩

private theorem prime_1753181 : Nat.Prime 1753181 := by
  refine primeOfLucasCertificate 1753181 2 [(2, 2), (5, 1), (11, 1), (13, 1), (613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_613, by reduce_mod_char; decide⟩

private theorem prime_1753613 : Nat.Prime 1753613 := by
  refine primeOfLucasCertificate 1753613 3 [(2, 2), (7, 2), (23, 1), (389, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_389, by reduce_mod_char; decide⟩

private theorem prime_1754033 : Nat.Prime 1754033 := by
  refine primeOfLucasCertificate 1754033 3 [(2, 4), (7, 1), (15661, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_15661, by reduce_mod_char; decide⟩

private theorem prime_1754461 : Nat.Prime 1754461 := by
  refine primeOfLucasCertificate 1754461 13 [(2, 2), (3, 5), (5, 1), (19, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_1754899 : Nat.Prime 1754899 := by
  refine primeOfLucasCertificate 1754899 2 [(2, 1), (3, 1), (292483, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_292483, by reduce_mod_char; decide⟩

private theorem prime_1755331 : Nat.Prime 1755331 := by
  refine primeOfLucasCertificate 1755331 10 [(2, 1), (3, 1), (5, 1), (58511, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_58511, by reduce_mod_char; decide⟩

private theorem prime_1755773 : Nat.Prime 1755773 := by
  refine primeOfLucasCertificate 1755773 2 [(2, 2), (109, 1), (4027, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩
  · exact ⟨prime_4027, by reduce_mod_char; decide⟩

private theorem prime_1756213 : Nat.Prime 1756213 := by
  refine primeOfLucasCertificate 1756213 2 [(2, 2), (3, 1), (31, 1), (4721, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_4721, by reduce_mod_char; decide⟩

private theorem prime_1756639 : Nat.Prime 1756639 := by
  refine primeOfLucasCertificate 1756639 6 [(2, 1), (3, 2), (13, 1), (7507, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_7507, by reduce_mod_char; decide⟩

private theorem prime_1757071 : Nat.Prime 1757071 := by
  refine primeOfLucasCertificate 1757071 3 [(2, 1), (3, 2), (5, 1), (7, 1), (2789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2789, by reduce_mod_char; decide⟩

private theorem prime_1757491 : Nat.Prime 1757491 := by
  refine primeOfLucasCertificate 1757491 15 [(2, 1), (3, 1), (5, 1), (7, 1), (8369, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_8369, by reduce_mod_char; decide⟩

private theorem prime_1757927 : Nat.Prime 1757927 := by
  refine primeOfLucasCertificate 1757927 5 [(2, 1), (43, 1), (20441, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_20441, by reduce_mod_char; decide⟩

private theorem prime_1758359 : Nat.Prime 1758359 := by
  refine primeOfLucasCertificate 1758359 7 [(2, 1), (7, 1), (125597, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_125597, by reduce_mod_char; decide⟩

theorem gapBatch036 : ∀ x : ℕ, 1636928 ≤ x → x ≤ 1656856 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1636928 1656856 [
    (⟨1636927, prime_1636927⟩, 1637353), (⟨1637299, prime_1637299⟩, 1637725), (⟨1637723, prime_1637723⟩, 1638149),
    (⟨1638149, prime_1638149⟩, 1638575), (⟨1638569, prime_1638569⟩, 1638995), (⟨1638991, prime_1638991⟩, 1639417),
    (⟨1639409, prime_1639409⟩, 1639835), (⟨1639829, prime_1639829⟩, 1640255), (⟨1640231, prime_1640231⟩, 1640657),
    (⟨1640657, prime_1640657⟩, 1641083), (⟨1641077, prime_1641077⟩, 1641504), (⟨1641473, prime_1641473⟩, 1641900),
    (⟨1641889, prime_1641889⟩, 1642316), (⟨1642313, prime_1642313⟩, 1642740), (⟨1642741, prime_1642741⟩, 1643168),
    (⟨1643141, prime_1643141⟩, 1643568), (⟨1643539, prime_1643539⟩, 1643966), (⟨1643963, prime_1643963⟩, 1644390),
    (⟨1644373, prime_1644373⟩, 1644800), (⟨1644791, prime_1644791⟩, 1645218), (⟨1645211, prime_1645211⟩, 1645638),
    (⟨1645613, prime_1645613⟩, 1646040), (⟨1646033, prime_1646033⟩, 1646460), (⟨1646461, prime_1646461⟩, 1646888),
    (⟨1646861, prime_1646861⟩, 1647288), (⟨1647253, prime_1647253⟩, 1647680), (⟨1647677, prime_1647677⟩, 1648104),
    (⟨1648081, prime_1648081⟩, 1648508), (⟨1648499, prime_1648499⟩, 1648926), (⟨1648919, prime_1648919⟩, 1649347),
    (⟨1649341, prime_1649341⟩, 1649769), (⟨1649759, prime_1649759⟩, 1650187), (⟨1650179, prime_1650179⟩, 1650607),
    (⟨1650601, prime_1650601⟩, 1651029), (⟨1651019, prime_1651019⟩, 1651447), (⟨1651411, prime_1651411⟩, 1651839),
    (⟨1651829, prime_1651829⟩, 1652257), (⟨1652243, prime_1652243⟩, 1652671), (⟨1652671, prime_1652671⟩, 1653099),
    (⟨1653083, prime_1653083⟩, 1653511), (⟨1653511, prime_1653511⟩, 1653939), (⟨1653929, prime_1653929⟩, 1654357),
    (⟨1654357, prime_1654357⟩, 1654785), (⟨1654739, prime_1654739⟩, 1655167), (⟨1655167, prime_1655167⟩, 1655595),
    (⟨1655593, prime_1655593⟩, 1656021), (⟨1656019, prime_1656019⟩, 1656447), (⟨1656427, prime_1656427⟩, 1656856)] (by decide +kernel)

theorem gapBatch037 : ∀ x : ℕ, 1656857 ≤ x → x ≤ 1677144 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1656857 1677144 [
    (⟨1656847, prime_1656847⟩, 1657276), (⟨1657277, prime_1657277⟩, 1657706), (⟨1657699, prime_1657699⟩, 1658128),
    (⟨1658119, prime_1658119⟩, 1658548), (⟨1658533, prime_1658533⟩, 1658962), (⟨1658963, prime_1658963⟩, 1659392),
    (⟨1659373, prime_1659373⟩, 1659802), (⟨1659797, prime_1659797⟩, 1660226), (⟨1660207, prime_1660207⟩, 1660636),
    (⟨1660609, prime_1660609⟩, 1661038), (⟨1661029, prime_1661029⟩, 1661458), (⟨1661447, prime_1661447⟩, 1661876),
    (⟨1661861, prime_1661861⟩, 1662290), (⟨1662281, prime_1662281⟩, 1662710), (⟨1662707, prime_1662707⟩, 1663136),
    (⟨1663133, prime_1663133⟩, 1663562), (⟨1663549, prime_1663549⟩, 1663978), (⟨1663973, prime_1663973⟩, 1664402),
    (⟨1664387, prime_1664387⟩, 1664817), (⟨1664807, prime_1664807⟩, 1665237), (⟨1665233, prime_1665233⟩, 1665663),
    (⟨1665659, prime_1665659⟩, 1666089), (⟨1666081, prime_1666081⟩, 1666511), (⟨1666507, prime_1666507⟩, 1666937),
    (⟨1666933, prime_1666933⟩, 1667363), (⟨1667363, prime_1667363⟩, 1667793), (⟨1667791, prime_1667791⟩, 1668221),
    (⟨1668211, prime_1668211⟩, 1668641), (⟨1668629, prime_1668629⟩, 1669059), (⟨1669049, prime_1669049⟩, 1669479),
    (⟨1669471, prime_1669471⟩, 1669901), (⟨1669897, prime_1669897⟩, 1670327), (⟨1670327, prime_1670327⟩, 1670757),
    (⟨1670741, prime_1670741⟩, 1671171), (⟨1671161, prime_1671161⟩, 1671591), (⟨1671581, prime_1671581⟩, 1672011),
    (⟨1672009, prime_1672009⟩, 1672440), (⟨1672441, prime_1672441⟩, 1672872), (⟨1672873, prime_1672873⟩, 1673304),
    (⟨1673297, prime_1673297⟩, 1673728), (⟨1673723, prime_1673723⟩, 1674154), (⟨1674151, prime_1674151⟩, 1674582),
    (⟨1674581, prime_1674581⟩, 1675012), (⟨1675013, prime_1675013⟩, 1675444), (⟨1675441, prime_1675441⟩, 1675872),
    (⟨1675873, prime_1675873⟩, 1676304), (⟨1676303, prime_1676303⟩, 1676734), (⟨1676713, prime_1676713⟩, 1677144)] (by decide +kernel)

theorem gapBatch038 : ∀ x : ℕ, 1677145 ≤ x → x ≤ 1697377 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1677145 1697377 [
    (⟨1677133, prime_1677133⟩, 1677564), (⟨1677539, prime_1677539⟩, 1677970), (⟨1677971, prime_1677971⟩, 1678402),
    (⟨1678399, prime_1678399⟩, 1678830), (⟨1678777, prime_1678777⟩, 1679208), (⟨1679203, prime_1679203⟩, 1679634),
    (⟨1679633, prime_1679633⟩, 1680065), (⟨1680023, prime_1680023⟩, 1680455), (⟨1680439, prime_1680439⟩, 1680871),
    (⟨1680871, prime_1680871⟩, 1681303), (⟨1681289, prime_1681289⟩, 1681721), (⟨1681721, prime_1681721⟩, 1682153),
    (⟨1682143, prime_1682143⟩, 1682575), (⟨1682573, prime_1682573⟩, 1683005), (⟨1682999, prime_1682999⟩, 1683431),
    (⟨1683403, prime_1683403⟩, 1683835), (⟨1683817, prime_1683817⟩, 1684249), (⟨1684247, prime_1684247⟩, 1684679),
    (⟨1684679, prime_1684679⟩, 1685111), (⟨1685111, prime_1685111⟩, 1685543), (⟨1685543, prime_1685543⟩, 1685975),
    (⟨1685963, prime_1685963⟩, 1686395), (⟨1686389, prime_1686389⟩, 1686821), (⟨1686779, prime_1686779⟩, 1687211),
    (⟨1687193, prime_1687193⟩, 1687625), (⟨1687613, prime_1687613⟩, 1688046), (⟨1688047, prime_1688047⟩, 1688480),
    (⟨1688471, prime_1688471⟩, 1688904), (⟨1688903, prime_1688903⟩, 1689336), (⟨1689319, prime_1689319⟩, 1689752),
    (⟨1689739, prime_1689739⟩, 1690172), (⟨1690153, prime_1690153⟩, 1690586), (⟨1690573, prime_1690573⟩, 1691006),
    (⟨1691003, prime_1691003⟩, 1691436), (⟨1691429, prime_1691429⟩, 1691862), (⟨1691863, prime_1691863⟩, 1692296),
    (⟨1692293, prime_1692293⟩, 1692726), (⟨1692727, prime_1692727⟩, 1693160), (⟨1693129, prime_1693129⟩, 1693562),
    (⟨1693553, prime_1693553⟩, 1693986), (⟨1693987, prime_1693987⟩, 1694420), (⟨1694393, prime_1694393⟩, 1694826),
    (⟨1694821, prime_1694821⟩, 1695254), (⟨1695233, prime_1695233⟩, 1695667), (⟨1695653, prime_1695653⟩, 1696087),
    (⟨1696081, prime_1696081⟩, 1696515), (⟨1696511, prime_1696511⟩, 1696945), (⟨1696943, prime_1696943⟩, 1697377)] (by decide +kernel)

theorem gapBatch039 : ∀ x : ℕ, 1697378 ≤ x → x ≤ 1717773 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1697378 1717773 [
    (⟨1697357, prime_1697357⟩, 1697791), (⟨1697771, prime_1697771⟩, 1698205), (⟨1698167, prime_1698167⟩, 1698601),
    (⟨1698569, prime_1698569⟩, 1699003), (⟨1699001, prime_1699001⟩, 1699435), (⟨1699427, prime_1699427⟩, 1699861),
    (⟨1699853, prime_1699853⟩, 1700287), (⟨1700287, prime_1700287⟩, 1700721), (⟨1700719, prime_1700719⟩, 1701153),
    (⟨1701151, prime_1701151⟩, 1701585), (⟨1701577, prime_1701577⟩, 1702011), (⟨1702009, prime_1702009⟩, 1702443),
    (⟨1702429, prime_1702429⟩, 1702863), (⟨1702849, prime_1702849⟩, 1703283), (⟨1703269, prime_1703269⟩, 1703704),
    (⟨1703693, prime_1703693⟩, 1704128), (⟨1704121, prime_1704121⟩, 1704556), (⟨1704551, prime_1704551⟩, 1704986),
    (⟨1704979, prime_1704979⟩, 1705414), (⟨1705409, prime_1705409⟩, 1705844), (⟨1705843, prime_1705843⟩, 1706278),
    (⟨1706251, prime_1706251⟩, 1706686), (⟨1706687, prime_1706687⟩, 1707122), (⟨1707119, prime_1707119⟩, 1707554),
    (⟨1707551, prime_1707551⟩, 1707986), (⟨1707983, prime_1707983⟩, 1708418), (⟨1708411, prime_1708411⟩, 1708846),
    (⟨1708829, prime_1708829⟩, 1709264), (⟨1709263, prime_1709263⟩, 1709698), (⟨1709699, prime_1709699⟩, 1710134),
    (⟨1710131, prime_1710131⟩, 1710566), (⟨1710539, prime_1710539⟩, 1710974), (⟨1710959, prime_1710959⟩, 1711395),
    (⟨1711379, prime_1711379⟩, 1711815), (⟨1711813, prime_1711813⟩, 1712249), (⟨1712237, prime_1712237⟩, 1712673),
    (⟨1712639, prime_1712639⟩, 1713075), (⟨1713071, prime_1713071⟩, 1713507), (⟨1713497, prime_1713497⟩, 1713933),
    (⟨1713931, prime_1713931⟩, 1714367), (⟨1714327, prime_1714327⟩, 1714763), (⟨1714759, prime_1714759⟩, 1715195),
    (⟨1715177, prime_1715177⟩, 1715613), (⟨1715603, prime_1715603⟩, 1716039), (⟨1716037, prime_1716037⟩, 1716473),
    (⟨1716469, prime_1716469⟩, 1716905), (⟨1716901, prime_1716901⟩, 1717337), (⟨1717337, prime_1717337⟩, 1717773)] (by decide +kernel)

theorem gapBatch040 : ∀ x : ℕ, 1717774 ≤ x → x ≤ 1738260 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1717774 1738260 [
    (⟨1717747, prime_1717747⟩, 1718183), (⟨1718177, prime_1718177⟩, 1718613), (⟨1718599, prime_1718599⟩, 1719035),
    (⟨1719001, prime_1719001⟩, 1719438), (⟨1719433, prime_1719433⟩, 1719870), (⟨1719869, prime_1719869⟩, 1720306),
    (⟨1720307, prime_1720307⟩, 1720744), (⟨1720711, prime_1720711⟩, 1721148), (⟨1721149, prime_1721149⟩, 1721586),
    (⟨1721579, prime_1721579⟩, 1722016), (⟨1722013, prime_1722013⟩, 1722450), (⟨1722449, prime_1722449⟩, 1722886),
    (⟨1722883, prime_1722883⟩, 1723320), (⟨1723303, prime_1723303⟩, 1723740), (⟨1723727, prime_1723727⟩, 1724164),
    (⟨1724153, prime_1724153⟩, 1724590), (⟨1724587, prime_1724587⟩, 1725024), (⟨1725013, prime_1725013⟩, 1725450),
    (⟨1725419, prime_1725419⟩, 1725856), (⟨1725833, prime_1725833⟩, 1726270), (⟨1726267, prime_1726267⟩, 1726704),
    (⟨1726693, prime_1726693⟩, 1727131), (⟨1727129, prime_1727129⟩, 1727567), (⟨1727563, prime_1727563⟩, 1728001),
    (⟨1727989, prime_1727989⟩, 1728427), (⟨1728409, prime_1728409⟩, 1728847), (⟨1728827, prime_1728827⟩, 1729265),
    (⟨1729261, prime_1729261⟩, 1729699), (⟨1729697, prime_1729697⟩, 1730135), (⟨1730119, prime_1730119⟩, 1730557),
    (⟨1730551, prime_1730551⟩, 1730989), (⟨1730983, prime_1730983⟩, 1731421), (⟨1731421, prime_1731421⟩, 1731859),
    (⟨1731857, prime_1731857⟩, 1732295), (⟨1732277, prime_1732277⟩, 1732715), (⟨1732697, prime_1732697⟩, 1733135),
    (⟨1733129, prime_1733129⟩, 1733567), (⟨1733549, prime_1733549⟩, 1733987), (⟨1733981, prime_1733981⟩, 1734419),
    (⟨1734401, prime_1734401⟩, 1734839), (⟨1734827, prime_1734827⟩, 1735266), (⟨1735259, prime_1735259⟩, 1735698),
    (⟨1735687, prime_1735687⟩, 1736126), (⟨1736101, prime_1736101⟩, 1736540), (⟨1736531, prime_1736531⟩, 1736970),
    (⟨1736971, prime_1736971⟩, 1737410), (⟨1737403, prime_1737403⟩, 1737842), (⟨1737821, prime_1737821⟩, 1738260)] (by decide +kernel)

theorem gapBatch041 : ∀ x : ℕ, 1738261 ≤ x → x ≤ 1758801 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1738261 1758801 [
    (⟨1738211, prime_1738211⟩, 1738650), (⟨1738651, prime_1738651⟩, 1739090), (⟨1739063, prime_1739063⟩, 1739502),
    (⟨1739483, prime_1739483⟩, 1739922), (⟨1739921, prime_1739921⟩, 1740360), (⟨1740359, prime_1740359⟩, 1740798),
    (⟨1740793, prime_1740793⟩, 1741232), (⟨1741231, prime_1741231⟩, 1741670), (⟨1741657, prime_1741657⟩, 1742096),
    (⟨1742077, prime_1742077⟩, 1742516), (⟨1742513, prime_1742513⟩, 1742953), (⟨1742947, prime_1742947⟩, 1743387),
    (⟨1743359, prime_1743359⟩, 1743799), (⟨1743793, prime_1743793⟩, 1744233), (⟨1744231, prime_1744231⟩, 1744671),
    (⟨1744663, prime_1744663⟩, 1745103), (⟨1745087, prime_1745087⟩, 1745527), (⟨1745519, prime_1745519⟩, 1745959),
    (⟨1745957, prime_1745957⟩, 1746397), (⟨1746397, prime_1746397⟩, 1746837), (⟨1746821, prime_1746821⟩, 1747261),
    (⟨1747247, prime_1747247⟩, 1747687), (⟨1747661, prime_1747661⟩, 1748101), (⟨1748083, prime_1748083⟩, 1748523),
    (⟨1748519, prime_1748519⟩, 1748959), (⟨1748959, prime_1748959⟩, 1749399), (⟨1749389, prime_1749389⟩, 1749829),
    (⟨1749779, prime_1749779⟩, 1750219), (⟨1750193, prime_1750193⟩, 1750633), (⟨1750631, prime_1750631⟩, 1751072),
    (⟨1751063, prime_1751063⟩, 1751504), (⟨1751467, prime_1751467⟩, 1751908), (⟨1751891, prime_1751891⟩, 1752332),
    (⟨1752323, prime_1752323⟩, 1752764), (⟨1752757, prime_1752757⟩, 1753198), (⟨1753181, prime_1753181⟩, 1753622),
    (⟨1753613, prime_1753613⟩, 1754054), (⟨1754033, prime_1754033⟩, 1754474), (⟨1754461, prime_1754461⟩, 1754902),
    (⟨1754899, prime_1754899⟩, 1755340), (⟨1755331, prime_1755331⟩, 1755772), (⟨1755773, prime_1755773⟩, 1756214),
    (⟨1756213, prime_1756213⟩, 1756654), (⟨1756639, prime_1756639⟩, 1757080), (⟨1757071, prime_1757071⟩, 1757512),
    (⟨1757491, prime_1757491⟩, 1757932), (⟨1757927, prime_1757927⟩, 1758368), (⟨1758359, prime_1758359⟩, 1758801)] (by decide +kernel)

end GrahamPrimeGaps.Part06
